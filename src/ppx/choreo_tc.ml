(** Combined typechecker and endpoint projector for choreographic expressions.

    We work directly on the ppxlib [expression] AST, carrying a small typing
    environment.  A single pass over the expression simultaneously:

    {ol
      {li validates choreographic constraints (process annotations, [com]/[select] usage)}
      {li computes the set of processes mentioned in the expression}
      {li builds the projected [expression] for every participant in scope}
    }

    The result is a {!tc_res} record.  Per-process projected code is then
    assembled into a [let rec ... and ...] group by {!typecheck_def}.

    Choreographic types ({!choreo_ty}):
    {ul
      {li [TyAt P]          — a base value owned by process [P]}
      {li [TyFun (ps, px, r)] — a function taking arguments [ps] (one per param),
          with proxy processes [px] and return type [r]}}

    Base-type checking is delegated to the OCaml compiler; we only track
    process ownership. *)

open Ppxlib
open Ast_builder.Default
open Ast_of_ocaml
open Choreo_proj
open Choreo_types


type tc_env = {
  procs : string list;
  (** Choreographic participants in scope. *)
  vars : (string * choreo_ty) list;
  (** Variable → type, most-recent binding first. *)
  topdefs : (string * (string list * choreo_ty * eff_call list)) list;
  (** Top-level choreographic definitions visible from this scope.
      Maps each name to [(proc_params, choreo_ty, topdef_effects)] where:
      - [choreo_ty] is the full signature (possibly a [TyFun] chain for defs
        with value parameters, or a plain type for zero-parameter defs).
      - [topdef_effects] is the effect set raised when the definition is
        invoked — only meaningful for zero-parameter (deferred) defs;
        defs with value parameters carry their effects inside the [TyFun] chain. *)
  effectdefs : (string * (string list * choreo_ty list * choreo_ty)) list;
  (** Top-level effect definitions visible from this scope.
      Maps each effect name to its [(proc_params, param_ty list, ret_ty)]. *)
  adtdefs : adt_def list;
  (** Top-level choreographic ADT definitions visible from this scope. *)
  effects_check : bool;
  (** When [true] (enabled by [[@effects_check]] on the [[%%choreff]] block),
      functions without [[@effects ...]] are treated as effect-free and
      [raised_effects] is validated against the declaration at each [tc_def].
      When [false], all effect annotations and [raised_effects] are ignored. *)
}

let empty_env = { procs = []; vars = []; topdefs = []; effectdefs = []; adtdefs = []; effects_check = false }

let add_var env x ty = { env with vars = (x, ty) :: env.vars }

let rec add_vars_from_pattern env pat ty = 
  match pat.ppat_desc, ty with
  | Ppat_any, _ | Ppat_constant _, _ -> env
  | Ppat_var { txt = x; _ }, _ -> add_var env x ty
  | Ppat_tuple pats, TyTuple tys when List.length pats = List.length tys ->
    List.fold_left2 add_vars_from_pattern env pats tys
  | Ppat_construct ({ txt = Lident ctor_name; _ }, args), TyADT (adt_name, proc_args) ->
    let adt_def = List.find_opt (fun ad -> ad.adt_name = adt_name) env.adtdefs in
    begin match adt_def with
    | None -> type_error "Choreff: Unknown ADT: %s" adt_name
    | Some { adt_ctors; adt_proc_params; _ } ->
      let subst = List.combine adt_proc_params proc_args in
      let ctor_def = List.find_opt (fun cd -> cd.ctor_name = ctor_name) adt_ctors in
      begin match ctor_def with
      | None -> type_error "Choreff: Unknown constructor %s for ADT %s" ctor_name adt_name
      | Some { ctor_args; _ } ->
          let ctor_arg_tys = List.map (subst_procs_in_ty subst) ctor_args in
          (match args, ctor_arg_tys with
            | None, [] -> env
            | Some (_, arg_pat), [arg_ty] -> add_vars_from_pattern env arg_pat arg_ty
            | Some (_, args_pat), args_ty -> add_vars_from_pattern env args_pat (TyTuple args_ty)
            | _ -> type_error "Choreff: Constructor %s for ADT %s expects %d argument(s)"
                        ctor_name adt_name (List.length ctor_arg_tys))
      end
    end
  | Ppat_constraint (p, _), _ -> add_vars_from_pattern env p ty
  | _ -> type_error "Choreff: Unsupported binding pattern: %s for type: %s" 
      (Format.asprintf "%a" Pprintast.pattern pat) (string_of_choreo_ty ty)

(** Result of the combined typecheck/project pass. *)
type tc_res = {
  expr_ty         : choreo_ty;
  (** Choreographic type of the expression. *)
  mentioned_procs : StringSet.t;
  (** All processes structurally mentioned in the expression. *)
  projections     : (string * expression) list;
  (** Association list mapping each process in [env.procs] to its
      projected [expression]. *)
  raised_effects  : eff_call list;
  (** Effects raised by evaluating this expression (only meaningful when
      [env.effects_check = true]). *)
}

type handler_branch_res_type =
  | ReturnRes of tc_res
  | HandleRes of string * (string list) * pattern * string * tc_res

(* ================================================================== *)
(** {1 Projection utilities} *)
(* ================================================================== *)

(** [make_projections env f] builds the projections list by applying [f] to
    each process in [env.procs]. *)
let make_projections (env : tc_env) (f : string -> expression) =
  List.map (fun proc -> (proc, f proc)) env.procs

(** [proj_of ~loc projections proc] retrieves the projection for [proc],
    defaulting to [bottom] if absent. *)
let proj_of ~loc projections proc =
  List.assoc_opt proc projections |> Option.value ~default:(bottom ~loc)

(** [union_mentioned res_list] unions the [mentioned_procs] fields of a list
    of [tc_res] values. *)
let union_mentioned res_list =
  List.fold_left (fun acc r -> StringSet.union acc r.mentioned_procs)
    StringSet.empty res_list

(** [make_error_res ~loc env msg] builds a [tc_res] where every process
    projection is an [[%ocaml.error]] node at [loc].  Used to embed
    type errors at the right source location instead of raising an exception
    that would escape to the enclosing [[%%choreff]] boundary. *)
let make_error_res ~loc (env : tc_env) msg : tc_res =
  {
    expr_ty = TyAt "_error";
    mentioned_procs = StringSet.of_list env.procs;
    raised_effects = [];
    projections = make_projections env (fun _ ->
      pexp_extension ~loc (Location.error_extensionf ~loc "%s" msg))
  }

let rec is_error_type (ty : choreo_ty) =
  match ty with
  | TyAt "_error" -> true
  | TyAt _ -> false
  | TyFun (param_ty, _, _, ret_ty) -> is_error_type param_ty || is_error_type ret_ty
  | TyTuple tys -> List.exists is_error_type tys
  | TyADT _ -> false

let is_error_res (r : tc_res) = is_error_type r.expr_ty

(* ================================================================== *)
(** {1 Per-case helpers} *)
(*
   Each helper below corresponds to one syntactic form.  It receives
   the already-computed tc_res values for sub-expressions (recursion
   was already done by typecheck_expr), and returns the tc_res for
   the whole form.
*)
(* ================================================================== *)

(** Collect all variable names bound by a pattern (does not recurse into sub-expressions). *)
let rec bound_in_pattern (pat : pattern) : StringSet.t =
  match pat.ppat_desc with
  | Ppat_var { txt = name; _ } -> StringSet.singleton name
  | Ppat_alias (p, { txt = name; _ }) -> StringSet.add name (bound_in_pattern p)
  | Ppat_tuple pats ->
    List.fold_left (fun acc p -> StringSet.union acc (bound_in_pattern p)) StringSet.empty pats
  | Ppat_construct (_, Some (_, p)) -> bound_in_pattern p
  | Ppat_record (fields, _) ->
    List.fold_left (fun acc (_, p) -> StringSet.union acc (bound_in_pattern p)) StringSet.empty fields
  | Ppat_or (p1, p2) -> StringSet.union (bound_in_pattern p1) (bound_in_pattern p2)
  | Ppat_constraint (p, _) -> bound_in_pattern p
  | _ -> StringSet.empty

(** Collect free identifiers in [expr] — names referenced but not locally bound within it.
    Accumulator is [(free, bound)] where [bound] is the set of locally-introduced names. *)
let free_idents_in_expr (expr : expression) : StringSet.t =
  let folder = object (self)
    inherit [StringSet.t * StringSet.t] Ast_traverse.fold as super

    (* Prevent the default fold from descending into patterns — we handle binding
       extraction via [bound_in_pattern] to keep [bound] accurate. *)
    method! pattern _ acc = acc

    method! expression e ((free, bound) as acc) =
      match e.pexp_desc with
      | Pexp_ident { txt = Lident name; _ } ->
        if StringSet.mem name bound then acc
        else (StringSet.add name free, bound)
      | Pexp_ident _ -> acc (* qualified names like M.x are never choreo vars *)
      | Pexp_function (params, _, Pfunction_body body) ->
        let acc = List.fold_left (fun (f, b) param ->
          match param.pparam_desc with
          | Pparam_val (_, Some default, pat) ->
            (* default is evaluated in outer scope, then pat extends bound for subsequent params *)
            let (f', _) = self#expression default (f, b) in
            (f', StringSet.union b (bound_in_pattern pat))
          | Pparam_val (_, None, pat) ->
            (f, StringSet.union b (bound_in_pattern pat))
          | Pparam_newtype _ -> (f, b)
        ) acc params in
        self#expression body acc
      | Pexp_function (_, _, Pfunction_cases (cases, _, _)) ->
        List.fold_left (fun (f, b) case ->
          let case_bound = StringSet.union b (bound_in_pattern case.pc_lhs) in
          let acc = Option.fold ~none:(f, case_bound) ~some:(fun g -> self#expression g (f, case_bound)) case.pc_guard in
          self#expression case.pc_rhs acc
        ) (free, bound) cases
      | Pexp_let (Nonrecursive, vbs, body) ->
        let acc = List.fold_left (fun a vb -> self#expression vb.pvb_expr a) (free, bound) vbs in
        let (f, b) = acc in
        let new_bound = List.fold_left (fun nb vb -> StringSet.union nb (bound_in_pattern vb.pvb_pat)) b vbs in
        self#expression body (f, new_bound)
      | Pexp_let (Recursive, vbs, body) ->
        let new_bound = List.fold_left
          (fun nb vb -> StringSet.union nb (bound_in_pattern vb.pvb_pat)) bound vbs in
        let acc = List.fold_left (fun a vb -> self#expression vb.pvb_expr a) (free, new_bound) vbs in
        self#expression body acc
      | Pexp_match (scrutinee, cases) | Pexp_try (scrutinee, cases) ->
        let acc = self#expression scrutinee (free, bound) in
        List.fold_left (fun (f, b) case ->
          let case_bound = StringSet.union b (bound_in_pattern case.pc_lhs) in
          let acc = Option.fold ~none:(f, case_bound) ~some:(fun g -> self#expression g (f, case_bound)) case.pc_guard in
          self#expression case.pc_rhs acc
        ) acc cases
      | Pexp_for (pat, e1, e2, _, body) ->
        let acc = self#expression e1 (free, bound) in
        let (f, b) = self#expression e2 acc in
        self#expression body (f, StringSet.union b (bound_in_pattern pat))
      | _ ->
        (* All other forms don't introduce bindings — let super recurse. *)
        super#expression e acc
  end in
  fst (folder#expression expr (StringSet.empty, StringSet.empty))

(** Check that all free choreographic variables in [base_expr] have types
    involving only [proc]. Returns [None] on success or [Some msg] on failure. *)
let check_local_expr_free_vars (env : tc_env) (proc : string) (base_expr : expression) : string option =
  let free = free_idents_in_expr base_expr in
  let violations =
    StringSet.fold (fun name acc ->
      match List.assoc_opt name env.vars with
      | None -> acc
      | Some ty ->
        let extra = StringSet.diff (mentioned_procs_of_ty ty) (StringSet.singleton proc) in
        if StringSet.is_empty extra then acc
        else (name, ty, extra) :: acc
    ) free []
  in
  match violations with
  | [] -> None
  | _ ->
    let lines = List.map (fun (name, ty, extra) ->
      Printf.sprintf "'%s' has type '%s' involving process(es) {%s}"
        name
        (string_of_choreo_ty ty)
        (String.concat ", " (StringSet.elements extra))
    ) violations in
    Some (Printf.sprintf
      "Choreff: local expression at %s uses variable(s) whose types involve other processes:\n  %s"
      proc (String.concat "\n  " lines))

(** Handle [[%at P body]]: a value localised to process [P]. *)
let tc_at_ext ~loc (env : tc_env) (proc : string) (base_expr : expression) : tc_res =
  match check_local_expr_free_vars env proc base_expr with
  | Some msg -> make_error_res ~loc env msg
  | None ->
    {
      expr_ty = TyAt proc;
      mentioned_procs = StringSet.singleton proc;
      raised_effects = [];
      projections = make_projections env (fun p -> if p = proc then base_expr else bottom ~loc)
    }

(** Handle [com (P, Q)]: communication from [P] to [Q]. *)
let tc_com ~loc (env : tc_env) p q : tc_res =
  let expr_ty = TyFun (TyAt p, [], [], TyAt q) in
  {
    expr_ty;
    mentioned_procs = StringSet.of_list [p; q];
    raised_effects = [];
    projections = make_projections env (fun proc ->
      if proc = p then
        eapply ~loc (evar ~loc "send") [evar ~loc (proc_var q)]
      else if proc = q then
        eapply ~loc (evar ~loc "recv") [evar ~loc (proc_var p)]
      else
        bottom ~loc)
  }

(** Handle [select (P, Q) "lbl"; rest]: label selection followed by continuation. *)
let tc_select ~loc (env : tc_env) p q lbl (rest_res : tc_res) : tc_res =
  {
    expr_ty = rest_res.expr_ty;
    mentioned_procs = StringSet.(add p (add q rest_res.mentioned_procs));
    raised_effects = rest_res.raised_effects;
    projections = make_projections env (fun proc ->
      let rest_proj = proj_of ~loc rest_res.projections proc in
      if proc = p then
        esequence ~loc
          [ eapply ~loc (evar ~loc "select") [evar ~loc (proc_var q); estring ~loc lbl]
          ; rest_proj ]
      else if proc = q then
        pexp_match ~loc
          (eapply ~loc (evar ~loc "branch") [evar ~loc (proc_var p)])
          [ case ~lhs:(ppat_constant ~loc (Pconst_string (lbl, loc, None)))
                 ~guard:None
                 ~rhs:rest_proj
          ; case ~lhs:(ppat_any ~loc)
                 ~guard:None
                 ~rhs:(eapply ~loc (evar ~loc "failwith")
                         [estring ~loc ("Unexpected label in branch from " ^ p)]) ]
      else
        rest_proj)
  }

(** Handle a variable reference [x]. *)
let tc_var ~loc (env : tc_env) (x : string) : tc_res =
  match List.assoc_opt x env.vars with
  | None -> make_error_res ~loc env (Printf.sprintf "Unbound variable: %s" x)
  | Some expr_ty ->
    let mentioned_procs = mentioned_procs_of_ty expr_ty in
    {
      expr_ty;
      mentioned_procs;
      raised_effects = [];
      projections = make_projections env (fun proc ->
        if StringSet.mem proc mentioned_procs then evar ~loc x else bottom ~loc)
    }

(** Extract the variable name from a [function_param], for use in projections. *)
let param_name_of (param : function_param) : string =
  match param.pparam_desc with
  | Pparam_val (Nolabel, None, pat) ->
    begin match pat.ppat_desc with
    | Ppat_constraint ({ ppat_desc = Ppat_var { txt = x; _ }; _ }, _) -> x
    | Ppat_var { txt = x; _ } -> x
    | _ -> type_error "Unsupported parameter pattern in function definition"
    end
  | _ -> type_error "Only unlabelled value parameters are supported in Choreff"

(** Handle [fun params -> body]: lambda abstraction.

    [param_tys] must have been extracted from the same [params] list and
    already validated.  [body_res] is the tc_res of the body under the
    extended environment. *)
let rec tc_lambda ~loc (env : tc_env) (params : function_param list) (param_tys : choreo_ty list) (param_core_tys : core_type list)
    (body_res : tc_res) : tc_res =
  let param = List.hd (List.rev params) in
  let param_ty = List.hd (List.rev param_tys) in

  let ret_mentioned   = mentioned_procs_of_ty body_res.expr_ty in
  let param_mentioned = mentioned_procs_of_ty param_ty in
  let proxy_procs = StringSet.(diff (diff body_res.mentioned_procs ret_mentioned) param_mentioned |> elements) in

  (* The effect set on the lambda's arrow: derived from the body's raised effects. *)
  let eff_set = if env.effects_check then body_res.raised_effects else [] in

  let expr_ty = TyFun (param_ty, proxy_procs, eff_set, body_res.expr_ty) in
  let mentioned_procs = StringSet.union body_res.mentioned_procs param_mentioned in
  let res = {
    expr_ty;
    mentioned_procs;
    raised_effects = [];
    projections = make_projections env (fun proc ->
      if StringSet.mem proc mentioned_procs then
        let body_proj = proj_of ~loc body_res.projections proc in
        let x = param_name_of param in
        let param_core_ty = List.hd (List.rev param_core_tys) in
        let param_pat = pparam_val ~loc Nolabel None 
          (ppat_constraint ~loc (ppat_var ~loc (Located.mk ~loc x)) (project_type proc param_core_ty)) in
        pexp_function ~loc [param_pat] None (Pfunction_body body_proj)
      else
        bottom ~loc)
  } in
  if List.length params > 1 then
    let params_rest = List.rev (List.tl (List.rev params)) in
    let param_tys_rest = List.rev (List.tl (List.rev param_tys)) in
    let param_core_tys_rest = List.rev (List.tl (List.rev param_core_tys)) in
    tc_lambda ~loc env params_rest param_tys_rest param_core_tys_rest res
  else
    res

(** Handle [f arg1 arg2 ...]: function application.

    [f_res] is the tc_res for the function expression; [args_res] is the
    list of tc_res values for each argument (in order).
    TODO: curried application (where [List.length param_tys < List.length args_res]). *)
let rec tc_apply ~loc (env : tc_env) (f_res : tc_res) (args_res : tc_res list) : tc_res =
  let arg_res = List.hd args_res in
  let args_res_rest = List.tl args_res in
  match f_res.expr_ty with
  | TyAt "_error" -> f_res  (* propagate upstream error *)
  | TyFun (param_ty, _, eff_set, ret_ty) ->
    let res =
      if is_error_res arg_res then arg_res
      else if not (is_subtype ~effects_check:env.effects_check arg_res.expr_ty param_ty) then
        make_error_res ~loc env
          (Printf.sprintf "Function application: argument type mismatch\nexpected: %s\nactual:   %s"
             (string_of_choreo_ty param_ty) (string_of_choreo_ty arg_res.expr_ty))
      else
        let all_mentioned = StringSet.union f_res.mentioned_procs arg_res.mentioned_procs in
        (* Consuming this arrow raises the effects declared on it. *)
        let arrow_effects =
          if env.effects_check then eff_set else []
        in
        let raised_effects =
          List.sort_uniq compare_eff_call
            (f_res.raised_effects @ arg_res.raised_effects @ arrow_effects)
        in
        {
          expr_ty = ret_ty;
          mentioned_procs = all_mentioned;
          raised_effects;
          projections = make_projections env (fun proc ->
            if StringSet.mem proc all_mentioned then
              let f_proj = proj_of ~loc f_res.projections proc in
              let arg_proj = proj_of ~loc arg_res.projections proc in
              eapply ~loc f_proj [arg_proj]
            else
              bottom ~loc)
        }
    in
    if List.is_empty args_res_rest then res
    else tc_apply ~loc env res args_res_rest
  | _ ->
    make_error_res ~loc env "Attempting to apply a non-function value"

(** Handle [let x = rhs in body]: non-recursive let.

    [vb_results] is a list of (original_value_binding, tc_res_for_rhs) pairs,
    in order; [body_res] is the tc_res of the body under the extended env. *)
let tc_let ~loc (env : tc_env)
    (vb_results : (value_binding * tc_res) list) (body_res : tc_res) : tc_res =
  let all_mentioned =
    List.fold_left (fun acc (_, r) -> StringSet.union acc r.mentioned_procs)
      body_res.mentioned_procs vb_results in
  let raised_effects =
    List.sort_uniq compare_eff_call
      (body_res.raised_effects @
       List.concat_map (fun (_, r) -> r.raised_effects) vb_results)
  in
  {
    expr_ty = body_res.expr_ty;
    mentioned_procs = all_mentioned;
    raised_effects;
    projections = make_projections env (fun proc ->
      let proj_bindings = List.filter_map (fun (vb, rhs_res) ->
        if StringSet.mem proc rhs_res.mentioned_procs then
          let expr_proj = proj_of ~loc rhs_res.projections proc in
          if StringSet.mem proc (mentioned_procs_of_ty rhs_res.expr_ty) then
            let pat_proj = project_pattern ~adt_defs:env.adtdefs proc vb.pvb_pat rhs_res.expr_ty in
            Some { vb with pvb_pat = pat_proj; pvb_expr = expr_proj; pvb_loc = loc }
          else
            Some (value_binding ~loc ~pat:(ppat_any ~loc) ~expr:expr_proj)
        else
          None
      ) vb_results in
      let body_proj = proj_of ~loc body_res.projections proc in
      match proj_bindings with
      | [] -> body_proj
      | _  -> pexp_let ~loc Nonrecursive proj_bindings body_proj)
  }

(** Handle [if cond then tb else fb]: conditional.

    [cond_res] is the tc_res of the condition (must have type [TyAt p]);
    [cond_p] is that owning process [p]; [tb_res]/[fb_res] are the branch results. *)
let tc_if ~loc (env : tc_env) (cond_res : tc_res) (tb_res : tc_res) (fb_res : tc_res) : tc_res =
  match least_common_supertype ~effects_check:env.effects_check tb_res.expr_ty fb_res.expr_ty with
  | None ->
    make_error_res ~loc env
      (Printf.sprintf "Branches of if-then-else have mismatched types\nthen: %s\nelse: %s"
         (string_of_choreo_ty tb_res.expr_ty) (string_of_choreo_ty fb_res.expr_ty))
  | Some expr_ty ->
    let all_mentioned = StringSet.union cond_res.mentioned_procs (StringSet.union tb_res.mentioned_procs fb_res.mentioned_procs) in
    let cond_ty_procs = mentioned_procs_of_ty cond_res.expr_ty in
    let raised_effects =
      List.sort_uniq compare_eff_call
        (cond_res.raised_effects @ tb_res.raised_effects @ fb_res.raised_effects)
    in
    {
      expr_ty;
      mentioned_procs = all_mentioned;
      raised_effects;
      projections = make_projections env (fun proc ->
        let cond_proj = proj_of ~loc cond_res.projections proc in
        let tb_proj = proj_of ~loc tb_res.projections proc in
        let fb_proj = proj_of ~loc fb_res.projections proc in
        if StringSet.mem proc cond_ty_procs then
          pexp_ifthenelse ~loc cond_proj tb_proj (Some fb_proj)
        else if StringSet.mem proc cond_res.mentioned_procs then
          pexp_let ~loc Nonrecursive
            [value_binding ~loc ~pat:(ppat_any ~loc) ~expr:cond_proj]
            (merge ~loc tb_proj fb_proj)
        else
          merge ~loc tb_proj fb_proj)
    }

let tc_perform ~loc (env : tc_env) (eff_name : string) (proc_args : string list) (args_res : tc_res list) : tc_res =
  match List.assoc_opt eff_name env.effectdefs with
  | None -> make_error_res ~loc env (Printf.sprintf "Effect %s not found" eff_name)
  | Some (proc_params, param_tys, ret_ty) ->
    if List.length proc_args <> List.length proc_params then
      make_error_res ~loc env
        (Printf.sprintf "Effect %s: expected %d process argument(s) but got %d"
           eff_name (List.length proc_params) (List.length proc_args))

    else if List.length (List.sort_uniq compare proc_args) <> List.length proc_args then
      make_error_res ~loc env
        (Printf.sprintf "Effect %s: duplicate process arguments" eff_name)
    
    else if not (List.for_all (fun p -> List.mem p env.procs) proc_args) then
      let unknown_procs = List.filter (fun p -> not (List.mem p env.procs)) proc_args in
      make_error_res ~loc env
        (Printf.sprintf "Effect %s: process arguments not in scope: %s"
           eff_name (String.concat ", " unknown_procs))

    else
      let subst = List.combine proc_params proc_args in
      let param_tys' = List.map (fun ty -> subst_procs_in_ty subst ty) param_tys in
      let ret_ty' = subst_procs_in_ty subst ret_ty in
      let args_tys = List.map (fun res -> res.expr_ty) args_res in

      (* If the function has a single parameter and multiple arguments, wrap them in a tuple *)
      let args_tys = if List.length param_tys' = 1 && List.length args_tys > 1 then
        [TyTuple args_tys]
      else
        args_tys in

      if List.exists2 (fun param_ty arg_ty -> not (is_subtype ~effects_check:env.effects_check arg_ty param_ty)) param_tys' args_tys then
        make_error_res ~loc env
          (Printf.sprintf "Effect %s: argument type mismatch\nexpected: (%s)\nactual:   (%s)"
            eff_name
            (String.concat ", " (List.map string_of_choreo_ty param_tys'))
            (String.concat ", " (List.map string_of_choreo_ty args_tys)))

      else
        let mentioned_procs = StringSet.(union (List.fold_left union empty (List.map (fun res -> res.mentioned_procs) args_res)) (of_list proc_args)) in
        let this_eff = { eff_name; eff_proc_args = proc_args } in
        let raised_effects =
          if env.effects_check then
            List.sort_uniq compare_eff_call
              (this_eff :: List.concat_map (fun r -> r.raised_effects) args_res)
          else []
        in
        {
          expr_ty = ret_ty';
          mentioned_procs;
          raised_effects;
          projections = make_projections env (fun proc ->
            if List.mem proc proc_args then
              let i = List.find_index (fun p -> p = proc) proc_args |> Option.value ~default:0 in
              let arg_projs = List.map (fun res -> proj_of ~loc res.projections proc) args_res in

              (* If the function has a single parameter and multiple arguments, wrap them in a tuple *)
              let arg_projs = if List.length param_tys = 1 && List.length args_res > 1 then
                if List.for_all (fun res -> not (StringSet.mem proc (mentioned_procs_of_ty res.expr_ty))) args_res then
                  [bottom ~loc]
                else
                  [pexp_tuple ~loc arg_projs]
              else
                arg_projs in

              let proc_args' = List.filteri (fun j _ -> j <> i) proc_args in
              let proc_args_exprs = List.map (fun p -> evar ~loc (proc_var p)) proc_args' in
              let proc_tuple =
                if List.is_empty proc_args_exprs then
                  pexp_construct ~loc (Located.mk ~loc (Lident "()")) None
                else if List.length proc_args_exprs = 1 then
                  List.hd proc_args_exprs
                else
                  pexp_tuple ~loc proc_args_exprs in
              let args_tuple = if List.length arg_projs = 1 then List.hd arg_projs else pexp_tuple ~loc arg_projs in
              let eff_name = projected_name eff_name i in
              eapply ~loc (evar ~loc "perform")
                [pexp_construct ~loc (Located.mk ~loc (Lident eff_name)) (Some (pexp_tuple ~loc [ proc_tuple ; args_tuple ]))]
            else if StringSet.mem proc mentioned_procs then
              let arg_projs = List.map (fun res -> proj_of ~loc res.projections proc) args_res in
              eapply ~loc (bottom ~loc) arg_projs
            else
              bottom ~loc)
        }

(** Handle [[fun] (P...)]: top-level function application.

    [procs] is the list of process argumetns; 
    [proc_params] is the list of process parameters in the function's definition (same length as [procs]).*)
let tc_toplevel_fun ~loc (env : tc_env) (fun_name : string) (procs: string list)
    (proc_params : string list) (return_ty : choreo_ty) (topdef_effects : eff_call list) : tc_res =
  if List.length procs <> List.length proc_params then
    make_error_res ~loc env
      (Printf.sprintf "Top-level function %s: expected %d process argument(s) but got %d"
         fun_name (List.length proc_params) (List.length procs))
  else if List.length (List.sort_uniq compare procs) <> List.length procs then
    make_error_res ~loc env
      (Printf.sprintf "Top-level function %s: duplicate process arguments" fun_name)
  else
  let subst = List.combine proc_params procs in
  (* For zero-parameter (deferred) definitions, the effects are raised at
     invocation time and are stored in [topdef_effects] (process-substituted). *)
  let raised_effects =
    if env.effects_check then List.map (subst_eff_call subst) topdef_effects else []
  in
  {
    expr_ty = subst_procs_in_ty subst return_ty;
    mentioned_procs = StringSet.of_list procs;
    raised_effects;
    projections = make_projections env (fun proc ->
      if List.mem proc procs then
        let i = List.find_index (fun p -> p = proc) procs |> Option.value ~default:0 in
        let other_procs = List.filteri (fun j _ -> j <> i) procs in
        let fname = projected_name fun_name i in
        let proc_vars = if List.is_empty other_procs then 
          [eunit ~loc] 
        else 
          List.map (fun p -> evar ~loc (proc_var p)) other_procs 
        in
        eapply ~loc (evar ~loc fname) proc_vars
      else
        bottom ~loc)
  }

(** Handle [(Ctor(P1,...)) val_arg1 ...]: choreographic ADT constructor application.

    [ctor_name] is the constructor name; [proc_args] are the concrete process
    arguments; [val_args_res] is the list of already-typechecked value arguments
    (empty for no-value-argument constructors like [None]). *)
let tc_ctor_app ~loc (env : tc_env) (ctor_name : string) (proc_args : string list)
    (val_args_res : tc_res list) : tc_res =
  let err fmt = Printf.ksprintf (make_error_res ~loc env) fmt in
  (* Find the ADT definition that declares this constructor. *)
  let adt_opt = List.find_opt
    (fun ad -> List.exists (fun cd -> cd.ctor_name = ctor_name) ad.adt_ctors)
    env.adtdefs
  in
  match adt_opt with
  | None -> err "Choreff: unknown ADT constructor: %s" ctor_name
  | Some ad ->
    let cd = List.find (fun c -> c.ctor_name = ctor_name) ad.adt_ctors in
    if List.length ad.adt_proc_params <> List.length proc_args then
      err "Choreff: constructor %s expects %d process argument(s) but got %d"
        ctor_name (List.length ad.adt_proc_params) (List.length proc_args)
    else
    let unknown = List.filter (fun p -> not (List.mem p env.procs)) proc_args in
    if unknown <> [] then
      err "Choreff: constructor %s: process(es) not in scope: %s"
        ctor_name (String.concat ", " unknown)
    else
    let subst = List.combine ad.adt_proc_params proc_args in
    let expected_tys = List.map (subst_procs_in_ty subst) cd.ctor_args in
    if List.length val_args_res <> List.length expected_tys then
      err "Choreff: constructor %s expects %d value argument(s) but got %d"
        ctor_name (List.length expected_tys) (List.length val_args_res)
    else
    let type_err =
      List.find_opt (fun (expected, res) -> not (is_subtype ~effects_check:env.effects_check res.expr_ty expected))
        (List.combine expected_tys val_args_res)
    in
    (match type_err with
    | Some (expected, actual_res) ->
      err "Choreff: constructor %s: argument type mismatch\nexpected: %s\nactual:   %s"
        ctor_name (string_of_choreo_ty expected) (string_of_choreo_ty actual_res.expr_ty)
    | None ->
      let raised_effects =
        List.sort_uniq compare_eff_call
          (List.concat_map (fun r -> r.raised_effects) val_args_res)
      in
      {
        expr_ty = TyADT (ad.adt_name, proc_args);
        mentioned_procs = StringSet.of_list proc_args;
        raised_effects;
        projections = make_projections env (fun proc ->
          match List.find_index (fun p -> p = proc) proc_args with
          | None -> bottom ~loc
          | Some i ->
            let ctor_proj = projected_name ctor_name i in
            let data_exps = List.map (fun res -> proj_of ~loc res.projections proc) val_args_res in
            let arg_expr = match data_exps with
              | []  -> None
              | [x] -> Some x
              | xs  -> Some (pexp_tuple ~loc xs)
            in
            pexp_construct ~loc (Located.mk ~loc (Lident ctor_proj)) arg_expr)
      })

(** Handle ADT constructor match: [match scrutinee with | (Ctor arg) [\@procs (P,...)] -> ...].

    [cases] is the list [(ctor_name, proc_args, val_pat, body_res)];
    [wildcard_res] is [Some r] if there is a wildcard/return branch. *)
let tc_pattern_match ~loc (env : tc_env) (scrutinee_res : tc_res) (cases : (pattern * tc_res) list) =
  let all_results = List.map snd cases in

  (* All branches must have the same type. *)
  let branch_ty = match all_results with
    | [] -> type_error "Choreff: match branches expected"
    | first :: rest ->
      List.fold_left (fun acc r ->
        let common_ty = least_common_supertype ~effects_check:env.effects_check acc r.expr_ty in
        if Option.is_none common_ty then
          type_error
            "Choreff: match branches have mismatched types\nexpected: %s\nactual: %s"
            (string_of_choreo_ty first.expr_ty) (string_of_choreo_ty r.expr_ty)
        else Option.get common_ty
      ) first.expr_ty rest
  in

  let all_mentioned =
    List.fold_left (fun acc r -> StringSet.union acc r.mentioned_procs) scrutinee_res.mentioned_procs all_results
  in
  let raised_effects =
    List.sort_uniq compare_eff_call
      (scrutinee_res.raised_effects @ List.concat_map (fun r -> r.raised_effects) all_results)
  in
  {
    expr_ty = branch_ty;
    mentioned_procs = all_mentioned;
    raised_effects;
    projections = make_projections env (fun proc ->
      let scrutinee_proj = proj_of ~loc scrutinee_res.projections proc in
      
      (* Owner: generate a projected OCaml match expression. *)
      if StringSet.mem proc (mentioned_procs_of_ty scrutinee_res.expr_ty) then
        let cases_proj = List.map (fun (pat, res) -> 
          let pat_proj = project_pattern ~adt_defs:env.adtdefs proc pat scrutinee_res.expr_ty in
          (pat_proj, proj_of ~loc res.projections proc)
        ) cases in
        let cases = List.map (fun (pat, res) -> case ~lhs:pat ~guard:None ~rhs:res) cases_proj in
        pexp_match ~loc scrutinee_proj cases

      (* Non-owner: merge branch projections. *)
      else 
        let cases_projs = List.map (fun (_, r) -> proj_of ~loc r.projections proc) cases in
        let cases_merged = List.fold_left (merge ~loc) (List.hd cases_projs) (List.tl cases_projs) in
        if StringSet.mem proc scrutinee_res.mentioned_procs then
          pexp_let ~loc Nonrecursive
            [value_binding ~loc ~pat:(ppat_any ~loc) ~expr:scrutinee_proj]
            cases_merged
        else
          cases_merged)
  }

let tc_handler_match ~loc (env: tc_env) (body_res: tc_res) (match_res: tc_res) handle_infos : tc_res =
  (* ── Validate proc_args across all handler branches ───────────── *)
  (* All branches must share the same proc_args set. *)
  let common_proc_args = body_res.mentioned_procs |> StringSet.elements in
  let common_cont = match handle_infos with
    | [] -> type_error "This case should not happen"
    | (_, _, _, first_cont, _, _) :: rest ->
      let sorted_first = List.sort compare common_proc_args in
      List.iter (fun (_, pa, _, cont, _, _) ->
        if List.sort compare pa <> sorted_first then
          type_error "Choreff: handler branch has different process arguments from the match scrutinee\n expected: \t%s\nactual: %s"
            (String.concat ", " sorted_first) (String.concat ", " (List.sort compare pa))
        else if cont <> first_cont then
          type_error "Choreff: handler branches have different continuation name"
      ) rest;
      first_cont
  in
  (* Within each branch, proc_args must be distinct. *)
  List.iter (fun (name, pa, _, _, _, _) ->
    if List.length (List.sort_uniq compare pa) <> List.length pa then
      type_error "Choreff: duplicate process arguments in handler branch for %s" name
  ) handle_infos;
  (* All proc_args must be in scope. *)
  List.iter (fun p ->
    if not (List.mem p env.procs) then
      type_error "Choreff: process %s not in scope" p
  ) common_proc_args;
  
  (* ── Propagate handler errors ────────────────────────────────── *)
  let handle_results = List.map (fun (_, _, _, _, res, _) -> res) handle_infos in
  match List.find_opt is_error_res handle_results with
  | Some err_res -> err_res
  | None ->

  (* ── Check all handler branches share ret_ty ─────────────────── *)
  let (type_mismatch, expr_ty) =
    List.fold_left2 (fun (acc, common_type) (eff_name, _, _, _, _, _) res ->
      match acc with
      | Some _ -> (acc, common_type)
      | None ->
        let common_ty = least_common_supertype ~effects_check:env.effects_check res.expr_ty match_res.expr_ty in
        if Option.is_none common_ty then
          Some (Printf.sprintf "Choreff: effect handler: branch for %s has type %s but expected %s"
                  eff_name (string_of_choreo_ty res.expr_ty) (string_of_choreo_ty match_res.expr_ty)), common_type
        else (None, Option.get common_ty)
    ) (None, match_res.expr_ty) handle_infos handle_results
  in
  match type_mismatch with
  | Some msg -> make_error_res ~loc env msg
  | None ->

  (* ── Mentioned processes ─────────────────────────────────────── *)
  let all_mentioned =
    StringSet.union body_res.mentioned_procs
      (union_mentioned (match_res :: handle_results))
  in
  let common_proc_args_set = StringSet.of_list common_proc_args in

  (* ── Raised effects ──────────────────────────────────────────── *)
  (* Body effects minus the ones handled here, plus effects from all branches. *)
  let handled_eff_calls =
    List.map (fun (eff_name, proc_args, _, _, _, _) -> { eff_name; eff_proc_args = proc_args })
      handle_infos
  in
  let unhandled_body_effects =
    List.filter (fun ec ->
      not (List.exists (fun h -> compare_eff_call ec h = 0) handled_eff_calls))
      body_res.raised_effects
  in
  let pattern_cases_effects = List.filter (fun ec ->
    not (List.exists (fun h -> compare_eff_call ec h = 0) body_res.raised_effects))
    match_res.raised_effects
  in
  let raised_effects =
    List.sort_uniq compare_eff_call
      (unhandled_body_effects
       @ List.concat_map (fun r -> r.raised_effects) handle_results
       @ pattern_cases_effects)
  in

  (* ── Projection ──────────────────────────────────────────────── *)
  {
    expr_ty;
    mentioned_procs = all_mentioned;
    raised_effects;
    projections = make_projections env (fun proc ->
      if StringSet.mem proc common_proc_args_set then begin
        (* Owner: project the match expression part-by-part,
           replacing each effect constructor with its projected name. *)
        let body_proj = proj_of ~loc body_res.projections proc in
        let match_proj = proj_of ~loc match_res.projections proc in
        let handle_cases =
          List.map2 (fun (eff_name, proc_args, eff_arg_pat, cont_name, _, is_multishot) h_res ->
            let i = List.find_index (fun p -> p = proc) proc_args |> Option.value ~default:0 in
            let eff_proj_name = projected_name eff_name i in
            let h_proj = proj_of ~loc h_res.projections proc in
            
            let proc_args' = List.filteri (fun j _ -> j <> i) proc_args in
            let proc_args_exp = if List.is_empty proc_args' then
                pexp_construct ~loc (Located.mk ~loc (Lident "()")) None
              else if List.length proc_args' = 1 then
                evar ~loc (proc_var (List.hd proc_args'))
              else
                pexp_tuple ~loc (List.map (fun p -> evar ~loc (proc_var p)) proc_args') in

            let (proc_params, eff_args_ty, _) = List.assoc eff_name env.effectdefs in
            let eff_args_ty' = List.map (subst_procs_in_ty (List.combine proc_params proc_args)) eff_args_ty in
            let projected_arg_pat = project_pattern ~adt_defs:env.adtdefs proc eff_arg_pat 
              (if List.length eff_args_ty' = 1 then List.hd eff_args_ty' else TyTuple eff_args_ty') in
            let eff_ctor_pat =
              ppat_construct ~loc
                (Located.mk ~loc (Lident eff_proj_name))
                (Some (ppat_tuple ~loc [ppat_var ~loc (Located.mk ~loc "__procs"); projected_arg_pat]))
            in

            let eff_handler_pat = ppat_effect ~loc eff_ctor_pat (ppat_var ~loc (Located.mk ~loc "__cont")) in
            let eff_handler_guard = pexp_apply ~loc (evar ~loc "=") [(Nolabel, evar ~loc "__procs"); (Nolabel, proc_args_exp)] in
            let cont_expr =
              let continuation = 
                if is_multishot then 
                  pexp_apply ~loc (evar ~loc "clone_continuation") [Nolabel, (evar ~loc "__cont")] 
                else 
                  (evar ~loc "__cont") 
              in
              pexp_fun ~loc Nolabel None (ppat_var ~loc (Located.mk ~loc "__arg")) 
              (pexp_apply ~loc (evar ~loc "continue") [Nolabel, continuation; Nolabel, (evar ~loc "__arg")]) in
            case 
              ~lhs:eff_handler_pat 
              ~guard:(Some eff_handler_guard) 
              ~rhs:(pexp_let ~loc Nonrecursive [(value_binding ~loc ~pat:(ppat_var ~loc (Located.mk ~loc cont_name)) ~expr:cont_expr )] h_proj)
          ) handle_infos handle_results
        in

        (* The return case might be a match expression from pattern matching - put the cases together *)
        let ret_cases = (match match_proj.pexp_desc with
        | Pexp_match (_, match_cases) -> match_cases
        | Pexp_let (_, _, exp) -> [case ~lhs:(ppat_any ~loc) ~guard:None ~rhs:exp]
        | _ -> type_error "This case should not happen") in
        pexp_match ~loc body_proj (handle_cases @ ret_cases)

      end else if StringSet.mem proc all_mentioned then begin
        let all_branch_projs =
          List.map (fun res -> proj_of ~loc res.projections proc)
            (match_res :: handle_results)
        in
        let merged =
          List.fold_left (merge ~loc)
            (List.hd all_branch_projs) (List.tl all_branch_projs)
        in
        let h_param   = pparam_val ~loc Nolabel None (ppat_any ~loc) in
        let h_body    = pexp_function ~loc [h_param] None (Pfunction_body merged) in
        let h_binding = value_binding ~loc
          ~pat:(ppat_var ~loc (Located.mk ~loc common_cont))
          ~expr:h_body
        in
        pexp_let ~loc Recursive [h_binding]
          (eapply ~loc (evar ~loc common_cont) [bottom ~loc])

      end else
        bottom ~loc)
  }

let tc_tuple ~loc (env : tc_env) (components_res : tc_res list) : tc_res =
  let expr_ty = TyTuple (List.map (fun r -> r.expr_ty) components_res) in
  let mentioned_procs = union_mentioned components_res in
  let raised_effects =
    List.sort_uniq compare_eff_call
      (List.concat_map (fun r -> r.raised_effects) components_res)
  in
  {
    expr_ty;
    mentioned_procs;
    raised_effects;
    projections = make_projections env (fun proc ->
      if StringSet.mem proc mentioned_procs then
        let comp_projs = List.map (fun r -> proj_of ~loc r.projections proc) components_res in
        pexp_tuple ~loc comp_projs
      else
        bottom ~loc)
  }

let tc_sequence ~loc (env : tc_env) (first_res : tc_res) (second_res : tc_res) : tc_res =
  let expr_ty = second_res.expr_ty in
  let mentioned_procs = StringSet.union first_res.mentioned_procs second_res.mentioned_procs in
  let raised_effects =
    List.sort_uniq compare_eff_call
      (first_res.raised_effects @ second_res.raised_effects)
  in
  {
    expr_ty;
    mentioned_procs;
    raised_effects;
    projections = make_projections env (fun proc ->
      let first_proj = proj_of ~loc first_res.projections proc in
      let second_proj = proj_of ~loc second_res.projections proc in
      if StringSet.mem proc mentioned_procs then
        esequence ~loc [first_proj; second_proj]
      else
        bottom ~loc)
  }

(* ================================================================== *)
(** {1 Main typechecker} *)
(* ================================================================== *)

(** [typecheck_expr ~loc env expr] validates [expr] under [env] and returns
    a {!tc_res} containing the type, mentioned processes, and per-process
    projected expressions.  Raises {!Type_error} on any violation. *)
let rec typecheck_expr (env : tc_env) (expr : expression) : tc_res =
  (* [eloc] is the source location of this specific expression — used to place
     error nodes at the right spot rather than at the top-level definition. *)
  let loc = expr.pexp_loc in
  let err fmt = Printf.ksprintf (make_error_res ~loc env) fmt in

  (* ── Choreographic idioms checked before structural dispatch ──── *)

  (* [%at P body] — localised expression *)
  match deconstruct_at_ext expr with
  | Some (proc, base_expr) ->
    if not (List.mem proc env.procs) then
      err "Choreff: process %s not in scope" proc
    else
      tc_at_ext ~loc env proc base_expr
  | None ->

  (* com (P, Q) — value communication *)
  match deconstruct_com expr with
  | Some (p, q, args) ->
    if not (List.mem p env.procs) then err "Choreff: process %s not in scope" p
    else if not (List.mem q env.procs) then err "Choreff: process %s not in scope" q
    else
      let c_res = tc_com ~loc env p q in
      if List.is_empty args then c_res
      else tc_apply ~loc env c_res (List.map (fun (_, a) -> typecheck_expr env a) args)
  | None ->

  (* [fun] (P...) - top-level function application *)
  match deconstruct_toplevel_fun expr with
  | Some (fun_name, procs, args) ->
    begin match List.assoc_opt fun_name env.topdefs with
    | None ->
      err "Top-level function %s not found" fun_name
    | Some (proc_params, return_ty, topdef_effects) ->
      let f_res = tc_toplevel_fun ~loc env fun_name procs proc_params return_ty topdef_effects in
      if List.is_empty args then f_res
      else
        let arg_res = List.map (fun (_, a) -> typecheck_expr env a) args in
        tc_apply ~loc env f_res arg_res
    end
  | None ->

  match deconstruct_perform expr with
  | Some ((eff_name, proc_args), arg_exprs) ->
    let args_res = List.map (fun arg_expr -> typecheck_expr env arg_expr) arg_exprs in
    if List.exists is_error_res args_res then
      List.find is_error_res args_res
    else
      tc_perform ~loc env eff_name proc_args args_res
  | None ->

  (* (Ctor(P1,...)) val_arg... — ADT constructor *)
  match deconstruct_ctor_app expr with
  | Some (ctor_name, proc_args, val_args) ->
    let vals_res = List.map (fun val_arg -> typecheck_expr env val_arg) val_args in
    if List.exists is_error_res vals_res then List.find is_error_res vals_res
    else tc_ctor_app ~loc env ctor_name proc_args vals_res
  | None ->

  (* select (P, Q) "lbl"; rest — label selection followed by continuation *)
  match expr.pexp_desc with
  | Pexp_sequence (sel_expr, rest)
    when Option.is_some (deconstruct_select sel_expr) ->
    let (p, q, lbl) = Option.get (deconstruct_select sel_expr) in
    if not (List.mem p env.procs) then err "Choreff: process %s not in scope" p
    else if not (List.mem q env.procs) then err "Choreff: process %s not in scope" q
    else tc_select ~loc env p q lbl (typecheck_expr env rest)
  | _ ->


  match deconstruct_match_with expr with
  | Some (body, parsed_cases) ->
    let body_res = typecheck_expr env body in
    if is_error_res body_res then body_res else

    let handle_cases   = List.filter_map (function Handle (a,b,c,d,e,f) -> Some (a,b,c,d,e,f) | _ -> None) parsed_cases in
    let pattern_cases  = List.filter_map (function Pattern (p, e) -> Some (p, e) | _ -> None) parsed_cases in
    if List.is_empty pattern_cases then
      err "Choreff: at least one pattern case is required in a match expression"
    else

    (* ── Pattern match ────────────────────────────────────────────────── *)
    let typed_pattern_cases = List.map (fun (pat, case_expr) ->
      let case_env = add_vars_from_pattern env pat body_res.expr_ty in
      (pat, typecheck_expr case_env case_expr)
    ) pattern_cases in

    let pattern_match_res = tc_pattern_match ~loc env body_res typed_pattern_cases in
    if handle_cases = [] then pattern_match_res
    else

    (* ── Effect handler match ─────────────────────────────────────── *)
    let ret_ty = pattern_match_res.expr_ty in

    let tc_handle_cases eff_cases =
      List.map (fun (eff_name, proc_args, pat, cont, handler_body, is_multishot) ->
        let eff_def_opt = List.assoc_opt eff_name env.effectdefs in
        if eff_def_opt = None then
          (eff_name, proc_args, pat, cont, err "Choreff: effect %s not found" eff_name, is_multishot)
        else
          let eff_def = Option.get eff_def_opt in
          let proc_params = let (params, _, _) = eff_def in params in
          if List.length proc_args <> List.length proc_params then
            (eff_name, proc_args, pat, cont,
              err "Choreff: effect %s expected %d arguments, got %d"
                eff_name (List.length proc_params) (List.length proc_args), is_multishot)
          else
          let subst = List.combine proc_params proc_args in
          let (eff_param_ty, eff_ret_ty) = match eff_def with
            | (_, param_tys, ret_ty) ->
              let tys = List.map (subst_procs_in_ty subst) param_tys in
              if List.length tys = 1 then (List.hd tys, subst_procs_in_ty subst ret_ty)
              else (TyTuple tys, subst_procs_in_ty subst ret_ty)
          in
          let handler_env = add_vars_from_pattern env pat eff_param_ty in
          let cont_type = TyFun (eff_ret_ty, proc_args, [], ret_ty) in
          let body_res = typecheck_expr (add_var handler_env cont cont_type) handler_body in
          (eff_name, proc_args, pat, cont, body_res, is_multishot)
      ) eff_cases
    in
    let initial_res = tc_handler_match ~loc env body_res pattern_match_res (tc_handle_cases handle_cases) in

    (* Second pass: refine continuation type with full effect/proc info. *)
    let handle_cases_res = List.map (fun (eff_name, proc_args, pat, cont, handler_body, is_multishot) ->
      let eff_def_opt = List.assoc_opt eff_name env.effectdefs in
      if eff_def_opt = None then
        (eff_name, proc_args, pat, cont, err "Choreff: effect %s not found" eff_name, is_multishot)
      else
        let eff_def = Option.get eff_def_opt in
        let proc_params = let (params, _, _) = eff_def in params in
        if List.length proc_args <> List.length proc_params then
          (eff_name, proc_args, pat, cont,
            err "Choreff: effect %s expected %d arguments, got %d"
              eff_name (List.length proc_params) (List.length proc_args), is_multishot)
        else
        let subst = List.combine proc_params proc_args in
        let (eff_param_ty, eff_ret_ty) = match eff_def with
          | (_, param_tys, ret_ty) ->
            let tys = List.map (subst_procs_in_ty subst) param_tys in
            if List.length tys = 1 then (List.hd tys, subst_procs_in_ty subst ret_ty)
            else (TyTuple tys, subst_procs_in_ty subst ret_ty)
        in
        let handler_env = add_vars_from_pattern env pat eff_param_ty in
        let unhandled = if env.effects_check then initial_res.raised_effects else [] in
        let cont_type = TyFun (eff_ret_ty, StringSet.to_list initial_res.mentioned_procs,
                                unhandled, ret_ty) in
        let body_res = typecheck_expr (add_var handler_env cont cont_type) handler_body in
        (eff_name, proc_args, pat, cont, body_res, is_multishot)
    ) handle_cases in
    tc_handler_match ~loc env body_res pattern_match_res handle_cases_res
  | None ->

  (* ── Structural dispatch ─────────────────────────────────────── *)
  match expr.pexp_desc with

  | Pexp_constant _ ->
    err "Choreff: bare constant — annotate with [@at P]: %s" (Pprintast.string_of_expression expr)

  | Pexp_construct ({ txt = Lident ctor_name; _ }, Some proc_arg_expr) ->
    (* (Ctor(P)) with no value argument — zero-data ADT constructor. *)
    begin match parse_proc_tuple proc_arg_expr with
    | Some procs -> tc_ctor_app ~loc env ctor_name procs []
    | None ->
      err "Choreff: bare constructor — annotate with [@at P] or use (Ctor(P)) syntax: %s"
        (Pprintast.string_of_expression expr)
    end

  | Pexp_construct _ ->
    err "Choreff: bare constructor (e.g. (), true) — annotate with [@at P]: %s"
      (Pprintast.string_of_expression expr)

  | Pexp_ident { txt = Lident x; _ } ->
    tc_var ~loc env x

  | Pexp_function (params, _constraint, Pfunction_body body) ->
    let param_tys, param_core_tys = List.split (List.map (fun param ->
      match param.pparam_desc with
      | Pparam_val (Nolabel, None, { ppat_desc = Ppat_constraint (_, ty); _ }) ->
        choreo_ty_of_core_type ty, ty
      | Pparam_val (Nolabel, None, { ppat_desc = Ppat_var _; _ }) ->
        type_error "Choreff: parameter must carry a type annotation: (x : ty [@at P])"
      | _ ->
        type_error "Choreff: unsupported parameter form"
    ) params) in
    let env' = List.fold_left2 (fun acc param ty ->
      add_var acc (param_name_of param) ty
    ) env params param_tys in
    tc_lambda ~loc env params param_tys param_core_tys (typecheck_expr env' body)

  | Pexp_function (_, _, Pfunction_cases _) ->
    err "Choreff: [function | pat -> ...] is not supported"

  | Pexp_apply (f, args) ->
    let f_res    = typecheck_expr env f in
    let args_res = List.map (fun (_, a) -> typecheck_expr env a) args in
    tc_apply ~loc env f_res args_res

  | Pexp_let (Nonrecursive, bindings, body) ->
    let (env', vb_results) =
      List.fold_left (fun (env_acc, acc) vb ->
        let rhs_res = typecheck_expr env_acc vb.pvb_expr in
        if is_error_res rhs_res then (env_acc, acc @ [(vb, rhs_res)])
        else
        (add_vars_from_pattern env_acc vb.pvb_pat rhs_res.expr_ty, acc @ [(vb, rhs_res)])
      ) (env, []) bindings
    in
    tc_let ~loc env vb_results (typecheck_expr env' body)

  | Pexp_let (Recursive, _, _) ->
    err "Choreff: recursive let is not supported\nHint: use a top-level let for recursive definitions"

  | Pexp_ifthenelse (cond, tb, fb_opt) ->
    let cond_res = typecheck_expr env cond in
    begin match cond_res.expr_ty with
    | TyAt "_error" -> cond_res  (* propagate error from condition *)
    | TyAt cond_p ->
      let tb_res = typecheck_expr env tb in
      let fb_res = match fb_opt with
        | Some fb -> typecheck_expr env fb
        | None    -> tc_at_ext ~loc env cond_p (eunit ~loc)
      in
      begin match tb_res.expr_ty, fb_res.expr_ty with
      | TyAt "_error", _ -> tb_res  (* propagate error from then-branch *)
      | _, TyAt "_error" -> fb_res  (* propagate error from else-branch *)
      | _ ->  tc_if ~loc env cond_res tb_res fb_res
      end
    | _ ->
      err "Choreff: condition of if-then-else must be a local value at some process"
    end

  | Pexp_tuple (exprs) ->
    let exprs_res = List.map (fun expr -> typecheck_expr env expr) exprs in
    if List.exists is_error_res exprs_res then
      List.find is_error_res exprs_res
    else
      tc_tuple ~loc env exprs_res

  | Pexp_sequence (e1, e2) ->
    let e1_res = typecheck_expr env e1 in
    if is_error_res e1_res then e1_res else
    let e2_res = typecheck_expr env e2 in
    if is_error_res e2_res then e2_res else
    tc_sequence ~loc env e1_res e2_res

  | _ -> err "Choreff: unsupported expression form: %s" (Pprintast.string_of_expression expr)

(* ================================================================== *)
(** {1 Top-level entry point} *)
(* ================================================================== *)

(** [def_signature ~effects_check def] computes the choreographic type of a
    top-level definition from its declared parameter and return type annotations.

    When [effects_check = true] and the definition has value parameters, the
    declared effect set ([def.def_effects], defaulting to [[]] if absent) is
    placed on the *innermost* arrow of the curried chain — the one consumed
    when the last argument is applied.  All outer arrows carry [None].

    Zero-parameter definitions return a plain [TyAt] (or [TyTuple]) type, not
    a [TyFun].  Their effects are stored separately in [tc_env.topdefs] and
    raised at invocation time in [tc_toplevel_fun]. *)
let def_signature ~effects_check (def : choreff_def) : choreo_ty =
  let param_tys = List.map (fun p -> choreo_ty_of_core_type p.param_type) def.def_params in
  let ret_ty    = choreo_ty_of_core_type def.def_ret_type in
  (* [fold_right] processes right-to-left, so the first call is the innermost arrow. *)
  let is_innermost = ref true in
  List.fold_right (fun param_ty acc ->
    let proxy_procs = StringSet.diff
      (StringSet.of_list def.def_procs)
      (StringSet.union (mentioned_procs_of_ty param_ty) (mentioned_procs_of_ty acc))
    in
    let eff =
      if !is_innermost then begin
        is_innermost := false;
        if effects_check then def.def_effects else []
      end else []
    in
    TyFun (param_ty, StringSet.to_list proxy_procs, eff, acc)
  ) param_tys ret_ty


(** [bindings_of_def ~loc def tc_res] builds the list of per-process
    [value_binding]s for [def] using the already-computed [tc_res]. *)
let bindings_of_def ~loc (def : choreff_def) (tc_res : tc_res) : value_binding list =
  List.mapi (fun i (proc, body_proj) ->
    let other_procs = List.filteri (fun j _ -> j <> i) def.def_procs in
    let fname = projected_name def.def_name i in

    (* Process-channel parameters: (proc_Q : process) for each other participant. *)
    let proc_params = if List.length other_procs > 0 then
      List.map (fun q ->
        ppat_constraint ~loc
          (ppat_var ~loc (Located.mk ~loc (proc_var q)))
          (ptyp_constr ~loc (Located.mk ~loc (Lident "process")) [])
      ) other_procs
    else
      [punit ~loc] in

    (* Value parameters: project each type annotation. *)
    let val_params = List.map (fun { param_pat; param_type } ->
      ppat_constraint ~loc
        (project_pattern proc param_pat (choreo_ty_of_core_type param_type))
        (project_type proc param_type)
    ) def.def_params in

    let ret_ty = project_type proc def.def_ret_type in
    let body_constrained = pexp_constraint ~loc body_proj ret_ty in

    let fn_expr =
      List.fold_right (fun pat acc -> pexp_fun ~loc Nolabel None pat acc)
        (proc_params @ val_params) body_constrained
    in

    let unhandleable_effects = List.filter (fun eff ->
      List.length eff.eff_proc_args <> List.length def.def_procs)
      def.def_effects in

    let attrs = if List.is_empty unhandleable_effects then [] else
      let effs_str = String.concat ", " (List.map (fun eff ->
        Printf.sprintf "%s(%s)" eff.eff_name (String.concat ", " eff.eff_proc_args)
      ) unhandleable_effects) in
      [Ppxlib.attribute_of_warning loc (Printf.sprintf "Choreff: Definition %s includes unhandleable effects: %s" def.def_name effs_str)]
    in

    let vb = value_binding ~loc
      ~pat:(ppat_var ~loc (Located.mk ~loc fname))
      ~expr:fn_expr
    in

    { vb with pvb_attributes = attrs }
  ) tc_res.projections

(** [error_bindings_of_def ~loc def msg] produces one projected binding per
    process, each with the correct function signature but an [[%ocaml.error]]
    node as the body.  Used when [typecheck_expr] raises structurally (e.g.
    bad parameter annotations) so the error appears on the function header
    rather than on the entire [[%%choreff]] block. *)
let error_bindings_of_def ~loc (def : choreff_def) (msg : string) : value_binding list =
  List.mapi (fun i proc ->
    let other_procs = List.filteri (fun j _ -> j <> i) def.def_procs in
    let fname = projected_name def.def_name i in
    let proc_params = List.map (fun q ->
      ppat_constraint ~loc
        (ppat_var ~loc (Located.mk ~loc (proc_var q)))
        (ptyp_constr ~loc (Located.mk ~loc (Lident "process")) [])
    ) other_procs in
    let val_params = List.map (fun { param_pat; param_type; _ } ->
      ppat_constraint ~loc
        (project_pattern proc param_pat (choreo_ty_of_core_type param_type))
        (project_type proc param_type)
    ) def.def_params in
    let error_body =
      Ast_helper.Exp.extension ~loc (Location.error_extensionf ~loc "%s" msg)
    in
    let fn_expr =
      List.fold_right (fun pat acc -> pexp_fun ~loc Nolabel None pat acc)
        (proc_params @ val_params) error_body
    in
    value_binding ~loc ~pat:(ppat_var ~loc (Located.mk ~loc fname)) ~expr:fn_expr
  ) def.def_procs

(** [tc_def ~effects_check topdefs effectdefs def] type-checks and projects a
    single definition, returning its projected value bindings.  Structural
    errors are caught and turned into error bindings via
    {!error_bindings_of_def}. *)
let tc_def
    ~effects_check
    (topdefs    : (string * (string list * choreo_ty * eff_call list)) list)
    (effectdefs : (string * (string list * choreo_ty list * choreo_ty)) list)
    (adtdefs    : adt_def list)
    (def : choreff_def)
    : value_binding list =
  let loc = def.def_loc in
  try
    (* Check parameter and return type declarations *)
    List.iter (fun { param_type; _ } ->
      let param_ty = choreo_ty_of_core_type param_type in
      let undeclared_procs_in_param_ty = StringSet.filter (fun p -> not (List.mem p def.def_procs)) (mentioned_procs_of_ty param_ty) in
      if not (StringSet.is_empty undeclared_procs_in_param_ty) then
        type_error "Choreff: Definition %s: parameter type mentions undeclared processes: %s"
          def.def_name (String.concat ", " (StringSet.to_list undeclared_procs_in_param_ty))
    ) def.def_params;

    let ret_ty = choreo_ty_of_core_type def.def_ret_type in
    let undeclared_procs_in_ret_ty = StringSet.filter (fun p -> not (List.mem p def.def_procs)) (mentioned_procs_of_ty ret_ty) in
    if not (StringSet.is_empty undeclared_procs_in_ret_ty) then
      type_error "Choreff: Definition %s: return type mentions undeclared processes: %s"
        def.def_name (String.concat ", " (StringSet.to_list undeclared_procs_in_ret_ty));

    (* Check effect declarations *)
    if List.exists (fun {eff_proc_args;_} -> (List.is_empty eff_proc_args)) def.def_effects then
      type_error "Choreff: Effect %s has no process arguments" (List.find (fun {eff_proc_args;_} -> (List.is_empty eff_proc_args)) def.def_effects |> fun {eff_name;_} -> eff_name);
    if List.exists (fun {eff_proc_args;_} -> List.length (List.sort_uniq compare eff_proc_args) <> List.length eff_proc_args) def.def_effects then
      type_error "Choreff: Effect %s has duplicate process arguments" 
        (List.find (fun {eff_proc_args;_} -> List.length (List.sort_uniq compare eff_proc_args) <> List.length eff_proc_args) def.def_effects |> fun {eff_name;_} -> eff_name);
    if List.exists (fun {eff_proc_args;_} -> List.exists (fun p -> not (List.mem p def.def_procs)) eff_proc_args) def.def_effects then
      (let malformed_effect = List.find (fun {eff_proc_args;_} -> List.exists (fun p -> not (List.mem p def.def_procs)) eff_proc_args) def.def_effects in
      type_error "Choreff: Effect %s has undeclared process argument(s): %s" 
        malformed_effect.eff_name
        (String.concat ", " (List.filter (fun p -> not (List.mem p def.def_procs)) malformed_effect.eff_proc_args)));

    let env =
      List.fold_left (fun acc { param_pat; param_type; _ } ->
          add_vars_from_pattern acc param_pat (choreo_ty_of_core_type param_type)
      ) { empty_env with procs = def.def_procs; topdefs; effectdefs; adtdefs; effects_check }
        def.def_params
    in
    let res = typecheck_expr env def.def_body in
    let expected_ty = choreo_ty_of_core_type def.def_ret_type in
    if not (is_subtype ~effects_check:env.effects_check res.expr_ty expected_ty) && not (is_error_res res) then
      type_error
        "Choreff: Definition %s: body type does not match declared return type\nexpected: %s\nactual:   %s"
          def.def_name (string_of_choreo_ty expected_ty) (string_of_choreo_ty res.expr_ty)
    else if effects_check && not (is_error_res res) then begin
      (* Verify that every raised effect was declared. *)
      let undeclared =
        List.filter (fun ec ->
          not (List.exists (fun d -> compare_eff_call ec d = 0) def.def_effects))
          res.raised_effects
      in
      if List.is_empty undeclared then
        bindings_of_def ~loc def res
      else
        type_error "Choreff: Definition %s raises undeclared effects: [%s]\ndeclared: [%s]"
          def.def_name
          (String.concat ", " (List.map string_of_eff_call undeclared))
          (String.concat ", " (List.map string_of_eff_call def.def_effects))
    end else
      bindings_of_def ~loc def res
  with
  | Type_error msg -> error_bindings_of_def ~loc def msg


let tc_effect_def (effdef : choreff_effect_def): type_extension =
  let loc = effdef.effect_loc in
  if List.is_empty effdef.effect_procs then
    type_error "Choreff: Effect %s has no process parameters" effdef.effect_name;
  if List.length (List.sort_uniq compare effdef.effect_procs) <> List.length effdef.effect_procs then
    type_error "Choreff: Effect %s has duplicate process parameters" effdef.effect_name;

  List.iter (fun ty ->
    let param_ty = choreo_ty_of_core_type ty in
    let undeclared_procs = StringSet.filter (fun p -> not (List.mem p effdef.effect_procs)) (mentioned_procs_of_ty param_ty) in
    if not (StringSet.is_empty undeclared_procs) then
      type_error "Choreff: Effect %s: parameter type mentions undeclared processes: %s"
        effdef.effect_name (String.concat ", " (StringSet.to_list undeclared_procs))
  ) effdef.effect_arg_types;
  let ret_ty = choreo_ty_of_core_type effdef.effect_ret_type in
  let undeclared_procs_in_ret_ty = StringSet.filter (fun p -> not (List.mem p effdef.effect_procs)) (mentioned_procs_of_ty ret_ty) in
  if not (StringSet.is_empty undeclared_procs_in_ret_ty) then
    type_error "Choreff: Effect %s: return type mentions undeclared processes: %s"
      effdef.effect_name (String.concat ", " (StringSet.to_list undeclared_procs_in_ret_ty));

  let proc_params = if List.length effdef.effect_procs > 1 then
    ptyp_tuple ~loc (List.init (List.length effdef.effect_procs - 1) (fun _ ->
      ptyp_constr ~loc (Located.mk ~loc (Lident "process")) []
    )) 
  else
    ptyp_constr ~loc (Located.mk ~loc (Lident "unit")) []
  in
  let type_ctrs = List.mapi (fun i proc ->
    let effect_name = projected_name effdef.effect_name i in
    let param_tys_proj = List.map (fun ty -> project_type proc ty) effdef.effect_arg_types in
    let return_ty_proj = project_type proc effdef.effect_ret_type in
      extension_constructor ~loc 
        ~name:(Located.mk ~loc effect_name)
        ~kind:(Pext_decl ([], 
          Pcstr_tuple [proc_params; ptyp_tuple ~loc param_tys_proj], 
          Some (ptyp_constr ~loc (Located.mk ~loc (Lident "t")) [return_ty_proj])))
      ) effdef.effect_procs in
    type_extension ~loc
      ~path:(Located.mk ~loc (Ldot (Lident "Effect", "t")))
      ~params:[(ptyp_any ~loc, (NoVariance, NoInjectivity))]
      ~constructors:type_ctrs
      ~private_:Public

(** [typecheck_module ~loc items] type-checks and projects an entire
    [[%%choreff ...]] block.

    Definitions are added to [topdefs] incrementally (left-to-right) so
    each group can see all previously defined groups, matching OCaml's
    own scoping semantics.  Errors in one definition do not abort
    typechecking of the rest. *)
let typecheck_module ~loc ~effects_check (items : choreff_item list) : structure_item list =
  (* Build a topdefs entry for [def].
     - [sig_ty]: full choreographic signature (TyFun chain for defs with params,
       plain type for zero-parameter defs).
     - [topdef_effects]: effects raised at invocation — only non-empty for
       zero-parameter (deferred) defs; defs with params store effects in TyFun. *)
  let def_to_topdef def =
    let sig_ty = def_signature ~effects_check def in
    let topdef_effects =
      match def.def_params with
      | [] -> if effects_check then def.def_effects else []
      | _  -> []
    in
    (def.def_name, (def.def_procs, sig_ty, topdef_effects))
  in
  let items', _, _, _ = List.fold_left (fun (acc, topdefs, effectdefs, adtdefs) item ->
    match item with
    | ChoreffDefs (flag, defs) ->
      let topdefs' = List.map def_to_topdef defs @ topdefs in
      let all_bindings = begin match flag with
      | Nonrecursive -> List.concat_map (tc_def ~effects_check topdefs  effectdefs adtdefs) defs
      | _            -> List.concat_map (tc_def ~effects_check topdefs' effectdefs adtdefs) defs
      end in
      acc @ [ pstr_value ~loc flag all_bindings ], topdefs', effectdefs, adtdefs

    | ChoreffEffectDefs defs ->
      let effdefs = List.map (fun effdef ->
        pstr_typext ~loc (tc_effect_def effdef)
      ) defs in
      let effectdefs' =
        List.map (fun effdef ->
          (effdef.effect_name,
           (effdef.effect_procs,
            List.map choreo_ty_of_core_type effdef.effect_arg_types,
            choreo_ty_of_core_type effdef.effect_ret_type)))
          defs @ effectdefs
      in
      acc @ effdefs, topdefs, effectdefs', adtdefs

    | ChoreffADTDefs (rec_flag, raw_adt_defs) ->
      (* Convert raw (core_type) definitions to typed (choreo_ty) ones. *)
      let new_adtdefs = List.map (fun (ad : choreff_adt_def) ->
        { 
          adt_name = ad.adt_name;
          adt_proc_params = ad.adt_proc_params;
          adt_ctors = List.map (fun (cd : choreff_ctor_def) -> { 
            ctor_name = cd.ctor_name;
            ctor_args = List.map choreo_ty_of_core_type cd.ctor_arg_types 
          }) ad.adt_ctors 
        }
      ) raw_adt_defs in
      let adtdefs' = new_adtdefs @ adtdefs in
      (* Emit projected type declarations. *)
      let projected_types = project_adt_def ~loc rec_flag raw_adt_defs in
      acc @ [projected_types], topdefs, effectdefs, adtdefs'

    | ChoreffPassthrough item ->
      let warning_attr =
        Ppxlib.attribute_of_warning item.pstr_loc "Choreff: unsupported top-level definition"
      in
      acc @ [pstr_attribute ~loc warning_attr], topdefs, effectdefs, adtdefs
  ) ([], [], [], []) items in
  items'

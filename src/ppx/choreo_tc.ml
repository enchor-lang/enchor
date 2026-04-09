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
open Choreo_common


type tc_env = {
  procs : string list;
  (** Choreographic participants in scope. *)
  vars : (string * choreo_ty) list;
  (** Variable → type, most-recent binding first. *)
  topdefs : (string * (string list * choreo_ty)) list;
  (** Top-level choreographic function definitions visible from this scope.
      Maps each function name to its [(proc_params, choreo_ty)]. *)
  effectdefs : (string * (string list * choreo_ty list * choreo_ty)) list;
  (** Top-level effect definitions visible from this scope.
      Maps each effect name to its [(proc_params, param_ty list, ret_ty)]. *)
}

let empty_env = { procs = []; vars = []; topdefs = []; effectdefs = [] }

let add_var env x ty = { env with vars = (x, ty) :: env.vars }

(** Result of the combined typecheck/project pass. *)
type tc_res = {
  expr_ty         : choreo_ty;
  (** Choreographic type of the expression. *)
  mentioned_procs : StringSet.t;
  (** All processes structurally mentioned in the expression. *)
  projections     : (string * expression) list;
  (** Association list mapping each process in [env.procs] to its
      projected [expression]. *)
}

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
    projections = make_projections env (fun _ ->
      Ast_helper.Exp.extension ~loc (Location.error_extensionf ~loc "%s" msg))
  }

let is_error_res (r : tc_res) =
  match r.expr_ty with TyAt "_error" -> true | _ -> false

(* ================================================================== *)
(** {1 Per-case helpers} *)
(*
   Each helper below corresponds to one syntactic form.  It receives
   the already-computed tc_res values for sub-expressions (recursion
   was already done by typecheck_expr), and returns the tc_res for
   the whole form.
*)
(* ================================================================== *)

(** Handle [[%at P body]]: a value localised to process [P]. *)
let tc_at_ext ~loc (env : tc_env) (proc : string) (base_expr : expression) : tc_res =
  { 
    expr_ty = TyAt proc;
    mentioned_procs = StringSet.singleton proc;
    projections = make_projections env (fun p -> if p = proc then base_expr else bottom ~loc)
  }

(** Handle [com (P, Q)]: communication from [P] to [Q]. *)
let tc_com ~loc (env : tc_env) p q : tc_res =
  let expr_ty = TyFun (TyAt p, [], TyAt q) in
  { 
    expr_ty;
    mentioned_procs = StringSet.of_list [p; q];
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
    { expr_ty
    ; mentioned_procs
    ; projections = make_projections env (fun proc ->
        if StringSet.mem proc mentioned_procs then evar ~loc x else bottom ~loc) }

(** Extract the variable name from a [function_param], for use in projections. *)
let param_name_of (param : function_param) : string =
  match param.pparam_desc with
  | Pparam_val (Nolabel, None, pat) ->
    begin match pat.ppat_desc with
    | Ppat_constraint ({ ppat_desc = Ppat_var { txt = x; _ }; _ }, _) -> x
    | Ppat_var { txt = x; _ } -> x
    | _ -> type_error "Unsupported parameter pattern in function definition"
    end
  | _ -> type_error "Only unlabelled value parameters are supported in let%%choreff"

(** Handle [fun params -> body]: lambda abstraction.

    [param_tys] must have been extracted from the same [params] list and
    already validated.  [body_res] is the tc_res of the body under the
    extended environment. *)
let rec tc_lambda ~loc (env : tc_env) (params : function_param list) (param_tys : choreo_ty list)
    (body_res : tc_res) : tc_res =
  let param = List.hd params in
  let param_ty = List.hd param_tys in

  let ret_mentioned   = mentioned_procs_of_ty body_res.expr_ty in
  let param_mentioned = mentioned_procs_of_ty param_ty in
  let proxy_procs = StringSet.(diff (diff body_res.mentioned_procs ret_mentioned) param_mentioned |> elements) in
  let expr_ty = TyFun (param_ty, proxy_procs, body_res.expr_ty) in
  let mentioned_procs = StringSet.union body_res.mentioned_procs param_mentioned in
  (* For each process, if it participates in the lambda, rebuild the function
     with bare (untyped) parameter patterns.  Otherwise emit [bottom]. *)
  let x = param_name_of param in
  let param_pat = pparam_val ~loc Nolabel None (ppat_var ~loc { txt = x; loc }) in
  let res = { 
    expr_ty; 
    mentioned_procs; 
    projections = make_projections env (fun proc ->
      if StringSet.mem proc mentioned_procs then
        let body_proj = proj_of ~loc body_res.projections proc in
        pexp_function ~loc [param_pat] None (Pfunction_body body_proj)
      else
        bottom ~loc)
  } in
  if List.length params > 1 then
    tc_lambda ~loc env (List.tl params) (List.tl param_tys) res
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
  | TyFun (param_ty, _, ret_ty) ->
    let res =
      if is_error_res arg_res then arg_res
      else if not (type_equals param_ty arg_res.expr_ty) then
        make_error_res ~loc env
          (Printf.sprintf "Function application: argument type mismatch\nexpected: %s\nactual:   %s"
             (string_of_choreo_ty param_ty) (string_of_choreo_ty arg_res.expr_ty))
      else
        let all_mentioned = StringSet.union f_res.mentioned_procs arg_res.mentioned_procs in
        { expr_ty = ret_ty
        ; mentioned_procs = all_mentioned
        ; projections = make_projections env (fun proc ->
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
  { 
    expr_ty = body_res.expr_ty; 
    mentioned_procs = all_mentioned; 
    projections = make_projections env (fun proc ->
      (* Collect the projected bindings that involve this process. *)
      let proj_bindings = List.filter_map (fun (vb, rhs_res) ->
        if StringSet.mem proc rhs_res.mentioned_procs then
          let expr_proj = proj_of ~loc rhs_res.projections proc in 
          if StringSet.mem proc (mentioned_procs_of_ty rhs_res.expr_ty) then
            Some { vb with pvb_expr = expr_proj; pvb_loc = loc }
          else
            Some (value_binding ~loc ~pat:(ppat_any ~loc) ~expr:expr_proj)
        else
          None
      ) vb_results in
      let body_proj = proj_of ~loc body_res.projections proc in
      match proj_bindings with
      | [] -> body_proj
      | _  -> pexp_let ~loc Nonrecursive proj_bindings body_proj) }

(** Handle [if cond then tb else fb]: conditional.

    [cond_res] is the tc_res of the condition (must have type [TyAt p]);
    [cond_p] is that owning process [p]; [tb_res]/[fb_res] are the branch results. *)
let tc_if ~loc (env : tc_env) (cond_res : tc_res) (tb_res : tc_res) (fb_res : tc_res) : tc_res =
  if not (type_equals tb_res.expr_ty fb_res.expr_ty) then
    make_error_res ~loc env
      (Printf.sprintf "Branches of if-then-else have mismatched types\nthen: %s\nelse: %s"
         (string_of_choreo_ty tb_res.expr_ty) (string_of_choreo_ty fb_res.expr_ty))
  else
  let all_mentioned = StringSet.union cond_res.mentioned_procs (StringSet.union tb_res.mentioned_procs fb_res.mentioned_procs) in
  let cond_ty_procs = mentioned_procs_of_ty cond_res.expr_ty in
  { 
    expr_ty = tb_res.expr_ty;
    mentioned_procs = all_mentioned; 
    projections = make_projections env (fun proc ->
      let cond_proj = proj_of ~loc cond_res.projections proc in
      let tb_proj = proj_of ~loc tb_res.projections proc in
      let fb_proj = proj_of ~loc fb_res.projections proc in
      if StringSet.mem proc cond_ty_procs then
        (* Condition owner: straightforward if-then-else. *)
        pexp_ifthenelse ~loc cond_proj tb_proj (Some fb_proj)
      else if StringSet.mem proc cond_res.mentioned_procs then
        (* Process participates in the result but not the condition:
           evaluate condition for its side-effects, then merge. *)
        pexp_let ~loc Nonrecursive
          [value_binding ~loc ~pat:(ppat_any ~loc) ~expr:cond_proj]
          (merge ~loc tb_proj fb_proj)
      else
        (* Process has no stake in either condition or result: just merge. *)
        merge ~loc tb_proj fb_proj) }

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
      if List.exists2 (fun param_ty arg_ty -> not (type_equals param_ty arg_ty)) param_tys' args_tys then
        make_error_res ~loc env
          (Printf.sprintf "Effect %s: argument type mismatch\nexpected: (%s)\nactual:   (%s)"
            eff_name
            (String.concat ", " (List.map string_of_choreo_ty param_tys'))
            (String.concat ", " (List.map string_of_choreo_ty args_tys)))

      else
        let mentioned_procs = StringSet.(union (List.fold_left union empty (List.map (fun res -> res.mentioned_procs) args_res)) (of_list proc_args)) in
        { 
          expr_ty = ret_ty';
          mentioned_procs;
          projections = make_projections env (fun proc ->
            if List.mem proc proc_args then
              let i = List.find_index (fun p -> p = proc) proc_args |> Option.value ~default:0 in
              let arg_projs = List.map (fun res -> proj_of ~loc res.projections proc) args_res in
              let proc_args' = List.filteri (fun j _ -> j <> i) proc_args in
              let proc_args_exprs = List.map (fun p -> evar ~loc (proc_var p)) proc_args' in
              let proc_tuple = 
                if List.is_empty proc_args_exprs then
                  pexp_construct ~loc { txt = Lident "()"; loc } None
                else if List.length proc_args_exprs = 1 then 
                  List.hd proc_args_exprs 
                else 
                  pexp_tuple ~loc proc_args_exprs in
              let args_tuple = if List.length arg_projs = 1 then List.hd arg_projs else pexp_tuple ~loc arg_projs in
              let eff_name = projected_name eff_name i in
              
              eapply ~loc (evar ~loc "perform") 
              [pexp_construct ~loc { txt = Lident eff_name; loc } (Some (pexp_tuple ~loc [ proc_tuple ; args_tuple ]))]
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
    (proc_params : string list) (return_ty : choreo_ty) : tc_res =
  if List.length procs <> List.length proc_params then
    make_error_res ~loc env
      (Printf.sprintf "Top-level function %s: expected %d process argument(s) but got %d"
         fun_name (List.length proc_params) (List.length procs))
  else if List.length (List.sort_uniq compare procs) <> List.length procs then
    make_error_res ~loc env
      (Printf.sprintf "Top-level function %s: duplicate process arguments" fun_name)
  else
  let subst = List.combine proc_params procs in
  {
    expr_ty = subst_procs_in_ty subst return_ty;
    mentioned_procs = StringSet.of_list procs;
    projections = make_projections env (fun proc ->
      if List.mem proc procs then
        let i = List.find_index (fun p -> p = proc) procs |> Option.value ~default:0 in
        let other_procs = List.filteri (fun j _ -> j <> i) procs in
        let fname = projected_name fun_name i in
        eapply ~loc (evar ~loc fname) (List.map (fun p -> evar ~loc (proc_var p)) other_procs)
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
      err "[%%%%at %s]: process not in scope" proc
    else
      tc_at_ext ~loc env proc base_expr
  | None ->

  (* com (P, Q) — value communication *)
  match deconstruct_com expr with
  | Some (p, q, args) ->
    if not (List.mem p env.procs) then err "com: process %s not in scope" p
    else if not (List.mem q env.procs) then err "com: process %s not in scope" q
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
    | Some (proc_params, return_ty) ->
      let f_res = tc_toplevel_fun ~loc env fun_name procs proc_params return_ty in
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

  (* select (P, Q) "lbl"; rest — label selection followed by continuation *)
  match expr.pexp_desc with
  | Pexp_sequence (sel_expr, rest)
    when Option.is_some (deconstruct_select sel_expr) ->
    let (p, q, lbl) = Option.get (deconstruct_select sel_expr) in
    if not (List.mem p env.procs) then err "select: process %s not in scope" p
    else if not (List.mem q env.procs) then err "select: process %s not in scope" q
    else tc_select ~loc env p q lbl (typecheck_expr env rest)
  | _ ->

  (* ── Structural dispatch ─────────────────────────────────────── *)
  match expr.pexp_desc with

  | Pexp_constant _ ->
    err "Bare constant — annotate with [@at P]: %s" (Pprintast.string_of_expression expr)

  | Pexp_construct _ ->
    err "Bare constructor (e.g. (), true) — annotate with [@at P]: %s"
      (Pprintast.string_of_expression expr)

  | Pexp_ident { txt = Lident x; _ } ->
    tc_var ~loc env x

  | Pexp_function (params, _constraint, Pfunction_body body) ->
    (* Parameter type errors still raise — caught at the definition level. *)
    let param_tys = List.map (fun param ->
      match param.pparam_desc with
      | Pparam_val (Nolabel, None, { ppat_desc = Ppat_constraint (_, ty); _ }) ->
        choreo_ty_of_core_type ty
      | Pparam_val (Nolabel, None, { ppat_desc = Ppat_var _; _ }) ->
        type_error "Parameter must carry a type annotation: (x : ty [@at P])"
      | _ ->
        type_error "Unsupported parameter form in Choreff"
    ) params in
    let env' = List.fold_left2 (fun acc param ty ->
      add_var acc (param_name_of param) ty
    ) env params param_tys in
    tc_lambda ~loc env params param_tys (typecheck_expr env' body)

  | Pexp_function (_, _, Pfunction_cases _) ->
    err "[function | pat -> ...] is not supported in Choreff"

  | Pexp_apply (f, args) ->
    let f_res    = typecheck_expr env f in
    let args_res = List.map (fun (_, a) -> typecheck_expr env a) args in
    tc_apply ~loc env f_res args_res

  | Pexp_let (Nonrecursive, bindings, body) ->
    let (env', vb_results) =
      List.fold_left (fun (env_acc, acc) vb ->
        let rhs_res = typecheck_expr env_acc vb.pvb_expr in
        let x = match vb.pvb_pat.ppat_desc with
          | Ppat_var { txt; _ } -> txt
          | _ -> type_error "Only plain variable patterns are supported in Choreff bindings"
        in
        (add_var env_acc x rhs_res.expr_ty, acc @ [(vb, rhs_res)])
      ) (env, []) bindings
    in
    tc_let ~loc env vb_results (typecheck_expr env' body)

  | Pexp_let (Recursive, _, _) ->
    err "Recursive let is not supported in Choreff\nHint: use a top-level let for recursive definitions"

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
      err "Condition of if-then-else must be a local value at some process"
    end

  | Pexp_tuple _ ->
    err "Tuples are not yet supported in let%%%%choreff"

  | Pexp_constraint _ ->
    err "Type constraints inside the body are not yet supported in let%%%%choreff"

  | Pexp_extension _ ->
    err "Unrecognised extension in let%%%%choreff body — only [%%%%at P expr] is supported"

  | _ ->
    err "Unsupported expression form in let%%%%choreff: %s" (Pprintast.string_of_expression expr)

(* ================================================================== *)
(** {1 Top-level entry point} *)
(* ================================================================== *)

(** [def_signature def] computes the choreographic type of a top-level
    definition from its declared parameter and return type annotations. *)
let def_signature (def : choreff_def) : choreo_ty =
  let param_tys = List.map (fun p -> choreo_ty_of_core_type p.param_type) def.def_params in
  let ret_ty    = choreo_ty_of_core_type def.def_ret_type in

  List.fold_right (fun param_ty acc ->
    let proxy_procs = StringSet.diff 
      (StringSet.of_list def.def_procs)
      (StringSet.union (mentioned_procs_of_ty param_ty) (mentioned_procs_of_ty acc))
    in
    TyFun (param_ty, StringSet.to_list proxy_procs, acc)
  ) param_tys ret_ty


(** [bindings_of_def ~loc def tc_res] builds the list of per-process
    [value_binding]s for [def] using the already-computed [tc_res]. *)
let bindings_of_def ~loc (def : choreff_def) (tc_res : tc_res) : value_binding list =
  List.mapi (fun i (proc, body_proj) ->
    let other_procs = List.filteri (fun j _ -> j <> i) def.def_procs in
    let fname = projected_name def.def_name i in

    (* Process-channel parameters: (proc_Q : process) for each other participant. *)
    let proc_params = List.map (fun q ->
      ppat_constraint ~loc
        (ppat_var ~loc { txt = proc_var q; loc })
        (ptyp_constr ~loc { txt = Lident "process"; loc } [])
    ) other_procs in

    (* Value parameters: project each type annotation. *)
    let val_params = List.map (fun { param_name; param_type; _ } ->
      ppat_constraint ~loc
        (ppat_var ~loc { txt = param_name; loc })
        (project_type proc param_type)
    ) def.def_params in

    let ret_ty = project_type proc def.def_ret_type in
    let body_constrained = pexp_constraint ~loc body_proj ret_ty in

    let fn_expr =
      List.fold_right (fun pat acc -> pexp_fun ~loc Nolabel None pat acc)
        (proc_params @ val_params) body_constrained
    in
    value_binding ~loc
      ~pat:(ppat_var ~loc { txt = fname; loc })
      ~expr:fn_expr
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
        (ppat_var ~loc { txt = proc_var q; loc })
        (ptyp_constr ~loc { txt = Lident "process"; loc } [])
    ) other_procs in
    let val_params = List.map (fun { param_name; param_type; _ } ->
      ppat_constraint ~loc
        (ppat_var ~loc { txt = param_name; loc })
        (project_type proc param_type)
    ) def.def_params in
    let error_body =
      Ast_helper.Exp.extension ~loc (Location.error_extensionf ~loc "%s" msg)
    in
    let fn_expr =
      List.fold_right (fun pat acc -> pexp_fun ~loc Nolabel None pat acc)
        (proc_params @ val_params) error_body
    in
    value_binding ~loc ~pat:(ppat_var ~loc { txt = fname; loc }) ~expr:fn_expr
  ) def.def_procs

(** [tc_def topdefs def] type-checks and projects a single definition,
    returning its projected value bindings.  Structural errors (raised by the
    parameter/annotation parsers) are caught and turned into error bindings
    via {!error_bindings_of_def}. *)
let tc_def (topdefs : (string * (string list * choreo_ty)) list) 
    (effectdefs : (string * (string list * choreo_ty list * choreo_ty)) list)
    (def : choreff_def)
    : value_binding list =
  let loc = def.def_loc in
  try
    let env =
      List.fold_left (fun acc { param_name; param_type; _ } ->
        add_var acc param_name (choreo_ty_of_core_type param_type)
      ) { empty_env with procs = def.def_procs; topdefs; effectdefs } def.def_params
    in
    let res = typecheck_expr env def.def_body in
    let expected_ty = choreo_ty_of_core_type def.def_ret_type in
    if not (type_equals res.expr_ty expected_ty) && not (is_error_res res) then
      let err_res = make_error_res ~loc env
        (Printf.sprintf "Definition %s: body type does not match declared return type\nexpected: %s\nactual:   %s"
           def.def_name (string_of_choreo_ty expected_ty) (string_of_choreo_ty res.expr_ty))
      in
      bindings_of_def ~loc def err_res
    else
      bindings_of_def ~loc def res
  with
  | Type_error msg -> error_bindings_of_def ~loc def msg


let tc_effect_def (effdef : choreff_effect_def): type_extension =
  let loc = effdef.effect_loc in
  let proc_params = if List.length effdef.effect_procs > 1 then
    ptyp_tuple ~loc (List.init (List.length effdef.effect_procs - 1) (fun _ ->
      ptyp_constr ~loc { txt = Lident "process"; loc } []
    )) 
  else
    ptyp_constr ~loc { txt = Lident "unit"; loc } []
  in
  let type_ctrs = List.mapi (fun i proc ->
    let effect_name = projected_name effdef.effect_name i in
    let param_tys_proj = List.map (fun ty -> project_type proc ty) effdef.effect_arg_types in
    let return_ty_proj = project_type proc effdef.effect_ret_type in
      { 
        pext_name = { txt = effect_name; loc }; 
        pext_kind = Pext_decl ([], Pcstr_tuple (proc_params::param_tys_proj), Some (ptyp_constr ~loc { txt = Lident "t"; loc } [return_ty_proj]));
        pext_loc = loc; 
        pext_attributes = []
      }) effdef.effect_procs in
    {
      ptyext_path = { txt = Ldot (Lident "Effect", "t"); loc };
      ptyext_params = [(ptyp_any ~loc, (NoVariance, NoInjectivity))];
      ptyext_constructors = type_ctrs;
      ptyext_private = Public;
      ptyext_loc = loc;
      ptyext_attributes = [];
    }

(** [typecheck_module ~loc items] type-checks and projects an entire
    [[%%choreff ...]] block.

    Definitions are added to [topdefs] incrementally (left-to-right) so
    each group can see all previously defined groups, matching OCaml's
    own scoping semantics.  Errors in one definition do not abort
    typechecking of the rest. *)
let typecheck_module ~loc (items : choreff_item list) : structure_item list =
  let items', _, _ = List.fold_left (fun (acc, topdefs, effectdefs) item ->
    match item with
    | ChoreffDefs (flag, defs) ->
      let topdefs' =
        List.map (fun def -> (def.def_name, (def.def_procs, def_signature def))) defs
        @ topdefs
      in
      let all_bindings = begin match flag with
      | Nonrecursive -> List.concat_map (tc_def topdefs effectdefs) defs
      | _ -> List.concat_map (tc_def topdefs' effectdefs) defs
      end in
      acc @ [ pstr_value ~loc flag all_bindings ], topdefs', effectdefs

    | ChoreffEffectDefs defs -> 
      let effdefs = List.map (fun effdef ->
        let type_ext = tc_effect_def effdef in
        pstr_typext ~loc type_ext
      ) defs in
      let effectdefs' = List.map (fun effdef -> 
        (effdef.effect_name, 
          (effdef.effect_procs, 
          List.map choreo_ty_of_core_type effdef.effect_arg_types, 
          choreo_ty_of_core_type effdef.effect_ret_type))) 
        defs @ effectdefs in
      acc @ effdefs, topdefs, effectdefs'

    | ChoreffPassthrough item ->
      let warning_attr = Ppxlib.attribute_of_warning item.pstr_loc "Choreff: unsupported top-level definition" in
      let item' = pstr_attribute ~loc warning_attr in
      acc @ [item'], topdefs, effectdefs
  ) ([], [], []) items in
  items'

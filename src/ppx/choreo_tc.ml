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
open Ast_of_ocaml
open Ast_builder.Default
open Choreo_proj

(* ================================================================== *)
(** {1 Types and environment} *)
(* ================================================================== *)

exception Type_error of string

let type_error fmt = Printf.ksprintf (fun s -> raise (Type_error s)) fmt

module StringSet = Set.Make(String)

(** Choreographic type — process ownership only; base types are left to OCaml. *)
type choreo_ty =
  | TyAt  of string
    (** Value at a single process. *)
  | TyFun of choreo_ty list * string list * choreo_ty
    (** [TyFun (param_tys, proxy_procs, ret_ty)] — a choreographic function.
        [proxy_procs] are processes mentioned in the body but not in [param_tys]
        or [ret_ty]; they must be passed as extra channel arguments. *)

let rec type_equals t1 t2 =
  match t1, t2 with
  | TyAt p1, TyAt p2 -> p1 = p2
  | TyFun (args1, ps1, ret1), TyFun (args2, ps2, ret2) ->
    List.length args1 = List.length args2
    && List.for_all2 type_equals args1 args2
    && List.sort String.compare ps1 = List.sort String.compare ps2
    && type_equals ret1 ret2
  | _ -> false

type tc_env = {
  procs : string list;
  (** Choreographic participants in scope. *)
  vars  : (string * choreo_ty) list;
  (** Variable → type, most-recent binding first. *)
}

let empty_env = { procs = []; vars = [] }

let add_var env x ty = { env with vars = (x, ty) :: env.vars }

let lookup_var env x =
  match List.assoc_opt x env.vars with
  | Some ty -> ty
  | None    -> type_error "Unbound variable: %s" x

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
(** {1 Type utilities} *)
(* ================================================================== *)

(** [choreo_ty_of_core_type ty] extracts the process annotation from an
    OCaml type, raising {!Type_error} if [[\@at P]] is absent. *)
let choreo_ty_of_core_type (ty : core_type) : choreo_ty =
  match get_at_attribute ty.ptyp_attributes with
  | Some p -> TyAt p
  | None   ->
    type_error "Type %s must be annotated with [@at P]"
      (Format.asprintf "%a" Pprintast.core_type ty)

(** [mentioned_procs_of_ty ty] returns the processes structurally mentioned
    by the type.  Used to compute proxy-process sets for lambdas. *)
let rec mentioned_procs_of_ty (ty : choreo_ty) : StringSet.t =
  match ty with
  | TyAt p -> StringSet.singleton p
  | TyFun (params, proxy, ret) ->
    List.fold_left (fun acc t -> StringSet.union acc (mentioned_procs_of_ty t))
      (StringSet.union (StringSet.of_list proxy) (mentioned_procs_of_ty ret))
      params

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

(** Handle [com (P, Q) body]: communication from [P] to [Q]. *)
let tc_com ~loc (env : tc_env) p q (body_res : tc_res) : tc_res =
  let expr_ty = match body_res.expr_ty with
    | TyAt r when r = p -> TyAt q
    | _ -> type_error "com (%s, %s): body must be a value at %s" p q p
  in
  { 
    expr_ty;
    mentioned_procs = StringSet.add q body_res.mentioned_procs;
    projections = make_projections env (fun proc ->
      let body_proj = proj_of ~loc body_res.projections proc in
      if proc = p then
        esequence ~loc
          [ eapply ~loc (evar ~loc "send") [evar ~loc (proc_var q); body_proj]
          ; bottom ~loc ]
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
  let expr_ty = lookup_var env x in
  let mentioned_procs = mentioned_procs_of_ty expr_ty in
  { 
    expr_ty; 
    mentioned_procs;
    projections = make_projections env (fun proc ->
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
let tc_lambda ~loc (env : tc_env) (params : function_param list) (param_tys : choreo_ty list)
    (body_res : tc_res) : tc_res =
  let ret_mentioned   = mentioned_procs_of_ty body_res.expr_ty in
  let param_mentioned = List.fold_left (fun acc t -> StringSet.union acc (mentioned_procs_of_ty t))
      StringSet.empty param_tys in
  let proxy_procs = StringSet.(diff (diff body_res.mentioned_procs ret_mentioned) param_mentioned |> elements) in
  let expr_ty = TyFun (param_tys, proxy_procs, body_res.expr_ty) in
  let mentioned_procs = StringSet.union body_res.mentioned_procs param_mentioned in
  (* For each process, if it participates in the lambda, rebuild the function
     with bare (untyped) parameter patterns.  Otherwise emit [bottom]. *)
  let param_pats = List.map (fun param ->
    let x = param_name_of param in
    pparam_val ~loc Nolabel None (ppat_var ~loc { txt = x; loc })
  ) params in
  { 
    expr_ty; 
    mentioned_procs; 
    projections = make_projections env (fun proc ->
      if StringSet.mem proc mentioned_procs then
        let body_proj = proj_of ~loc body_res.projections proc in
        pexp_function ~loc param_pats None (Pfunction_body body_proj)
      else
        bottom ~loc) 
  }

(** Handle [f arg1 arg2 ...]: function application.

    [f_res] is the tc_res for the function expression; [args_res] is the
    list of tc_res values for each argument (in order).
    TODO: curried application (where [List.length param_tys < List.length args_res]). *)
let tc_apply ~loc (env : tc_env) (f_res : tc_res) (args_res : tc_res list) : tc_res =
  let (param_tys, ret_ty) = match f_res.expr_ty with
    | TyFun (pts, _, rt) -> (pts, rt)
    | _ -> type_error "Attempting to apply a non-function value"
  in
  if List.length param_tys <> List.length args_res then
    type_error "Function application: expected %d argument(s) but got %d"
      (List.length param_tys) (List.length args_res);
  List.iter2 (fun param_ty arg_res ->
    if not (type_equals param_ty arg_res.expr_ty) then
      type_error "Function application: argument type mismatch"
  ) param_tys args_res;
  let args_mentioned = union_mentioned args_res in
  let all_mentioned = StringSet.union f_res.mentioned_procs args_mentioned in
  { 
    expr_ty = ret_ty; 
    mentioned_procs = all_mentioned; 
    projections = make_projections env (fun proc ->
      if StringSet.mem proc all_mentioned then
        let f_proj = proj_of ~loc f_res.projections proc in
        let arg_projs = List.map (fun r -> proj_of ~loc r.projections proc) args_res in
        eapply ~loc f_proj arg_projs
      else
        bottom ~loc)
  }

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
          Some { vb with pvb_expr = proj_of ~loc rhs_res.projections proc; pvb_loc = loc }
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
    type_error "Branches of if-then-else have mismatched types";
  let all_mentioned = StringSet.union cond_res.mentioned_procs (StringSet.union tb_res.mentioned_procs fb_res.mentioned_procs) in
  let cond_ty_procs = mentioned_procs_of_ty cond_res.expr_ty in
  let tb_ty_procs = mentioned_procs_of_ty tb_res.expr_ty in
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
      else if StringSet.mem proc tb_ty_procs then
        (* Process participates in the result but not the condition:
           evaluate condition for its side-effects, then merge. *)
        pexp_let ~loc Nonrecursive
          [value_binding ~loc ~pat:(ppat_any ~loc) ~expr:cond_proj]
          (merge ~loc tb_proj fb_proj)
      else
        (* Process has no stake in either condition or result: just merge. *)
        merge ~loc tb_proj fb_proj) }

(* ================================================================== *)
(** {1 Main typechecker} *)
(* ================================================================== *)

(** [typecheck_expr ~loc env expr] validates [expr] under [env] and returns
    a {!tc_res} containing the type, mentioned processes, and per-process
    projected expressions.  Raises {!Type_error} on any violation. *)
let rec typecheck_expr ~loc (env : tc_env) (expr : expression) : tc_res =

  (* ── Choreographic idioms checked before structural dispatch ──── *)

  (* [%at P body] — localised expression *)
  match deconstruct_at_ext expr with
  | Some (proc, base_expr) ->
    if not (List.mem proc env.procs) then
      type_error "[%%at %s]: process not in scope" proc;
    tc_at_ext ~loc env proc base_expr
  | None ->

  (* com (P, Q) body — value communication *)
  match deconstruct_com expr with
  | Some (p, q, body) ->
    if not (List.mem p env.procs) then type_error "com: process %s not in scope" p;
    if not (List.mem q env.procs) then type_error "com: process %s not in scope" q;
    tc_com ~loc env p q (typecheck_expr ~loc env body)
  | None ->

  (* select (P, Q) "lbl"; rest — label selection followed by continuation *)
  match expr.pexp_desc with
  | Pexp_sequence (sel_expr, rest)
    when Option.is_some (deconstruct_select sel_expr) ->
    let (p, q, lbl) = Option.get (deconstruct_select sel_expr) in
    if not (List.mem p env.procs) then type_error "select: process %s not in scope" p;
    if not (List.mem q env.procs) then type_error "select: process %s not in scope" q;
    tc_select ~loc env p q lbl (typecheck_expr ~loc env rest)
  | _ ->

  (* ── Structural dispatch ─────────────────────────────────────── *)
  match expr.pexp_desc with

  | Pexp_constant _ ->
    type_error "Bare constant — annotate with [%%at P]: %s"
      (Pprintast.string_of_expression expr)

  | Pexp_construct _ ->
    type_error "Bare constructor (e.g. (), true) — annotate with [%%at P]: %s"
      (Pprintast.string_of_expression expr)

  | Pexp_ident { txt = Lident x; _ } ->
    tc_var ~loc env x

  | Pexp_function (params, _constraint, Pfunction_body body) ->
    let param_tys = List.map (fun param ->
      match param.pparam_desc with
      | Pparam_val (Nolabel, None, { ppat_desc = Ppat_constraint (_, ty); _ }) ->
        choreo_ty_of_core_type ty
      | Pparam_val (Nolabel, None, { ppat_desc = Ppat_var _; _ }) ->
        type_error "Parameter must carry a type annotation: (x : ty [@at P])"
      | _ ->
        type_error "Unsupported parameter form in let%%choreff"
    ) params in
    let env' = List.fold_left2 (fun acc param ty ->
      add_var acc (param_name_of param) ty
    ) env params param_tys in
    tc_lambda ~loc env params param_tys (typecheck_expr ~loc env' body)

  | Pexp_function (_, _, Pfunction_cases _) ->
    type_error "[function | pat -> ...] is not supported in let%%choreff"

  | Pexp_apply (f, args) ->
    let f_res    = typecheck_expr ~loc env f in
    let args_res = List.map (fun (_, a) -> typecheck_expr ~loc env a) args in
    tc_apply ~loc env f_res args_res

  | Pexp_let (Nonrecursive, bindings, body) ->
    let (env', vb_results) =
      List.fold_left (fun (env_acc, acc) vb ->
        let rhs_res = typecheck_expr ~loc env_acc vb.pvb_expr in
        let x = match vb.pvb_pat.ppat_desc with
          | Ppat_var { txt; _ } -> txt
          | _ -> type_error "Only plain variable patterns are supported in let%%choreff bindings"
        in
        (add_var env_acc x rhs_res.expr_ty, acc @ [(vb, rhs_res)])
      ) (env, []) bindings
    in
    tc_let ~loc env vb_results (typecheck_expr ~loc env' body)

  | Pexp_let (Recursive, _, _) ->
    type_error "Recursive let is not supported in let%%choreff \
                (use a top-level let%%choreff for recursive definitions)"

  | Pexp_ifthenelse (cond, tb, fb_opt) ->
    let cond_res = typecheck_expr ~loc env cond in
    let cond_p = match cond_res.expr_ty with
      | TyAt p -> p
      | _      -> type_error "Condition of if-then-else must be a local value at some process"
    in
    let tb_res = typecheck_expr ~loc env tb in
    let fb_res = match fb_opt with
      | Some fb -> typecheck_expr ~loc env fb
      | None    ->
        (* Absent else-branch: treat as [%at cond_p ()] *)
        tc_at_ext ~loc env cond_p (eunit ~loc)
    in
    tc_if ~loc env cond_res tb_res fb_res

  | Pexp_tuple _ ->
    type_error "Tuples are not yet supported in let%%choreff"

  | Pexp_constraint _ ->
    type_error "Type constraints inside the body are not yet supported in let%%choreff"

  | Pexp_extension _ ->
    type_error "Unrecognised extension in let%%choreff body — \
                only [%%at P expr] is supported"

  | _ ->
    type_error "Unsupported expression form in let%%choreff: %s"
      (Pprintast.string_of_expression expr)

(* ================================================================== *)
(** {1 Top-level entry point} *)
(* ================================================================== *)

(** [typecheck_def ~loc def] type-checks and projects a {!Ast_of_ocaml.choreff_def},
    returning a [structure_item list] containing one [let rec ... and ...]
    group with one binding per participant process. *)
let typecheck_def ~loc (def : choreff_def) : structure_item list =
  let env =
    List.fold_left (fun acc { param_name; param_type; _ } ->
      add_var acc param_name (choreo_ty_of_core_type param_type)
    ) { empty_env with procs = def.def_procs }
      def.def_params
  in
  let tc_res = typecheck_expr ~loc env def.def_body in

  let bindings = List.mapi (fun i (proc, body_proj) ->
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
  ) tc_res.projections in

  [ pstr_value ~loc Nonrecursive bindings ]

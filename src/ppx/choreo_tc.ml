(** Lightweight typechecker for choreographic OCaml expressions.

    We work directly on the ppxlib [expression] AST, carrying a small
    typing environment that maps variable names to their choreographic type.
    The goal is to catch misuse of choreographic constructs (wrong process
    annotations, type mismatches in [com]/[select]/[perform]) before the
    projection step produces ill-formed OCaml.

    The "type" of an expression is one of:

    {ul
      {li [TyAt (basety, P)] — a base value owned by a single process [P]}
      {li [TyChoreographic]  — spans multiple processes (e.g. [com], [select])}
      {li [TyFun (a, ps, r)]     — a choreographic function type}
    }
*)

open Ppxlib
open Ast_of_ocaml

(* ------------------------------------------------------------------ *)
(** {1 Types} *)

exception Type_error of string

let type_error fmt = Printf.ksprintf (fun s -> raise (Type_error s)) fmt

type basety =
  | BTUnit
  | BTInt
  | BTBool
  | BTString
  | BTCustom of string

type choreo_ty =
  | TyAt of basety * string         (** value of [basety] at process [P] *)
  | TyChoreographic                 (** multi-process expression *)
  | TyFun of choreo_ty list * string list * choreo_ty  (** function type *)

let rec type_equals t1 t2 =
  match t1, t2 with
  | TyAt (b1, p1), TyAt (b2, p2) -> b1 = b2 && p1 = p2
  | TyChoreographic, TyChoreographic -> true
  | TyFun (args1, ps1, ret1), TyFun (args2, ps2, ret2) ->
    List.length args1 = List.length args2 &&
    List.for_all2 type_equals args1 args2 &&
    List.sort String.compare ps1 = List.sort String.compare ps2 &&
    type_equals ret1 ret2
  | _ -> false

(* ------------------------------------------------------------------ *)
(** {1 Typing environment} *)

type tc_env = {
  procs : string list;
  (** The choreographic participants in scope. *)
  vars : (string * choreo_ty) list;
  (** Variable → type map, most-recent binding first. *)
}

let empty_env = { procs = []; vars = [] }

let add_var env x ty = { env with vars = (x, ty) :: env.vars }

let lookup_var env x =
  match List.assoc_opt x env.vars with
  | Some ty -> ty
  | None    -> type_error "Unbound variable: %s" x

(* ------------------------------------------------------------------ *)
(** {1 String sets} *)

module StringSet = Set.Make(String)

(* ------------------------------------------------------------------ *)
(** {1 Utilities} *)

let basety_of_ptyp_constr name =
  match name with
  | "unit"   -> Some BTUnit
  | "int"    -> Some BTInt
  | "bool"   -> Some BTBool
  | "string" -> Some BTString
  | other    -> Some (BTCustom other)

(** [choreo_ty_of_core_type ty] converts a ppxlib [core_type] (possibly
    carrying [[@at P]]) to a [choreo_ty].
    A type without [[@at P]] is treated as [TyChoreographic]. *)
let choreo_ty_of_core_type (ty : core_type) : choreo_ty =
  let proc_opt = get_at_attribute ty.ptyp_attributes in
  let base_opt = match ty.ptyp_desc with
    | Ptyp_constr ({ txt = Lident name; _ }, []) -> basety_of_ptyp_constr name
    | _ -> None
  in
  match proc_opt, base_opt with
  | Some p, Some b -> TyAt (b, p)
  | None,   _      -> TyChoreographic
  | Some _, None   -> TyChoreographic  (* complex type at a process — treat as choreographic *)

(** [mentioned_procs_of_ty ty] returns the set of process names structurally
    mentioned by [ty].  [TyChoreographic] contributes nothing — it is the
    "we don't know yet" case; callers that need exact information should use
    [mentioned_procs_of_expr] instead. *)
let rec mentioned_procs_of_ty (ty : choreo_ty) : StringSet.t =
  match ty with
  | TyAt (_, p) -> StringSet.singleton p
  | TyChoreographic -> StringSet.empty
  | TyFun (params, proxy, ret) ->
    List.fold_left (fun acc t -> StringSet.union acc (mentioned_procs_of_ty t))
      (StringSet.union (StringSet.of_list proxy) (mentioned_procs_of_ty ret))
      params

(* ------------------------------------------------------------------ *)
(** {1 Typechecker} *)

(** [typecheck_expr env expr] validates [expr] under [env] and returns
    its [choreo_ty].  Raises {!Type_error} on any violation.
    This typechecker only handles process-related type checking.
    The actual base type is checked by the OCaml typechecker. *)
let rec typecheck_expr (env : tc_env) (expr : expression) : choreo_ty =
  (* First, check for [%at P body] *)
  match deconstruct_at_ext expr with
  | Some (proc, _) ->
    if not (List.mem proc env.procs) then
      type_error "Process %s is not in scope" proc;
      TyAt (BTUnit, proc)  (* Arbitrary choice: treat as unit until we check the inner expression *)
    (* let _inner_ty = typecheck_expr env inner in begin
      match _inner_ty with
      | TyAt (base_ty, p) when p = proc -> TyAt (base_ty, proc)
      | _ -> type_error "Process annotation [%%at %s] must wrap a value at the same process, got unexpected type" proc
    end *)
  | None ->

  (* Check for choreographic call idioms *)
  match deconstruct_com expr with
  | Some (p, q, body) ->
    if not (List.mem p env.procs) then type_error "com: process %s not in scope" p;
    if not (List.mem q env.procs) then type_error "com: process %s not in scope" q;
    let body_ty = typecheck_expr env body in
    (match body_ty with
     | TyAt (base_ty, r) when r = p -> TyAt(base_ty, q) 
     | _ -> type_error "com (%s, %s): body must be a value at %s, got unexpected type" p q p)

  | None ->

  match deconstruct_select expr with
  | Some (p, q, _lbl) ->
    if not (List.mem p env.procs) then type_error "select: process %s not in scope" p;
    if not (List.mem q env.procs) then type_error "select: process %s not in scope" q;
    TyAt(BTUnit, p)  (* Arbitrary choice: select returns unit at the sender *)

  | None ->

  match deconstruct_perform expr with
  | Some ((eff_name, procs), arg) ->
    List.iter (fun p ->
      if not (List.mem p env.procs) then
        type_error "perform (%s): process %s not in scope" eff_name p
    ) procs;
    let _arg_ty = typecheck_expr env arg in
    TyChoreographic

  | None ->

  (* Fall back to structural traversal *)
  match expr.pexp_desc with

  | Pexp_ident { txt = Lident x; _ } ->
    lookup_var env x

  | Pexp_constant _ -> type_error "Constant expression must be annotated with [@at P]"
  | Pexp_construct _ -> type_error "Constructors (e.g. (), bool) must be annotated with [@at P]"

  | Pexp_apply (f, args) ->
    let _f_ty = typecheck_expr env f in
    List.iter (fun (_, arg) -> ignore (typecheck_expr env arg)) args;
    (match _f_ty with
     | TyFun (_, _, ret_ty) -> ret_ty
     | _ -> type_error "Attempting to apply a non-function value")

  | Pexp_function (params, _, Pfunction_body body) ->
    (* Lambda: bind annotated params into the env, then check the body *)
    let env' = List.fold_left (fun acc param ->
      match param.pparam_desc with
      | Pparam_val (Nolabel, None, pat) ->
        begin match pat.ppat_desc with
        | Ppat_constraint ({ ppat_desc = Ppat_var { txt = x; _ }; _ }, ty) ->
          add_var acc x (choreo_ty_of_core_type ty)
        | Ppat_var { txt = _x; _ } ->
          type_error "Function parameters must be annotated with a type\nTODO: support unannotated params with type inference"
        | _ -> type_error "Unsupported parameter pattern in function definition\nTODO: support more complex patterns"
        end
      | _ -> acc
    ) env params in

    let body_ty = typecheck_expr env' body in
    let param_tys = List.map (fun param ->
      match param.pparam_desc with
      | Pparam_val (Nolabel, None, pat) ->
        begin match pat.ppat_desc with
        | Ppat_constraint (_, ty) ->
          choreo_ty_of_core_type ty
        | _ -> type_error "Function parameters must be annotated with a type\nTODO: support unannotated params with type inference"
        end
      | _ -> type_error "Unsupported parameter pattern in function definition\nTODO: support Pparam_newtype"
    ) params in
    
    (* Proxy processes: processes mentioned in the body that are not mentioned
       in the parameter types or return type.  These need to be passed as extra
       process arguments during projection (à la the choreff standalone compiler). *)
    let body_mentioned  = mentioned_procs_of_expr env' body in
    let ret_mentioned   = mentioned_procs_of_ty body_ty in
    let param_mentioned =
      List.fold_left (fun acc t -> StringSet.union acc (mentioned_procs_of_ty t))
        StringSet.empty param_tys in
    let proxy_procs =
      StringSet.diff (StringSet.diff body_mentioned ret_mentioned) param_mentioned
      |> StringSet.elements in
    TyFun (param_tys, proxy_procs, body_ty)

  | Pexp_function (_, _, Pfunction_cases _) ->
    (* function ... | pat -> ... not used in choreff *)
    type_error "Pattern matching functions are not supported in choreff\nTODO: support pattern matching functions"

  | Pexp_let (Nonrecursive, bindings, body) ->
    let env' = List.fold_left (fun acc vb ->
      let rhs_ty = typecheck_expr acc vb.pvb_expr in
      match vb.pvb_pat.ppat_desc with
      | Ppat_var { txt = x; _ } -> add_var acc x rhs_ty
      | _ -> type_error "Only simple variable patterns are supported in let-bindings\nTODO: support more complex patterns"
    ) env bindings in
    typecheck_expr env' body
  
  | Pexp_let (Recursive, _bindings, _body) ->
    type_error "Recursive let-bindings are not supported in choreff\nTODO: support recursive functions"

  | Pexp_ifthenelse (cond, tb, fb_opt) ->
    let _cond_ty = typecheck_expr env cond in
    (match _cond_ty with
     | TyAt (_, p) -> 
      let _tb_ty   = typecheck_expr env tb   in
      let _fb_ty = (match fb_opt with
      | Some fb -> typecheck_expr env fb
      | None -> TyAt (BTUnit, p)) in
      (* Unify types instead of equality? *)
      type_equals _tb_ty _fb_ty |> (function
      | true -> _tb_ty  (* if-then-else has the type of the branches *)
      | false -> type_error "Branches of if-then-else have mismatched types")
     | _ -> type_error "Condition of if-then-else must be a local value at some process")
    

  | Pexp_sequence (e1, e2) ->
    ignore (typecheck_expr env e1);
    typecheck_expr env e2

  | Pexp_tuple _es ->
    type_error "Tuples are not supported in choreff\nTODO: support tuples"
    (* List.iter (fun e -> ignore (typecheck_expr env e)) es;
    TyChoreographic *)

  | Pexp_constraint (_e, _ty) ->
    type_error "Type constraints are not supported in choreff\nTODO: support type constraints"
    (* typecheck_expr env e *)

  | Pexp_extension _ext ->
     type_error "Extensions are not supported in choreff"

  | _ -> type_error "Unsupported expression form in choreff\nTODO: support more OCaml constructs as needed"

(** [mentioned_procs_of_expr env expr] collects all process names structurally
    mentioned in [expr] — i.e. those named in [[@at P]], [com], [select],
    [perform], or in the types of variables in scope.

    This is computed by re-traversal (no annotated AST is built), which is
    fine for the small programs targeted by this PPX.  [env] is needed to
    resolve variable types. *)
and mentioned_procs_of_expr (env : tc_env) (expr : expression) : StringSet.t =
  let merge_list es =
    List.fold_left (fun acc e -> StringSet.union acc (mentioned_procs_of_expr env e))
      StringSet.empty es
  in
  (* Choreographic constructs first *)
  match deconstruct_at_ext expr with
  | Some (p, inner) ->
    StringSet.add p (mentioned_procs_of_expr env inner)
  | None ->
  match deconstruct_com expr with
  | Some (p, q, body) ->
    StringSet.of_list [p; q] |> StringSet.union (mentioned_procs_of_expr env body)
  | None ->
  match deconstruct_select expr with
  | Some (p, q, _lbl) ->
    StringSet.of_list [p; q]
  | None ->
  match deconstruct_perform expr with
  | Some ((_, procs), arg) ->
    StringSet.of_list procs |> StringSet.union (mentioned_procs_of_expr env arg)
  | None ->
  (* Structural traversal *)
  match expr.pexp_desc with
  | Pexp_ident { txt = Lident x; _ } ->
    (match List.assoc_opt x env.vars with
     | Some ty -> mentioned_procs_of_ty ty
     | None    -> StringSet.empty)
  | Pexp_constant _ | Pexp_construct _ -> StringSet.empty
  | Pexp_apply (f, args) ->
    StringSet.union
      (mentioned_procs_of_expr env f)
      (List.fold_left (fun acc (_, e) -> StringSet.union acc (mentioned_procs_of_expr env e))
         StringSet.empty args)
  | Pexp_function (params, _, Pfunction_body body) ->
    (* Bind params into a local env so variable lookups work in the body *)
    let env' = List.fold_left (fun acc param ->
      match param.pparam_desc with
      | Pparam_val (Nolabel, None, { ppat_desc = Ppat_constraint
            ({ ppat_desc = Ppat_var { txt = x; _ }; _ }, ty); _ }) ->
        add_var acc x (choreo_ty_of_core_type ty)
      | _ -> acc
    ) env params in
    let param_mentioned = List.fold_left (fun acc param ->
      match param.pparam_desc with
      | Pparam_val (Nolabel, None, { ppat_desc = Ppat_constraint (_, ty); _ }) ->
        StringSet.union acc (mentioned_procs_of_ty (choreo_ty_of_core_type ty))
      | _ -> acc
    ) StringSet.empty params in
    StringSet.union param_mentioned (mentioned_procs_of_expr env' body)
  | Pexp_let (_, bindings, body) ->
    let (env', binding_mentioned) = List.fold_left (fun (acc_env, acc_set) vb ->
      let s = mentioned_procs_of_expr acc_env vb.pvb_expr in
      let acc_env' = match vb.pvb_pat.ppat_desc with
        | Ppat_var { txt = x; _ } ->
          (* Best-effort: use the typechecked type if we can, else TyChoreographic *)
          let ty = (try typecheck_expr acc_env vb.pvb_expr
                    with Type_error _ -> TyChoreographic) in
          add_var acc_env x ty
        | _ -> acc_env
      in
      (acc_env', StringSet.union acc_set s)
    ) (env, StringSet.empty) bindings in
    StringSet.union binding_mentioned (mentioned_procs_of_expr env' body)
  | Pexp_ifthenelse (cond, tb, fb_opt) ->
    let s = StringSet.union (mentioned_procs_of_expr env cond) (mentioned_procs_of_expr env tb) in
    (match fb_opt with
     | Some fb -> StringSet.union s (mentioned_procs_of_expr env fb)
     | None    -> s)
  | Pexp_sequence (e1, e2) ->
    StringSet.union (mentioned_procs_of_expr env e1) (mentioned_procs_of_expr env e2)
  | Pexp_tuple es ->
    merge_list es
  | Pexp_constraint (e, _) ->
    mentioned_procs_of_expr env e
  | _ -> StringSet.empty

(* ------------------------------------------------------------------ *)
(** {1 Top-level entry point} *)

(** [typecheck_def def] validates a fully-parsed {!Ast_of_ocaml.choreff_def}.
    Raises {!Type_error} on any choreographic violation. *)
let typecheck_def (def : choreff_def) : unit =
  let env =
    List.fold_left (fun acc { param_name; param_type; _ } ->
      let ty = choreo_ty_of_core_type param_type in
      add_var acc param_name ty
    ) { empty_env with procs = def.def_procs }
    def.def_params
  in
  ignore (typecheck_expr env def.def_body)

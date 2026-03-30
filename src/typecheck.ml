open Ast
open Typed_ast
open Varset

(** {1 Errors} *)

exception Type_error of string

let type_error fmt = Printf.ksprintf (fun s -> raise (Type_error s)) fmt

let rec string_of_effsig (name, procs) =
  if procs = [] then name
  else Printf.sprintf "%s[%s]" name (String.concat ", " procs)

and string_of_ty = function
  | TyBase (TyInt,  p) -> Printf.sprintf "int@%s" p
  | TyBase (TyBool, p) -> Printf.sprintf "bool@%s" p
  | TyFun (args, ret, procs, effs) ->
    Printf.sprintf "(%s) -[%s | %s]-> %s"
      (String.concat ", " (List.map string_of_ty args))
      (String.concat ", " procs)
      (String.concat ", " (List.map string_of_effsig effs))
      (string_of_ty ret)

(** {1 Typing environment} *)

(** The full context for a typing judgement:
      [procs | vars; effdefs ⊢ e : ty | effects]  *)
type tc_env = {
  procs   : ProcSet.t;
  (** Processes in scope. *)
  vars    : (name * ty) list;
  (** Term-variable environment, most-recent binding first. *)
  topdefs : (name * (process list * ty)) list;
  (** Top-level definitions: def_name ↦ (process params, body). *)
  effdefs : (name * (process list * ty * ty)) list;
  (** Effect definitions: eff_name ↦ (process params, input ty, output ty). *)
}

let lookup_var env x =
  match List.assoc_opt x env.vars with
  | Some ty -> ty
  | None    -> type_error "Unbound variable: %s" x

let lookup_effdef env eff_name =
  match List.assoc_opt eff_name env.effdefs with
  | Some def -> def
  | None     -> type_error "Unknown effect: %s" eff_name

let add_var  env x ty       = { env with vars = (x, ty) :: env.vars }
let add_vars env bindings   = { env with vars = bindings @ env.vars }
let set_procs env ps        = { env with procs = ProcSet.of_list ps }

(** {1 Alpha normalization}

    Renames all term-level bound variables (Lambda params, Let binders,
    handler params and continuations) to globally-unique names of the form
    [base_N].  Process names are left untouched per the language convention. *)

let fresh_counter = ref 0
let reset_fresh () = fresh_counter := 0

let fresh_name base =
  let n = !fresh_counter in
  incr fresh_counter;
  Printf.sprintf "%s_%d" base n

(** [apply_subst subst x] looks up [x] in the substitution; returns [x]
    unchanged when it is not bound (i.e. it is a free variable). *)
let apply_subst (subst : (name * name) list) x =
  match List.assoc_opt x subst with Some y -> y | None -> x

let rec alpha_norm (subst : (name * name) list) : expr -> expr = function
  | Int _  | Bool _ as e -> e
  | Var x  -> Var (apply_subst subst x)
  | Lambda (params, body) ->
    (* Bind each parameter to a fresh name, shadow previous bindings. *)
    let fresh_params = List.map (fun (p, _) -> (p, fresh_name p)) params in
    let subst' = fresh_params @ subst in
    Lambda (List.map2 (fun (_, p) y -> (p, y)) fresh_params (List.map snd params), alpha_norm subst' body)
  | App (f, args) ->
    App (alpha_norm subst f, List.map (alpha_norm subst) args)
  | Let (x, e1, e2) ->
    let x' = fresh_name x in
    Let (x', alpha_norm subst e1, alpha_norm ((x, x') :: subst) e2)
  | If (cond, tb, fb) ->
    If (alpha_norm subst cond, alpha_norm subst tb, alpha_norm subst fb)
  | Com (p, q, e) ->
    Com (p, q, alpha_norm subst e)
  | Select (p, q, l, e) ->
    Select (p, q, l, alpha_norm subst e)
  | Call (f, ps) ->
    (* [f] is a top-level definition name, not a term variable; leave as-is. *)
    Call (f, ps)
  | Try { handle_body; handlers; return } ->
    Try {
      handle_body = alpha_norm subst handle_body;
      handlers    = List.map (alpha_norm_hdl subst) handlers;
      return      = alpha_norm subst return;
    }
  | Perform (eff, arg) ->
    Perform (eff, alpha_norm subst arg)

and alpha_norm_hdl (subst : (name * name) list) (hdl : hdl) : hdl =
  (* Each handler binds its value parameters and its continuation. *)
  let fresh_params = List.map (fun p -> (p, fresh_name p)) hdl.params in
  let cont'  = fresh_name hdl.cont in
  let subst' = (hdl.cont, cont') :: fresh_params @ subst in
  { hdl with
    params   = List.map snd fresh_params;
    cont     = cont';
    hdl_body = alpha_norm subst' hdl.hdl_body;
  }

let alpha_normalize (e : expr) : expr =
  reset_fresh ();
  alpha_norm [] e

(** {1 Helpers for effects} *)

let union_effects = EffSigSet.union

(** {1 Mentioned processes} *)

let rec mentioned_procs_of_ty (ty : ty) : ProcSet.t =
  match ty with
  | TyBase (_, p) -> ProcSet.singleton p
  | TyFun (t1s, t2, ps, _) -> 
    ProcSet.union (List.fold_left ProcSet.union ProcSet.empty (List.map mentioned_procs_of_ty t1s))
    (ProcSet.union (mentioned_procs_of_ty t2) (ProcSet.of_list ps))

(** {1 Type utilities} *)


(** [type_compat t1 t2] checks that [t1] and [t2] are structurally compatible
    and returns their least common type.  For [TyBase] the process must match
    exactly; for [TyFun] argument and return types are recursively checked for
    compatibility while the process and effect lists are unioned.
    Raises [Type_error] if the types are incompatible. *)
let rec type_compat t1 t2 =
  match t1, t2 with
  | TyBase (b1, p1), TyBase (b2, p2) ->
    if b1 <> b2 then
      type_error "Type mismatch: %s vs %s" (string_of_ty t1) (string_of_ty t2);
    if p1 <> p2 then
      type_error "Process mismatch in base type: %s vs %s" (string_of_ty t1) (string_of_ty t2);
    TyBase (b1, p1)
  | TyFun (args1, ret1, procs1, effs1), TyFun (args2, ret2, procs2, effs2) ->
    if List.length args1 <> List.length args2 then
      type_error "Function arity mismatch: %s vs %s" (string_of_ty t1) (string_of_ty t2);
    let lc_args  = List.map2 type_compat args1 args2 in
    let lc_ret   = type_compat ret1 ret2 in
    let lc_procs = ProcSet.(to_list (union (of_list procs1) (of_list procs2))) in
    let lc_effs  = EffSigSet.(to_list (union (of_list effs1) (of_list effs2))) in
    TyFun (lc_args, lc_ret, lc_procs, lc_effs)
  | _ ->
    type_error "Incompatible types: %s vs %s" (string_of_ty t1) (string_of_ty t2)

(** [is_subtype t1 t2] returns [true] iff [t1] is a subtype of [t2].
    The structural check on argument and return types uses the same compatibility
    rules as [type_compat]; additionally the process and effect lists of [t1]
    must be subsets of those of [t2]. *)
let rec is_subtype t1 t2 =
  match t1, t2 with
  | TyBase (b1, p1), TyBase (b2, p2) ->
    b1 = b2 && p1 = p2
  | TyFun (args1, ret1, procs1, effs1), TyFun (args2, ret2, procs2, effs2) ->
    List.length args1 = List.length args2
    && (try List.iter2 (fun a1 a2 -> ignore (type_compat a1 a2)) args1 args2; true
        with Type_error _ -> false)
    && is_subtype ret1 ret2
    && ProcSet.(subset (of_list procs1) (of_list procs2))
    && EffSigSet.(subset (of_list effs1) (of_list effs2))
  | _ -> false

(** {1 Type checking} *)

(** [typecheck_expr env e] elaborates [e] into a [typed_expr] under [env],
    or raises [Type_error].  The judgement encoded here is:
      [env.procs | env.vars ⊢ e : te_ty | te_effects] *)
let rec typecheck_expr (env : tc_env) (e : expr): typed_expr =
  match e with

  | Int (n, p) ->
    let ty = TyBase (TyInt, p) in
    if not (ProcSet.mem p env.procs) then
      type_error "Process %s not in environment" p;
    { te_desc = TEInt n; te_ty = ty; te_effects = EffSigSet.empty; te_mentioned_procs = ProcSet.singleton p }

  | Bool (b, p) ->
    let ty = TyBase (TyBool, p) in
    if not (ProcSet.mem p env.procs) then
      type_error "Process %s not in environment" p;
    { te_desc = TEBool b; te_ty = ty; te_effects = EffSigSet.empty; te_mentioned_procs = ProcSet.singleton p }

  | Var x ->
    let ty = lookup_var env x in
    { te_desc = TEVar x; te_ty = ty; te_effects = EffSigSet.empty; te_mentioned_procs = mentioned_procs_of_ty ty }

  | Lambda (params, body) ->
    let _env = add_vars env params in
    let _tbody = typecheck_expr env body in
    let _params_mentioned_procs = List.fold_left ProcSet.union ProcSet.empty (List.map (Fun.compose mentioned_procs_of_ty snd) params) in
    { 
      te_desc = TELambda (params, _tbody);
      te_ty = TyFun (
        List.map snd params, 
        _tbody.te_ty, 
        ProcSet.to_list (ProcSet.diff _tbody.te_mentioned_procs _params_mentioned_procs), 
        EffSigSet.to_list _tbody.te_effects
      );
      te_effects = EffSigSet.empty; 
      te_mentioned_procs = ProcSet.union _tbody.te_mentioned_procs _params_mentioned_procs
    }

  | App (f, args) ->
    let _tf  = typecheck_expr env f   in
    let _targs = List.map (typecheck_expr env) args in
    (match _tf.te_ty with
    | TyFun (param_tys, ret_ty, proc_params, effs) -> 
      if List.length param_tys <> List.length _targs then
        type_error "Expected %d arguments, got %d" (List.length param_tys) (List.length _targs);
      List.iter2 (fun param_ty targ ->
        if not (is_subtype targ.te_ty param_ty) then 
          type_error "Argument type mismatch: expected %s, got %s" (string_of_ty param_ty) (string_of_ty targ.te_ty)
      ) param_tys _targs;
      let args_eff = List.fold_left union_effects EffSigSet.empty (List.map (fun targ -> targ.te_effects) _targs) in
      let args_mentioned_procs = List.fold_left ProcSet.union ProcSet.empty (List.map (fun targ -> targ.te_mentioned_procs) _targs) in
      { 
        te_desc = TEApp (_tf, _targs);
        te_ty = ret_ty;
        te_effects = EffSigSet.union (EffSigSet.of_list effs) args_eff;
        te_mentioned_procs = ProcSet.union (ProcSet.of_list proc_params) args_mentioned_procs
      }
    | _ -> type_error "Expected a function type in application, got %s" (string_of_ty _tf.te_ty))

  | Let (x, e1, e2) ->
    let te1 = typecheck_expr env e1 in
    let env' = add_var env x te1.te_ty in
    let te2 = typecheck_expr env' e2 in
    let effs = union_effects te1.te_effects te2.te_effects in
    { 
      te_desc = TELet (x, te1, te2);
      te_ty = te2.te_ty; 
      te_effects = effs;
      te_mentioned_procs = ProcSet.union te1.te_mentioned_procs te2.te_mentioned_procs
    }

  | If (cond, tb, fb) ->
    let _tcond = typecheck_expr env cond in
    let _ttb   = typecheck_expr env tb   in
    let _tfb   = typecheck_expr env fb   in
    let effs = union_effects (union_effects _tcond.te_effects _ttb.te_effects) _tfb.te_effects in
    if not (match _tcond.te_ty with TyBase (TyBool, p) when ProcSet.mem p env.procs -> true | _ -> false) then
      type_error "Condition of if must be a boolean at a process in scope, got %s" (string_of_ty _tcond.te_ty);
    let branches_type = type_compat _ttb.te_ty _tfb.te_ty in
    { 
      te_desc = TEIf (_tcond, _ttb, _tfb);
      te_ty = branches_type;
      te_effects = effs;
      te_mentioned_procs = ProcSet.union _tcond.te_mentioned_procs (mentioned_procs_of_ty branches_type)
    }

  | Com (p, q, e) ->
    if not (ProcSet.mem p env.procs) then
      type_error "Process %s not in environment" p;
    if not (ProcSet.mem q env.procs) then
      type_error "Process %s not in environment" q;
    let _te = typecheck_expr env e in
    { 
      te_desc = TECom (p, q, _te);
      te_ty = _te.te_ty;
      te_effects = _te.te_effects;
      te_mentioned_procs = ProcSet.union (ProcSet.of_list [p; q]) _te.te_mentioned_procs
    }

  | Select (p, q, l, e) ->
    if not (ProcSet.mem p env.procs) then
      type_error "Process %s not in environment" p;
    if not (ProcSet.mem q env.procs) then
      type_error "Process %s not in environment" q;
    let _te = typecheck_expr env e in
    { 
      te_desc = TESelect (p, q, l, _te);
      te_ty = _te.te_ty;
      te_effects = _te.te_effects;
      te_mentioned_procs = ProcSet.union (ProcSet.of_list [p; q]) _te.te_mentioned_procs
    }

  | Call (f, ps) ->
    (*TODO: look up f in effdefs or global defs, instantiate process params *)
    ignore (f, ps, lookup_effdef);
    failwith "TODO: Call"

  | Try { handle_body; handlers; return } ->
    (*TODO: check handle_body, collect its effects, ensure each effect has a
       matching handler, check return branch, combine residual effects *)
    let _tbody    = typecheck_expr env handle_body in
    let _thandlers = List.map (typecheck_hdl env) handlers in
    let _treturn  = typecheck_expr env return in
    failwith "TODO: Try"

  | Perform (eff, arg) ->
    (*TODO: look up eff in effdefs, check arg against input type,
       result type is the output type of the effect; effect is added *)
    let (eff_name, _eff_procs) = eff in
    let (_proc_params, _ty_in, _ty_out) = lookup_effdef env eff_name in
    let _targ = typecheck_expr env arg in
    failwith "TODO: Perform"

(** [typecheck_hdl env hdl] elaborates a single handler clause.
    The judgement is roughly:
      [env.procs | env.vars, params:ty_in, cont:(ty_out→τ) ⊢ hdl_body : τ | effs] *)
and typecheck_hdl (env : tc_env) (hdl : hdl) =
  (*TODO: look up the effect signature for hdl.effect_sig,
     bind hdl.params to its input type,
     bind hdl.cont to the continuation type,
     check hdl.hdl_body in the extended environment *)
  let (eff_name, _eff_procs) = hdl.effect_sig in
  let (_proc_params, _ty_in, _ty_out) = lookup_effdef env eff_name in
  let _tbody = typecheck_expr env hdl.hdl_body in
  failwith "TODO: handler"

(** {1 Top-level declarations} *)

(** [typecheck_toplevel env tl] processes one top-level declaration. *)
let typecheck_toplevel (env : tc_env) (tl : toplevel) =
  match tl with
  | Effect (eff_name, procs, ty_in, ty_out) ->
    let mentioned_procs = ProcSet.union (mentioned_procs_of_ty ty_in) (mentioned_procs_of_ty ty_out) in
    if not (ProcSet.subset mentioned_procs (ProcSet.of_list procs)) then
      type_error "Effect definition %s mentions processes not in its parameter list: %s" eff_name (String.concat ", " (ProcSet.to_list (ProcSet.diff mentioned_procs (ProcSet.of_list procs))))
  | Def (_, procs, t, body) ->
    (*TODO: check body under (set_procs env procs), infer its type,
       bind def_name in env for use by subsequent definitions *)
    let _env' = set_procs env procs in
    let _tbody = typecheck_expr (set_procs env procs) (alpha_normalize body) in
    if not (is_subtype _tbody.te_ty t) then
      type_error "Type of definition body does not match declared type: expected %s, got %s" (string_of_ty t) (string_of_ty _tbody.te_ty)

(** [typecheck_program decls] type-checks a whole program. *)
let typecheck_program (decls : toplevel list) : unit =
  let topdefs, effdefs = List.partition_map (function
    | Def (name, ps, ty, _) -> Left (name, (ps, ty))
    | Effect (name, ps, ty_in, ty_out) -> Right (name, (ps, ty_in, ty_out)))
    decls in
  let empty_env = { procs = ProcSet.empty; vars = []; topdefs; effdefs } in
  List.iter (typecheck_toplevel empty_env) decls

open Ast
open Typed_ast
open Varset
open Common

(** {1 Errors} *)

exception Type_error of string

let type_error fmt = Printf.ksprintf (fun s -> raise (Type_error s)) fmt

(** {1 Typing environment} *)

(** The full context for a typing judgement:
      [procs | vars; effdefs ⊢ e : ty | effects]  *)
type tc_env = {
  procs   : ProcSet.t;
  (** Processes in scope. *)
  vars    : (name * ty) list;
  (** Term-variable environment, most-recent binding first. *)
  topdefs : (name * (process list * ty * EffSigSet.t)) list;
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

let lookup_topdef env def_name =
  match List.assoc_opt def_name env.topdefs with
  | Some def -> def
  | None     -> type_error "Unknown top-level definition: %s" def_name

let add_var  env x ty       = { env with vars = (x, ty) :: env.vars }
let add_vars env bindings   = { env with vars = bindings @ env.vars }
let set_procs env ps        = { env with procs = ProcSet.of_list ps }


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
  | TyFun (arg1, procs1, effs1, ret1), TyFun (arg2, procs2, effs2, ret2) ->
    let lc_arg  = type_compat arg1 arg2 in
    let lc_ret   = type_compat ret1 ret2 in
    let lc_procs = ProcSet.(to_list (union (of_list procs1) (of_list procs2))) in
    let lc_effs  = EffSigSet.(to_list (union (of_list effs1) (of_list effs2))) in
    TyFun (lc_arg, lc_procs, lc_effs, lc_ret)
  | TyTuple tys1, TyTuple tys2 ->
    if List.length tys1 <> List.length tys2 then
      type_error "Tuple length mismatch: %s vs %s" (string_of_ty t1) (string_of_ty t2);
    let lc_tys = List.map2 type_compat tys1 tys2 in
    TyTuple lc_tys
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
  | TyFun (arg1, _, effs1, ret1), TyFun (arg2, _, effs2, ret2) ->
    is_subtype arg2 arg1
    && is_subtype ret1 ret2
    && ProcSet.(subset (mentioned_procs_of_ty t1) (mentioned_procs_of_ty t2))
    && EffSigSet.(subset (of_list effs1) (of_list effs2))
  | TyTuple tys1, TyTuple tys2 ->
    List.length tys1 = List.length tys2
    && List.for_all2 is_subtype tys1 tys2
  | _ -> false

let is_subeffect e1 e2 = EffSigSet.subset e1 e2

(** {1 Type checking} *)

(** [typecheck_expr env e] elaborates [e] into a [typed_expr] under [env],
    or raises [Type_error].  The judgement encoded here is:
      [env.procs | env.vars ⊢ e : te_ty | te_effects] *)
let rec typecheck_expr (env : tc_env) (e : expr): typed_expr =
  match e with

  | Unit p ->
    let ty = TyBase (TyUnit, p) in
    if not (ProcSet.mem p env.procs) then
      type_error "Process %s not in environment" p;
    { te_desc = TEUnit; te_ty = ty; te_effects = EffSigSet.empty; te_mentioned_procs = ProcSet.singleton p }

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

  | String (s, p) ->
    let ty = TyBase (TyString, p) in
    if not (ProcSet.mem p env.procs) then
      type_error "Process %s not in environment" p;
    { te_desc = TEString s; te_ty = ty; te_effects = EffSigSet.empty; te_mentioned_procs = ProcSet.singleton p }

  | Tuple es ->
    let tes = List.map (typecheck_expr env) es in
    let tys = List.map (fun te -> te.te_ty) tes in
    let effs = List.fold_left EffSigSet.union EffSigSet.empty (List.map (fun te -> te.te_effects) tes) in
    let mentioned_procs = List.fold_left ProcSet.union ProcSet.empty (List.map (fun te -> te.te_mentioned_procs) tes) in
    { te_desc = TETuple tes; te_ty = TyTuple tys; te_effects = effs; te_mentioned_procs = mentioned_procs }

  | Var x ->
    let ty = lookup_var env x in
    if not (ProcSet.subset (mentioned_procs_of_ty ty) env.procs) then
      type_error "Variable %s has type %s mentioning processes not in scope: %s" x (string_of_ty ty) (String.concat ", " (ProcSet.elements (ProcSet.diff (mentioned_procs_of_ty ty) env.procs)));
    { te_desc = TEVar x; te_ty = ty; te_effects = EffSigSet.empty; te_mentioned_procs = mentioned_procs_of_ty ty }

  | Lambda (param, ty, body) ->
    let _env = add_var env param ty in
    let _tbody = typecheck_expr _env body in
    let _param_ty_mentioned_procs = mentioned_procs_of_ty ty in
    let _return_ty_mentioned_procs = mentioned_procs_of_ty _tbody.te_ty in
    let _effs_mentioned_procs = EffSigSet.fold (fun (_, ps) acc ->
         ProcSet.union acc (ProcSet.of_list ps))
        _tbody.te_effects ProcSet.empty in
    { 
      te_desc = TELambda (param, ty, _tbody);
      te_ty = TyFun (
        ty,
        ProcSet.to_list (ProcSet.diff (ProcSet.diff (ProcSet.diff _tbody.te_mentioned_procs _return_ty_mentioned_procs) _param_ty_mentioned_procs) _effs_mentioned_procs), 
        EffSigSet.to_list _tbody.te_effects,
        _tbody.te_ty
      );
      te_effects = EffSigSet.empty; 
      te_mentioned_procs = ProcSet.union _tbody.te_mentioned_procs _param_ty_mentioned_procs
    }

  | App (f, arg) ->
    let _tf  = typecheck_expr env f   in
    let _targ = typecheck_expr env arg in
    (match _tf.te_ty with
    | TyFun (param_ty, _, effs, ret_ty) -> 
      if not (is_subtype _targ.te_ty param_ty) then 
        type_error "Argument type mismatch: \n\texpected:\t%s\n\tgot:\t\t%s" (string_of_ty param_ty) (string_of_ty _targ.te_ty);
      { 
        te_desc = TEApp (_tf, _targ);
        te_ty = ret_ty;
        te_effects = EffSigSet.union (EffSigSet.of_list effs) _targ.te_effects;
        te_mentioned_procs = ProcSet.union _tf.te_mentioned_procs _targ.te_mentioned_procs
      }
    | _ -> type_error "Expected a function type in application, got %s" (string_of_ty _tf.te_ty))

  | Let (x, e1, e2) ->
    let te1 = typecheck_expr env e1 in
    let env' = add_var env x te1.te_ty in
    let te2 = typecheck_expr env' e2 in
    let effs = EffSigSet.union te1.te_effects te2.te_effects in
    { 
      te_desc = TELet (x, te1, te2);
      te_ty = te2.te_ty; 
      te_effects = effs;
      te_mentioned_procs = ProcSet.union te1.te_mentioned_procs te2.te_mentioned_procs
    }

  | LetTuple (xs, e1, e2) ->
    let te1 = typecheck_expr env e1 in
    (match te1.te_ty with
    | TyTuple tys ->
      if List.length xs <> List.length tys then
        type_error "Expected %d variables in let-tuple, got %d" (List.length tys) (List.length xs);
      if List.length xs <> List.length (List.sort_uniq compare xs) then
        type_error "Duplicate variables in let-tuple: %s" (String.concat ", " xs);
      let env' = add_vars env (List.combine xs tys) in
      let te2 = typecheck_expr env' e2 in
      let effs = EffSigSet.union te1.te_effects te2.te_effects in
      { 
        te_desc = TELetTuple (xs, te1, te2);
        te_ty = te2.te_ty; 
        te_effects = effs;
        te_mentioned_procs = ProcSet.union te1.te_mentioned_procs te2.te_mentioned_procs
      }
    | _ -> type_error "Expected a tuple type in let-tuple, got %s" (string_of_ty te1.te_ty))

  | If (cond, tb, fb) ->
    let _tcond = typecheck_expr env cond in
    let _ttb   = typecheck_expr env tb   in
    let _tfb   = typecheck_expr env fb   in
    let effs = EffSigSet.union (EffSigSet.union _tcond.te_effects _ttb.te_effects) _tfb.te_effects in
    if not (match _tcond.te_ty with TyBase (TyBool, p) when ProcSet.mem p env.procs -> true | _ -> false) then
      type_error "Condition of if must be a boolean at a process in scope, got %s" (string_of_ty _tcond.te_ty);
    let branches_type = type_compat _ttb.te_ty _tfb.te_ty in
    { 
      te_desc = TEIf (_tcond, _ttb, _tfb);
      te_ty = branches_type;
      te_effects = effs;
      te_mentioned_procs = ProcSet.union _tcond.te_mentioned_procs (ProcSet.union _ttb.te_mentioned_procs _tfb.te_mentioned_procs)
    }

  | Local (mod_name, p, f, ty, args) ->
    if not (ProcSet.mem p env.procs) then
      type_error "Process %s not in environment" p;
    if not (match ty with TyBase (_, q) when p = q -> true | _ -> false) then
      type_error "Local function must have a base type at process %s, got %s" p (string_of_ty ty);
    let arg_tys = List.map (typecheck_expr env) args in
    List.iteri (fun i arg_ty ->
      if not (match arg_ty.te_ty with TyBase (_, q) when p = q -> true | _ -> false) then
        type_error "Argument %d of local function must have a base type at process %s, got %s" (i + 1) p (string_of_ty arg_ty.te_ty)
    ) arg_tys;
    let effs = List.fold_left EffSigSet.union EffSigSet.empty (List.map (fun te -> te.te_effects) arg_tys) in
    { 
      te_desc = TELocal (mod_name, p, f, ty, arg_tys);
      te_ty = ty;
      te_effects = effs;
      te_mentioned_procs = ProcSet.union (ProcSet.singleton p) (List.fold_left ProcSet.union ProcSet.empty (List.map (fun te -> te.te_mentioned_procs) arg_tys))
    }

  | Com (p, q, e) ->
    if not (ProcSet.mem p env.procs) then
      type_error "Process %s not in environment" p;
    if not (ProcSet.mem q env.procs) then
      type_error "Process %s not in environment" q;
    let _te = typecheck_expr env e in
    (match _te.te_ty with
    | TyBase (b, r) when r = p ->
    { 
      te_desc = TECom (p, q, _te);
      te_ty = TyBase (b, q);
      te_effects = _te.te_effects;
      te_mentioned_procs = ProcSet.union (ProcSet.of_list [p; q]) _te.te_mentioned_procs
    }
    | _ -> type_error "Type of communication body must be a base type at sender, got %s" (string_of_ty _te.te_ty))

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
    let (procs, ty, effs) = lookup_topdef env f in
    if List.length procs <> List.length ps then
      type_error "Expected %d process arguments, got %d" (List.length procs) (List.length ps);
    if not (is_processes_unique ps) then
      type_error "Duplicate processes in call to %s: %s" f (String.concat ", " ps);
    {
      te_desc = TECall (f, ps);
      te_ty = substitute_process_in_ty (List.combine procs ps) ty;
      te_effects = effs;
      te_mentioned_procs = ProcSet.of_list ps
    }

  | Try { procs; handle_body; handlers; return=(x, body) } ->
    let _tbody    = typecheck_expr (set_procs env procs) handle_body in
    let _treturn  = typecheck_expr (add_var env x _tbody.te_ty) body in
    let _body_unhandled_effects = EffSigSet.diff _tbody.te_effects (EffSigSet.of_list (List.map (fun h -> h.effect_sig) handlers)) in
    
    let _thandlers = List.map (typecheck_hdl env procs (ProcSet.of_list procs) _body_unhandled_effects _treturn.te_ty) handlers in
    let _ty = List.fold_left (fun acc h -> 
      type_compat acc h.teh_hdl_body.te_ty)
    _treturn.te_ty _thandlers in

    let _handlers_unhandled_effects = List.fold_left (fun acc h -> EffSigSet.union acc h.teh_hdl_body.te_effects) EffSigSet.empty _thandlers in
    let mentioned_procs = List.fold_left (fun acc h -> ProcSet.union acc h.teh_hdl_body.te_mentioned_procs) _tbody.te_mentioned_procs _thandlers in
    let te_effects = EffSigSet.union _body_unhandled_effects (EffSigSet.union _handlers_unhandled_effects _treturn.te_effects) in

    (* Do another pass to unify the effects and mentioned processes *)
    let _thandlers = List.map (typecheck_hdl env procs mentioned_procs te_effects _treturn.te_ty) handlers in
    let te_ty = List.fold_left (fun acc h -> 
      type_compat acc h.teh_hdl_body.te_ty)
    _treturn.te_ty _thandlers in

    let _handlers_mentioned_procs = List.fold_left (fun acc h -> ProcSet.union acc h.teh_hdl_body.te_mentioned_procs) ProcSet.empty _thandlers in
    {
      te_desc = TETry { te_procs = procs; te_handle_body = _tbody; te_handlers = _thandlers; te_return = (x, _treturn) };
      te_ty;
      te_effects;
      te_mentioned_procs = ProcSet.union (ProcSet.of_list procs) (ProcSet.union _handlers_mentioned_procs _treturn.te_mentioned_procs)
    }

  | BinOp (op, e1, e2) ->
    let te1 = typecheck_expr env e1 in
    let te2 = typecheck_expr env e2 in
    (match te1.te_ty, te2.te_ty with
    | TyBase (TyInt, p1), TyBase (TyInt, p2) when p1 = p2 ->
      { 
        te_desc = TEBinOp (op, te1, te2);
        te_ty   = TyBase (TyInt, p1);
        te_effects = EffSigSet.union te1.te_effects te2.te_effects;
        te_mentioned_procs = ProcSet.union te1.te_mentioned_procs te2.te_mentioned_procs
      }
    | _ ->
      type_error "Arithmetic operands must both be int at the same process, got %s and %s"
        (string_of_ty te1.te_ty) (string_of_ty te2.te_ty))

  | CmpOp (op, e1, e2) ->
    let te1 = typecheck_expr env e1 in
    let te2 = typecheck_expr env e2 in
    (match te1.te_ty, te2.te_ty with
    | TyBase (TyInt, p1), TyBase (TyInt, p2) when p1 = p2 ->
      { 
        te_desc = TECmpOp (op, te1, te2);
        te_ty   = TyBase (TyBool, p1);
        te_effects = EffSigSet.union te1.te_effects te2.te_effects;
        te_mentioned_procs = ProcSet.union te1.te_mentioned_procs te2.te_mentioned_procs
      }
    | _ ->
      type_error "Arithmetic operands must both be int at the same process, got %s and %s"
        (string_of_ty te1.te_ty) (string_of_ty te2.te_ty))

  | BoolOp (op, e1, e2) ->
    let te1 = typecheck_expr env e1 in
    let te2 = typecheck_expr env e2 in
    (match te1.te_ty, te2.te_ty with
    | TyBase (TyBool, p1), TyBase (TyBool, p2) when p1 = p2 ->
      { 
        te_desc = TEBoolOp (op, te1, te2);
        te_ty   = TyBase (TyBool, p1);
        te_effects = EffSigSet.union te1.te_effects te2.te_effects;
        te_mentioned_procs = ProcSet.union te1.te_mentioned_procs te2.te_mentioned_procs
      }
    | _ ->
      type_error "Boolean operands must both be bool at the same process, got %s and %s"
        (string_of_ty te1.te_ty) (string_of_ty te2.te_ty))

  | Not e ->
    let te = typecheck_expr env e in
    (match te.te_ty with
    | TyBase (TyBool, p) ->
      { 
        te_desc = TENot te;
        te_ty   = TyBase (TyBool, p);
        te_effects = te.te_effects;
        te_mentioned_procs = te.te_mentioned_procs
      }
    | _ ->
      type_error "Operand to 'not' must be boolean, got %s" (string_of_ty te.te_ty))

  | Perform (eff, arg) ->
    let (eff_name, eff_procs) = eff in
    let (proc_params, ty_in, ty_out) = lookup_effdef env eff_name in

    if not (is_processes_unique eff_procs) then
      type_error "Duplicate processes in effect operation %s: %s" eff_name (String.concat ", " eff_procs);
    if not (ProcSet.subset (ProcSet.of_list eff_procs) env.procs) then
      type_error "Processes in effect operation %s not in environment: %s" eff_name (String.concat ", " (ProcSet.to_list (ProcSet.diff (ProcSet.of_list eff_procs) env.procs)));

    let _ty_in = substitute_process_in_ty (List.combine proc_params eff_procs) ty_in in
    let _ty_out = substitute_process_in_ty (List.combine proc_params eff_procs) ty_out in

    let _targ = typecheck_expr env arg in
    if not (is_subtype _targ.te_ty _ty_in) then
      type_error "Effect argument type mismatch: \n\texpected:\t%s\n\tgot:\t\t%s" (string_of_ty _ty_in) (string_of_ty _targ.te_ty);
    {
      te_desc = TEPerform (eff, _targ);
      te_ty = _ty_out;
      te_effects = EffSigSet.add eff _targ.te_effects;
      te_mentioned_procs = ProcSet.union (ProcSet.of_list eff_procs) _targ.te_mentioned_procs
    }
    

(** [typecheck_hdl env hdl] elaborates a single handler clause.
    The judgement is roughly:
      [env.procs | env.vars, params:ty_in, cont:(ty_out→τ) ⊢ hdl_body : τ | effs] *)
and typecheck_hdl (env : tc_env) (procs: process list) (mentioned_procs: ProcSet.t) (unhandled_effects : EffSigSet.t) (return_ty : ty) (hdl : hdl): typed_hdl =
  let (eff_name, eff_procs) = hdl.effect_sig in
  if not (is_processes_unique eff_procs) then
    type_error "Duplicate processes in handler for effect %s: %s" eff_name (String.concat ", " eff_procs);
  if not (ProcSet.equal (ProcSet.of_list eff_procs) (ProcSet.of_list procs)) then
    type_error "Processes in handler for effect %s do not match those in try: \n\texpected:\t%s\n\tgot:\t\t%s" eff_name (String.concat ", " procs) (String.concat ", " eff_procs);
  let (proc_params, ty_in, ty_out) = lookup_effdef env eff_name in
  let _ty_in = substitute_process_in_ty (List.combine proc_params eff_procs) ty_in in
  let _ty_out = substitute_process_in_ty (List.combine proc_params eff_procs) ty_out in

  let cont_proxy_procs = ProcSet.diff (ProcSet.diff mentioned_procs (mentioned_procs_of_ty _ty_out)) (mentioned_procs_of_ty return_ty) in
  let _env = add_vars env [
    (hdl.param, _ty_in); 
    (hdl.cont, TyFun (
      _ty_out, ProcSet.to_list cont_proxy_procs, EffSigSet.to_list unhandled_effects, return_ty)) 
  ] in
  let _tbody = typecheck_expr _env hdl.hdl_body in
  {
    teh_multishot = hdl.multishot;
    teh_effect_sig = hdl.effect_sig;
    teh_param = hdl.param;
    teh_cont = hdl.cont;
    teh_hdl_body = _tbody
  }
  

(** {1 Top-level declarations} *)

(** [typecheck_toplevel env tl] processes one top-level declaration. *)
let typecheck_toplevel (env : tc_env) (tl : toplevel) : typed_toplevel =
  match tl with
  | Effect (eff_name, procs, ty_in, ty_out) ->
    if not (is_processes_unique procs) then
      type_error "Effect definition %s has duplicate process parameters" eff_name;
    let mentioned_procs = ProcSet.union (mentioned_procs_of_ty ty_in) (mentioned_procs_of_ty ty_out) in
    if not (ProcSet.subset mentioned_procs (ProcSet.of_list procs)) then
      type_error "Effect definition %s mentions processes not in its parameter list: %s" eff_name (String.concat ", " (ProcSet.to_list (ProcSet.diff mentioned_procs (ProcSet.of_list procs))));
    TEffect (eff_name, procs, ty_in, ty_out)

  | Def (def_name, procs, params, t, effsigs, body) ->
    if not (is_processes_unique procs) then
      type_error "Definition %s has duplicate process parameters: %s" def_name (String.concat ", " procs);
    if not (ProcSet.subset (mentioned_procs_of_ty t) (ProcSet.of_list procs)) then
      type_error "Definition %s has return type mentioning processes not in parameter list: %s" def_name (String.concat ", " (ProcSet.to_list (ProcSet.diff (mentioned_procs_of_ty t) (ProcSet.of_list procs))));

    List.iter (fun (param_name, param_ty) ->
      if not (ProcSet.subset (mentioned_procs_of_ty param_ty) (ProcSet.of_list procs)) then
        type_error "Definition %s has parameter %s with type mentioning processes not in parameter list: %s" def_name param_name (String.concat ", " (ProcSet.to_list (ProcSet.diff (mentioned_procs_of_ty param_ty) (ProcSet.of_list procs))));) params;

    List.iter (fun (eff_name, eff_procs) ->
      if not (ProcSet.subset (ProcSet.of_list eff_procs) (ProcSet.of_list procs)) then
        type_error "Effect signature %s in definition %s mentions processes not in the parameter list: %s" eff_name def_name (String.concat ", " (ProcSet.to_list (ProcSet.diff (ProcSet.of_list eff_procs) (ProcSet.of_list procs))));
      if not (List.mem_assoc eff_name env.effdefs) then
        type_error "Effect signature %s in definition %s not found" eff_name def_name;
      if List.length eff_procs <> List.length ((fun (ps, _, _) -> ps) (lookup_effdef env eff_name)) then
        type_error "Effect signature %s in definition %s has wrong number of process parameters" eff_name def_name;
      if not (is_processes_unique eff_procs) then
        type_error "Effect signature %s in definition %s has duplicate process parameters" eff_name def_name
    ) effsigs;
    
    let _env = add_vars env params in
    let _tbody = typecheck_expr (set_procs _env procs) body in
    let effsig_set = (EffSigSet.of_list effsigs) in
    if not (is_subtype _tbody.te_ty t) then
      type_error "Type of definition body for %s does not match declared type: \n\texpected:\t%s\n\tgot:\t\t%s" def_name (string_of_ty t) (string_of_ty _tbody.te_ty);
    if not (is_subeffect _tbody.te_effects effsig_set) then
      type_error "Effects of definition body for %s are not a subeffect of the declared effects: \n\texpected:\t{ %s }\n\tgot:\t\t{ %s }" 
        def_name 
        (String.concat ", " (List.map string_of_effsig (EffSigSet.to_list effsig_set)))
        (String.concat ", " (List.map string_of_effsig (EffSigSet.to_list _tbody.te_effects)));
    TDef (def_name, procs, params, t, effsig_set, _tbody)

(** [typecheck_program decls] type-checks a whole program. *)
let typecheck_program (decls : toplevel list) : typed_toplevel list =
  let topdefs, effdefs = List.partition_map (function
    | Def (name, ps, params, ty, effsigs, _) ->
      let proxy_procs = ProcSet.(diff 
        (diff
          (diff (ProcSet.of_list ps) (mentioned_procs_of_ty ty)) 
          (List.fold_left (fun acc (_, eff_procs) -> union acc (of_list eff_procs)) empty effsigs))
        (List.fold_left (fun acc (_, param_ty) -> union acc (mentioned_procs_of_ty param_ty)) empty params)) in
        (* Add proxy processes and effect in the innermost TyFun *)
      let (topdef_ty, _, _effsigs) = List.fold_right (fun (_, param_ty) (acc, procs, eff) -> (TyFun (param_ty, procs, eff, acc), [], []))
        params (ty, ProcSet.to_list proxy_procs, effsigs) in
      Left (name, (ps, topdef_ty, EffSigSet.of_list _effsigs))
    | Effect (name, ps, ty_in, ty_out) -> Right (name, (ps, ty_in, ty_out)))
    decls in
  let empty_env = { procs = ProcSet.empty; vars = []; topdefs; effdefs } in
  List.map (typecheck_toplevel empty_env) decls

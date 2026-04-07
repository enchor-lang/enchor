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
open Ast_builder.Default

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
  | TyAt of string         (** value of [basety] at process [P] *)
  (* | TyChoreographic                 * multi-process expression *)
  | TyFun of choreo_ty list * string list * choreo_ty  (** function type *)

let rec type_equals t1 t2 =
  match t1, t2 with
  | TyAt p1, TyAt p2 -> p1 = p2
  (* | TyChoreographic, TyChoreographic -> true *)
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
  (* let base_opt = match ty.ptyp_desc with
    | Ptyp_constr ({ txt = Lident name; _ }, []) -> basety_of_ptyp_constr name
    | _ -> None
  in *)
  match proc_opt with
  | Some p -> TyAt p
  (* | None,   _      -> TyChoreographic
  | Some _, None   -> TyChoreographic  complex type at a process — treat as choreographic *)
  | None -> type_error "Type %s must be annotated with [@at P]" (Format.asprintf "%a" Pprintast.core_type ty)

(** [mentioned_procs_of_ty ty] returns the set of process names structurally
    mentioned by [ty].  [TyChoreographic] contributes nothing — it is the
    "we don't know yet" case; callers that need exact information should use
    [mentioned_procs_of_expr] instead. *)
let rec mentioned_procs_of_ty (ty : choreo_ty) : StringSet.t =
  match ty with
  | TyAt p -> StringSet.singleton p
  (* | TyChoreographic -> StringSet.empty *)
  | TyFun (params, proxy, ret) ->
    List.fold_left (fun acc t -> StringSet.union acc (mentioned_procs_of_ty t))
      (StringSet.union (StringSet.of_list proxy) (mentioned_procs_of_ty ret))
      params

(* ------------------------------------------------------------------ *)
(** {1 Name helpers} *)

(** Runtime channel variable name for process [q]: [proc_q]. *)
let proc_var (q : string) : string = "proc_" ^ q

(** Projected function name: [f_i] where [i] is the 0-based index of [p]
    in the process list.  Matches the existing [src/projection.ml] convention. *)
let projected_name (f : string) (i : int) : string =
  Printf.sprintf "%s_%d" f i

(* ------------------------------------------------------------------ *)
(** {1 Bottom} *)

(** [bottom ~loc] builds the expression [bottom] — the unreachable/elided value
    emitted when a sub-expression does not involve the current participant. *)
let bottom ~loc = evar ~loc "bottom"


(* ------------------------------------------------------------------ *)
(** {1 Typechecker} *)

type tc_res = {
  expr_ty : choreo_ty;
  mentioned_procs: StringSet.t;
  projections: (string * expression) list;  (* process name → projected expression *)
}

(** [typecheck_expr env expr] combines typechecking and endpoint projection.
    It validates [expr] under [env] and returns [tc_res] describing:
    - the choreographic type of [expr]
    - the set of processes mentioned in [expr]
    - the projected expressions for each process in [env.procs], if [expr] is a choreographic function

    Raises {!Type_error} on any violation. *)
let rec typecheck_expr ~loc (env : tc_env) (expr : expression) : tc_res =

  (* Local expression [%at P body] *)
  match deconstruct_at_ext expr with
  | Some (proc, base_expr) ->
    if not (List.mem proc env.procs) then
      type_error "Process %s is not in scope" proc;
      {
        expr_ty = TyAt proc;
        mentioned_procs = StringSet.singleton proc;
        projections = List.map (fun p -> if p = proc then (p, base_expr) else (p, bottom ~loc)) env.procs
      }
  | None ->

  (* Communication *)
  match deconstruct_com expr with
  | Some (p, q, body) ->
    if not (List.mem p env.procs) then type_error "com: process %s not in scope" p;
    if not (List.mem q env.procs) then type_error "com: process %s not in scope" q;
    let { expr_ty = body_ty; mentioned_procs; projections = body_projections } = typecheck_expr ~loc env body in
    let expr_ty = (match body_ty with
     | TyAt r when r = p -> TyAt q
     | _ -> type_error "com (%s, %s): body must be a value at %s, got unexpected type" p q p)
    in

    let projections = List.map (fun (proc, body_proj) ->
      let proj_expr = if proc = p then
        (* send proc_Q body; bottom *)
        esequence ~loc
          [eapply ~loc (evar ~loc "send") [evar ~loc (proc_var q); body_proj]
          ; bottom ~loc]
      else if proc = q then
        (* recv proc_P *)
        eapply ~loc (evar ~loc "recv") [evar ~loc (proc_var p)]
      else
        bottom ~loc
      in (proc, proj_expr)
    ) body_projections in
    {
      expr_ty;
      mentioned_procs = StringSet.add q mentioned_procs;
      projections
    }

  | None ->

  match expr.pexp_desc with
  | Pexp_constant _ -> type_error "Constant expression must be annotated with [@at P]"
  | Pexp_construct _ -> type_error "Constructors (e.g. (), bool) must be annotated with [@at P]"

  (* Variable *)
  | Pexp_ident { txt = Lident x; _ } ->
    let expr_ty = lookup_var env x in
    let projections = List.map (fun proc ->
      (* Project the variable access for each process.  If the variable is not
         mentioned at that process, project to [bottom]. *)
      let proj_expr = if StringSet.mem proc (mentioned_procs_of_ty expr_ty) then
        evar ~loc x
      else
        bottom ~loc
      in (proc, proj_expr)
    ) env.procs in
    {
      expr_ty;
      mentioned_procs = mentioned_procs_of_ty expr_ty;
      projections
    }
  
  (* Lambda Expression *)
  | Pexp_function (params, _constraint, Pfunction_body body) ->
    (* bind annotated params into the env, then check the body *)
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

    let { expr_ty = body_ty; mentioned_procs = body_mentioned; projections = body_projections } = typecheck_expr ~loc env' body in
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
    
    let ret_mentioned   = mentioned_procs_of_ty body_ty in
    let param_mentioned =
      List.fold_left (fun acc t -> StringSet.union acc (mentioned_procs_of_ty t))
        StringSet.empty param_tys in
    let proxy_procs =
      StringSet.diff (StringSet.diff body_mentioned ret_mentioned) param_mentioned
      |> StringSet.elements in
    let expr_ty = TyFun (param_tys, proxy_procs, body_ty) in

    let mentioned_procs = StringSet.union body_mentioned param_mentioned in

    let projections = List.map (fun proc ->
      (* Project the function body for each process.  If the process is not
         mentioned in the body, project to [bottom]. *)
      let proj_expr = if StringSet.mem proc mentioned_procs then
        let body_projection = body_projections |> List.assoc_opt proc |> Option.value ~default:(bottom ~loc) in
        let param_projections = List.map2 (fun param _ ->
          let param_proj = (match param.pparam_desc with
              | Pparam_val (Nolabel, None, { ppat_desc = Ppat_constraint
                    ({ ppat_desc = Ppat_var { txt = x; _ }; _ }, _); _ }) -> x
              | Pparam_val (Nolabel, None, { ppat_desc = Ppat_var { txt = x; _ }; _ }) -> x
              | _ -> type_error "Unsupported parameter pattern in function definition\nTODO: support more complex patterns")
          in
          pparam_val ~loc Nolabel None (ppat_var ~loc { txt = param_proj; loc } )
        ) params param_tys in

        (* fun param1 param2 ... -> body_projection *)
        pexp_function ~loc param_projections None (Pfunction_body body_projection)
        (* bottom ~loc *)
      else
        bottom ~loc
      in (proc, proj_expr)
    ) env.procs in
    {
      expr_ty;
      mentioned_procs;
      projections
    }

    (* Selection *)
  | Pexp_sequence (sel, rest) when Option.is_some (deconstruct_select sel) ->
    let (p, q, lbl) = Option.get (deconstruct_select sel) in
    if not (List.mem p env.procs) then type_error "select: process %s not in scope" p;
    if not (List.mem q env.procs) then type_error "select: process %s not in scope" q;
    let { expr_ty = rest_ty; mentioned_procs; projections = rest_projections } = typecheck_expr ~loc env rest in
    let projections = List.map (fun (proc, rest_proj) ->
      let proj_expr = if proc = p then
        (* select proc_Q lbl; rest_proj *)
        esequence ~loc
          [eapply ~loc (evar ~loc "select") [evar ~loc (proc_var q); estring ~loc lbl]
          ; rest_proj]
      else if proc = q then
        (* branch proc_P { lbl -> rest_proj; _ -> failwith } *)
        pexp_match ~loc
          (eapply ~loc (evar ~loc "branch") [evar ~loc (proc_var p)])
          [ case ~lhs:(ppat_constant ~loc (Pconst_string (lbl, loc, None)))
                 ~guard:None
                 ~rhs:rest_proj
          ; case ~lhs:(ppat_any ~loc) ~guard:None
                 ~rhs:(eapply ~loc (evar ~loc "failwith")
                         [estring ~loc ("Unexpected label in branch from " ^ p)]) ]
      else
        rest_proj
      in (proc, proj_expr)
    ) rest_projections in
    {
      expr_ty = rest_ty;
      mentioned_procs = StringSet.(add p (add q mentioned_procs));
      projections
    }


  (* Function Application *)
  | Pexp_apply (f, args) ->
    let { expr_ty = f_ty; mentioned_procs = f_mentioned_procs; projections = f_projections } = typecheck_expr ~loc env f in
    let args_tc_res = List.map (fun (_, arg) -> typecheck_expr ~loc env arg) args in
    (match f_ty with
     | TyFun (param_tys, _, ret_ty) ->
      (* TODO: Currying *)
        if List.length param_tys <> List.length args_tc_res then
          type_error "Function application: expected %d arguments but got %d" (List.length param_tys) (List.length args_tc_res);
        List.iter2 (fun param_ty arg_res ->
          if not (type_equals param_ty arg_res.expr_ty) then
            type_error "Function application: argument type mismatch")
          param_tys args_tc_res;

        Printf.eprintf "Function application: f_mentioned_procs = %s, # of parameteres: %d\n" (String.concat ", " (StringSet.elements f_mentioned_procs)) (List.length param_tys);
        Printf.eprintf "length of args_tc_res: %d\n" (List.length args_tc_res);

        let args_mentioned_procs, args_projections = List.fold_left (fun (acc_mentioned, acc_projs) arg_res ->
          let mentioned = StringSet.union acc_mentioned arg_res.mentioned_procs in
          let projs = List.map (fun proc ->
            let arg_projs = acc_projs |> List.assoc_opt proc |> Option.value ~default:[] in
            let arg_proj = arg_res.projections |> List.assoc_opt proc |> Option.value ~default:(bottom ~loc) in
            (proc, arg_proj::arg_projs))
          env.procs in
          (mentioned, projs)
        ) (StringSet.empty, []) args_tc_res in

        Printf.eprintf "length of args_projections: %d\n" (List.length args_projections);
        
        let projections = List.map (fun proc ->
          let proj_expr = if StringSet.(mem proc (union f_mentioned_procs args_mentioned_procs)) then
            let arg_projs = args_projections |> List.assoc_opt proc |> Option.value ~default:[] in
            let f_proj = f_projections |> List.assoc_opt proc |> Option.value ~default:(bottom ~loc) in
            eapply ~loc f_proj (arg_projs |> List.rev)  (* reverse because we built them in reverse order *)
          else
            bottom ~loc
          in (proc, proj_expr)
        ) env.procs in

        {
          expr_ty = ret_ty;
          mentioned_procs = StringSet.union f_mentioned_procs args_mentioned_procs;
          projections;
        }
     | _ -> type_error "Attempting to apply a non-function value")

  | Pexp_function (_, _, Pfunction_cases _) ->
    (* function ... | pat -> ... not used in choreff *)
    type_error "Pattern matching functions are not supported in choreff\nTODO: support pattern matching functions"

  (* Let Expression *)
  | Pexp_let (Nonrecursive, bindings, body) ->
    (* Build up environment and bindings *)
    let (env', mentioned_procs, binding_projections) = List.fold_left (fun (env, mentioned_procs, projections) vb ->
      let { expr_ty = rhs_ty; mentioned_procs = vb_mentioned_procs; projections = binding_projections } = typecheck_expr ~loc env vb.pvb_expr in
      match vb.pvb_pat.ppat_desc with
      | Ppat_var { txt = x; _ } -> 
        (add_var env x rhs_ty, 
        StringSet.union mentioned_procs vb_mentioned_procs, 
        let _ = Printf.eprintf "Binding variable %s, mentioned_procs: %s\n" x (String.concat ", " (StringSet.elements vb_mentioned_procs)) in
        List.map (fun (proc, proj_list) ->
          if StringSet.mem proc vb_mentioned_procs then
            let proj_expr = binding_projections |> List.assoc_opt proc |> Option.value ~default:(bottom ~loc) in
            let binding = {
              pvb_pat = vb.pvb_pat;
              pvb_expr = proj_expr;
              pvb_attributes = vb.pvb_attributes;
              pvb_constraint = vb.pvb_constraint;
              pvb_loc = loc;
            } in
            (proc, binding::proj_list)
          else
            (proc, proj_list)
        ) projections)
      | _ -> type_error "Only simple variable patterns are supported in let-bindings\nTODO: support more complex patterns"
    ) (env, StringSet.empty, List.map (fun proc -> (proc, [])) env.procs) bindings in
    let { expr_ty; mentioned_procs = body_mentioned_procs; projections = body_projections } = typecheck_expr ~loc env' body in

    let projections = List.map (fun proc ->
      let bindings = binding_projections |> List.assoc_opt proc |> Option.value ~default:[] in
      let body_proj = if StringSet.mem proc body_mentioned_procs then
        body_projections |> List.assoc_opt proc |> Option.value ~default:(bottom ~loc)
      else
        bottom ~loc
      in
      if List.is_empty bindings then
        (proc, body_proj)
      else
        (proc, pexp_let ~loc Nonrecursive bindings body_proj)
    ) env.procs in
    {
      expr_ty;
      mentioned_procs = StringSet.union mentioned_procs body_mentioned_procs;
      projections;
    }
  
  | Pexp_let (Recursive, _bindings, _body) ->
    type_error "Recursive let-bindings are not supported in choreff\nTODO: support recursive functions"

  | Pexp_ifthenelse (cond, tb, fb_opt) ->
    let { expr_ty = cond_ty; mentioned_procs = cond_mentioned_procs; projections = cond_projections } = typecheck_expr ~loc env cond in
    (match cond_ty with
     | TyAt p -> 
      let { expr_ty = tb_ty; mentioned_procs = tb_mentioned_procs ; projections = tb_projections } = typecheck_expr ~loc env tb in
      let { expr_ty = fb_ty; mentioned_procs = fb_mentioned_procs ; projections = fb_projections } = (match fb_opt with
      | Some fb -> typecheck_expr ~loc env fb
      | None -> { 
        expr_ty = TyAt p; 
        mentioned_procs = StringSet.singleton p; 
        projections = List.map (fun proc -> (proc, if proc = p then eunit ~loc else bottom ~loc)) env.procs
      }) in
      (* Unify types instead of equality? *)
      type_equals tb_ty fb_ty |> (function
      | true -> {
        expr_ty = tb_ty;  (* if-then-else has the type of the branches *)
        mentioned_procs = StringSet.union cond_mentioned_procs (StringSet.union tb_mentioned_procs fb_mentioned_procs);
        projections = List.map (fun proc ->
          let tb_projection = (tb_projections |> List.assoc_opt proc |> Option.value ~default:(bottom ~loc)) in
          let fb_projection = (fb_projections |> List.assoc_opt proc |> Option.value ~default:(bottom ~loc)) in
          let proj_expr = if StringSet.mem proc (mentioned_procs_of_ty cond_ty) then
            (* P in pn(cond) -> translate to if-then-else *)
            pexp_ifthenelse ~loc
              (cond_projections |> List.assoc_opt proc |> Option.value ~default:(bottom ~loc))
              tb_projection (Some fb_projection)
          else if StringSet.mem proc (mentioned_procs_of_ty tb_ty) then
            (* P in pn(tb) but not pn(cond) -> translate to let _ = cond in (merge tb fb) *)
            pexp_let ~loc Nonrecursive
              [ value_binding ~loc
                  ~pat:(ppat_any ~loc)
                  ~expr:(cond_projections |> List.assoc_opt proc |> Option.value ~default:(bottom ~loc))
              ]
              (Choreo_proj.merge ~loc tb_projection fb_projection) 
          else
            (* P not in pn(cond) or pn(tb) -> merge tb fb *)
            (Choreo_proj.merge ~loc tb_projection fb_projection) 
          in (proc, proj_expr)
        ) env.procs
      }
      | false -> type_error "Branches of if-then-else have mismatched types")
      | _ -> type_error "Condition of if-then-else must be a local value at some process")
    

      (* TODO: Sequence *)
  (* | Pexp_sequence (e1, e2) ->
    ignore (typecheck_expr env e1);
    typecheck_expr env e2 *)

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

(* ------------------------------------------------------------------ *)
(** {1 Top-level entry point} *)

(** [typecheck_def def] validates a fully-parsed {!Ast_of_ocaml.choreff_def}.
    Raises {!Type_error} on any choreographic violation. *)
let typecheck_def ~loc (def : choreff_def) =
  let env =
    List.fold_left (fun acc { param_name; param_type; _ } ->
      let ty = choreo_ty_of_core_type param_type in
      add_var acc param_name ty
    ) { empty_env with procs = def.def_procs }
    def.def_params
  in
  let tc_res = typecheck_expr ~loc env def.def_body in

  let bindings = List.mapi (fun i (proc, body) -> 
    let other_procs = List.filteri (fun j _ -> j <> i) def.def_procs in
    let fname = projected_name def.def_name i in

    let proc_params = List.map (fun q ->
      let ty = ptyp_constr ~loc { txt = Lident "process"; loc } [] in
      ppat_constraint ~loc (ppat_var ~loc { txt = proc_var q; loc }) ty
    ) other_procs in

    let val_params = List.map (fun { param_name; param_type; _ } ->
      ppat_constraint ~loc
        (ppat_var ~loc { txt = param_name; loc })
        (Choreo_proj.project_type proc param_type)
    ) def.def_params in

    let all_params = proc_params @ val_params in
    let ret_ty = Choreo_proj.project_type proc def.def_ret_type in

    let body_constrained = pexp_constraint ~loc body ret_ty in

    (* Build the function: fun p1 p2 ... -> body *)
    let fn_expr = List.fold_right
      (fun pat acc -> pexp_fun ~loc Nolabel None pat acc)
      all_params body_constrained
    in

    Printf.eprintf "project_def: projected body for process %s:\n%s\n%!"
      proc (Pprintast.string_of_expression fn_expr);

    value_binding ~loc ~pat:(ppat_var ~loc { txt = fname; loc }) ~expr:fn_expr
  ) tc_res.projections in

  [ pstr_value ~loc Nonrecursive bindings ]

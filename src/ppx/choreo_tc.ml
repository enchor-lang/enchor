(** Typechecker for choreographic expressions, and the driver for the whole
    [[%%choreff ...]] block.

    We work directly on the ppxlib [expression] AST, carrying a small typing
    environment.  {!typecheck_expr} makes one pass over an expression and:

    {ol
      {li validates choreographic constraints (process annotations, [com]/[select] usage)}
      {li computes the set of processes mentioned in the expression}
      {li records, in a location-keyed annotation table, the type information
          that projection will need}
    }

    The result is a {!tc_res} record.  It contains no projected code: endpoint
    projection is a separate second pass over the same AST, implemented in
    {!Choreo_epp} and reading the annotation table this pass filled in.
    {!tc_def} sequences the two for one definition and hands the per-process
    expressions to {!bindings_of_def}, which assembles them into a binding
    group; {!typecheck_module} does that for every item in the block.

    Choreographic types ({!Choreo_types.choreo_ty}):
    {ul
      {li [TyAt P] — a base value owned by process [P]}
      {li [TyFun (param, proxy, effs, ret)] — a one-argument function; proxy
          processes are those mentioned in the body but in neither [param] nor
          [ret], and [effs] is the effect set (empty unless [effects_check])}
      {li [TyTuple tys] and [TyADT (name, proc_args)]}}

    Base-type checking is delegated to the OCaml compiler; we only track
    process ownership. *)

open Ppxlib
open Ast_builder.Default
open Ast_of_ocaml
open Ppx_helpers
open Choreo_types


(** The signature of a top-level choreographic definition, as call sites see it. *)
type topdef_sig = {
  td_procs   : string list;   (** Concrete process parameters. *)
  td_census  : string list;   (** Census parameters (see [census.md]). *)
  td_ty      : choreo_ty;
  (** The full signature: a [TyFun] chain for defs with value parameters, a
      plain type for zero-parameter defs. *)
  td_effects : eff_call list;
  (** Effects raised when the definition is invoked — only meaningful for
      zero-parameter (deferred) defs; defs with value parameters carry their
      effects inside the [TyFun] chain. *)
}

type tc_env = {
  procs : string list;
  (** Concrete choreographic participants in scope. *)
  census_vars : string list;
  (** Census parameters in scope.  Disjoint from [procs]; together with it, and
      in that order, they fix the projection indices of the definition. *)
  vars : (string * choreo_ty) list;
  (** Variable → type, most-recent binding first. *)
  topdefs : (string * topdef_sig) list;
  (** Top-level choreographic definitions visible from this scope. *)
  effectdefs : (string * effect_sig) list;
  (** Top-level effect definitions visible from this scope. *)
  adtdefs : adt_def list;
  (** Top-level choreographic ADT definitions visible from this scope. *)
  effects_check : bool;
  (** When [true] (enabled by [[@effects_check]] on the [[%%choreff]] block),
      functions without [[@effects ...]] are treated as effect-free and
      [raised_effects] is validated against the declaration at each [tc_def].
      When [false], all effect annotations and [raised_effects] are ignored. *)
  flexible_subtyping : bool;
  (** When [true] (enabled by [[@@@flexible_subtyping]] or the ppx flag
      [-flexible-subtyping]), a supertype of an arrow may mention more
      processes than the arrow itself.  When [false] (the default), subtyping
      is the paper's: both sides mention the same processes.  See
      {!Choreo_types.is_subtype}. *)
  annots : tc_annots;
  (** Annotation table written by the TC pass and consumed by the EPP pass. *)
  errors : (Location.t * string) list ref;
  (** Accumulated type errors found during this definition's TC pass.
      Shared (by [ref]) across all environments derived via [add_var] etc.,
      so the list is the same object throughout an entire [tc_def] run. *)
}

(** A function rather than a value so that every definition gets its own
    [errors] accumulator: a shared ref would leak one definition's errors into
    every definition typechecked after it. *)
let empty_env () = { procs = []; census_vars = []; vars = []; topdefs = []; effectdefs = []; adtdefs = []; effects_check = false; flexible_subtyping = false; annots = Hashtbl.create 0; errors = ref [] }

(** All participants in scope, in projection-index order: the concrete
    processes first, then the censuses. *)
let participants env = env.procs @ env.census_vars

let is_census env p = List.mem p env.census_vars
let in_scope env p = List.mem p env.procs || is_census env p

(** [resolve env slots] classifies a use site's process-argument slots against
    the census variables in scope. *)
let resolve env slots = resolve_proc_slots ~census_vars:env.census_vars slots

(** [check_proc_args env pa] validates a use site's arguments: every concrete
    argument (including every member of a literal set) must be a process in
    scope, and every census variable must be a census parameter in scope.
    Returns [Some msg] on failure. *)
let check_proc_args (env : tc_env) (pa : proc_args) : string option =
  let concrete =
    pa.pa_procs @ List.concat_map (function CSet ps -> ps | CVar _ -> []) pa.pa_census in
  let bad_procs = List.filter (fun p -> not (List.mem p env.procs)) concrete in
  let bad_census =
    List.filter_map (function CVar x when not (is_census env x) -> Some x | _ -> None)
      pa.pa_census in
  if bad_procs <> [] then
    Some (Printf.sprintf "process(es) not in scope: %s" (String.concat ", " bad_procs))
  else if bad_census <> [] then
    Some (Printf.sprintf "census variable(s) not in scope: %s" (String.concat ", " bad_census))
  else
    let names = proc_args_names pa in
    if List.length (List.sort_uniq String.compare names) <> List.length names then
      Some (Printf.sprintf
        "overlapping process and census arguments in (%s)\n\
         Hint: a process may take part at only one position" (string_of_proc_args pa))
    else None

(** [string_of_formals procs census] renders a declaration's parameter list,
    for "expected … but got …" messages. *)
let string_of_formals (procs : string list) (census : string list) : string =
  string_of_proc_args { pa_procs = procs; pa_census = List.map (fun x -> CVar x) census }

(** [arity_matches pa procs census] is [true] when [pa] supplies exactly as many
    concrete and census arguments as the declaration has parameters. *)
let arity_matches (pa : proc_args) (procs : string list) (census : string list) : bool =
  List.length pa.pa_procs = List.length procs
  && List.length pa.pa_census = List.length census

let add_var env x ty = { env with vars = (x, ty) :: env.vars }

let rec add_vars_from_pattern env pat ty = 
  match pat.ppat_desc, ty with
  | Ppat_any, _ | Ppat_constant _, _ -> env
  | Ppat_construct ({ txt = Lident "()"; _ }, None), _ -> env
  | Ppat_var { txt = x; _ }, _ -> add_var env x ty
  | Ppat_tuple pats, TyTuple tys when List.length pats = List.length tys ->
    List.fold_left2 add_vars_from_pattern env pats tys
  | Ppat_construct ({ txt = Lident ctor_name; _ }, args), TyADT (adt_name, proc_args) ->
    let adt_def = List.find_opt (fun ad -> ad.adt_name = adt_name) env.adtdefs in
    begin match adt_def with
    | None -> type_error "Choreff: Unknown ADT: %s" adt_name
    | Some { adt_ctors; adt_proc_params; _ } ->
      let subst = subst_of_procs (List.combine adt_proc_params proc_args) in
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

(** Result of the typecheck pass. Projections are built separately by the EPP pass. *)
type tc_res = {
  expr_ty         : choreo_ty;
  (** Choreographic type of the expression. *)
  mentioned_procs : StringSet.t;
  (** All processes structurally mentioned in the expression. *)
  raised_effects  : eff_call list;
  (** Effects raised by evaluating this expression (only meaningful when
      [env.effects_check = true]). *)
}

(* ================================================================== *)
(** {1 Utilities} *)
(* ================================================================== *)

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
  Hashtbl.replace env.annots loc (TCError msg);
  env.errors := (loc, msg) :: !(env.errors);
  { expr_ty = TyAt "_error"; mentioned_procs = StringSet.of_list (participants env); raised_effects = [] }

(** Subtyping and least upper bound under the block's settings. *)
let subtype (env : tc_env) t1 t2 =
  is_subtype ~effects_check:env.effects_check ~flexible:env.flexible_subtyping t1 t2

let lub (env : tc_env) t1 t2 =
  least_common_supertype ~effects_check:env.effects_check ~flexible:env.flexible_subtyping t1 t2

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

(** Handle [[%at P body]]: a value localised to process [P].

    [body] is plain OCaml and may call any choreographic function in scope
    whose type involves only [P] (a lambda bound by an enclosing [let], say).
    Those calls are invisible to the ppx, so the effects such a function may
    raise ({!Choreo_types.latent_effects}) are counted as raised here. *)
let tc_at_ext ~loc (env : tc_env) (proc : string) (base_expr : expression) : tc_res =
  match check_local_expr_free_vars env proc base_expr with
  | Some msg -> make_error_res ~loc env msg
  | None ->
    let raised_effects =
      if not env.effects_check then []
      else
        free_idents_in_expr base_expr
        |> StringSet.elements
        |> List.concat_map (fun x ->
             match List.assoc_opt x env.vars with
             | Some ty -> latent_effects ty
             | None -> [])
        |> List.sort_uniq compare_eff_call
    in
    { expr_ty = TyAt proc; mentioned_procs = StringSet.singleton proc; raised_effects }

(** Handle [com (P, Q)]: communication from [P] to [Q]. *)
let tc_com ~loc:_ (_env : tc_env) p q : tc_res =
  { expr_ty = TyFun (TyAt p, [], [], TyAt q);
    mentioned_procs = StringSet.of_list [p; q];
    raised_effects = [] }

(** Handle [select (P, Q) "lbl"; rest]: label selection followed by continuation.

    [recipients] is the recipient's name set: a singleton for a concrete
    process, the members of a literal census set, or the census variable's own
    name when the recipient is a census parameter. *)
let tc_select ~loc:_ (_env : tc_env) p (recipients : string list) _lbl (rest_res : tc_res) : tc_res =
  { expr_ty = rest_res.expr_ty;
    mentioned_procs =
      StringSet.add p (StringSet.union (StringSet.of_list recipients) rest_res.mentioned_procs);
    raised_effects = rest_res.raised_effects }

(** Handle a variable reference [x].  Writes a [VarProcs] annotation so EPP
    knows which processes own the variable without re-consulting the type env. *)
let tc_var ~loc (env : tc_env) (x : string) : tc_res =
  match List.assoc_opt x env.vars with
  | None -> make_error_res ~loc env (Printf.sprintf "Unbound variable: %s" x)
  | Some expr_ty ->
    let mentioned_procs = mentioned_procs_of_ty expr_ty in
    Hashtbl.replace env.annots loc (VarProcs mentioned_procs);
    { expr_ty; mentioned_procs; raised_effects = [] }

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
let rec tc_lambda ~loc (env : tc_env) (params : function_param list) (param_tys : choreo_ty list)
    (param_core_tys : core_type list) (body_res : tc_res) : tc_res =
  let param_ty = List.hd (List.rev param_tys) in
  let ret_mentioned   = mentioned_procs_of_ty body_res.expr_ty in
  let param_mentioned = mentioned_procs_of_ty param_ty in
  let proxy_procs = StringSet.(diff (diff body_res.mentioned_procs ret_mentioned) param_mentioned |> elements) in
  let eff_set = if env.effects_check then body_res.raised_effects else [] in
  let expr_ty = TyFun (param_ty, proxy_procs, eff_set, body_res.expr_ty) in
  let mentioned_procs = StringSet.union body_res.mentioned_procs param_mentioned in
  let res = { expr_ty; mentioned_procs; raised_effects = [] } in
  if List.length params > 1 then
    let params_rest = List.rev (List.tl (List.rev params)) in
    let param_tys_rest = List.rev (List.tl (List.rev param_tys)) in
    let param_core_tys_rest = List.rev (List.tl (List.rev param_core_tys)) in
    tc_lambda ~loc env params_rest param_tys_rest param_core_tys_rest res
  else
    res

(** Handle [f arg1 arg2 ...]: function application.

    [f_res] is the tc_res for the function expression; [args_res] is the
    list of tc_res values for each argument (in order).  [f] is either a
    choreographic function ([TyFun]) or a local function at one process
    ([TyAt p], e.g. [[%at S List.iter]]), whose arguments must be at [p].
    TODO: curried application (where [List.length param_tys < List.length args_res]). *)
let rec tc_apply ~loc (env : tc_env) (f_res : tc_res) (args_res : tc_res list) : tc_res =
  let arg_res = List.hd args_res in
  let args_res_rest = List.tl args_res in
  match f_res.expr_ty with
  | TyAt "_error" -> f_res
  | TyFun (param_ty, _, eff_set, ret_ty) ->
    let res =
      if is_error_res arg_res then arg_res
      else if not (subtype env arg_res.expr_ty param_ty) then
        make_error_res ~loc env
          (Printf.sprintf "Function application: argument type mismatch\nexpected: %s\nactual:   %s"
             (string_of_choreo_ty param_ty) (string_of_choreo_ty arg_res.expr_ty))
      else
        let all_mentioned = StringSet.union f_res.mentioned_procs arg_res.mentioned_procs in
        let arrow_effects = if env.effects_check then eff_set else [] in
        let raised_effects =
          List.sort_uniq compare_eff_call
            (f_res.raised_effects @ arg_res.raised_effects @ arrow_effects)
        in
        { expr_ty = ret_ty; mentioned_procs = all_mentioned; raised_effects }
    in
    if List.is_empty args_res_rest then res
    else tc_apply ~loc env res args_res_rest
  | TyAt p ->
    (* A local function at [p], e.g. [[%at S List.iter]] or [List.iter(S)]:
       ordinary OCaml code run by [p] alone.  Its arguments must therefore be
       values at [p] only (choreographic functions included, so long as they
       involve no other process); the result is at [p].  Every other process
       evaluates the arguments and skips the call, as in any application.
       The local code may call a function argument, so that argument's
       effects count as raised. *)
    let res =
      if is_error_res arg_res then arg_res
      else
        let extra = StringSet.remove p (mentioned_procs_of_ty arg_res.expr_ty) in
        if not (StringSet.is_empty extra) then
          make_error_res ~loc env
            (Printf.sprintf "Choreff: argument of a local function at %s has type %s, \
                             which involves process(es) {%s}\n\
                             Hint: a local function can only take values at %s"
               p (string_of_choreo_ty arg_res.expr_ty)
               (String.concat ", " (StringSet.elements extra)) p)
        else
          let raised_effects =
            if not env.effects_check then []
            else
              List.sort_uniq compare_eff_call
                (f_res.raised_effects @ arg_res.raised_effects
                 @ latent_effects arg_res.expr_ty)
          in
          { expr_ty = TyAt p;
            mentioned_procs = StringSet.union f_res.mentioned_procs arg_res.mentioned_procs;
            raised_effects }
    in
    if List.is_empty args_res_rest || is_error_res res then res
    else tc_apply ~loc env res args_res_rest
  | _ ->
    make_error_res ~loc env "Attempting to apply a non-function value"

(** Handle [let x = rhs in body]: non-recursive let.

    [vb_results] is a list of (original_value_binding, tc_res_for_rhs) pairs,
    in order; [body_res] is the tc_res of the body under the extended env. *)
let tc_let ~loc:_ (_env : tc_env)
    (vb_results : (value_binding * tc_res) list) (body_res : tc_res) : tc_res =
  let all_mentioned =
    List.fold_left (fun acc (_, r) -> StringSet.union acc r.mentioned_procs)
      body_res.mentioned_procs vb_results in
  let raised_effects =
    List.sort_uniq compare_eff_call
      (body_res.raised_effects @
       List.concat_map (fun (_, r) -> r.raised_effects) vb_results)
  in
  { expr_ty = body_res.expr_ty; mentioned_procs = all_mentioned; raised_effects }

(** Handle [if cond then tb else fb]: conditional.

    [cond_res] is the tc_res of the condition (must have type [TyAt p]);
    [cond_p] is that owning process [p]; [tb_res]/[fb_res] are the branch results. *)
let tc_if ~loc (env : tc_env) (cond_res : tc_res) (tb_res : tc_res) (fb_res : tc_res) : tc_res =
  match lub env tb_res.expr_ty fb_res.expr_ty with
  | None ->
    make_error_res ~loc env
      (Printf.sprintf "Branches of if-then-else have mismatched types\nthen: %s\nelse: %s"
         (string_of_choreo_ty tb_res.expr_ty) (string_of_choreo_ty fb_res.expr_ty))
  | Some expr_ty ->
    let all_mentioned = StringSet.union cond_res.mentioned_procs (StringSet.union tb_res.mentioned_procs fb_res.mentioned_procs) in
    let raised_effects =
      List.sort_uniq compare_eff_call
        (cond_res.raised_effects @ tb_res.raised_effects @ fb_res.raised_effects)
    in
    { expr_ty; mentioned_procs = all_mentioned; raised_effects }

let tc_perform ~loc (env : tc_env) (eff_name : string) (pa : proc_args) (args_res : tc_res list) : tc_res =
  match List.assoc_opt eff_name env.effectdefs with
  | None -> make_error_res ~loc env (Printf.sprintf "Effect %s not found" eff_name)
  | Some ed ->
    if not (arity_matches pa ed.ed_procs ed.ed_census) then
      make_error_res ~loc env
        (Printf.sprintf "Effect %s: expected (%s) but got (%s)"
           eff_name (string_of_formals ed.ed_procs ed.ed_census) (string_of_proc_args pa))

    else match check_proc_args env pa with
    | Some msg -> make_error_res ~loc env (Printf.sprintf "Effect %s: %s" eff_name msg)
    | None ->
      let subst = { ps_procs  = List.combine ed.ed_procs pa.pa_procs;
                    ps_census = List.combine ed.ed_census pa.pa_census } in
      let param_tys' = List.map (fun ty -> subst_procs_in_ty subst ty) ed.ed_params in
      let ret_ty' = subst_procs_in_ty subst ed.ed_ret in
      let args_tys = List.map (fun res -> res.expr_ty) args_res in

      (* If the function has a single parameter and multiple arguments, wrap them in a tuple *)
      let args_tys = if List.length param_tys' = 1 && List.length args_tys > 1 then
        [TyTuple args_tys]
      else
        args_tys in

      if List.exists2 (fun param_ty arg_ty -> not (subtype env arg_ty param_ty)) param_tys' args_tys then
        make_error_res ~loc env
          (Printf.sprintf "Effect %s: argument type mismatch\nexpected: (%s)\nactual:   (%s)"
            eff_name
            (String.concat ", " (List.map string_of_choreo_ty param_tys'))
            (String.concat ", " (List.map string_of_choreo_ty args_tys)))

      else
        let mentioned_procs = StringSet.(union (List.fold_left union empty (List.map (fun res -> res.mentioned_procs) args_res)) (of_list (proc_args_names pa))) in
        let this_eff = { eff_name; eff_proc_args = pa } in
        let raised_effects =
          if env.effects_check then
            List.sort_uniq compare_eff_call
              (this_eff :: List.concat_map (fun r -> r.raised_effects) args_res)
          else []
        in
        { expr_ty = ret_ty'; mentioned_procs; raised_effects }

(** Handle [[fun] (P...)]: top-level function application.

    [pa] are the process and census arguments at the call site; [td] is the
    callee's declared signature. *)
let tc_toplevel_fun ~loc (env : tc_env) (fun_name : string) (pa : proc_args)
    (td : topdef_sig) : tc_res =
  if not (arity_matches pa td.td_procs td.td_census) then
    make_error_res ~loc env
      (Printf.sprintf "Top-level function %s: expected (%s) but got (%s)"
         fun_name (string_of_formals td.td_procs td.td_census) (string_of_proc_args pa))
  else match check_proc_args env pa with
  | Some msg -> make_error_res ~loc env
      (Printf.sprintf "Top-level function %s: %s" fun_name msg)
  | None ->
  let subst = { ps_procs  = List.combine td.td_procs pa.pa_procs;
                ps_census = List.combine td.td_census pa.pa_census } in
  (* For zero-parameter (deferred) definitions, the effects are raised at
     invocation time and are stored in [td_effects] (already substituted). *)
  let raised_effects =
    if env.effects_check then List.map (subst_eff_call subst) td.td_effects else []
  in
  { expr_ty = subst_procs_in_ty subst td.td_ty;
    mentioned_procs = StringSet.of_list (proc_args_names pa);
    raised_effects }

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
    let subst = subst_of_procs (List.combine ad.adt_proc_params proc_args) in
    let expected_tys = List.map (subst_procs_in_ty subst) cd.ctor_args in
    if List.length val_args_res <> List.length expected_tys then
      err "Choreff: constructor %s expects %d value argument(s) but got %d"
        ctor_name (List.length expected_tys) (List.length val_args_res)
    else
    let type_err =
      List.find_opt (fun (expected, res) -> not (subtype env res.expr_ty expected))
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
      { expr_ty = TyADT (ad.adt_name, proc_args); mentioned_procs = StringSet.of_list proc_args; raised_effects })

(** Handle a pure pattern match: [match scrutinee with | pat -> ...].

    [cases] pairs each case pattern with the {!tc_res} of its already-checked
    right-hand side.  All branches must have a least common supertype, which
    becomes the type of the match. *)
let tc_pattern_match ~loc:_ (env : tc_env) (scrutinee_res : tc_res) (cases : (pattern * tc_res) list) =
  let all_results = List.map snd cases in

  (* All branches must have the same type. *)
  let branch_ty = match all_results with
    | [] -> type_error "Choreff: match branches expected"
    | first :: rest ->
      List.fold_left (fun acc r ->
        let common_ty = lub env acc r.expr_ty in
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
  { expr_ty = branch_ty; mentioned_procs = all_mentioned; raised_effects }

let tc_handler_match ~loc (env: tc_env) (body_res: tc_res) (match_res: tc_res) handle_infos : tc_res =
  (* ── Validate proc_args across all handler branches ───────────── *)
  (* Every branch's [@procs ...] must be exactly the same 
     and contain all processes involved in the scrutinee.  
     A process involved in the scrutinee but absent from the
     handler would keep running the body while the others jump to the handler,
     which can deadlock. *)
  let common_proc_args = body_res.mentioned_procs |> StringSet.elements in
  let _common_cont = match handle_infos with
    | [] -> type_error "This case should not happen"
    | _ :: _ ->
      let first_cont = common_cont_name (List.map (fun (_, _, _, c, _, _) -> c) handle_infos) in
      let sorted_first = List.sort compare common_proc_args in
      List.iter (fun (eff_name, pa, _, cont, _, _) ->
        (* A census counts as covered when the branch names it, either as the
           same census variable or as a literal set containing it. *)
        let declared = proc_args_names pa in
        if not (List.for_all (fun p -> List.mem p declared) sorted_first) then
          type_error "Choreff: handler branch for %s does not cover all processes in the match scrutinee\nscrutinee involves: %s\nhandler declares:   %s\nHint: every process involved in the scrutinee must also be handled here"
            eff_name
            (String.concat ", " sorted_first) (string_of_proc_args pa)
        else if cont <> first_cont && cont <> wildcard_cont then
          type_error "Choreff: handler branches have different continuation name"
      ) handle_infos;
      first_cont
  in
  (* Within each branch, the process and census arguments must be disjoint. *)
  List.iter (fun (name, pa, _, _, _, _) ->
    let names = proc_args_names pa in
    if List.length (List.sort_uniq String.compare names) <> List.length names then
      type_error "Choreff: overlapping process and census arguments in handler branch for %s: (%s)"
        name (string_of_proc_args pa)
  ) handle_infos;
  (* All participants named by the scrutinee must be in scope. *)
  List.iter (fun p ->
    if not (in_scope env p) then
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
        let common_ty = lub env res.expr_ty match_res.expr_ty in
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
  let _common_proc_args_set = StringSet.of_list common_proc_args in

  (* ── Raised effects ──────────────────────────────────────────── *)
  (* Body effects minus the ones handled here, plus effects from all branches. *)
  let handled_eff_calls =
    List.map (fun (eff_name, pa, _, _, _, _) -> { eff_name; eff_proc_args = pa })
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

  { expr_ty; mentioned_procs = all_mentioned; raised_effects }

let tc_tuple ~loc:_ (_ : tc_env) (components_res : tc_res list) : tc_res =
  let expr_ty = TyTuple (List.map (fun r -> r.expr_ty) components_res) in
  let mentioned_procs = union_mentioned components_res in
  let raised_effects =
    List.sort_uniq compare_eff_call
      (List.concat_map (fun r -> r.raised_effects) components_res)
  in
  { expr_ty; mentioned_procs; raised_effects }

let tc_sequence ~loc:_ (_ : tc_env) (first_res : tc_res) (second_res : tc_res) : tc_res =
  let expr_ty = second_res.expr_ty in
  let mentioned_procs = StringSet.union first_res.mentioned_procs second_res.mentioned_procs in
  let raised_effects =
    List.sort_uniq compare_eff_call
      (first_res.raised_effects @ second_res.raised_effects)
  in
  { expr_ty; mentioned_procs; raised_effects }

(* ================================================================== *)
(** {1 Main typechecker} *)
(* ================================================================== *)

(** [typecheck_expr env expr] validates [expr] under [env] and returns a
    {!tc_res} with its choreographic type, mentioned processes and raised
    effects, writing any {!tc_annot}s that {!Choreo_epp} will need.

    Most violations are reported via {!make_error_res}, which records the error
    at [expr]'s own location and yields the [TyAt "_error"] sentinel so the
    enclosing form can propagate rather than cascade.  Malformed declarations
    that leave nothing sensible to return still raise {!Type_error}, which
    {!tc_def} catches. *)
let rec typecheck_expr (env : tc_env) (expr : expression) : tc_res =
  (* [eloc] is the source location of this specific expression — used to place
     error nodes at the right spot rather than at the top-level definition. *)
  let loc = expr.pexp_loc in
  let err fmt = Printf.ksprintf (make_error_res ~loc env) fmt in

  (* ── Choreographic idioms checked before structural dispatch ──── *)

  (* [%at P body] — localised expression *)
  match deconstruct_at_ext expr with
  | Some (proc, base_expr) ->
    (* [%at Cs e] is allowed: it means every member of the census runs [e]
       locally.  See [census.md]. *)
    if not (in_scope env proc) then
      err "Choreff: process %s not in scope" proc
    else
      tc_at_ext ~loc env proc base_expr
  | None ->

  (* Any other attribute on an expression.  The matchers below would raise
     ppxlib's "Attributes not allowed here", which aborts the whole block.
     No EPP counterpart: EPP runs only on definitions without TC errors. *)
  match expr.pexp_attributes with
  | { attr_name = { txt = "procs"; _ }; _ } :: _
    when (match expr.pexp_desc with
          | Pexp_apply ({ pexp_desc = Pexp_ident { txt = Lident "perform"; _ }; _ }, _) -> true
          | _ -> false) ->
    err "Choreff: write the processes of a performed effect on its constructor, \
         as in perform ((Eff(P, Q)) arg), not in a [@procs] attribute"
  | attr :: _ -> err "Choreff: attribute [@%s] not allowed on this expression" attr.attr_name.txt
  | [] ->

  (* com (P, Q) — value communication *)
  match deconstruct_com expr with
  | Some (p, q, args) ->
    if is_census env p || is_census env q then
      err "Choreff: a census may not be an endpoint of com\n\
           Hint: broadcast and gather over a census are not supported"
    else if not (List.mem p env.procs) then err "Choreff: process %s not in scope" p
    else if not (List.mem q env.procs) then err "Choreff: process %s not in scope" q
    else
      let c_res = tc_com ~loc env p q in
      if List.is_empty args then c_res
      else tc_apply ~loc env c_res (List.map (fun (_, a) -> typecheck_expr env a) args)
  | None ->

  (* [fun] (P...) - top-level function application *)
  match deconstruct_toplevel_fun expr with
  | Some (fun_name, slots, args) ->
    begin match List.assoc_opt fun_name env.topdefs with
    | None ->
      begin match slots with
      | [SName p] ->
        err "Top-level function %s not found\n\
             Hint: to call the OCaml function %s locally at %s, write \
             [%%at %s %s] or a qualified name such as Stdlib.%s(%s)"
          fun_name fun_name p p fun_name fun_name p
      | _ -> err "Top-level function %s not found" fun_name
      end
    | Some td ->
      begin match resolve env slots with
      | Error msg -> err "%s" msg
      | Ok pa ->
        let f_res = tc_toplevel_fun ~loc env fun_name pa td in
        if List.is_empty args then f_res
        else
          let arg_res = List.map (fun (_, a) -> typecheck_expr env a) args in
          tc_apply ~loc env f_res arg_res
      end
    end
  | None ->

  (* M.f (P) args — a library function called locally at P: [%at P M.f] args *)
  match deconstruct_local_call expr with
  | Some (p, f, args) ->
    if not (List.mem p env.procs) then err "Choreff: process %s not in scope" p
    else
      let f_res = tc_at_ext ~loc env p f in
      if List.is_empty args then f_res
      else tc_apply ~loc env f_res (List.map (fun (_, a) -> typecheck_expr env a) args)
  | None ->

  match deconstruct_perform expr with
  | Some ((eff_name, slots), arg_exprs) ->
    let args_res = List.map (fun arg_expr -> typecheck_expr env arg_expr) arg_exprs in
    if List.exists is_error_res args_res then
      List.find is_error_res args_res
    else
      begin match resolve env slots with
      | Error msg -> err "%s" msg
      | Ok pa -> tc_perform ~loc env eff_name pa args_res
      end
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
    let (p_slot, q_slot, lbl) = Option.get (deconstruct_select sel_expr) in
    let recipient = resolve_participant ~census_vars:env.census_vars q_slot in
    begin match resolve_participant ~census_vars:env.census_vars p_slot with
    | PSCensus _ ->
      err "Choreff: a census may not be the sender of a select\n\
           Hint: only select (P, Cs) is supported, not select (Cs, P)"
    | PSProc p ->
      if not (List.mem p env.procs) then err "Choreff: process %s not in scope" p
      else
        let recipients = participant_names recipient in
        (* A literal census set must name concrete processes, not censuses. *)
        let bad_set = match recipient with
          | PSCensus (CSet ps) -> List.filter (is_census env) ps
          | _ -> []
        in
        if bad_set <> [] then
          err "Choreff: a literal census set may not contain a census variable: %s"
            (String.concat ", " bad_set)
        else match List.find_opt (fun x -> not (in_scope env x)) recipients with
        | Some x -> err "Choreff: process %s not in scope" x
        | None -> tc_select ~loc env p recipients lbl (typecheck_expr env rest)
    end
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

    Hashtbl.replace env.annots loc (MatchScrut body_res.expr_ty);
    let pattern_match_res = tc_pattern_match ~loc env body_res typed_pattern_cases in
    if handle_cases = [] then pattern_match_res
    else

    (* ── Effect handler match ─────────────────────────────────────── *)
    let ret_ty = pattern_match_res.expr_ty in

    (* Resolve one branch's process/census arguments and instantiate the
       effect's argument and result types at them. *)
    let handler_case_sig eff_name slots
        : (proc_args * choreo_ty * choreo_ty, proc_args * string) result =
      let pa_or_empty = match resolve env slots with Ok pa -> pa | Error _ -> no_census [] in
      match List.assoc_opt eff_name env.effectdefs, resolve env slots with
      | None, _ ->
        Error (pa_or_empty, Printf.sprintf "Choreff: effect %s not found" eff_name)
      | _, Error msg -> Error (pa_or_empty, msg)
      | Some ed, Ok pa ->
        if not (arity_matches pa ed.ed_procs ed.ed_census) then
          Error (pa, Printf.sprintf "Choreff: effect %s expected (%s) but got (%s)"
                   eff_name (string_of_formals ed.ed_procs ed.ed_census)
                   (string_of_proc_args pa))
        else
          let subst = { ps_procs  = List.combine ed.ed_procs pa.pa_procs;
                        ps_census = List.combine ed.ed_census pa.pa_census } in
          let tys = List.map (subst_procs_in_ty subst) ed.ed_params in
          let eff_param_ty = if List.length tys = 1 then List.hd tys else TyTuple tys in
          Ok (pa, eff_param_ty, subst_procs_in_ty subst ed.ed_ret)
    in

    (* Handler branches are typed twice.  The first pass has no handler result
       yet, so the continuation gets a provisional type; the second pass, given
       the first's result, gives it the real one and writes the annotations EPP
       reads.  [refine] is what distinguishes the two. *)
    let tc_handle_cases ~(refine : tc_res option) eff_cases =
      List.map (fun (eff_name, slots, pat, cont, handler_body, is_multishot) ->
        match handler_case_sig eff_name slots with
        | Error (pa, msg) ->
          (eff_name, pa, pat, cont, err "%s" msg, is_multishot)
        | Ok (pa, eff_param_ty, eff_ret_ty) ->
          let cont_type = match refine with
            | None -> TyFun (eff_ret_ty, proc_args_names pa, [], ret_ty)
            | Some initial_res ->
              Hashtbl.replace env.annots pat.ppat_loc (HandlerArgTy eff_param_ty);
              let unhandled = if env.effects_check then initial_res.raised_effects else [] in
              TyFun (eff_ret_ty, StringSet.to_list initial_res.mentioned_procs,
                     unhandled, ret_ty)
          in
          let handler_env = add_vars_from_pattern env pat eff_param_ty in
          let body_res = typecheck_expr (add_var handler_env cont cont_type) handler_body in
          (eff_name, pa, pat, cont, body_res, is_multishot)
      ) eff_cases
    in
    let initial_res =
      tc_handler_match ~loc env body_res pattern_match_res
        (tc_handle_cases ~refine:None handle_cases)
    in
    let handle_cases_res = tc_handle_cases ~refine:(Some initial_res) handle_cases in
    Hashtbl.replace env.annots loc
      (HandlerScrut { scrut_ty = body_res.expr_ty;
                      handler_procs = StringSet.elements body_res.mentioned_procs });
    tc_handler_match ~loc env body_res pattern_match_res handle_cases_res
  | None ->

  (* ── Structural dispatch ─────────────────────────────────────── *)
  match expr.pexp_desc with

  | Pexp_constant _ ->
    err "Choreff: bare constant — annotate with [@at P]: %s" (Pprintast.string_of_expression expr)

  | Pexp_construct ({ txt = Lident ctor_name; _ }, Some proc_arg_expr) ->
    (* (Ctor(P)) with no value argument — zero-data ADT constructor. *)
    begin match parse_concrete_proc_tuple proc_arg_expr with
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
        else begin
          Hashtbl.replace env_acc.annots vb.pvb_pat.ppat_loc (BindTy rhs_res.expr_ty);
          (add_vars_from_pattern env_acc vb.pvb_pat rhs_res.expr_ty, acc @ [(vb, rhs_res)])
        end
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
      Hashtbl.replace env.annots loc (CondOwner cond_p);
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
    when the last argument is applied.  All outer arrows carry [[]].

    Zero-parameter definitions return a plain [TyAt] (or [TyTuple]) type, not
    a [TyFun].  Their effects are stored separately in [tc_env.topdefs] and
    raised at invocation time in [tc_toplevel_fun]. *)
let def_signature ~effects_check (def : choreff_def) : choreo_ty =
  let param_tys = List.map (fun p -> choreo_ty_of_core_type p.param_type) def.def_params in
  let ret_ty    = choreo_ty_of_core_type def.def_ret_type in
  (* [fold_right] processes right-to-left, so the first call is the innermost arrow. *)
  let is_innermost = ref true in
  List.fold_right (fun param_ty acc ->
    (* Census parameters are always proxies: by restriction they never appear in
       a parameter or return type, yet they are passed as extra arguments. *)
    let proxy_procs = StringSet.diff
      (StringSet.of_list (def.def_procs @ def.def_census))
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


(** [bindings_of_def ~loc def body_projs] builds the list of per-process
    [value_binding]s for [def] given [body_projs], a list of
    [(proc_name, projected_body)] pairs in the same order as [def.def_procs].
    Called from {!tc_def} once the EPP pass has supplied [body_projs]. *)
let bindings_of_def ~loc (def : choreff_def) (body_projs : (string * expression) list) : value_binding list =
  let parts = binder_participants ~procs:def.def_procs ~census:def.def_census in
  List.mapi (fun i (proc, body_proj) ->
    let fname = projected_name def.def_name i in

    (* Channel parameters: (proc_Q : process) for each other concrete
       participant, (census_X : census) for each other census. *)
    let proc_params = other_participant_pats ~loc parts i in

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
      proc_args_arity eff.eff_proc_args <> List.length parts)
      def.def_effects in

    let attrs = if List.is_empty unhandleable_effects then [] else
      let effs_str = String.concat ", " (List.map string_of_eff_call unhandleable_effects) in
      [Ppxlib.attribute_of_warning loc (Printf.sprintf "Choreff: Definition %s includes unhandleable effects: %s" def.def_name effs_str)]
    in

    let vb = value_binding ~loc
      ~pat:(ppat_var ~loc (Located.mk ~loc fname))
      ~expr:fn_expr
    in

    { vb with pvb_attributes = attrs }
  ) body_projs

(** [error_bindings_of_def ~loc def msg] produces one projected binding per
    process, each with the correct function signature but an [[%ocaml.error]]
    node as the body.  Used when [typecheck_expr] raises structurally (e.g.
    bad parameter annotations) so the error appears on the function header
    rather than on the entire [[%%choreff]] block. *)
let error_bindings_of_def ?(error_loc = None) ~loc (def : choreff_def) (msg : string) : value_binding list =
  let eloc = Option.value ~default:loc error_loc in
  let parts = binder_participants ~procs:def.def_procs ~census:def.def_census in
  List.mapi (fun i proc ->
    let fname = projected_name def.def_name i in
    let proc_params = other_participant_pats ~loc parts i in
    let val_params = List.map (fun { param_pat; param_type; _ } ->
      ppat_constraint ~loc
        (project_pattern proc param_pat (choreo_ty_of_core_type param_type))
        (project_type proc param_type)
    ) def.def_params in
    let error_body =
      Ast_helper.Exp.extension ~loc:eloc (Location.error_extensionf ~loc:eloc "%s" msg)
    in
    let fn_expr =
      List.fold_right (fun pat acc -> pexp_fun ~loc Nolabel None pat acc)
        (proc_params @ val_params) error_body
    in
    value_binding ~loc ~pat:(ppat_var ~loc (Located.mk ~loc fname)) ~expr:fn_expr
  ) (def.def_procs @ def.def_census)

(** [tc_def ~effects_check topdefs effectdefs def] type-checks and projects a
    single definition, returning its projected value bindings.  Structural
    errors are caught and turned into error bindings via
    {!error_bindings_of_def}. *)
let tc_def
    ~effects_check
    ~flexible_subtyping
    (topdefs    : (string * topdef_sig) list)
    (effectdefs : (string * effect_sig) list)
    (adtdefs    : adt_def list)
    (def : choreff_def)
    : value_binding list =
  let loc = def.def_loc in
  try
    (* Check parameter and return type declarations.

       A census may not appear in a signature type: at a call site it would
       denote a value owned jointly by several processes, which [choreo_ty]
       cannot express.  See [census.md]. *)
    let check_sig_ty what ty =
      let mentioned = mentioned_procs_of_ty ty in
      let census = StringSet.filter (fun p -> List.mem p def.def_census) mentioned in
      if not (StringSet.is_empty census) then
        type_error "Choreff: Definition %s: %s mentions census parameter(s): %s\n\
                    Hint: a census may not appear in a parameter or return type"
          def.def_name what (String.concat ", " (StringSet.to_list census));
      let undeclared = StringSet.filter (fun p -> not (List.mem p def.def_procs)) mentioned in
      if not (StringSet.is_empty undeclared) then
        type_error "Choreff: Definition %s: %s mentions undeclared processes: %s"
          def.def_name what (String.concat ", " (StringSet.to_list undeclared))
    in
    List.iter (fun { param_type; _ } ->
      check_sig_ty "parameter type" (choreo_ty_of_core_type param_type)) def.def_params;
    check_sig_ty "return type" (choreo_ty_of_core_type def.def_ret_type);

    (* Check effect declarations.  Concrete arguments and literal-set members
       must be declared processes; census arguments, declared censuses. *)
    List.iter (fun ({ eff_name; eff_proc_args = pa } : eff_call) ->
      if proc_args_arity pa = 0 then
        type_error "Choreff: Effect %s has no process arguments" eff_name;
      let names = proc_args_names pa in
      if List.length (List.sort_uniq String.compare names) <> List.length names then
        type_error "Choreff: Effect %s has overlapping process and census arguments: (%s)"
          eff_name (string_of_proc_args pa);
      let concrete =
        pa.pa_procs @ List.concat_map (function CSet ps -> ps | CVar _ -> []) pa.pa_census in
      let undeclared = List.filter (fun p -> not (List.mem p def.def_procs)) concrete in
      if undeclared <> [] then
        type_error "Choreff: Effect %s has undeclared process argument(s): %s"
          eff_name (String.concat ", " undeclared);
      let undeclared_census =
        List.filter_map (function
          | CVar x when not (List.mem x def.def_census) -> Some x
          | _ -> None) pa.pa_census in
      if undeclared_census <> [] then
        type_error "Choreff: Effect %s has undeclared census argument(s): %s"
          eff_name (String.concat ", " undeclared_census)
    ) def.def_effects;

    let annots : tc_annots = Hashtbl.create 64 in
    let env =
      List.fold_left (fun acc { param_pat; param_type; _ } ->
          add_vars_from_pattern acc param_pat (choreo_ty_of_core_type param_type)
      ) { (empty_env ()) with procs = def.def_procs; census_vars = def.def_census;
                              topdefs; effectdefs; adtdefs; effects_check;
                              flexible_subtyping; annots }
        def.def_params
    in
    let res = typecheck_expr env def.def_body in
    (* Skip EPP if TC found any errors. The errors accumulator captures all
       type errors precisely, even when HandlerScrut/MatchScrut overwrites a
       TCError annotation at the same location. *)
    let tc_errors = !(env.errors) in
    if tc_errors <> [] then begin
      (* Report the first error found (errors are pushed on the front): later
         ones may be consequences of it, e.g. a [let] whose right-hand side
         failed leaves its variable unbound. *)
      let (error_loc, error_msg) = List.hd (List.rev tc_errors) in
      error_bindings_of_def ~error_loc:(Some error_loc) ~loc def error_msg
    end else
    let expected_ty = choreo_ty_of_core_type def.def_ret_type in
    if not (subtype env res.expr_ty expected_ty) then
      type_error
        "Choreff: Definition %s: body type does not match declared return type\nexpected: %s\nactual:   %s"
          def.def_name (string_of_choreo_ty expected_ty) (string_of_choreo_ty res.expr_ty)
    else if effects_check then begin
      (* Verify that every raised effect was declared. *)
      let undeclared =
        List.filter (fun ec ->
          not (List.exists (fun d -> compare_eff_call ec d = 0) def.def_effects))
          res.raised_effects
      in
      if List.is_empty undeclared then
        let epp_env = Choreo_epp.{ procs = def.def_procs @ def.def_census;
                                   census_vars = def.def_census;
                                   annots; adtdefs; effectdefs } in
        let body_epp = Choreo_epp.epp_expr epp_env def.def_body in
        bindings_of_def ~loc def body_epp.Choreo_epp.epp_projections
      else
        type_error "Choreff: Definition %s raises undeclared effects: [%s]\ndeclared: [%s]"
          def.def_name
          (String.concat ", " (List.map string_of_eff_call undeclared))
          (String.concat ", " (List.map string_of_eff_call def.def_effects))
    end else
      let epp_env = Choreo_epp.{ procs = def.def_procs @ def.def_census;
                                   census_vars = def.def_census;
                                   annots; adtdefs; effectdefs } in
      let body_epp = Choreo_epp.epp_expr epp_env def.def_body in
      bindings_of_def ~loc def body_epp.Choreo_epp.epp_projections
  with
  | Type_error msg -> error_bindings_of_def ~loc def msg


let tc_effect_def (effdef : choreff_effect_def): type_extension =
  let loc = effdef.effect_loc in
  let all_params = effdef.effect_procs @ effdef.effect_census in
  if List.is_empty effdef.effect_procs then
    type_error "Choreff: Effect %s has no process parameters" effdef.effect_name;
  if List.length (List.sort_uniq compare all_params) <> List.length all_params then
    type_error "Choreff: Effect %s has duplicate process or census parameters" effdef.effect_name;

  (* As for definitions, a census may not appear in a signature type. *)
  let check_sig_ty what ty =
    let mentioned = mentioned_procs_of_ty (choreo_ty_of_core_type ty) in
    let census = StringSet.filter (fun p -> List.mem p effdef.effect_census) mentioned in
    if not (StringSet.is_empty census) then
      type_error "Choreff: Effect %s: %s mentions census parameter(s): %s\n\
                  Hint: a census may not appear in an argument or result type"
        effdef.effect_name what (String.concat ", " (StringSet.to_list census));
    let undeclared =
      StringSet.filter (fun p -> not (List.mem p effdef.effect_procs)) mentioned in
    if not (StringSet.is_empty undeclared) then
      type_error "Choreff: Effect %s: %s mentions undeclared processes: %s"
        effdef.effect_name what (String.concat ", " (StringSet.to_list undeclared))
  in
  List.iter (check_sig_ty "parameter type") effdef.effect_arg_types;
  check_sig_ty "return type" effdef.effect_ret_type;

  (* The [__procs] payload differs per index: [process] for each other concrete
     participant, [census] for each other census. *)
  let parts = binder_participants ~procs:effdef.effect_procs ~census:effdef.effect_census in
  let type_ctrs = List.mapi (fun i proc ->
    let effect_name = projected_name effdef.effect_name i in
    let param_tys_proj = List.map (fun ty -> project_type proc ty) effdef.effect_arg_types in
    let return_ty_proj = project_type proc effdef.effect_ret_type in
    let proc_params =
      payload_ty ~loc
        (List.filteri (fun j _ -> j <> i) parts
         |> List.map (participant_channel_ty ~loc))
    in
      extension_constructor ~loc 
        ~name:(Located.mk ~loc effect_name)
        ~kind:(Pext_decl ([], 
          Pcstr_tuple [proc_params; ptyp_tuple ~loc param_tys_proj], 
          Some (ptyp_constr ~loc (Located.mk ~loc (Lident "t")) [return_ty_proj])))
      ) all_params in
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
let typecheck_module ~loc ~effects_check ~flexible_subtyping (items : choreff_item list) : structure_item list =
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
    (def.def_name, { td_procs = def.def_procs; td_census = def.def_census;
                     td_ty = sig_ty; td_effects = topdef_effects })
  in
  let items', _, _, _ = List.fold_left (fun (acc, topdefs, effectdefs, adtdefs) item ->
    match item with
    | ChoreffDefs (flag, defs) ->
      let topdefs' = List.map def_to_topdef defs @ topdefs in
      let all_bindings = begin match flag with
      | Nonrecursive -> List.concat_map (tc_def ~effects_check ~flexible_subtyping topdefs  effectdefs adtdefs) defs
      | _            -> List.concat_map (tc_def ~effects_check ~flexible_subtyping topdefs' effectdefs adtdefs) defs
      end in
      acc @ [ pstr_value ~loc flag all_bindings ], topdefs', effectdefs, adtdefs

    | ChoreffEffectDefs defs ->
      let effdefs = List.map (fun effdef ->
        pstr_typext ~loc (tc_effect_def effdef)
      ) defs in
      let effectdefs' =
        List.map (fun effdef ->
          (effdef.effect_name,
           { ed_procs  = effdef.effect_procs;
             ed_census = effdef.effect_census;
             ed_params = List.map choreo_ty_of_core_type effdef.effect_arg_types;
             ed_ret    = choreo_ty_of_core_type effdef.effect_ret_type }))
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
      (* Not a choreographic definition: emit it unchanged, preceded by a
         floating warning located on the item itself (not on the enclosing
         block) so the message points at the offending line. *)
      let msg = match item.pstr_desc with
        | Pstr_value _ ->
          "Choreff: not a choreographic definition — no process-parameter \
           list, e.g. `let f (A, B) ... =`.  Emitted unchanged, without \
           typechecking or projection."
        | _ ->
          "Choreff: not a choreographic definition; emitted unchanged, \
           without typechecking or projection."
      in
      let warning_attr = Ppxlib.attribute_of_warning item.pstr_loc msg in
      acc @ [pstr_attribute ~loc:item.pstr_loc warning_attr; item],
      topdefs, effectdefs, adtdefs
  ) ([], [], [], []) items in
  items'

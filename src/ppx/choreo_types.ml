(** Choreographic types, shared by the TC and EPP passes.

    A choreographic type ({!choreo_ty}) records only where values live;
    the base types are left to the OCaml compiler, which checks the projected
    code.  This module provides:
    {ul
      {li {!choreo_ty} and the ADT definitions it refers to;}
      {li substitution of concrete processes for process parameters;}
      {li conversion from annotated OCaml types ([int [\@at P]], ...) and
          printing;}
      {li subtyping, least upper and greatest lower bounds, strict (the
          paper's) or flexible (effect sets are compared only when effect
          checking is on);}
      {li the effects a value's type may raise when local code calls it;}
      {li the {!Type_error} exception for malformed declarations;}
      {li {!tc_annot}, the table through which TC passes type information
          to EPP.}} *)

open Ppxlib
open Ast_of_ocaml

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
  | TyFun of choreo_ty * string list * eff_set * choreo_ty
    (** [TyFun (param_ty, proxy_procs, eff_set, ret_ty)] — a choreographic function.
        [proxy_procs] are processes mentioned in the body but not in [param_ty]
        or [ret_ty]; they must be passed as extra channel arguments. *)
  | TyTuple of choreo_ty list
    (** Tuple of choreographic types. *)
  | TyADT of string * string list
    (** [TyADT(name, proc_args)] — a choreographic ADT instantiated with concrete
        process arguments.  E.g. [sum_chor(A, B)] is [TyADT("sum_chor", ["A";"B"])]. *)

(** A single constructor in a choreographic ADT definition. *)
type ctor_def = {
  ctor_name : string;
  ctor_args : choreo_ty list;
  (** Argument types using formal proc-param names (e.g. "P", "Q").
      Substituted with concrete processes at use sites. *)
}

(** A choreographic ADT definition. *)
type adt_def = {
  adt_name        : string;
  adt_proc_params : string list;  (** Formal process parameters, e.g. ["P"; "Q"]. *)
  adt_ctors       : ctor_def list;
}

(** A choreographic effect declaration, as the two passes consult it. *)
type effect_sig = {
  ed_procs  : string list;     (** Concrete process parameters. *)
  ed_census : string list;     (** Census parameters (see [census.md]). *)
  ed_params : choreo_ty list;  (** Argument types; may not mention a census. *)
  ed_ret    : choreo_ty;       (** Result type; may not mention a census. *)
}

(* ================================================================== *)
(** {1 Process substitution}

    Choreographic definitions, ADTs and effects are declared with formal
    process parameters (["P"], ["Q"], …) and instantiated at use sites with
    concrete process arguments.  These functions perform that substitution.

    (The [merge] operator on projected branches lives in {!Ppx_helpers}, since
    it works on projected ppxlib expressions rather than on {!choreo_ty}.) *)
(* ================================================================== *)

let subst_proc (subst : (string * string) list) (p : string) : string =
  Option.value ~default:p (List.assoc_opt p subst)

(** Substitution from a definition's (or effect's) formal parameters to the
    arguments at a use site.

    Types are substituted with [ps_procs] alone: a census may not appear in a
    signature type (see [census.md]), so {!subst_procs_in_ty} never meets one.
    [ps_census] is needed only for effect calls, where a census parameter can be
    replaced either by another census variable or by a literal set. *)
type proc_subst = {
  ps_procs  : (string * string) list;
  ps_census : (string * census_arg) list;
}

let subst_of_procs (ps : (string * string) list) : proc_subst =
  { ps_procs = ps; ps_census = [] }

let subst_census_arg (subst : proc_subst) (c : census_arg) : census_arg =
  match c with
  | CVar x ->
    (* An unbound census variable substitutes to itself: inside a definition
       body its own parameters are formal and stay so. *)
    Option.value ~default:c (List.assoc_opt x subst.ps_census)
  | CSet ps ->
    CSet (List.sort_uniq String.compare (List.map (subst_proc subst.ps_procs) ps))

let subst_proc_args (subst : proc_subst) (a : proc_args) : proc_args =
  { pa_procs  = List.map (subst_proc subst.ps_procs) a.pa_procs;
    pa_census = List.map (subst_census_arg subst) a.pa_census }

let subst_eff_call (subst : proc_subst) ({eff_name; eff_proc_args} : eff_call) : eff_call =
  { eff_name; eff_proc_args = subst_proc_args subst eff_proc_args }

let subst_eff_set (subst : proc_subst) (es : eff_set) : eff_set =
  List.map (subst_eff_call subst) es

(** [subst_proxy subst ps] substitutes a proxy-process list.  A census parameter
    *expands* to the names its argument denotes, so that a proxy set remains a
    set of participant names after instantiation. *)
let subst_proxy (subst : proc_subst) (ps : string list) : string list =
  List.sort_uniq String.compare (List.concat_map (fun p ->
    match List.assoc_opt p subst.ps_census with
    | Some c -> census_arg_names c
    | None   -> [subst_proc subst.ps_procs p]) ps)

(** [subst_procs_in_ty subst ty] instantiates a formal type at a use site.

    [TyAt], [TyADT] and the proxy lists use [subst.ps_procs] only: a census may
    not appear in a signature type (see [census.md]).  The census half of the
    substitution is still needed, because an arrow's [eff_set] *can* mention a
    census — [[\@effects [Error (C, [Rest])]]] on a definition lands on its
    innermost arrow. *)
let rec subst_procs_in_ty (subst : proc_subst) (ty : choreo_ty) : choreo_ty =
  match ty with
  | TyAt p ->
    begin match List.assoc_opt p subst.ps_procs with
    | Some p' -> TyAt p'
    | None -> ty
    end
  | TyFun (param_ty, proxy_procs, eff_set, ret_ty) ->
    let param_ty'    = subst_procs_in_ty subst param_ty in
    let proxy_procs' = subst_proxy subst proxy_procs in
    let eff_set'     = subst_eff_set subst eff_set in
    let ret_ty'      = subst_procs_in_ty subst ret_ty in
    TyFun (param_ty', proxy_procs', eff_set', ret_ty')
  | TyTuple tys ->
    TyTuple (List.map (subst_procs_in_ty subst) tys)
  | TyADT (name, proc_args) ->
    TyADT (name, List.map (subst_proc subst.ps_procs) proc_args)

let rec string_of_choreo_ty ty =
  match ty with
  | TyAt p -> Printf.sprintf "@%s" p
  | TyFun (param_ty, proxy_procs, eff_set, ret_ty) ->
    let param_str = string_of_choreo_ty param_ty in
    let proxy_str = match proxy_procs with
      | [] -> ""
      | ps -> Printf.sprintf " [@via {%s}]" (String.concat ", " ps)
    in
    let eff_str = match eff_set with
      | [] -> ""
      | effs -> Printf.sprintf " [!{%s}]" (String.concat ", " (List.map string_of_eff_call effs))
    in
    Printf.sprintf "(%s -> %s)%s%s" param_str (string_of_choreo_ty ret_ty) proxy_str eff_str
  | TyTuple tys ->
    let ty_strs = List.map string_of_choreo_ty tys in
    Printf.sprintf "(%s)" (String.concat " * " ty_strs)
  | TyADT (name, proc_args) ->
    match proc_args with
    | [] -> name
    | ps -> Printf.sprintf "%s(%s)" name (String.concat ", " ps)


(* ================================================================== *)
(** {1 Type utilities} *)
(* ================================================================== *)

(** [choreo_ty_of_core_type ty] extracts the process annotations from an OCaml type.

    An arrow type picks up its proxy processes from a [[\@via [P; Q]]]
    attribute and its effect set from an [[\@effects ...]] attribute on the
    arrow itself, both defaulting to empty.  The effect set of a whole
    definition comes from the [[\@effects ...]] attribute on its [let]
    binding instead; see {!Choreo_tc.def_signature}. *)
let rec choreo_ty_of_core_type (ty : core_type) : choreo_ty =
  match ty.ptyp_desc with
  (* A base type: any type constructor, with or without type arguments
     ([string], [string list], ['a option]), a type variable ['a], or [_].
     Only its location matters here; OCaml checks the rest.  A choreographic
     ADT ([string result [@procs (C, S)]]) keeps its type arguments in the
     OCaml type, which [Ppx_helpers.project_type] carries over. *)
  | Ptyp_constr ({ txt = Lident name; _ }, _) ->
    if procs_attribute_has_census ty.ptyp_attributes then
      type_error "Choreff: choreographic ADT %s: censuses are not supported in ADTs" name;
    begin match get_concrete_procs_attribute ty.ptyp_attributes with
    | Some procs -> TyADT (name, procs)
    | None ->
      begin match get_at_attribute ty.ptyp_attributes with
      | Some p -> TyAt p
      | None ->
        type_error "Primitive type %s must be annotated with [@at P] or [@procs (P,...)]"
          (Format.asprintf "%a" Pprintast.core_type ty)
      end
    end
  | Ptyp_constr (_, _) | Ptyp_var _ | Ptyp_any ->
    begin match get_at_attribute ty.ptyp_attributes with
    | Some p -> TyAt p
    | None ->
      type_error "Primitive type %s must be annotated with [@at P]"
        (Format.asprintf "%a" Pprintast.core_type ty)
    end
  | Ptyp_arrow (_, param_ty, ret_ty) ->
    let param_choreo_ty = choreo_ty_of_core_type param_ty in
    let ret_choreo_ty = choreo_ty_of_core_type ret_ty in
    let proxy_procs = Option.value (get_via_attribute ty.ptyp_attributes) ~default:[] in
    let eff_set = get_effects_attribute ty.ptyp_attributes in
      TyFun (param_choreo_ty, proxy_procs, eff_set, ret_choreo_ty)
  | Ptyp_tuple param_tys ->
    let param_choreo_tys = List.map choreo_ty_of_core_type param_tys in
    TyTuple param_choreo_tys
  | _ -> type_error "Unsupported type form: %s" (Format.asprintf "%a" Pprintast.core_type ty)

(** [mentioned_procs_of_ty ty] returns the processes mentioned by the type,
    the paper's pn(τ).  As in the paper, an arrow mentions the processes of
    its effects too: calling a function that raises [E(S, C)] involves [C]
    even when neither its parameter nor its result is at [C]. *)
let rec mentioned_procs_of_ty (ty : choreo_ty) : StringSet.t =
  match ty with
  | TyAt p -> StringSet.singleton p
  | TyFun (param, proxy, eff, ret) ->
    let eff_procs = StringSet.of_list (List.concat_map (fun ec -> proc_args_names ec.eff_proc_args) eff) in
    StringSet.(union eff_procs
      (union (mentioned_procs_of_ty param) (union (StringSet.of_list proxy) (mentioned_procs_of_ty ret))))
  | TyTuple tys ->
    List.fold_left (fun acc ty -> StringSet.union acc (mentioned_procs_of_ty ty)) StringSet.empty tys
  | TyADT (_, proc_args) ->
    StringSet.of_list proc_args

(** [eff_subset e1 e2] is [true] when every element of [e1] appears in [e2]. *)
let eff_subset (e1 : eff_call list) (e2 : eff_call list) : bool =
  List.for_all (fun ec -> List.exists (fun ec2 -> compare_eff_call ec ec2 = 0) e2) e1

(** {2 Subtyping}

    Base types are invariant ([Bool@p ≤ Bool@p] only), so subtyping only
    matters for arrows, which may differ in their proxy processes and their
    effect sets.  There are two modes:
    {ul
      {li {b strict} (the default) is the paper's rule: [τ₁ ≤ τ₂] requires
          the two arrows to mention exactly the same processes (pn(τ₁) =
          pn(τ₂)), so only the effect set may grow, and only by effects whose
          processes the arrow already mentions.  This is the system the
          formal results are proved for.}
      {li {b flexible} ([~flexible:true], enabled by [[\@\@\@flexible_subtyping]]
          or the ppx flag [-flexible-subtyping]) also lets a supertype
          mention more processes, so that a function involving [P] and [Q]
          can be used where one involving [P], [Q] and [R] is expected.}}
    [least_common_supertype] and [greatest_common_subtype] are the
    corresponding bounds; in strict mode two arrows have one only when they
    mention the same processes. *)

let rec is_subtype ?(effects_check = true) ?(flexible = false) t1 t2 =
  match t1, t2 with
  | TyAt p1, TyAt p2 -> p1 = p2
  | TyFun (arg1, _, eff1, ret1), TyFun (arg2, _, eff2, ret2) ->
    let pn1 = mentioned_procs_of_ty t1 and pn2 = mentioned_procs_of_ty t2 in
    is_subtype ~effects_check ~flexible arg2 arg1 (* contravariant in arg *)
    && (if flexible then StringSet.subset pn1 pn2 (* processes can only be added *)
        else StringSet.equal pn1 pn2)
    && (not effects_check || eff_subset eff1 eff2) (* effects can only be added *)
    && is_subtype ~effects_check ~flexible ret1 ret2 (* covariant in return *)
  | TyTuple tys1, TyTuple tys2 when List.length tys1 = List.length tys2 ->
    List.for_all2 (is_subtype ~effects_check ~flexible) tys1 tys2
  | TyADT (n1, ps1), TyADT (n2, ps2) -> n1 = n2 && ps1 = ps2  (* ADTs are invariant *)
  | _ -> false

let merge_eff_sets (es1 : eff_set) (es2 : eff_set) ~(union : bool) : eff_set =
  if union then
    List.sort_uniq compare_eff_call (es1 @ es2)
  else
    List.filter (fun ec -> List.exists (fun ec2 -> compare_eff_call ec ec2 = 0) es2) es1

let rec least_common_supertype ?(effects_check = true) ?(flexible = false) t1 t2 =
  match t1, t2 with
  | TyAt p1, TyAt p2 when p1 = p2 -> Some (TyAt p1)
  | TyFun _, TyFun _
    when not flexible
      && not (StringSet.equal (mentioned_procs_of_ty t1) (mentioned_procs_of_ty t2)) -> None
  | TyFun (arg1, ps1, eff1, ret1), TyFun (arg2, ps2, eff2, ret2) ->
    let arg_super = greatest_common_subtype ~effects_check ~flexible arg1 arg2 in
    let ret_super = least_common_supertype ~effects_check ~flexible ret1 ret2 in
    let proxy_super = List.sort_uniq compare (ps1 @ ps2) in
    let eff_super = if effects_check then merge_eff_sets eff1 eff2 ~union:true else [] in
    (match arg_super, ret_super with
    | Some arg_super, Some ret_super -> Some (TyFun (arg_super, proxy_super, eff_super, ret_super))
    | _ -> None)
  | TyTuple tys1, TyTuple tys2 when List.length tys1 = List.length tys2 ->
    let super_tys = List.map2 (least_common_supertype ~effects_check ~flexible) tys1 tys2 in
    if List.for_all Option.is_some super_tys then
      Some (TyTuple (List.map Option.get super_tys))
    else
      None
  | TyADT (n1, ps1), TyADT (n2, ps2) when n1 = n2 && ps1 = ps2 -> Some (TyADT (n1, ps1))
  | _ -> None

and greatest_common_subtype ?(effects_check = true) ?(flexible = false) t1 t2 =
  match t1, t2 with
  | TyAt p1, TyAt p2 when p1 = p2 -> Some (TyAt p1)
  | TyFun _, TyFun _
    when not flexible
      && not (StringSet.equal (mentioned_procs_of_ty t1) (mentioned_procs_of_ty t2)) -> None
  | TyFun (arg1, ps1, eff1, ret1), TyFun (arg2, ps2, eff2, ret2) ->
    let arg_sub = least_common_supertype ~effects_check ~flexible arg1 arg2 in
    let ret_sub = greatest_common_subtype ~effects_check ~flexible ret1 ret2 in
    (* In strict mode both arrows mention the same processes, so the
       intersection below cannot drop one that the result still needs. *)
    let proxy_sub = List.filter (fun p -> List.mem p ps1 && List.mem p ps2) (List.sort_uniq compare (ps1 @ ps2)) in
    let eff_sub = if effects_check then merge_eff_sets eff1 eff2 ~union:false else [] in
    (match arg_sub, ret_sub with
    | Some arg_sub, Some ret_sub -> Some (TyFun (arg_sub, proxy_sub, eff_sub, ret_sub))
    | _ -> None)
  | TyTuple tys1, TyTuple tys2 when List.length tys1 = List.length tys2 ->
    let sub_tys = List.map2 (greatest_common_subtype ~effects_check ~flexible) tys1 tys2 in
    if List.for_all Option.is_some sub_tys then
      Some (TyTuple (List.map Option.get sub_tys))
    else
      None
  | TyADT (n1, ps1), TyADT (n2, ps2) when n1 = n2 && ps1 = ps2 -> Some (TyADT (n1, ps1))
  | _ -> None

(** [latent_effects ty] collects the effect sets of every arrow in [ty]: the
    effects that local OCaml code may raise by calling a value of type [ty],
    or a function it returns or receives.  Used where a choreographic value
    is handed to code the ppx does not see into ([[%at P e]], and the
    application of a local function). *)
let rec latent_effects (ty : choreo_ty) : eff_set =
  match ty with
  | TyAt _ | TyADT _ -> []
  | TyFun (param, _, eff, ret) ->
    List.sort_uniq compare_eff_call (eff @ latent_effects param @ latent_effects ret)
  | TyTuple tys -> List.sort_uniq compare_eff_call (List.concat_map latent_effects tys)

(* ================================================================== *)
(** {1 TC → EPP annotation table} *)
(* ================================================================== *)

(** Type information recorded by the TC pass for consumption by the EPP pass.
    Each variant is keyed on a specific source location in the annotation table. *)
type tc_annot =
  | TCError      of string
    (** Keyed on the expression that produced the error (direct or propagated).
        EPP emits [[%ocaml.error]] nodes for all processes at that location. *)
  | VarProcs     of StringSet.t
    (** Keyed on [Pexp_ident] location.
        Stores [mentioned_procs_of_ty var_ty] so EPP knows which processes own the variable. *)
  | BindTy       of choreo_ty
    (** Keyed on [pvb_expr.pexp_loc] for each let-binding RHS.
        Stores the choreographic type of the RHS so EPP can call [project_pattern]. *)
  | CondOwner    of string
    (** Keyed on [Pexp_ifthenelse] location.
        Stores the owning process of the condition (TC verifies it is [TyAt p]). *)
  | MatchScrut   of choreo_ty
    (** Keyed on [Pexp_match] location (pattern-only match).
        Stores the choreographic type of the scrutinee. *)
  | HandlerScrut of { scrut_ty : choreo_ty; handler_procs : string list }
    (** Keyed on [Pexp_match] location (handler match).
        Stores the scrutinee type and the process scope (= body.mentioned_procs). *)
  | HandlerArgTy of choreo_ty
    (** Keyed on the handler case's [eff_arg_pat.ppat_loc].
        Stores the fully-substituted type of the effect argument, for [project_pattern]. *)

(** The annotation table passed between the TC and EPP passes. *)
type tc_annots = (Location.t, tc_annot) Hashtbl.t
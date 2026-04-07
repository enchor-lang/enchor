(** Projection helpers: pure ppxlib utilities used by {!Choreo_tc}.

    This module has no dependency on choreographic types — it only builds
    and inspects ppxlib AST nodes. *)

open Ppxlib
open Ast_builder.Default
open Choreo_common

(* ------------------------------------------------------------------ *)
(** {1 Name helpers} *)

(** Runtime channel variable name for process [q]: ["proc_q"]. *)
let proc_var (q : string) : string = "proc_" ^ q

(** Projected function name for the [i]-th process: ["f_i"]. *)
let projected_name (f : string) (i : int) : string =
  Printf.sprintf "%s_%d" f i

(* ------------------------------------------------------------------ *)
(** {1 Bottom} *)

(** [bottom ~loc] is the [bottom] identifier — the diverging value emitted
    when a sub-expression does not involve the current participant. *)
let bottom ~loc = evar ~loc "bottom"

(* ------------------------------------------------------------------ *)
(** {1 Merge} *)

(** [merge ~loc e1 e2] reconciles the projections of the two branches of a
    conditional for a participant who does not own the condition.

    The two projections must either both be [bottom] (the process does not
    participate in either branch) or both be [match (branch proc_P) with ...]
    nodes (label-directed selection), in which case their case lists are
    concatenated.

    Any other combination is a choreographic type error at projection time. *)
let merge ~loc (e1 : expression) (e2 : expression) : expression =
  match e1.pexp_desc, e2.pexp_desc with
  | Pexp_ident { txt = Lident "bottom"; _ },
    Pexp_ident { txt = Lident "bottom"; _ } ->
    bottom ~loc
  | Pexp_match (scrutinee1, cases1),
    Pexp_match ({ pexp_desc = Pexp_apply (branch2, _); _ }, cases2)
    when (match scrutinee1.pexp_desc with
          | Pexp_apply ({ pexp_desc = Pexp_ident { txt = Lident "branch"; _ }; _ }, _) -> true
          | _ -> false)
      && (match branch2 with
          | { pexp_desc = Pexp_ident { txt = Lident "branch"; _ }; _ } -> true
          | _ -> false) ->
    (* Both are branch-style matches — merge their case lists. *)
    let non_wildcard = List.filter (fun c ->
      match c.pc_lhs.ppat_desc with Ppat_any -> false | _ -> true) cases1 in
    { e1 with pexp_desc = Pexp_match (scrutinee1, non_wildcard @ cases2) }
  | _ ->
    pexp_extension ~loc (Location.error_extensionf ~loc
      "choreff: cannot merge branches. \
      Hint: add explicit select annotations to guide non-owning participants")

(* ------------------------------------------------------------------ *)
(** {1 Type projection} *)

(** [project_type proc ty] projects the OCaml type [ty] for participant [proc].

    - If [ty] carries [[\@at P]] and [P = proc]: strip the attribute, return the bare type.
    - If [ty] carries [[\@at P]] and [P ≠ proc]: return [bot].
    - If [ty] has no [[\@at]] attribute: return [ty] unchanged. *)
let rec project_type (proc : string) (ty : core_type) : core_type =
  let chor_ty = choreo_ty_of_core_type ty in
  match chor_ty with
  | TyAt p when p = proc ->
    { ty with ptyp_attributes =
        List.filter (fun a -> a.attr_name.txt <> "at") ty.ptyp_attributes }
  | TyAt _ ->
    ptyp_constr ~loc:ty.ptyp_loc { txt = Lident "bot"; loc = ty.ptyp_loc } []
  | TyFun _ ->
    match ty with
    | { ptyp_desc = Ptyp_arrow (lbl, pty, rty); _ } ->
      if StringSet.mem proc (mentioned_procs_of_ty chor_ty) then
        let param_ty' = project_type proc pty in
        let ret_ty' = project_type proc rty in
        ptyp_arrow ~loc:ty.ptyp_loc lbl param_ty' ret_ty'
      else
        ptyp_constr ~loc:ty.ptyp_loc { txt = Lident "bot"; loc = ty.ptyp_loc } []
    | _ -> ty

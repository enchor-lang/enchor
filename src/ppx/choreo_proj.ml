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

let bottom_pattern = Ast_pattern.(pexp_ident (lident (string "bottom")))
let branch_pattern = Ast_pattern.(pexp_match 
  (pexp_apply (pexp_ident (lident (string "branch"))) (no_label (pexp_ident (lident __)) ^:: nil))
  __)
(* let merge_error_pattern = Ast_pattern.(pexp_extension (extension (string "ocaml.error") __)) *)

(** [merge ~loc e1 e2] reconciles the projections of the two branches of a
    conditional for a participant who does not own the condition.

    The two projections must either both be [bottom] (the process does not
    participate in either branch) or both be [match (branch proc_P) with ...]
    nodes (label-directed selection), in which case their case lists are
    concatenated.

    Any other combination is a choreographic type error at projection time. *)
let merge ~loc (e1 : expression) (e2 : expression) : expression =
  (* Both are bottom *)
  Ast_pattern.parse bottom_pattern e1.pexp_loc e1 
    (Ast_pattern.parse bottom_pattern e2.pexp_loc e2 
      (bottom ~loc)
      ~on_error:(fun () -> 

    match e2.pexp_desc with
    | Pexp_extension ({ txt = "ocaml.error"; _ }, _) -> e2
    | _ -> pexp_extension ~loc (Location.error_extensionf ~loc "Choreff: cannot merge branches of different forms.\nHint: add explicit select annotations to guide non-owning participants")))
    ~on_error:(fun () ->
      
  (* Both start with selection from same process *)
  Ast_pattern.parse branch_pattern e1.pexp_loc e1
    (fun proc1 cases1 ->
    Ast_pattern.parse branch_pattern e2.pexp_loc e2
      (fun proc2 cases2 ->
        if proc1 = proc2 then
          let non_wildcard = List.filter (fun c ->
            match c.pc_lhs.ppat_desc with Ppat_any -> false | _ -> true) cases1 in
          pexp_match ~loc (pexp_apply ~loc (evar ~loc "branch") [(Nolabel, evar ~loc proc1)]) (non_wildcard @ cases2)
        else
          pexp_extension ~loc (Location.error_extensionf ~loc "Choreff: cannot merge branches with selection from different processes."))
    ~on_error:(fun () ->
    
    match e2.pexp_desc with
    | Pexp_extension ({ txt = "ocaml.error"; _ }, _) -> e2
    | _ -> pexp_extension ~loc (Location.error_extensionf ~loc "Choreff: cannot merge branches of different forms.\nHint: add explicit select annotations to guide non-owning participants")))

    ~on_error:(fun () ->
      match e1.pexp_desc with
    | Pexp_extension ({ txt = "ocaml.error"; _ }, _) -> e1
    | _ -> pexp_extension ~loc (Location.error_extensionf ~loc "Choreff: cannot merge branches.\nHint: add explicit select annotations to guide non-owning participants")))

(* ------------------------------------------------------------------ *)
(** {1 Type projection} *)

(** [project_type proc ty] projects the OCaml type [ty] for participant [proc]. *)
let rec project_type (proc : string) (ty : core_type) : core_type =
  let chor_ty = choreo_ty_of_core_type ty in
  match chor_ty with
  | TyAt p when p = proc ->
    { ty with ptyp_attributes =
        List.filter (fun a -> a.attr_name.txt <> "at") ty.ptyp_attributes }
  | TyAt _ ->
    ptyp_constr ~loc:ty.ptyp_loc { txt = Lident "bot"; loc = ty.ptyp_loc } []
  | TyFun _ ->
    (match ty with
    | { ptyp_desc = Ptyp_arrow (lbl, pty, rty); _ } ->
      if StringSet.mem proc (mentioned_procs_of_ty chor_ty) then
        let param_ty' = project_type proc pty in
        let ret_ty' = project_type proc rty in
        ptyp_arrow ~loc:ty.ptyp_loc lbl param_ty' ret_ty'
      else
        ptyp_constr ~loc:ty.ptyp_loc { txt = Lident "bot"; loc = ty.ptyp_loc } []
    | _ -> ty)
  | TyTuple _ ->
    match ty with
    | { ptyp_desc = Ptyp_tuple tys; _ } ->
      let projected_tys = List.map (project_type proc) tys in
      if StringSet.mem proc (mentioned_procs_of_ty chor_ty) then
        ptyp_tuple ~loc:ty.ptyp_loc projected_tys
      else
        ptyp_constr ~loc:ty.ptyp_loc { txt = Lident "bot"; loc = ty.ptyp_loc } []
    | _ -> ty

(** [project_pattern proc pat ty] projects the OCaml pattern [pat] for participant [proc],
  based on the choreography type [ty]. *)
let rec project_pattern (proc : string) (pat : pattern) (chor_ty : choreo_ty) : pattern =
  match pat.ppat_desc, chor_ty with
  | _, ty when not (StringSet.mem proc (mentioned_procs_of_ty ty)) -> ppat_any ~loc:pat.ppat_loc
  | Ppat_any, _ -> pat
  | Ppat_var { txt = name; loc }, _ -> ppat_var ~loc:pat.ppat_loc { txt = name; loc }
  | Ppat_tuple pats, TyTuple chor_tys ->
    ppat_tuple ~loc:pat.ppat_loc (List.map2 (project_pattern proc) pats chor_tys)
  | _ -> pat


(** [project_pattern_from_core_ty pat ty] projects the OCaml pattern [pat]
  given the projected type [ty]. *)
let rec project_pattern_from_core_ty (pat : pattern) (ty: core_type) : pattern =
  match pat.ppat_desc, ty.ptyp_desc with
  | _, Ptyp_constr ({ txt = Lident "bot"; _ }, _) -> ppat_any ~loc:pat.ppat_loc
  | Ppat_any, _ -> pat
  | Ppat_var { txt = name; loc }, _ -> ppat_var ~loc:pat.ppat_loc { txt = name; loc }
  | Ppat_tuple pats, Ptyp_tuple tys ->
    ppat_tuple ~loc:pat.ppat_loc (List.map2 (project_pattern_from_core_ty) pats tys)
  | _ -> pat

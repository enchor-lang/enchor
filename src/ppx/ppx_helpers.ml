(** Projection helpers shared by {!Choreo_tc} and {!Choreo_epp}.

    Everything here builds or inspects ppxlib AST nodes.  Naming helpers
    ([proc_var], [projected_name]) and [merge] are purely syntactic, but the
    [project_*] functions are type-directed and so depend on {!Choreo_types}. *)

open Ppxlib
open Ast_builder.Default
open Choreo_types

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
    (match ty with
    | { ptyp_desc = Ptyp_tuple tys; _ } ->
      let projected_tys = List.map (project_type proc) tys in
      if StringSet.mem proc (mentioned_procs_of_ty chor_ty) then
        ptyp_tuple ~loc:ty.ptyp_loc projected_tys
      else
        ptyp_constr ~loc:ty.ptyp_loc { txt = Lident "bot"; loc = ty.ptyp_loc } []
    | _ -> ty)
  | TyADT (adt_name, proc_args) ->
    begin match List.find_index (fun p -> p = proc) proc_args with
    | None ->
      ptyp_constr ~loc:ty.ptyp_loc { txt = Lident "bot"; loc = ty.ptyp_loc } []
    | Some i ->
      ptyp_constr ~loc:ty.ptyp_loc
        { txt = Lident (projected_name adt_name i); loc = ty.ptyp_loc } []
    end

(** [project_pattern proc pat ty] projects the OCaml pattern [pat] for participant [proc],
  based on the choreography type [ty]. *)
let rec project_pattern_opt (adt_defs: adt_def list) (proc : string) (pat : pattern) (chor_ty : choreo_ty) : pattern option =  
  match pat.ppat_desc, chor_ty with
  | _, ty when not (StringSet.mem proc (mentioned_procs_of_ty ty)) -> Some (ppat_any ~loc:pat.ppat_loc)
  | Ppat_any, _ -> Some pat
  | Ppat_var { txt = name; loc }, _ -> Some (ppat_var ~loc:pat.ppat_loc { txt = name; loc })
  | Ppat_tuple pats, TyTuple chor_tys ->
    let projected_pats_opt = List.map2 (project_pattern_opt adt_defs proc) pats chor_tys in
    if List.exists Option.is_none projected_pats_opt then None
    else
      Some (ppat_tuple ~loc:pat.ppat_loc (List.map Option.get projected_pats_opt))
  | Ppat_construct ({ txt = Lident ctor_name; _ }, pat_opt), TyADT (adt_name, proc_args) ->
    begin match List.find_index (fun p -> p = proc) proc_args with
    | None -> Some (ppat_any ~loc:pat.ppat_loc)
    | Some i ->
      let ctor_proj_name = projected_name ctor_name i in

      let adt_def_opt = List.find_opt (fun ad -> ad.adt_name = adt_name) adt_defs in
      if Option.is_none adt_def_opt then None 
      else let adt_def = Option.get adt_def_opt in

      let ctor_def_opt = List.find_opt (fun cd -> cd.ctor_name = ctor_name) adt_def.adt_ctors in
      if Option.is_none ctor_def_opt then None
      else let ctor_def = Option.get ctor_def_opt in
      let subst = List.combine adt_def.adt_proc_params proc_args in

      (match pat_opt, ctor_def.ctor_args with
      | None, [] -> Some (ppat_construct ~loc:pat.ppat_loc { txt = Lident ctor_proj_name; loc = pat.ppat_loc } None)

      | Some (_, pat), [arg_ty] ->
        let pat_proj = project_pattern_opt adt_defs proc pat (subst_procs_in_ty subst arg_ty) in
        (match pat_proj with
        | Some p -> Some (ppat_construct ~loc:pat.ppat_loc { txt = Lident ctor_proj_name; loc = pat.ppat_loc } (Some p))
        | None -> None)

      | Some (_, pat), arg_tys ->
        let pat_proj = project_pattern_opt adt_defs proc pat (TyTuple (List.map (subst_procs_in_ty subst) arg_tys)) in
        (match pat_proj with
        | Some p -> Some (ppat_construct ~loc:pat.ppat_loc { txt = Lident ctor_proj_name; loc = pat.ppat_loc } (Some p))
        | None -> None)

      | _ -> None)
    end
  | _ -> None

let project_pattern ?(adt_defs = []) (proc : string) (pat : pattern) (chor_ty : choreo_ty) : pattern =
  (* Printf.eprintf "Projecting pattern for process %s, adt_defs: %d\n" proc (List.length adt_defs); *)
  match project_pattern_opt adt_defs proc pat chor_ty with
  | Some p -> p
  | None -> ppat_extension ~loc:pat.ppat_loc (Location.error_extensionf ~loc:pat.ppat_loc 
    "Choreff: Pattern does not match the choreographic type %s." (string_of_choreo_ty chor_ty))


(** [project_pattern_from_core_ty pat ty] projects the OCaml pattern [pat]
  given the already-projected type [ty].  Currently unused: call sites project
  patterns from the choreographic type via {!project_pattern} instead. *)

let rec project_pattern_from_core_ty_opt (pat : pattern) (ty: core_type) : pattern option =
  match pat.ppat_desc, ty.ptyp_desc with
  | _, Ptyp_constr ({ txt = Lident "bot"; _ }, _) -> Some (ppat_any ~loc:pat.ppat_loc)
  | Ppat_any, _ -> Some pat
  | Ppat_var { txt = name; loc }, _ -> Some (ppat_var ~loc:pat.ppat_loc { txt = name; loc })
  | Ppat_tuple pats, Ptyp_tuple tys ->
    let projected_pats_opt = List.map2 project_pattern_from_core_ty_opt pats tys in
    if List.exists Option.is_none projected_pats_opt then None
    else
      Some (ppat_tuple ~loc:pat.ppat_loc (List.map Option.get projected_pats_opt))
  (* | Ppat_construct ({ txt = Lident ctor_name; _ }, pat_opt), Ptyp_constr ({ txt = Lident adt_name; _ }, _) 
      when ctor_name = adt_name ->
    begin match pat_opt with
    | None -> Some (ppat_construct ~loc:pat.ppat_loc { txt = Lident ctor_name; loc = pat.ppat_loc } None)
    | Some (_, pat) ->
      let pat_proj = project_pattern_from_core_ty_opt pat ty in
      (match pat_proj with
      | Some p -> Some (ppat_construct ~loc:pat.ppat_loc { txt = Lident ctor_name; loc = pat.ppat_loc } (Some p))
      | None -> None)
    end *)
  | _ -> None

let project_pattern_from_core_ty (pat : pattern) (ty: core_type) : pattern =
  match project_pattern_from_core_ty_opt pat ty with
  | Some p -> p
  | None -> ppat_extension ~loc:pat.ppat_loc (Location.error_extensionf ~loc:pat.ppat_loc 
    "Choreff: Pattern does not match the projected type.")

(* ------------------------------------------------------------------ *)
(** {1 ADT projection helpers} *)

(** The three [make_other_procs_*] helpers below are currently unused.  They
    support a design in which a projected ADT constructor also carries the
    channels of the other participants; {!project_adt_def} as written projects
    only the constructor's data fields and stores no channels. *)

(** [make_other_procs_exp ~loc other_procs] builds the expression representing
    the process channel(s) stored inside a projected ADT constructor.
    - 0 others → [unit]
    - 1 other  → [(evar "proc_Q")]
    - N others → [(tuple [proc_Q; proc_R; ...])] *)
let make_other_procs_exp ~loc (other_procs : string list) : expression =
  match other_procs with
  | []  -> eunit ~loc
  | [q] -> evar ~loc (proc_var q)
  | qs  -> pexp_tuple ~loc (List.map (fun q -> evar ~loc (proc_var q)) qs)

(** [make_other_procs_pat ~loc n] builds the pattern that binds the stored
    process channel(s) in a projected ADT constructor match.
    - 0 others → [None]
    - 1+ others → [Some (ppat_var "__procs")] *)
let make_other_procs_pat ~loc (n_others : int) : pattern option =
  if n_others = 0 then None
  else Some (ppat_var ~loc (Located.mk ~loc "__procs"))

(** [make_other_procs_ty ~loc n] is the OCaml type for the stored process
    channel(s) inside a projected ADT constructor:
    - 0 others → [unit]
    - 1 other  → [process]
    - N others → [(process * process * ...)] *)
let make_other_procs_ty ~loc (n_others : int) : core_type =
  let process_ty = ptyp_constr ~loc (Located.mk ~loc (Lident "process")) [] in
  match n_others with
  | 0 -> ptyp_constr ~loc (Located.mk ~loc (Lident "unit")) []
  | 1 -> process_ty
  | n -> ptyp_tuple ~loc (List.init n (fun _ -> process_ty))

(** [project_adt_def ~loc rec_flag raw_adt_defs] projects a list of
    choreographic ADT definitions to a single [Pstr_type] structure item.
    Each [choreff_adt_def] with N process parameters produces N projected
    type declarations, one per process index. *)
let project_adt_def ~loc (rec_flag : rec_flag)
    (raw_adt_defs : Ast_of_ocaml.choreff_adt_def list) : structure_item =
  let type_decls = List.concat_map (fun (ad : Ast_of_ocaml.choreff_adt_def) ->
    let n = List.length ad.adt_proc_params in
    
    if n = 0 then
      type_error "Choreff: Type definition %s has no process parameters" ad.adt_name;
    if List.length (List.sort_uniq String.compare ad.adt_proc_params) <> n then
      type_error "Choreff: Type definition %s has duplicate process parameters" ad.adt_name;

    List.init n (fun i ->
      let loc = ad.adt_loc in
      let proc_i = List.nth ad.adt_proc_params i in
      let ctors = List.map (fun (cd : Ast_of_ocaml.choreff_ctor_def) ->
        let ctor_mentioned_procs = cd.ctor_arg_types |> List.map (fun t -> mentioned_procs_of_ty (choreo_ty_of_core_type t)) |> List.fold_left StringSet.union StringSet.empty in
        let undeclared_procs = StringSet.filter (fun p -> not (List.mem p ad.adt_proc_params)) ctor_mentioned_procs in
        if not (StringSet.is_empty undeclared_procs) then
          type_error "Choreff: Constructor %s of type %s has un declared process parameters: %s" cd.ctor_name ad.adt_name (StringSet.to_list undeclared_procs |> String.concat ", ");

        let ctor_proj_name = projected_name cd.ctor_name i in
        let param_tys_proj = List.map (project_type proc_i) cd.ctor_arg_types in
        constructor_declaration ~loc
          ~name:(Located.mk ~loc ctor_proj_name)
          ~args:(Pcstr_tuple param_tys_proj)
          ~res:None
      ) ad.adt_ctors in
      type_declaration ~loc
        ~name:(Located.mk ~loc (projected_name ad.adt_name i))
        ~params:[]
        ~cstrs:[]
        ~kind:(Ptype_variant ctors)
        ~private_:Public
        ~manifest:None
    )
  ) raw_adt_defs in
  pstr_type ~loc rec_flag type_decls

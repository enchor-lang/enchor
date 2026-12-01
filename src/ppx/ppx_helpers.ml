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
          (* The paper's merge of two offers requires disjoint label sets: a
             label offered by both branches would always select the first. *)
          let labels cases = List.filter_map (fun c ->
            match c.pc_lhs.ppat_desc with
            | Ppat_constant (Pconst_string (l, _, _)) -> Some l
            | _ -> None) cases in
          let labels2 = labels cases2 in
          (match List.filter (fun l -> List.mem l labels2) (labels non_wildcard) with
           | l :: _ ->
             pexp_extension ~loc (Location.error_extensionf ~loc
               "Choreff: cannot merge branches: both branches select label %S from %s.\nHint: use distinct labels in the two branches"
               l (match String.index_opt proc1 '_' with   (* proc_P -> P *)
                  | Some i -> String.sub proc1 (i + 1) (String.length proc1 - i - 1)
                  | None -> proc1))
           | [] ->
          pexp_match ~loc (pexp_apply ~loc (evar ~loc "branch") [(Nolabel, evar ~loc proc1)]) (non_wildcard @ cases2))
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
      (* Keep the OCaml type arguments: [string result [@procs (C, S)]]
         projects to [string result_0] at [C]. *)
      let type_args = match ty.ptyp_desc with
        | Ptyp_constr (_, args) -> args
        | _ -> []
      in
      ptyp_constr ~loc:ty.ptyp_loc
        { txt = Lident (projected_name adt_name i); loc = ty.ptyp_loc } type_args
    end

(** [project_pattern proc pat ty] projects the OCaml pattern [pat] for participant [proc],
  based on the choreography type [ty]. *)
let rec project_pattern_opt (adt_defs: adt_def list) (proc : string) (pat : pattern) (chor_ty : choreo_ty) : pattern option =  
  match pat.ppat_desc, chor_ty with
  | _, ty when not (StringSet.mem proc (mentioned_procs_of_ty ty)) -> Some (ppat_any ~loc:pat.ppat_loc)
  | Ppat_any, _ -> Some pat
  | Ppat_var { txt = name; loc }, _ -> Some (ppat_var ~loc:pat.ppat_loc { txt = name; loc })
  (* Constants, and [()], are kept at their owner; elsewhere the first case
     above has already replaced them by [_]. *)
  | (Ppat_constant _ | Ppat_construct ({ txt = Lident "()"; _ }, None)), _ -> Some pat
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
  match project_pattern_opt adt_defs proc pat chor_ty with
  | Some p -> p
  | None -> ppat_extension ~loc:pat.ppat_loc (Location.error_extensionf ~loc:pat.ppat_loc 
    "Choreff: Pattern does not match the choreographic type %s." (string_of_choreo_ty chor_ty))


(* ------------------------------------------------------------------ *)
(** {1 ADT projection helpers} *)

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
        ~params:ad.adt_type_params
        ~cstrs:[]
        ~kind:(Ptype_variant ctors)
        ~private_:Public
        ~manifest:None
    )
  ) raw_adt_defs in
  pstr_type ~loc rec_flag type_decls

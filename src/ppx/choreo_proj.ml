(** Choreographic projection: transform a [choreff_def] into per-process OCaml.

    For a choreographic definition

    {[
      let%choreff f (A, B) (n : int [@at A]) : unit [@at A] = body
    ]}

    projection produces one OCaml function per participant, e.g.:

    {[
      let rec f_A (proc_B : process) (n : int) : unit = <A's view of body>
      and     f_B (proc_A : process) (n : bot) : bot = <B's view of body>
    ]}

    The projected functions are mutually recursive ([let rec ... and ...]) because
    choreographic recursion may interleave participants.

    {1 Projection rules (expression level)}

    Each rule takes the current participant [p] and rewrites an expression:

    - [[%at P e]]          → [e]       if [p = P],  else [bottom]
    - [com (P, Q) e]       → [send proc_Q (e); bottom]  if [p = P]
                             [recv proc_P]               if [p = Q]
                             [bottom]                    otherwise
    - [select (P, Q) "l"; rest]
                           → [select proc_Q "l"; <proj rest>]   if [p = P]
                             [(match branch proc_P with "l" -> <proj rest> | ...)]   if [p = Q]
                             [<proj rest>]               otherwise
    - [if cond then t else f]
                           → [if <proj cond> then <proj t> else <proj f>]   if p owns cond
                             [merge (<proj t>) (<proj f>)]                    otherwise
    - [f (procs)]          → [f_i (other_procs)]   if [p = procs[i]]
                             [bottom]              otherwise
*)

open Ppxlib
open Ast_of_ocaml
open Ast_builder.Default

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
(** {1 Merge} *)

(** [merge ~loc e1 e2] reconciles the projections of two branches of a
    conditional for a participant who does not own the condition.
    Both branches must project to [bottom] (neither participates) or both must
    be a [match (branch proc_P) with ...] expression (label selection). *)
let merge ~loc (e1 : expression) (e2 : expression) : expression =
  (* TODO: implement merge.
     For now, raise a PPX error at projection time if merge is needed but
     the branches cannot be reconciled statically. *)
  ignore (e1, e2);
  pexp_extension ~loc (Location.error_extensionf ~loc
    "choreff projection: cannot merge branches — \
     add explicit select/branch annotations to guide non-owning participants")

(* ------------------------------------------------------------------ *)
(** {1 Expression projection} *)

(** [project ~loc proc all_procs expr] projects [expr] for participant [proc].

    [all_procs] is the full process list of the enclosing choreographic definition,
    used for generating channel variable names and projected call indices. *)
let rec project ~loc ~(proc : string) ~(all_procs : string list) (expr : expression) : expression =
  (* 1. [%at P body] *)
  match deconstruct_at_ext expr with
  | Some (p, body) ->
    if p = proc then body else bottom ~loc
  | None ->

  (* 2. com (P, Q) body *)
  match deconstruct_com expr with
  | Some (p, q, body) ->
    let body' = project ~loc ~proc ~all_procs body in
    if proc = p then
      (* send proc_Q body; bottom *)
      esequence ~loc
        [eapply ~loc (evar ~loc "send") [evar ~loc (proc_var q); body']
        ; bottom ~loc]
    else if proc = q then
      (* recv proc_P *)
      eapply ~loc (evar ~loc "recv") [evar ~loc (proc_var p)]
    else
      bottom ~loc
  | None ->

  (* 3. select (P, Q) "lbl" ; rest
         The continuation [rest] is the second arm of a Pexp_sequence. *)
  match expr.pexp_desc with
  | Pexp_sequence (sel, rest) when Option.is_some (deconstruct_select sel) ->
    let (p, q, lbl) = Option.get (deconstruct_select sel) in
    let rest' = project ~loc ~proc ~all_procs rest in
    if proc = p then
      esequence ~loc
        [eapply ~loc (evar ~loc "select")
           [evar ~loc (proc_var q); estring ~loc lbl]
        ; rest']
    else if proc = q then
      pexp_match ~loc
        (eapply ~loc (evar ~loc "branch") [evar ~loc (proc_var p)])
        [ case ~lhs:(ppat_constant ~loc (Pconst_string (lbl, loc, None)))
               ~guard:None
               ~rhs:rest'
        ; case ~lhs:(ppat_any ~loc) ~guard:None
               ~rhs:(eapply ~loc (evar ~loc "failwith")
                       [estring ~loc ("Unexpected label in branch from " ^ p)]) ]
    else
      rest'
  | _ ->

  (* 4. if cond then tb else fb *)
  match expr.pexp_desc with
  | Pexp_ifthenelse (cond, tb, fb_opt) ->
    (* Determine who owns the condition by looking for a [%at P] annotation. *)
    (* TODO: Use type information *)
    let cond_owner = match deconstruct_at_ext cond with
      | Some (p, _) -> Some p
      | None -> None
    in
    let tb'  = project ~loc ~proc ~all_procs tb in
    let fb'  = match fb_opt with
      | Some fb -> project ~loc ~proc ~all_procs fb
      | None    -> eunit ~loc
    in
    if cond_owner = Some proc then
      let cond' = project ~loc ~proc ~all_procs cond in
      pexp_ifthenelse ~loc cond' tb' (Some fb')
    else
      merge ~loc tb' fb'
  | _ ->

  (* 5. Recursive call f (P, Q) → f_i (other_procs) *)
  match expr.pexp_desc with
  | Pexp_apply (f, args) -> begin
      match f.pexp_desc with
      | Pexp_ident { txt = Lident fname; _ } ->
        (* Check if any argument looks like a process list *)
        begin match args with
        | (Nolabel, procs_expr) :: rest_args ->
          begin match proc_tuple procs_expr with
          | Some procs ->
            begin match List.find_index (( = ) proc) procs with
            | Some i ->
              let other_procs = List.filteri (fun j _ -> j <> i) procs in
              let call_args = List.map (fun q -> evar ~loc (proc_var q)) other_procs in
              let rest_args' = List.map (fun (lbl, e) ->
                (lbl, project ~loc ~proc ~all_procs e)) rest_args in
              eapply ~loc (evar ~loc (projected_name fname i)) (call_args @ List.map snd rest_args')
            | None -> bottom ~loc
            end
          | None ->
            (* Regular application — project each argument *)
            let proj_f = project ~loc ~proc ~all_procs f in
            let proj_args = List.map (fun (lbl, e) -> (lbl, project ~loc ~proc ~all_procs e)) args in
            eapply ~loc proj_f (List.map snd proj_args)
          end
        | _ ->
          let proj_f = project ~loc ~proc ~all_procs f in
          let proj_args = List.map (fun (lbl, e) -> (lbl, project ~loc ~proc ~all_procs e)) args in
          eapply ~loc proj_f (List.map snd proj_args)
        end
      | _ ->
        let proj_f = project ~loc ~proc ~all_procs f in
        let proj_args = List.map (fun (lbl, e) -> (lbl, project ~loc ~proc ~all_procs e)) args in
        eapply ~loc proj_f (List.map snd proj_args)
    end
  | _ ->

  (* 6. Structural fallthrough — recurse into sub-expressions *)
  project_structural ~loc ~proc ~all_procs expr

(** [project_structural] handles expression forms not caught by the choreographic
    rules above: [let], [let rec], sequences, tuples, etc. *)
and project_structural ~loc ~proc ~all_procs (expr : expression) : expression =
  match expr.pexp_desc with

  | Pexp_let (rf, bindings, body) ->
    let bindings' = List.map (fun vb ->
      { vb with pvb_expr = project ~loc ~proc ~all_procs vb.pvb_expr }
    ) bindings in
    let body' = project ~loc ~proc ~all_procs body in
    pexp_let ~loc rf bindings' body'

  | Pexp_sequence (e1, e2) ->
    pexp_sequence ~loc
      (project ~loc ~proc ~all_procs e1)
      (project ~loc ~proc ~all_procs e2)

      (* TODO *)
  (* | Pexp_tuple es ->
    pexp_tuple ~loc (List.map (project ~loc ~proc ~all_procs) es)

  | Pexp_constraint (e, ty) ->
    pexp_constraint ~loc (project ~loc ~proc ~all_procs e) ty *)

  | Pexp_function (params, constraint_, Pfunction_body body) ->
    (* Lambda: project the body, leave the parameters alone for now *)
    (* TODO: project per-process lambda parameters and their type annotations *)
    { expr with pexp_desc = Pexp_function (params, constraint_, Pfunction_body (project ~loc ~proc ~all_procs body)) }

  | _ -> 
    (* Leaf expression — leave as-is (e.g. constants, identifiers) *)
    expr

(* ------------------------------------------------------------------ *)
(** {1 Type projection} *)

(** [project_type proc ty] projects the OCaml type [ty] for participant [proc].
    Types carrying [[@at P]] project to the bare type if [P = proc], or to
    [bot] otherwise.  Unannotated types pass through unchanged. *)
let project_type (proc : string) (ty : core_type) : core_type =
  match get_at_attribute ty.ptyp_attributes with
  | Some p when p = proc ->
    (* Strip the [@at P] attribute and return the bare type *)
    { ty with ptyp_attributes =
        List.filter (fun a -> a.attr_name.txt <> "at") ty.ptyp_attributes }
  | Some _ ->
    (* This type belongs to a different process — use [bot] *)
    ptyp_constr ~loc:ty.ptyp_loc { txt = Lident "bot"; loc = ty.ptyp_loc } []
  | None ->
    ty

(* ------------------------------------------------------------------ *)
(** {1 Top-level projection} *)

(** [project_def ~loc def] projects a {!Ast_of_ocaml.choreff_def} into a list
    of OCaml structure items — one [let rec ... and ...] group whose members are
    the per-process projections of the choreographic function. *)
let project_def ~loc (def : choreff_def) : structure_item list =
  let { def_name; def_procs; def_params; def_ret_type; def_ret_proc = _; def_body; _ } = def in
  Printf.eprintf "project_def: projecting definition %s for processes [%s]\n%!"
    def_name (String.concat ", " def_procs);

  (* Build one value_binding per process. *)
  let bindings = List.mapi (fun i proc ->
    Printf.eprintf "project_def: projecting for process %s (index %d)\n%!" proc i;
    let other_procs = List.filteri (fun j _ -> j <> i) def_procs in
    let fname = projected_name def_name i in

    (* Parameters: (proc_Q : process) for each other process, then value params *)
    let proc_params = List.map (fun q ->
      let ty = ptyp_constr ~loc { txt = Lident "process"; loc } [] in
      ppat_constraint ~loc (ppat_var ~loc { txt = proc_var q; loc }) ty
    ) other_procs in

    let val_params = List.map (fun { param_name; param_type; _ } ->
      ppat_constraint ~loc
        (ppat_var ~loc { txt = param_name; loc })
        (project_type proc param_type)
    ) def_params in

    let all_params = proc_params @ val_params in
    let ret_ty = project_type proc def_ret_type in

    (* Project the body for this process. *)
    let body = project ~loc ~proc ~all_procs:def_procs def_body in
    let body_constrained = pexp_constraint ~loc body ret_ty in

    (* Build the function: fun p1 p2 ... -> body *)
    let fn_expr = List.fold_right
      (fun pat acc -> pexp_fun ~loc Nolabel None pat acc)
      all_params body_constrained
    in

    Printf.eprintf "project_def: projected body for process %s:\n%s\n%!"
      proc (Pprintast.string_of_expression fn_expr);

    value_binding ~loc ~pat:(ppat_var ~loc { txt = fname; loc }) ~expr:fn_expr
  ) def_procs in

  [ pstr_value ~loc Recursive bindings ]

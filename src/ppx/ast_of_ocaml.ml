(** Helpers for deconstructing choreographic syntax within the ppxlib AST.

    The surface syntax for [let%choreff] uses two annotation mechanisms:

    {ul
      {li [[@at P]] attributes on types:  [n : int [@at A]]}
      {li [[%at P expr]] extensions on expressions: [[%at A (Int.to_string i)]]}
    }

    and special function-call idioms recognised by name:

    {ul
      {li [com (P, Q) e]              — value communication from P to Q}
      {li [select (P, Q) "lbl"; rest] — label selection from P to Q}
      {li [perform (Eff (P, Q) arg)]  — choreographic effect perform}
    }

    A full [let%choreff] binding looks like:

    {[
      let%choreff f (A, B) (n : int [@at A]) (i : int [@at A]) : unit [@at A] =
        body
    ]}

    Note: this code targets OCaml 5.x / ppxlib 0.37 where functions are
    represented as [Pexp_function (params, constraint, body)] rather than the
    older [Pexp_fun (label, default, pat, body)].
*)

open Ppxlib

exception Parse_error of string
let parse_error fmt = Printf.ksprintf (fun msg -> raise (Parse_error msg)) fmt

(* ------------------------------------------------------------------ *)
(** {1 Attribute helpers} *)

(** [get_at_attribute attrs] searches [attrs] for [[@at P]] where [P] is a
    capitalised constructor name (e.g. [A], [Alice]).
    Returns [Some "A"] on success, [None] if no such attribute is present. *)
let get_at_attribute (attrs : attributes) : string option =
  List.find_map (fun attr ->
    if attr.attr_name.txt = "at" then
      match attr.attr_payload with
      | PStr [{ pstr_desc = Pstr_eval (
          { pexp_desc = Pexp_construct ({ txt = Lident proc; _ }, None); _ }, _); _ }] ->
        Some proc
      | _ -> None
    else None
  ) attrs

let get_via_attribute (attrs : attributes) : string list option =
  List.find_map (fun attr ->
    if attr.attr_name.txt = "via" then
      match attr.attr_payload with
        | PStr [{ pstr_desc = Pstr_eval (e, _); _ }] ->
        let rec extract_procs acc expr =
          match expr.pexp_desc with
          | Pexp_construct ({ txt = Lident "::"; _ }, 
            (Some { pexp_desc = Pexp_tuple 
              ({ pexp_desc = Pexp_construct ({ txt = Lident proc; _ }, None); _}::[e2]); _ })) -> extract_procs (proc::acc) e2
          | Pexp_construct ({ txt = Lident "[]"; _ }, None) -> acc
          | _ -> []
        in
        Some (List.rev (extract_procs [] e))
      | _ -> None
    else None
  ) attrs

let get_procs_attribute (attrs : attributes) : string list option =
  List.find_map (fun attr ->
    if attr.attr_name.txt = "procs" then
      match attr.attr_payload with
      | PStr [{ pstr_desc = Pstr_eval ( { pexp_desc = Pexp_construct ({ txt = Lident proc; _ }, None); _ }, _); _ }] ->
        Some [proc]
      | PStr [{ pstr_desc = Pstr_eval ( { pexp_desc = Pexp_tuple procs; _ }, _); _ }] ->
        Some (List.filter_map (fun e ->
          match e.pexp_desc with
          | Pexp_construct ({ txt = Lident proc; _ }, None) -> Some proc
          | _ -> None) procs)
      | _ -> None
    else None
  ) attrs

(* ------------------------------------------------------------------ *)
(** {1 Extension helpers} *)

(** [deconstruct_at_ext expr] matches [[%at P inner_expr]] and returns
    [Some ("P", inner_expr)], or [None] for any other expression.

    The payload of [[%at P body]] is parsed as the application [P body] when
    [body] is non-empty, or just the constructor [P] for [[%at P ()]] (unit). *)
let deconstruct_at_ext (expr : expression) : (string * expression) option =
  match expr.pexp_desc with
  | Pexp_extension ({ txt = "at"; _ }, PStr [{ pstr_desc = Pstr_eval (inner, _); _ }]) ->
    begin match inner.pexp_desc with
    (* [%at P body]  →  application "P body" *)
    | Pexp_apply
        ( { pexp_desc = Pexp_construct ({ txt = Lident proc; _ }, None); _ }
        , [(Nolabel, body)] ) ->
      Some (proc, body)
    (* [%at P ()]  →  just the constructor "P" with no body; treat body as unit *)
    | Pexp_construct ({ txt = Lident proc; _ }, None) ->
      Some (proc, Ast_builder.Default.eunit ~loc:inner.pexp_loc)
    | Pexp_construct ({ txt = Lident proc; _ }, Some expr) -> Some (proc, expr)
    | _ -> None
    end
  | _  -> 
    match get_at_attribute expr.pexp_attributes with
    | Some proc -> 
      let expr_without_at = { expr with pexp_attributes = List.filter (fun attr -> attr.attr_name.txt <> "at") expr.pexp_attributes } in
      Some (proc, expr_without_at)
    | None -> None

(* ------------------------------------------------------------------ *)
(** {1 Choreographic call helpers} *)

let ident_name (expr : expression) : string option =
  match expr.pexp_desc with
  | Pexp_ident { txt = Lident name; _ } -> Some name
  | _ -> None

(** [proc_tuple expr] returns the list of process names if [expr] is a tuple
    (or single constructor) of constructor identifiers — e.g. [(A, B)].
    ppxlib's internal [Pexp_tuple] carries a plain [expression list]. *)
let proc_tuple (expr : expression) : string list option =
  match expr.pexp_desc with
  | Pexp_tuple elems ->
    let names = List.filter_map (fun e ->
      match e.pexp_desc with
      | Pexp_construct ({ txt = Lident p; _ }, None) -> Some p
      | _ -> None
    ) elems in
    if List.length names = List.length elems then Some names else None
  | Pexp_construct ({ txt = Lident p; _ }, None) -> Some [p]
  | _ -> None

(** [deconstruct_com expr] matches [com (P, Q) body] → [Some (P, Q, body)]. *)
let deconstruct_com (expr : expression) : (string * string * (arg_label * expression) list) option =
  match expr.pexp_desc with
  | Pexp_apply (f, (Nolabel, procs_expr)::args) ->
    begin match ident_name f, proc_tuple procs_expr with
    | Some "com", Some [p; q] -> Some (p, q, args)
    | _ -> None
    end
  | _ -> None

(** [deconstruct_select expr] matches [select (P, Q) "label"] → [Some (P, Q, lbl)].
    The continuation is a separate sequence expression handled by the caller. *)
let deconstruct_select (expr : expression) : (string * string * string) option =
  match expr.pexp_desc with
  | Pexp_apply (f, [(Nolabel, procs_expr); (Nolabel, lbl_expr)]) ->
    begin match ident_name f, proc_tuple procs_expr with
    | Some "select", Some [p; q] ->
      begin match lbl_expr.pexp_desc with
      | Pexp_constant (Pconst_string (lbl, _, _)) -> Some (p, q, lbl)
      | _ -> None
      end
    | _ -> None
    end
  | _ -> None

(** [deconstruct_toplevel_fun expr] matches [[fun] (P...) (args...)] → [Some ([fun], (P...), args...)]. *)
let deconstruct_toplevel_fun (expr : expression) : (string * string list * (arg_label * expression) list) option =
  match expr.pexp_desc with
  | Pexp_apply (f, (Nolabel, procs_expr)::args) ->
    begin match ident_name f, proc_tuple procs_expr with
    | Some fun_name, Some procs -> Some (fun_name, procs, args)
    | _ -> None
    end
  | _ -> None

(** [deconstruct_perform expr] matches [perform (Eff (P, Q) args)] →
    [Some (("Eff", ["P"; "Q"]), args)].  Also handles single-process effects. *)
let deconstruct_perform (expr : expression) : ((string * string list) * expression list) option =
  match expr.pexp_desc with
  | Pexp_apply (f, [(Nolabel, eff_app)]) when ident_name f = Some "perform" ->
    Printf.eprintf "Found perform: %s\n" (Pprintast.string_of_expression eff_app);
    begin match eff_app.pexp_desc with
    (* Multi-process: (Eff (procs)) arg  where procs is a tuple/constructor *)
    | Pexp_apply (
        { pexp_desc = Pexp_construct ({ txt = Lident eff_name; _ }, Some procs_exp);_ },
        [(Nolabel, args_expr)]) ->
      let args = match args_expr.pexp_desc with
        | Pexp_tuple arg_list -> arg_list
        | _ -> [args_expr]
      in
      begin match proc_tuple procs_exp with
      | Some procs -> Some ((eff_name, procs), args)
      | None -> None
      end
    | _ -> None
    end
  | _ -> None

(* ------------------------------------------------------------------ *)
(** {1 Top-level Choreff deconstruction} *)

type choreff_param = {
  param_name : string;
  param_type : core_type;       (** OCaml type, possibly carrying [[@at P]] *)
  param_proc : string option;   (** Process annotation [P], extracted from [[@at P]] *)
}

type choreff_def = {
  def_name     : string;
  def_procs    : string list;         (** E.g. [["A"; "B"]] *)
  def_params   : choreff_param list;
  def_ret_type : core_type;
  def_ret_proc : string option;
  def_body     : expression;
  def_loc      : location;
}

type choreff_effect_def = {
  effect_name : string;
  effect_procs : string list;
  effect_arg_types : core_type list;
  effect_ret_type : core_type;
  effect_loc : location;
}

(* [extract_procs_from_param param] returns Some procs if [param] looks like
   a process-name tuple (A, B).  ppxlib's Ppat_tuple is a plain pattern list. *)
let extract_procs_from_param (param : function_param) : string list option =
  match param.pparam_desc with
  | Pparam_val (Nolabel, None, pat) ->
    begin match pat.ppat_desc with
    | Ppat_tuple elems ->
      let names = List.filter_map (fun p ->
        match p.ppat_desc with
        | Ppat_var { txt; _ } -> Some txt
        | Ppat_construct ({ txt = Lident txt; _ }, None) -> Some txt
        | _ -> None
      ) elems in
      if List.length names = List.length elems then Some names else None
    | Ppat_var { txt; _ } -> Some [txt]
    | Ppat_construct ({ txt = Lident txt; _ }, None) -> Some [txt]
    | _ -> None
    end
  | _ -> None

(** [param_to_choreff_param p] converts a single value [function_param] to a
    {!choreff_param}.  Raises {!Parse_error} for unsupported patterns. *)
let param_to_choreff_param (param : function_param) : choreff_param =
  match param.pparam_desc with
  | Pparam_val (Nolabel, None, pat) ->
    begin match pat.ppat_desc with
    (* (n : ty)  — constrained pattern carries the type annotation *)
    | Ppat_constraint ({ ppat_desc = Ppat_var { txt = name; _ }; _ }, ty) ->
      { param_name = name; param_type = ty; param_proc = get_at_attribute ty.ptyp_attributes }
    (* plain n   — no type annotation *)
    | Ppat_var { txt = name; _ } ->
      let any_ty = Ast_builder.Default.ptyp_any ~loc:pat.ppat_loc in
      { param_name = name; param_type = any_ty; param_proc = None }
    | _ ->
      raise (Parse_error "Choreff: unsupported parameter pattern (only plain or constrained variable patterns are supported)")
    end
  | _ ->
    raise (Parse_error "Choreff: only unlabelled value parameters are supported")

(* [vb_to_choreff_def loc vb] converts a single [value_binding] to a
   [choreff_def].  [loc] is the enclosing structure item location. *)
let vb_to_choreff_def (loc : location) (vb : value_binding) : choreff_def =
  let def_name = match vb.pvb_pat.ppat_desc with
    | Ppat_var { txt; _ } -> txt
    | _ -> raise (Parse_error "Choreff: expected a plain function name")
  in
  (* In OCaml 5.x, [fun p1 p2 ... -> body] is [Pexp_function ([p1;p2;...], None, Pfunction_body body)] *)
  let (params, constr, body_with_ret) = match vb.pvb_expr.pexp_desc with
    | Pexp_function (params, constr, Pfunction_body body) -> (params, constr, body)
    | _ -> raise (Parse_error "Choreff: expected a function expression")
  in
  (* First parameter must be the process-list tuple (A, B) *)
  let (proc_param, rest_params) = match params with
    | [] -> raise (Parse_error "Choreff: missing process-list parameter, e.g. (A, B)")
    | first :: rest -> (first, rest)
  in
  let def_procs = match extract_procs_from_param proc_param with
    | Some ps -> ps
    | None -> raise (Parse_error "Choreff: first parameter must be a process-name tuple, e.g. (A, B)")
  in
  (* The body may be wrapped in a return-type constraint from the [pvb_constraint] field
     or from a [Pexp_constraint] node at the top of the body. *)
  let (def_ret_type, def_ret_proc, def_body) =
    match body_with_ret.pexp_desc with
    | Pexp_constraint (body, ret_ty) ->
      (ret_ty, get_at_attribute ret_ty.ptyp_attributes, body)
    | _ ->
      match constr with
      | Some (Pconstraint ret_ty) ->
        (ret_ty, get_at_attribute ret_ty.ptyp_attributes, body_with_ret)
      | _ ->
        raise (Parse_error "Choreff: missing return type annotation, expected syntax like `let%choreff f (A, B) (x : int [@at A]) : int [@at A] = body`")
  in
  let def_params = List.map param_to_choreff_param rest_params in
  { def_name; def_procs; def_params; def_ret_type; def_ret_proc; def_body; def_loc = loc }

(** [deconstruct_let_choreff stri] parses the payload of [let%choreff ...] and
    returns a {!choreff_def}.  Raises {!Parse_error} on malformed input.

    Expected shape (OCaml 5.x):
    {[
      Pstr_value (_, [{ pvb_expr = Pexp_function ([proc_param; ...], None,
                          Pfunction_body body); ... }])
    ]}
*)
let deconstruct_let_choreff (stri : structure_item) : choreff_def =
  match stri.pstr_desc with
  | Pstr_value (_, [vb]) -> vb_to_choreff_def stri.pstr_loc vb
  | Pstr_value (_, []) -> raise (Parse_error "Choreff: empty binding group")
  | Pstr_value (_, _) -> raise (Parse_error "Choreff: use deconstruct_let_choreff_group for multiple bindings")
  | _ -> raise (Parse_error "Choreff: expected a value binding")

(** [deconstruct_let_choreff_group stri] parses the payload of
    [let%choreff (rec)? f ... (and g ...)*] and returns the list of
    {!choreff_def} values — one per binding.
    Raises {!Parse_error} on malformed input. *)
let deconstruct_let_choreff_group (stri : structure_item) : rec_flag * choreff_def list =
  match stri.pstr_desc with
  | Pstr_value (_, []) -> raise (Parse_error "Choreff: empty binding group")
  | Pstr_value (flag, bindings) ->
    (flag, List.map (vb_to_choreff_def stri.pstr_loc) bindings)
  | _ -> raise (Parse_error "Choreff: expected a value binding")

(* ------------------------------------------------------------------ *)
(** {1 Module-level [%%choreff] deconstruction} *)

(** An item inside a [[%%choreff ...]] block: either a choreographic
    let-group or a non-choreographic item that is passed through verbatim. *)
type choreff_item =
  | ChoreffDefs of rec_flag * choreff_def list
    (** A [let (rec)? f ... (and g ...)*] group, fully deconstructed. *)
  | ChoreffEffectDefs of choreff_effect_def list
    (** A [type _ Effect.t += Eff : (arg_ty [@at P]) -> (ret_ty [@at P]) t [@@procs P]] effect definition. *)
  | ChoreffPassthrough of structure_item
    (** Anything else — type definitions, open statements, etc. — emitted
        verbatim into the output. *)
    (* TODO: implement other variants *)

(** [deconstruct_choreff_module items] classifies each structure item in the
    [[%%choreff ...]] payload as either a {!ChoreffDefs} group or a
    {!ChoreffPassthrough}.  Raises {!Parse_error} on malformed let-bindings. *)
let deconstruct_choreff_module (items : structure_item list) : choreff_item list =
  List.map (fun item ->
    match item.pstr_desc with
    | Pstr_value (_, []) ->
      raise (Parse_error "Choreff: empty value binding group")

    (* Let bindings *)
    | Pstr_value (flag, bindings) ->
      ChoreffDefs (flag, List.map (vb_to_choreff_def item.pstr_loc) bindings)

    (* Effect definitions *)
    | Pstr_typext {
        ptyext_path = { txt = Ldot (Lident "Effect", "t"); _ };
        ptyext_constructors = ext_cstrs;
        _
      } ->
      let effdefs = List.map (fun cstr ->
        match cstr.pext_kind with
        | Pext_decl ([], args, ret_ty_opt) ->
          begin match args, ret_ty_opt with
          | Pcstr_tuple arg_tys, Some { ptyp_desc = Ptyp_constr(_, [ret_ty]); _ } -> 
            let procs = match get_procs_attribute cstr.pext_attributes with
              | Some ps -> ps
              | None -> parse_error "Choreff: effect definition %s missing process parameters\nHint: annotate with [@@procs (P1, P2, ...)]" cstr.pext_name.txt
            in
            {
              effect_name = cstr.pext_name.txt;
              effect_procs = procs;
              effect_arg_types = arg_tys;
              effect_ret_type = ret_ty;
              effect_loc = cstr.pext_loc;
            }
          | _ -> parse_error "Choreff: effect constructor %s must have both argument and return type" cstr.pext_name.txt
          end
        | _ -> raise (Parse_error "Choreff: expected an effect constructor declaration")
      ) ext_cstrs in
      ChoreffEffectDefs effdefs
    | _ ->
      ChoreffPassthrough item
  ) items

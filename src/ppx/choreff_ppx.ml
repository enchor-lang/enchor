(** PPX entry point for choreographic extensions.

    Two surface syntaxes are supported, both handled by a single ppxlib
    extension registered under the name ["choreff"]:

    {ul
      {li [let%choreff (rec)? f (Procs) params : ret = body]
          (and [g ...])* — one or more mutually-defined bindings.
          The payload contains a single [Pstr_value] item.}
      {li [[%%choreff let f ... let g ... type t = ... ]] — a module-level
          block mixing choreographic let-groups and ordinary definitions.
          The payload may contain many [structure_item]s.}}

    Both cases share the same pipeline:
      0. {!strip_merlin_attributes} — drop the attributes that Merlin's parser
         (used by editors through ocamllsp) adds, so that the block is
         checked as the compiler would parse it.
      1. {!Ast_of_ocaml.deconstruct_choreff_module} — classify each structure
         item as a choreographic let-group, effect definition, ADT definition,
         or a passthrough item.
      2. {!Choreo_tc.typecheck_module} — walk the items left to right,
         typechecking and projecting each one against the definitions that
         precede it (a [let rec] group additionally sees itself), so scoping
         matches OCaml's own.
      3. Wrap the resulting [structure_item list] in [include struct ... end]
         so the expander (which must return a single [structure_item]) can
         emit many bindings.

    Optional leading attributes in the block, in any order, apply to every
    definition in it: [[@@@effects_check]] turns on effect checking, and
    [[@@@flexible_subtyping]] the flexible subtyping of
    {!Choreo_types.is_subtype} (also the default for every block under the
    ppx flag [-flexible-subtyping]). *)

open Ppxlib

(** Wrap [items] in [include struct items end] so the expander,
    which must return a single [structure_item], can produce many bindings. *)
let wrap_in_include ~loc items =
  Ast_builder.Default.pstr_include ~loc
    { pincl_mod = Ast_builder.Default.pmod_structure ~loc items
    ; pincl_loc = loc
    ; pincl_attributes = [] }

(** Removes [merlin.*] attributes everywhere in [items].  Merlin's parser, which
    ocamllsp uses to check files in an editor, attaches some to the AST (for
    example [merlin.loc] on a parenthesized expression); the compiler's parser
    never does.  The ppx rejects attributes it does not know, so without this
    an editor would report errors that [dune build] does not. *)
let strip_merlin_attributes (items : structure_item list) : structure_item list =
  let is_merlin attr =
    String.length attr.attr_name.txt >= 7 && String.sub attr.attr_name.txt 0 7 = "merlin."
  in
  let mapper =
    object
      inherit Ast_traverse.map as super
      method! attributes attrs = super#attributes (List.filter (fun a -> not (is_merlin a)) attrs)
    end
  in
  mapper#structure items

(** Set by the ppx flag [-flexible-subtyping]: the subtyping mode of every
    block that does not itself say [[@@@flexible_subtyping]]. *)
let flexible_subtyping_default = ref false

let () =
  Driver.add_arg "-flexible-subtyping" (Arg.Set flexible_subtyping_default)
    ~doc:" Let a function type be a subtype of one that involves more \
          processes (default: the paper's subtyping, where both involve the \
          same processes)"

(** Common expander: receives the list of [structure_item]s in the extension
    payload (either from [let%choreff] or [[%%choreff ...]]) and returns a
    single [structure_item] containing the projected bindings. *)
let expand_choreff ~ctxt (items : structure_item list) : structure_item =
  let loc = Expansion_context.Extension.extension_point_loc ctxt in
  let error msg =
    Ast_builder.Default.pstr_extension ~loc
      (Location.error_extensionf ~loc "%s" msg) []
  in
  let items = strip_merlin_attributes items in
  (* Read the optional leading block attributes, in any order. *)
  let rec block_settings ((effects_check, flexible) as acc) items =
    match items with
    | { pstr_desc = Pstr_attribute { attr_name = { txt = "effects_check"; _ }; _ }; _ }
      :: rest -> block_settings (true, flexible) rest
    | { pstr_desc = Pstr_attribute { attr_name = { txt = "flexible_subtyping"; _ }; _ }; _ }
      :: rest -> block_settings (effects_check, true) rest
    | _ -> (acc, items)
  in
  let (effects_check, flexible_subtyping), items =
    block_settings (false, !flexible_subtyping_default) items
  in
  match Ast_of_ocaml.deconstruct_choreff_module items with
  | exception Ast_of_ocaml.Parse_error msg -> error msg
  | choreff_items ->
    match Choreo_tc.typecheck_module ~loc ~effects_check ~flexible_subtyping choreff_items with
    | exception Choreo_types.Type_error msg -> error msg
    | output -> wrap_in_include ~loc output

let choreff_extension =
  Extension.V3.declare
    "choreff"
    Extension.Context.structure_item
    Ast_pattern.(pstr __)
    expand_choreff

let () =
  Driver.register_transformation
    ~rules:[ Context_free.Rule.extension choreff_extension ]
    "choreff_ppx"

(** PPX entry point for [let%choreff].

    Pipeline:
      1. {!Ast_of_ocaml.deconstruct_let_choreff} — parse payload into a {!Ast_of_ocaml.choreff_def}
      2. {!Choreo_tc.typecheck_def}              — validate choreographic constraints
      3. {!Choreo_proj.project_def}              — project per-process; returns multiple structure items
         wrapped in [include struct ... end] so the expander returns a single [structure_item].
*)

open Ppxlib

(** Wrap a list of structure items in [include struct items end] so the ppxlib
    expander, which must return a single [structure_item], can produce many bindings. *)
let wrap_in_include ~loc items =
  Ast_builder.Default.pstr_include ~loc
    { pincl_mod = Ast_builder.Default.pmod_structure ~loc items
    ; pincl_loc = loc
    ; pincl_attributes = [] }

let expand_choreff ~ctxt (stri : structure_item) : structure_item =
  let loc = Expansion_context.Extension.extension_point_loc ctxt in
  match Ast_of_ocaml.deconstruct_let_choreff stri with
  | exception Ast_of_ocaml.Parse_error msg ->
    Ast_builder.Default.pstr_extension ~loc
      (Location.error_extensionf ~loc "%s" msg) []
  | def ->
    match Choreo_tc.typecheck_def def with
    | exception Choreo_tc.Type_error msg ->
      Ast_builder.Default.pstr_extension ~loc
        (Location.error_extensionf ~loc "%s" msg) []
    | () ->
      Printf.eprintf "expand_choreff: typechecking succeeded, proceeding to projection\n%!";
      wrap_in_include ~loc (Choreo_proj.project_def ~loc def)

let my_extension =
  Extension.V3.declare
    "choreff"
    Extension.Context.structure_item
    Ast_pattern.(pstr (__ ^:: nil))
    expand_choreff

let () = Driver.register_transformation ~rules:[Context_free.Rule.extension my_extension] "choreff_ppx"

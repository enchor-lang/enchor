(* choreff-epp — prints the endpoint projection of Choreff code.

     choreff-epp FILE...              each file with its [%%choreff] blocks
                                      replaced by their projections
     choreff-epp -o OUT FILE...       the same, written to OUT
     choreff-epp --errors FILE...     only the ppx's errors and warnings

   Run it from the repository root with [dune exec choreff-epp -- FILE...].
   The files are not compiled, and need no dune stanza of their own.

   The projection is printed as OCaml source, exactly what the compiler sees
   after the ppx runs (as with [dune describe pp], minus its ppx-context
   header).  The ppx reports errors by embedding [%ocaml.error "..."] nodes in
   its output and warnings as [@@@ocaml.ppwarning "..."] attributes; [--errors]
   lists both, with their source positions, in source order.  The test suites
   under tests/ snapshot both kinds of output.

   A syntax error, or an error that aborts the ppx, is reported with its
   location instead of the file's output.  The exit status is 1 if any file
   has an error (not just a warning), and 2 for a usage error. *)

open Ppxlib

let parse file =
  let ic = open_in_bin file in
  Fun.protect ~finally:(fun () -> close_in ic) @@ fun () ->
  let lexbuf = Lexing.from_channel ic in
  Lexing.set_filename lexbuf file;
  Parse.implementation lexbuf

(* Payload of an [ocaml.error] / [ocaml.ppwarning] node: a string constant. *)
let message_of_payload = function
  | PStr [ { pstr_desc = Pstr_eval ({ pexp_desc = Pexp_constant (Pconst_string (s, _, _)); _ }, _); _ } ] -> s
  | _ -> "<unrecognised payload>"

(* The definition a projected binding [f_i] comes from: [f]. *)
let def_name_of_binding (vb : value_binding) =
  match vb.pvb_pat.ppat_desc with
  | Ppat_var { txt; _ } | Ppat_constraint ({ ppat_desc = Ppat_var { txt; _ }; _ }, _) -> (
      match String.rindex_opt txt '_' with
      | Some i when i > 0 && int_of_string_opt (String.sub txt (i + 1) (String.length txt - i - 1)) <> None ->
          Some (String.sub txt 0 i)
      | _ -> Some txt)
  | _ -> None

(* Every diagnostic in [str] as (definition, location, kind, message).  The
   definition is the outermost binding the node occurs in, so an error that
   leaked from one definition into another shows up under the wrong name.
   A definition's error appears once per participant; duplicates are merged. *)
let diagnostics (str : structure) =
  let collector =
    object
      inherit [string option * (string option * Location.t * string * string) list] Ast_traverse.fold as super

      method! value_binding vb ((def, _) as acc) =
        match def with
        | Some _ -> super#value_binding vb acc
        | None ->
            let _, ds = super#value_binding vb (def_name_of_binding vb, snd acc) in
            (None, ds)

      method! extension ((name, payload) as ext) acc =
        let def, ds = super#extension ext acc in
        if name.txt = "ocaml.error" then (def, (def, name.loc, "Error", message_of_payload payload) :: ds)
        else (def, ds)

      method! attribute attr acc =
        let def, ds = super#attribute attr acc in
        if attr.attr_name.txt = "ocaml.ppwarning" then
          (def, (def, attr.attr_loc, "Warning", message_of_payload attr.attr_payload) :: ds)
        else (def, ds)
    end
  in
  snd (collector#structure str (None, []))
  |> List.sort_uniq (fun (d1, l1, _, m1) (d2, l2, _, m2) ->
         compare (l1.loc_start.pos_cnum, d1, m1) (l2.loc_start.pos_cnum, d2, m2))

let string_of_diagnostic (def, loc, kind, msg) =
  let line = loc.loc_start.pos_lnum and col = loc.loc_start.pos_cnum - loc.loc_start.pos_bol in
  let msg = String.concat "\n    " (String.split_on_char '\n' msg) in
  let where = match def with Some d -> Printf.sprintf " (in %s)" d | None -> "" in
  Printf.sprintf "  line %d, column %d%s: %s: %s" line col where kind msg

let usage = "Usage: choreff-epp [--errors] [-o OUT] FILE..."

let () =
  let errors_only = ref false and out = ref "" and files = ref [] in
  Arg.parse
    [ ("--errors", Arg.Set errors_only, " print only the ppx's errors and warnings");
      ("-o", Arg.Set_string out, "OUT write the output to OUT instead of stdout") ]
    (fun f -> files := f :: !files)
    usage;
  if !files = [] then (prerr_endline usage; exit 2);
  let oc = if !out = "" then stdout else open_out !out in
  let ppf = Format.formatter_of_out_channel oc in
  let failed = ref false in
  List.iter
    (fun file ->
      match Driver.map_structure (parse file) with
      | exception Sys_error msg -> prerr_endline msg; exit 2
      | exception exn -> (
          (* Syntax errors (Syntaxerr.Error) and errors raised by the ppx
             (Location.Error), printed as the compiler prints them. *)
          match Ocaml_common.Location.error_of_exn exn with
          | Some (`Ok report) ->
              failed := true;
              Format.fprintf ppf "=== %s@.%a@?" (Filename.basename file)
                Ocaml_common.Location.print_report report
          | Some `Already_displayed | None -> raise exn)
      | str when !errors_only -> (
          Format.fprintf ppf "=== %s@." (Filename.basename file);
          match diagnostics str with
          | [] -> Format.fprintf ppf "  (no diagnostics)@."
          | ds ->
              if List.exists (fun (_, _, kind, _) -> kind = "Error") ds then failed := true;
              List.iter (fun d -> Format.fprintf ppf "%s@." (string_of_diagnostic d)) ds)
      | str ->
          if List.exists (fun (_, _, kind, _) -> kind = "Error") (diagnostics str) then
            failed := true;
          (* Print with the compiler's own printer, after migrating to its AST:
             ppxlib's AST predates OCaml 5.3 effect patterns. *)
          Format.fprintf ppf "(* === %s *)@.%a@." (Filename.basename file)
            Ocaml_common.Pprintast.structure
            (Ppxlib_ast.Selected_ast.To_ocaml.copy_structure str))
    (List.rev !files);
  Format.pp_print_flush ppf ();
  if oc != stdout then close_out oc;
  if !failed then exit 1

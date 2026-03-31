let () =
  let usage = "usage: choreff <input.chor> <output.ml>" in
  let input_file, output_file =
    match Array.length Sys.argv with
    | 3 -> Sys.argv.(1), Sys.argv.(2)
    | _ -> prerr_endline usage; exit 1
  in
  let ic = open_in input_file in
  let lexbuf = Lexing.from_channel ic in
  Lexing.set_filename lexbuf input_file;
  let program =
    (try
      let p = Parser.program Lexer.token lexbuf in
      close_in ic; p
    with
    | Lexer.Lexer_error msg ->
        let pos = lexbuf.Lexing.lex_curr_p in
        Printf.eprintf "%s:%d:%d: lexer error: %s\n"
          input_file pos.Lexing.pos_lnum
          (pos.Lexing.pos_cnum - pos.Lexing.pos_bol) msg;
        exit 1
    | Parser.Error ->
        let pos = lexbuf.Lexing.lex_curr_p in
        Printf.eprintf "%s:%d:%d: parse error\n"
          input_file pos.Lexing.pos_lnum
          (pos.Lexing.pos_cnum - pos.Lexing.pos_bol);
        exit 1)
  in
  let typed_program =
    (try Typecheck.typecheck_program program
    with Typecheck.Type_error msg ->
      Printf.eprintf "%s: type error: %s\n" input_file msg;
      exit 1)
  in
  let network_program =
    (try Projection.project_program typed_program
    with Projection.Projection_error msg ->
      Printf.eprintf "%s: projection error: %s\n" input_file msg;
      exit 1)
  in
  let output = Codegen.emit_toplevels network_program in
  let oc = open_out output_file in
  output_string oc output;
  close_out oc

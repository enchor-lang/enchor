let () =
  let filename =
    if Array.length Sys.argv > 1 then Sys.argv.(1)
    else (prerr_endline "usage: choreff <file>"; exit 1)
  in
  let ic = open_in filename in
  let lexbuf = Lexing.from_channel ic in
  Lexing.set_filename lexbuf filename;
  (try
    let program = Parser.program Lexer.token lexbuf in
    close_in ic;
    print_endline (Codegen.emit program)
  with
  | Lexer.Lexer_error msg ->
      let pos = lexbuf.Lexing.lex_curr_p in
      Printf.eprintf "%s:%d:%d: lexer error: %s\n"
        filename pos.Lexing.pos_lnum
        (pos.Lexing.pos_cnum - pos.Lexing.pos_bol) msg;
      exit 1
  | Parser.Error ->
      let pos = lexbuf.Lexing.lex_curr_p in
      Printf.eprintf "%s:%d:%d: parse error\n"
        filename pos.Lexing.pos_lnum
        (pos.Lexing.pos_cnum - pos.Lexing.pos_bol);
      exit 1)

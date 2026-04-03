{
  open Parser

  exception Lexer_error of string
}

let whitespace = [' ' '\t' '\r']+
let newline    = '\n'
let digit      = ['0'-'9']
let alpha      = ['a'-'z' 'A'-'Z' '_']
let ident      = ['a'-'z' '_'] (alpha | digit)*
let cap_ident  = ['A'-'Z'] (alpha | digit)*
let int_lit    = '-'? digit+

rule token = parse
  | whitespace  { token lexbuf }
  | newline     { Lexing.new_line lexbuf; token lexbuf }
  | "//"        { line_comment lexbuf }

  | int_lit     { INT (int_of_string (Lexing.lexeme lexbuf)) }
  | "true"      { BOOL true }
  | "false"     { BOOL false }
  | '"' { read_string (Buffer.create 17) lexbuf }

  | "fun"       { FN }
  | "let"       { LET }
  | "in"        { IN }
  | "if"        { IF }
  | "then"      { THEN }
  | "else"      { ELSE }
  | "com"       { COM }
  | "select"    { SELECT }
  | "try"       { TRY }
  | "with"      { WITH }
  | "perform"   { PERFORM }
  | "effect"    { EFFECT }
  | "multishot" { MULTISHOT }

  | "+"         { PLUS }
  | "-"         { MINUS }
  | "*"         { STAR }
  | "/"         { SLASH }
  | "%"         { PERCENT }
  | "<"         { LTS }
  | ">"         { GTS }
  | "<="        { LTE }
  | ">="        { GTE }
  | "<>"        { NEQ }
  | "->"        { ARROW }
  | "=>"        { FAT_ARROW }
  | "="         { EQ }
  | "&&"        { AND }
  | "||"        { OR }
  | "not"       { NOT }
  | "("         { LPAREN }
  | ")"         { RPAREN }
  | "["         { LBRACKET }
  | "]"         { RBRACKET }
  | "{"         { LBRACE }
  | "}"         { RBRACE }
  | ","         { COMMA }
  | "."         { DOT }
  | ":"         { COLON }
  | ";"         { SEMICOLON }
  | "@"         { AT }
  | "|"         { BAR }

  | "unit"      { TUNIT }
  | "int"       { TINT }
  | "bool"      { TBOOL }
  | "string"    { TSTRING }

  | ident       { IDENT (Lexing.lexeme lexbuf) }
  | cap_ident   { CAP_IDENT (Lexing.lexeme lexbuf) }
  | eof         { EOF }
  | _ as c      { raise (Lexer_error (Printf.sprintf "unexpected character: %c" c)) }

and line_comment = parse
  | newline  { Lexing.new_line lexbuf; token lexbuf }
  | eof      { EOF }
  | _        { line_comment lexbuf }

and read_string buf =
  parse
  | '"'       { STRING (Buffer.contents buf) }
  | '\\' '/'  { Buffer.add_string buf "/"; read_string buf lexbuf }
  | '\\' '\\' { Buffer.add_string buf "\\\\"; read_string buf lexbuf }
  | '\\' 'b'  { Buffer.add_string buf "\\b"; read_string buf lexbuf }
  | '\\' 'f'  { Buffer.add_string buf "\\012"; read_string buf lexbuf }
  | '\\' 'n'  { Buffer.add_string buf "\\n"; read_string buf lexbuf }
  | '\\' 'r'  { Buffer.add_string buf "\\r"; read_string buf lexbuf }
  | '\\' 't'  { Buffer.add_string buf "\\t"; read_string buf lexbuf }
  | '\\' '"'  { Buffer.add_string buf "\\\""; read_string buf lexbuf }
  | [^ '"' '\\']+
    { Buffer.add_string buf (Lexing.lexeme lexbuf);
      read_string buf lexbuf
    }
  | _ { raise (Lexer_error ("Illegal string character: " ^ Lexing.lexeme lexbuf)) }
  | eof { raise (Lexer_error ("String is not terminated")) }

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
  | "return"    { RETURN }
  | "->"        { ARROW }
  | "="         { EQ }
  | "("         { LPAREN }
  | ")"         { RPAREN }
  | "["         { LBRACKET }
  | "]"         { RBRACKET }
  | "{"         { LBRACE }
  | "}"         { RBRACE }
  | ","         { COMMA }
  | ":"         { COLON }
  | ";"         { SEMICOLON }
  | "@"         { AT }
  | "|"         { BAR }
  | "int"       { TINT }
  | "bool"      { TBOOL }
  | "/"         { SLASH }
  | ident       { IDENT (Lexing.lexeme lexbuf) }
  | cap_ident   { CAP_IDENT (Lexing.lexeme lexbuf) }
  | eof         { EOF }
  | _ as c      { raise (Lexer_error (Printf.sprintf "unexpected character: %c" c)) }

and line_comment = parse
  | newline  { Lexing.new_line lexbuf; token lexbuf }
  | eof      { EOF }
  | _        { line_comment lexbuf }

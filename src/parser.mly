%{
  open Ast
%}

%token <int>    INT
%token <bool>   BOOL
%token <string> IDENT
%token FN LET IN IF THEN ELSE
%token ARROW EQ
%token LPAREN RPAREN
%token EOF

%start <Ast.toplevel list> program

%%

program:
  | ts = list(toplevel) EOF  { ts }

toplevel:
  | LET x = IDENT EQ e = expr  { Def (x, e) }
  | e = expr                   { Expr e }

expr:
  | FN xs = nonempty_list(IDENT) ARROW e = expr  { Lambda (xs, e) }
  | LET x = IDENT EQ e1 = expr IN e2 = expr      { Let (x, e1, e2) }
  | IF c = expr THEN t = expr ELSE f = expr       { If (c, t, f) }
  | e = app_expr                                  { e }

app_expr:
  | f = app_expr a = atom_expr  { App (f, [a]) }
  | e = atom_expr               { e }

atom_expr:
  | n = INT               { Lit_int n }
  | b = BOOL              { Lit_bool b }
  | x = IDENT             { Var x }
  | LPAREN e = expr RPAREN { e }

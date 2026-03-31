%{
  open Ast
%}

%token <int>    INT
%token <bool>   BOOL
%token <string> IDENT CAP_IDENT
%token FN LET IN IF THEN ELSE
%token COM SELECT
%token TRY WITH PERFORM EFFECT RETURN
%token ARROW EQ
%token LPAREN RPAREN LBRACKET RBRACKET LBRACE RBRACE
%token COMMA COLON SEMICOLON
%token AT
%token BAR
%token TINT TBOOL
%token SLASH
%token EOF

%right ARROW

%start <Ast.toplevel list> program

%%

program:
  | ts = list(toplevel) EOF  { ts }

basetype:
  | TINT  { TyInt }
  | TBOOL { TyBool }

effectsig:
  | x = CAP_IDENT LPAREN ps = separated_list(COMMA, CAP_IDENT) RPAREN  { (x, ps) }

type_exp:
  | bt = basetype AT p = CAP_IDENT  { TyBase (bt, p) }
  | LPAREN t1s = separated_list(COMMA, type_exp) ARROW RPAREN
      LBRACKET ps = list(CAP_IDENT) RBRACKET 
      LBRACE effs = list(effectsig) RBRACE 
      t2 = type_exp
    { TyFun (t1s, t2, ps, effs) }

effsig_set:
  | LBRACE effs = separated_list(COMMA, effectsig) RBRACE { effs }
  | eff = effectsig { [eff] }

toplevel:
  | LET x = IDENT LPAREN ps = separated_list(COMMA, CAP_IDENT) RPAREN COLON t = type_exp EQ e = expr  { Def (x, ps, t, [], e) }
  | LET x = IDENT LPAREN ps = separated_list(COMMA, CAP_IDENT) RPAREN COLON t = type_exp SLASH effs = effsig_set EQ e = expr  { Def (x, ps, t, effs, e) }
  | EFFECT x = CAP_IDENT LPAREN ps = separated_list(COMMA, CAP_IDENT) RPAREN COLON t1 = type_exp ARROW t2 = type_exp { Effect (x, ps, t1, t2) }

hdl_def:
  | BAR EFFECT 
      LPAREN eff = effectsig COMMA params = separated_list(COMMA, IDENT) RPAREN COMMA 
      cont = IDENT ARROW 
      e = expr  
    { { effect_sig = eff; params = params; cont = cont; hdl_body = e } }

param:
  | LPAREN name = IDENT COLON param_type = type_exp RPAREN { (name, param_type) }

expr:
  | FN xs = separated_list(COMMA, param) ARROW e = expr  { Lambda (xs, e) }
  | LET x = IDENT EQ e1 = expr IN e2 = expr       { Let (x, e1, e2) }
  | IF c = expr THEN t = expr ELSE f = expr       { If (c, t, f) }
  | TRY e1 = expr WITH hdls = list(hdl_def) RETURN e = expr { Try { handle_body = e1; handlers = hdls; return = e } }
  | PERFORM LPAREN eff = effectsig e = expr RPAREN { Perform (eff, e) }
  | COM p1 = CAP_IDENT p2 = CAP_IDENT e = expr { Com (p1, p2, e) }
  | SELECT p1 = CAP_IDENT p2 = CAP_IDENT l = IDENT SEMICOLON e = expr { Select (p1, p2, l, e) }
  | f = IDENT LBRACKET procs = separated_list(COMMA, CAP_IDENT) RBRACKET  { Call (f, procs) }
  | e = app_expr                                  { e }

app_expr:
  | f = app_expr arg = atom_expr  { App (f, [arg]) }
  | e = atom_expr               { e }

atom_expr:
  | n = INT AT p = CAP_IDENT    { Int (n, p) }
  | b = BOOL AT p = CAP_IDENT   { Bool (b, p) }
  | x = IDENT                   { Var x }
  | LPAREN e = expr RPAREN      { e }

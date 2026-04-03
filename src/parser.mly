%{
  open Ast
%}

%token <int>    INT
%token <bool>   BOOL
%token <string> IDENT CAP_IDENT
%token <string> STRING
%token FN LET IN IF THEN ELSE
%token COM SELECT
%token TRY WITH PERFORM EFFECT MULTISHOT
%token PLUS MINUS STAR SLASH PERCENT
%token NEQ LTS GTS LTE GTE
%token AND OR NOT
%token ARROW EQ
%token LPAREN RPAREN LBRACKET RBRACKET LBRACE RBRACE
%token COMMA DOT COLON SEMICOLON
%token AT
%token BAR
%token TUNIT TINT TBOOL TSTRING
%token FAT_ARROW
%token EOF

%right ARROW
%nonassoc below_BAR
%nonassoc BAR
%left SEMICOLON
%nonassoc ELSE
%left OR
%left AND
%left NOT
%nonassoc EQ NEQ LTS GTS LTE GTE
%left PLUS MINUS
%left STAR SLASH PERCENT

%start <Ast.toplevel list> program

%%

program:
  | ts = list(toplevel) EOF  { ts }

basetype:
  | TUNIT { TyUnit }
  | TINT  { TyInt }
  | TBOOL { TyBool }
  | TSTRING { TyString }
  | t = IDENT { TyLocal t }

effectsig:
  | x = CAP_IDENT LBRACKET ps = separated_list(COMMA, CAP_IDENT) RBRACKET  { (x, ps) }

type_exp:
  | bt = basetype AT p = CAP_IDENT  { TyBase (bt, p) }
  | t1 = type_exp ARROW
      ps = proxy_proc_set
      effs = effsig_set
      t2 = type_exp
    { TyFun (t1, ps, effs, t2) }
  | LPAREN ty1 = type_exp STAR tys = separated_nonempty_list(STAR, type_exp) RPAREN { TyTuple (ty1::tys) }
  | LPAREN ty = type_exp RPAREN { ty }

proxy_proc_set:
  | LBRACKET ps = separated_list(COMMA, CAP_IDENT) RBRACKET { ps }
  | { [] }

effsig_set:
  | LBRACE effs = separated_list(COMMA, effectsig) RBRACE { effs }
  | eff = effectsig { [eff] }
  | { [] }

toplevel:
  | LET x = IDENT 
      LBRACKET ps = separated_list(COMMA, CAP_IDENT) RBRACKET params = list(param) COLON 
      effs = effsig_set t = type_exp EQ 
      e = expr  
    { Def (x, ps, params, t, effs, e) }
  | EFFECT x = CAP_IDENT LBRACKET ps = separated_list(COMMA, CAP_IDENT) RBRACKET COLON t1 = type_exp FAT_ARROW t2 = type_exp { Effect (x, ps, t1, t2) }

hdl_def:
  | EFFECT 
      LPAREN eff = effectsig param = IDENT RPAREN COMMA 
      cont = IDENT ARROW 
      e = expr  
    { { multishot = false; effect_sig = eff; param; cont = cont; hdl_body = e } }
  | MULTISHOT EFFECT 
      LPAREN eff = effectsig param = IDENT RPAREN COMMA 
      cont = IDENT ARROW 
      e = expr  
    { { multishot = true; effect_sig = eff; param; cont = cont; hdl_body = e } }

return_def:
  | x = IDENT ARROW e = expr { (x, e) }

param:
  | LPAREN name = IDENT COLON param_type = type_exp RPAREN { (name, param_type) }

hdl_list:
  | hdl = hdl_def BAR hdls = hdl_list { hdl :: hdls }
  | hdl = hdl_def %prec below_BAR { [hdl] }

ident_tuple:
  | LPAREN x = IDENT COMMA xs = separated_list(COMMA, IDENT) RPAREN { x::xs }
  | x = IDENT COMMA xs = separated_list(COMMA, IDENT) { x::xs }

expr:
  | e1 = expr PLUS    e2 = expr { BinOp (Add, e1, e2) }
  | e1 = expr MINUS   e2 = expr { BinOp (Sub, e1, e2) }
  | e1 = expr STAR    e2 = expr { BinOp (Mul, e1, e2) }
  | e1 = expr SLASH   e2 = expr { BinOp (Div, e1, e2) }
  | e1 = expr PERCENT e2 = expr { BinOp (Mod, e1, e2) }

  | e1 = expr EQ   e2 = expr { CmpOp (Eq, e1, e2) }
  | e1 = expr NEQ  e2 = expr { CmpOp (Neq, e1, e2) }
  | e1 = expr LTS   e2 = expr { CmpOp (Lt, e1, e2) }
  | e1 = expr GTS   e2 = expr { CmpOp (Gt, e1, e2) }
  | e1 = expr LTE  e2 = expr { CmpOp (Lte, e1, e2) }
  | e1 = expr GTE  e2 = expr { CmpOp (Gte, e1, e2) }

  | e1 = expr AND e2 = expr { BoolOp (And, e1, e2) }
  | e1 = expr OR e2 = expr { BoolOp (Or, e1, e2) }
  | NOT e = expr { Not e }

  | FN xs = nonempty_list(param) ARROW e = expr  { List.fold_right (fun (x, ty) acc -> Lambda (x, ty, acc)) xs e }
  | LET x = IDENT EQ e1 = expr IN e2 = expr %prec below_BAR { Let (x, e1, e2) }
  | e1 = expr SEMICOLON e2 = expr %prec below_BAR { Let ("_",e1, e2) }
  | IF c = expr THEN t = expr ELSE f = expr { If (c, t, f) }
  | TRY 
      LBRACKET procs = separated_list(COMMA, CAP_IDENT) RBRACKET 
      e1 = expr 
      WITH BAR? ret = return_def 
      BAR hdls = hdl_list 
    { Try { procs; handle_body = e1; handlers = hdls; return = ret } }
  | TRY 
      LBRACKET procs = separated_list(COMMA, CAP_IDENT) RBRACKET 
      e1 = expr 
      WITH BAR? hdls = hdl_list 
    { Try { procs; handle_body = e1; handlers = hdls; return = ("v", Var "v") } }
  | PERFORM LPAREN eff = effectsig e = expr RPAREN { Perform (eff, e) }
  | COM LBRACKET p1 = CAP_IDENT COMMA p2 = CAP_IDENT RBRACKET e = atom_expr { Com (p1, p2, e) }
  | SELECT LBRACKET p1 = CAP_IDENT COMMA p2 = CAP_IDENT RBRACKET l = STRING SEMICOLON e = expr { Select (p1, p2, l, e) }
  | m = CAP_IDENT AT p = CAP_IDENT DOT f = IDENT 
      LPAREN args = separated_list(COMMA, expr) RPAREN
      COLON t = type_exp
    { Local (m, p, f, t, args) }
  | LET xs = ident_tuple EQ e1 = expr IN e2 = expr %prec below_BAR { LetTuple (xs, e1, e2) }
  | e = app_expr { e }

app_expr:
  | f = app_expr arg = atom_expr  { App (f, arg) }
  | e = atom_expr { e }

atom_expr:
  | LPAREN RPAREN AT p = CAP_IDENT { Unit p }
  | n = INT AT p = CAP_IDENT    { Int (n, p) }
  | b = BOOL AT p = CAP_IDENT   { Bool (b, p) }
  | x = IDENT                   { Var x }
  | s = STRING AT p = CAP_IDENT { String (s, p) }
  | f = IDENT LBRACKET procs = separated_list(COMMA, CAP_IDENT) RBRACKET  { Call (f, procs) }
  | LPAREN e1 = expr COMMA es = separated_list(COMMA, expr) RPAREN { Tuple (e1::es) }
  | LPAREN e = expr RPAREN      { e }

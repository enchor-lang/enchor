open Ast
open Varset

type typed_expr = 
{
  te_desc : typed_expr_desc;
  te_ty : ty;  
  te_effects : EffSigSet.t;
  te_mentioned_procs : ProcSet.t;
}

and typed_expr_desc =
  | TEUnit
  | TEInt of int
  | TEBool of bool
  | TEString of string
  | TETuple of typed_expr list
  | TEVar of name
  | TELambda of name * ty * typed_expr
  | TEApp of typed_expr * typed_expr
  | TELet of name * typed_expr * typed_expr
  | TELetTuple of name list * typed_expr * typed_expr
  | TEIf of typed_expr * typed_expr * typed_expr
  | TELocal of process * name * name * ty * typed_expr list
  | TECom of process * process * typed_expr
  | TESelect of process * process * label * typed_expr
  | TECall of name * process list
  | TETry of {
    te_procs: process list;
    te_handle_body : typed_expr;
    te_handlers : typed_hdl list;
    te_return : name * typed_expr;
  }
  | TEBinOp of binop * typed_expr * typed_expr
  | TECmpOp of cmpop * typed_expr * typed_expr
  | TEBoolOp of boolop * typed_expr * typed_expr
  | TENot of typed_expr
  | TEPerform of effsig * typed_expr

and typed_hdl = {
  teh_multishot : bool;
  teh_effect_sig : effsig;
  teh_param : name;
  teh_cont : name;
  teh_hdl_body : typed_expr;
}

type typed_toplevel =
  | TDef of name * process list * (name * ty) list * ty * EffSigSet.t * typed_expr
  | TEffect of name * process list * ty * ty

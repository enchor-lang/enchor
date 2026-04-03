(** Abstract Syntax Tree for the target network language. *)

type name = string
type process = string
type label = string

type nbinop = NAdd | NSub | NMul | NDiv | NMod
type ncmpop = NEq | NNeq | NLt | NGt | NLte | NGte
type nboolop = NAnd | NOr

type network_hdl = {
  nmultishot : bool;
  neffect_sig : neffsig;
  nparam : name;
  ncont : name;
  nhdl_body : network_expr;
}

and network_expr =
  | NBot
  | NUnit
  | NInt of int
  | NBool of bool
  | NString of string
  | NTuple of network_expr list
  | NVar of name
  | NLambda of name * network_ty * network_expr
  | NApp of network_expr * network_expr
  | NLet of name * network_expr * network_expr
  | NLetRec of name * name * network_ty * network_expr * network_expr
  | NLetTuple of name list * network_expr * network_expr
  | NIf of network_expr * network_expr * network_expr
  | NLocal of  name * name * network_expr list
  | NSend of process * network_expr
  | NRecv of process
  | NSelect of process * label * network_expr
  | NBranch of process * (label * network_expr) list
  | NCall of name * process list
  | NTry of {
    handle_body : network_expr;
    handlers : network_hdl list;
    return : name * network_expr;
  }
  | NBinOp of nbinop * network_expr * network_expr
  | NCmpOp of ncmpop * network_expr * network_expr
  | NBoolOp of nboolop * network_expr * network_expr
  | NNot of network_expr
  | NPerform of neffsig * network_expr

and network_basety = 
  | TyNUnit
  | TyNInt
  | TyNBool
  | TyNString
  | TyNLocal of name

and network_ty =
  | TyNBot
  | TyNBase of network_basety
  | TyNFun of network_ty * neffsig list * network_ty
  | TyNTuple of network_ty list

and neffsig = name * process list

type network_toplevel =
  | NDef of name * process list * (name * network_ty) list * network_ty * network_expr
  | NEffect of name * process list * network_ty * network_ty

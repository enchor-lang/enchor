(** Abstract Syntax Tree for the target network language. *)

type name = string
type process = string
type label = string

type hdl = {
  effect_sig : effsig;
  params : name list;
  cont : name;
  hdl_body : network_expr;
}

and network_expr =
  | NBot
  | NInt of int
  | NBool of bool
  | NString of string
  | NVar of name
  | NLambda of (name * network_ty) list * network_expr
  | NApp of network_expr * (network_expr list)
  | NLet of name * network_expr * network_expr
  | NIf of network_expr * network_expr * network_expr
  | NLocal of  name * name * network_expr list
  | NSend of process * network_expr
  | NRecv of process
  | NSelect of process * label * network_expr
  | NBranch of process * (label * network_expr) list
  | NCall of name * process list
  | NTry of {
    handle_body : network_expr;
    handlers : hdl list;
    return : network_expr;
  }
  | NPerform of effsig * network_expr

and network_basety = 
  | TyNInt
  | TyNBool
  | TyNString
  | TyNLocal of name

and network_ty =
  | TyNBot
  | TyNBase of network_basety
  | TyNFun of (network_ty list) * network_ty * effsig list

and effsig = name * process list

type network_toplevel =
  | NDef of name * process list * network_ty * network_expr
  | NEffect of name * process list * network_ty * network_ty

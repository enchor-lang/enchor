(** Abstract Syntax Tree for the source language. *)

type name = string
type process = string
type label = string

type binop = Add | Sub | Mul | Div | Mod
type cmpop = Eq | Neq | Lt | Gt | Lte | Gte
type boolop = And | Or

type hdl = {
  multishot : bool;
  effect_sig : effsig;
  param : name;
  cont : name;
  hdl_body : expr;
}

and expr =
  | Unit of process
  | Int of int * process
  | Bool of bool * process
  | String of string * process
  | Tuple of expr list
  | Var of name
  | Lambda of name * ty * expr
  | App of expr * expr
  | Let of name * expr * expr
  | LetTuple of name list * expr * expr
  | If of expr * expr * expr
  | Local of process * name * name * ty * expr list
  | Com of process * process * expr
  | Select of process * process * label * expr
  | Call of name * process list
  | Try of {
    procs: process list;
    handle_body : expr;
    handlers : hdl list;
    return : name * expr;
  }
  | BinOp of binop * expr * expr
  | CmpOp of cmpop * expr * expr
  | BoolOp of boolop * expr * expr
  | Not of expr
  | Perform of effsig * expr

and basety = 
  | TyUnit
  | TyInt
  | TyBool
  | TyString
  | TyLocal of name

and ty =
  | TyBase of basety * process
  | TyFun of ty * process list * effsig list * ty
  | TyTuple of ty list

and effsig = name * process list

type toplevel =
  | Def of name * process list * (name * ty) list * ty * effsig list * expr
  | Effect of name * process list * ty * ty

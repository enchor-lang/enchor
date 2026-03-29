(** Abstract Syntax Tree for the source language. *)

type name = string

type expr =
  | Lit_int of int
  | Lit_bool of bool
  | Var of name
  | Lambda of name list * expr
  | App of expr * expr list
  | Let of name * expr * expr
  | If of expr * expr * expr

type toplevel =
  | Def of name * expr
  | Expr of expr

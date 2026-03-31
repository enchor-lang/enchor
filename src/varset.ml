open Ast

module ProcSet = Set.Make(String)

module EffSigSet = Set.Make(struct
  type t = effsig
  let compare = compare
end)

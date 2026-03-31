open Ast

module ProcSet = Set.Make(String)

module EffSigSet = Set.Make(struct
  type t = effsig
  let compare = compare
end)


let is_processes_unique (procs: process list) : bool =
  let set = List.fold_left (fun acc p -> ProcSet.add p acc) ProcSet.empty procs in
  ProcSet.cardinal set = List.length procs
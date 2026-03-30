open Ast
open Varset

(** {1 String conversions} *)

let rec string_of_effsig (name, procs) =
  if procs = [] then name
  else Printf.sprintf "%s[%s]" name (String.concat ", " procs)

and string_of_ty = function
  | TyBase (TyInt,  p) -> Printf.sprintf "int@%s" p
  | TyBase (TyBool, p) -> Printf.sprintf "bool@%s" p
  | TyFun (args, ret, procs, effs) ->
    Printf.sprintf "(%s) -[%s | %s]-> %s"
      (String.concat ", " (List.map string_of_ty args))
      (String.concat ", " procs)
      (String.concat ", " (List.map string_of_effsig effs))
      (string_of_ty ret)

(** {1 Mentioned processes} *)

let rec mentioned_procs_of_ty (ty : ty) : ProcSet.t =
  match ty with
  | TyBase (_, p) -> ProcSet.singleton p
  | TyFun (t1s, t2, ps, _) -> 
    ProcSet.union (List.fold_left ProcSet.union ProcSet.empty (List.map mentioned_procs_of_ty t1s))
    (ProcSet.union (mentioned_procs_of_ty t2) (ProcSet.of_list ps))

(** {1 Auxiliary helpers} *)
  
let remove_nth n lst =
  let rec aux i acc = function
    | [] -> List.rev acc
    | hd :: tl ->
        if i = n then
          aux (i + 1) acc tl
        else
          aux (i + 1) (hd :: acc) tl
  in
  aux 0 [] lst
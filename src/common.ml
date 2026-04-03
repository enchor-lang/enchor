open Ast
open Varset

(** {1 String conversions} *)

let rec string_of_effsig (name, procs) =
  if procs = [] then name
  else Printf.sprintf "%s[%s]" name (String.concat ", " procs)

and string_of_ty = function
  | TyBase (TyUnit, p) -> Printf.sprintf "unit@%s" p
  | TyBase (TyInt,  p) -> Printf.sprintf "int@%s" p
  | TyBase (TyBool, p) -> Printf.sprintf "bool@%s" p
  | TyBase (TyString, p) -> Printf.sprintf "string@%s" p
  | TyBase (TyLocal t, p) -> Printf.sprintf "%s@%s" t p
  | TyFun (arg, procs, effs, ret) ->
    let proc_str = if List.is_empty procs then "" else Printf.sprintf " [ %s ]" (String.concat ", " procs) in
    let effs_str = if List.is_empty effs then "" else Printf.sprintf " { %s }" (String.concat ", " (List.map string_of_effsig effs)) in
     Printf.sprintf "(%s) ->%s%s %s"
      (string_of_ty arg)
      proc_str
      effs_str
      (string_of_ty ret)
  | TyTuple tys -> Printf.sprintf "(%s)" (String.concat " * " (List.map string_of_ty tys))

(** {1 Mentioned processes} *)

let rec mentioned_procs_of_ty (ty : ty) : ProcSet.t =
  match ty with
  | TyBase (_, p) -> ProcSet.singleton p
  | TyFun (arg, procs, effs, ret) -> 
    ProcSet.union (mentioned_procs_of_ty arg)
    (ProcSet.union (mentioned_procs_of_ty ret) 
    (ProcSet.union (ProcSet.of_list procs) (List.fold_left ProcSet.union ProcSet.empty (List.map (Fun.compose ProcSet.of_list snd) effs))))
  | TyTuple tys -> List.fold_left (fun acc ty -> ProcSet.union acc (mentioned_procs_of_ty ty)) ProcSet.empty tys


(** {1 Process Substitution} *)

let rec substitute_process_in_ty (subst : (process * process) list) (ty : ty) : ty =
  match ty with
  | TyBase (b, p) ->
    let new_p = Option.value (List.assoc_opt p subst) ~default:p in
    TyBase (b, new_p)
  | TyFun (arg, procs, effs, ret) ->
    let new_arg = substitute_process_in_ty subst arg in
    let new_ret = substitute_process_in_ty subst ret in
    let new_procs = List.map (fun p -> Option.value (List.assoc_opt p subst) ~default:p) procs in
    let new_effs = List.map (fun (eff_name, eff_procs) ->
      let new_eff_procs = List.map (fun p -> Option.value (List.assoc_opt p subst) ~default:p) eff_procs in 
      (eff_name, new_eff_procs)) effs in
    TyFun (new_arg, new_procs, new_effs, new_ret)
  | TyTuple tys ->
    TyTuple (List.map (substitute_process_in_ty subst) tys)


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

let is_processes_unique (procs: process list) : bool =
  let set = List.fold_left (fun acc p -> ProcSet.add p acc) ProcSet.empty procs in
  ProcSet.cardinal set = List.length procs
(** Emit OCaml source from the AST. *)

open Network_ast

let process_name p = Printf.sprintf "proc_%s" p
let main_process = ref []

let rec emit_expr = function
  | NUnit -> "()"
  | NBot -> "bottom"
  | NInt n  -> string_of_int n
  | NBool b -> string_of_bool b
  | NString s -> Printf.sprintf "\"%s\"" s
  | NTuple es -> Printf.sprintf "(%s)" (String.concat ", " (List.map emit_expr es))
  | NVar x -> x
  | NLambda (x, ty, body) ->
    Printf.sprintf "(fun (%s: %s) -> %s)" x (emit_type ty)
      (emit_expr body)
  | NApp (f, arg) ->
      Printf.sprintf "(%s %s)" (emit_expr f) (emit_expr arg)
  | NLet (x, e1, e2) ->
      Printf.sprintf "(let %s = %s in %s)" x (emit_expr e1) (emit_expr e2)
  | NLetTuple (xs, e1, e2) ->
      Printf.sprintf "(let (%s) = %s in %s)" (String.concat ", " xs) (emit_expr e1) (emit_expr e2)
  | NLetRec (f, x, ty, e1, e2) ->
      Printf.sprintf "(let rec %s (%s: %s) = %s in %s)" f x (emit_type ty) (emit_expr e1) (emit_expr e2)
  | NIf (c, t, f) ->
      Printf.sprintf "(if %s then %s else %s)"
        (emit_expr c) (emit_expr t) (emit_expr f)
  | NLocal (mod_proc, f, args) ->
      let _args = List.map emit_expr args in
      Printf.sprintf "(%s.%s %s)" mod_proc f (String.concat " " _args)
  | NSend (dst, e) ->
      Printf.sprintf "(send %s (%s); bottom)" (process_name dst) (emit_expr e)
  | NRecv src ->
      Printf.sprintf "(recv %s)" (process_name src)
  | NSelect (dst, lbl, e) ->
      Printf.sprintf "(select %s \"%s\"; (%s))" (process_name dst) lbl (emit_expr e)
  | NBranch (src, branches) ->
      Printf.sprintf "(match (branch %s) with %s | _ -> failwith \"Unhandled branch\")" (process_name src) 
      (String.concat " " (List.map (fun (lbl, e) -> Printf.sprintf "| \"%s\" -> (%s)" lbl (emit_expr e)) branches))
  | NCall (f, ps) ->
      Printf.sprintf "(%s %s)" f (String.concat " " (List.map process_name ps))
  | NBinOp (op, e1, e2) ->
    let sop = match op with
      | NAdd -> "+" | NSub -> "-" | NMul -> "*" | NDiv -> "/" | NMod -> "mod" in
    Printf.sprintf "(%s %s %s)" (emit_expr e1) sop (emit_expr e2)
  | NCmpOp (op, e1, e2) ->
    let sop = match op with
      | NEq -> "=" | NNeq -> "<>" | NLt -> "<" | NGt -> ">" | NLte -> "<=" | NGte -> ">=" in
    Printf.sprintf "(%s %s %s)" (emit_expr e1) sop (emit_expr e2)
  | NBoolOp (op, e1, e2) ->
    let sop = match op with
      | NAnd -> "&&" | NOr -> "||" in
    (* NB: Prevent short-circuit evaluation *)
    Printf.sprintf "(let __bool1 = %s in let __bool2 = %s in __bool1 %s __bool2)" (emit_expr e1) (emit_expr e2) sop
  | NNot e ->
    Printf.sprintf "(not %s)" (emit_expr e)
  | NTry {handle_body; handlers; return=(ret_name, ret_expr)} ->
      let handlers_str = String.concat " | " (List.map (fun h ->
        let cont_name = Printf.sprintf "__%s" h.ncont in
        let (eff_name, eff_procs) = h.neffect_sig in
        if List.is_empty eff_procs then
          Printf.sprintf "effect (%s %s), %s -> %s %s"
            eff_name
            h.nparam 
            cont_name
            (if h.nmultishot then 
              Printf.sprintf 
{|let %s = Multicont.Deep.promote %s in 
let %s = fun __v -> Multicont.Deep.resume %s __v in|} 
              cont_name cont_name h.ncont cont_name
            else 
              Printf.sprintf "let %s = fun __v -> continue %s __v in" h.ncont cont_name)
            (emit_expr h.nhdl_body)
        else
          let temp_proc_names = String.concat ", " (List.mapi (fun i _ -> Printf.sprintf "__proc_%d" i) eff_procs) in
          let when_clauses = String.concat " && " (List.mapi (fun i p -> Printf.sprintf "__proc_%d = %s" i (process_name p)) eff_procs) in
          Printf.sprintf 
{|effect (%s (__procs, %s)), %s -> 
  let %s = fun __v -> continue %s __v in
  (match (__procs) with 
    (%s) when %s -> %s
    | _ -> continue %s (perform (%s (__procs, %s)))
)|}
            eff_name h.nparam cont_name
            h.ncont cont_name
            temp_proc_names when_clauses 
            (emit_expr h.nhdl_body)
            cont_name eff_name h.nparam
        ) handlers) in
      Printf.sprintf "(match %s with %s -> %s | %s)"
        (emit_expr handle_body)
        ret_name
        (emit_expr ret_expr)
        handlers_str
  | NPerform ((eff, ps), e) ->
    if List.is_empty ps then
      Printf.sprintf "(perform (%s (%s)))" eff (emit_expr e)
    else
      Printf.sprintf "(perform (%s ((%s), %s)))" eff (String.concat ", " (List.map process_name ps)) (emit_expr e)

and emit_type = function
  | TyNBase (TyNUnit) -> "unit"
  | TyNBase (TyNInt) -> "int"
  | TyNBase (TyNBool) -> "bool"
  | TyNBase (TyNString) -> "string"
  | TyNBase (TyNLocal t) -> t
  | TyNFun (arg, _, ret) ->
      Printf.sprintf "(%s) -> %s"
        (emit_type arg)
        (emit_type ret)
  | TyNTuple tys -> Printf.sprintf "(%s)" (String.concat " * " (List.map emit_type tys))
  | TyNBot -> "bot"


let emit_toplevel_effects sig_name ps ty_in ty_out = 
  if List.is_empty ps then
    Printf.sprintf "type _ Effect.t += %s : %s -> %s t" sig_name (emit_type ty_in) (emit_type ty_out)
  else
    Printf.sprintf "type _ Effect.t += %s : ((%s) * %s) -> %s t"
      sig_name (String.concat " * " (List.map (fun _ -> "process") ps)) (emit_type ty_in) (emit_type ty_out)

let emit_toplevel_def def_name ps params ty _body =
  Printf.sprintf "and %s %s %s : %s = %s"
    def_name 
    (String.concat " " (List.map (Fun.compose (Printf.sprintf "(%s: process)") process_name) ps)) 
    (String.concat " " (List.map (fun (param, param_ty) -> Printf.sprintf "(%s: %s)" param (emit_type param_ty)) params))
    (emit_type ty) 
    (emit_expr _body)

let emit_toplevels (decls: network_toplevel list) : string =
  let topdefs, effdefs = List.partition_map (function
    | NDef (name, ps, params, ty, b) -> Left (name, ps, params, ty, b)
    | NEffect (name, ps, ty_in, ty_out) -> Right (name, ps, ty_in, ty_out))
    decls in
  let effs = List.map (fun (name, ps, ty_in, ty_out) -> emit_toplevel_effects name ps ty_in ty_out) effdefs in
  let defs = List.map (fun (name, ps, params, ty, b) -> emit_toplevel_def name ps params ty b) topdefs in
  let header =
{|(* Auto-generated by choreff *)
[@@@warning "-5-26-27-32-33-38-39"]

open Effect
open Effect.Deep
open Runtime

type bot = bot -> bot

|} in
  let entry_point = if List.is_empty !main_process then ""
  else begin
  main_process := (List.rev !main_process);
  Printf.sprintf 
{|


(* Auto-generated entry point from "main" — edit as needed *)
let () =
  Runtime.setup [%s];
  %s;
  Runtime.wait_all ()
|} 
  (!main_process |> List.map fst |> List.map (Printf.sprintf "\"%s\"") |> String.concat "; ")
  (!main_process |> List.map (fun (p, f) ->
    Printf.sprintf "Runtime.run \"%s\" (fun () -> ignore(%s %s))" 
    p f (String.concat " " (List.map (Printf.sprintf "\"%s\"") (List.filter ((<>) p) (List.map fst !main_process))))) |> String.concat ";\n  ")
  end
  in
  header ^ String.concat "\n\n" (effs @ ["let rec bottom = fun _ -> bottom"] @ defs) ^ entry_point

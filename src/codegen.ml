(** Emit OCaml source from the AST. *)

open Network_ast

let process_name p = Printf.sprintf "proc_%s" p

let rec emit_expr = function
  | NBot -> "bottom"
  | NInt n  -> string_of_int n
  | NBool b -> string_of_bool b
  | NVar x      -> x
  | NLambda (xs, body) ->
    let args = List.map fst xs in
    let _types = List.map (Fun.compose emit_type snd) xs in
    Printf.sprintf "(fun %s -> %s)" 
      (String.concat " " (List.map2 (Printf.sprintf "(%s: %s)") args _types)) 
      (emit_expr body)
  | NApp (f, args) ->
      Printf.sprintf "(%s %s)" (emit_expr f)
        (String.concat " " (List.map emit_expr args))
  | NLet (x, e1, e2) ->
      Printf.sprintf "(let %s = %s in %s)" x (emit_expr e1) (emit_expr e2)
  | NIf (c, t, f) ->
      Printf.sprintf "(if %s then %s else %s)"
        (emit_expr c) (emit_expr t) (emit_expr f)
  | NCall (f, ps) ->
      Printf.sprintf "(%s %s)" f (String.concat " " (List.map process_name ps))
  | _ -> failwith "Codegen for this expression not implemented yet"

and emit_type = function
  | TyNBase (TyNInt) -> "int"
  | TyNBase (TyNBool) -> "bool"
  | TyNFun (args, ret, _) ->
      Printf.sprintf "%s -> %s"
        (String.concat " -> " (List.map emit_type args))
        (emit_type ret)
  | TyNBot -> "('a -> 'b)"


let emit_toplevel_effects sig_name ps ty_in ty_out = 
  Printf.sprintf "type _ Effect.t += %s : (%s * %s) -> %s t"
    sig_name (String.concat " * " (List.map (fun _ -> "process") ps)) (emit_type ty_in) (emit_type ty_out)

let emit_toplevel_def def_name ps ty _body =
  Printf.sprintf "and %s %s : %s = %s"
    def_name (String.concat " " (List.map (Fun.compose (Printf.sprintf "(%s: process)") process_name) ps)) (emit_type ty) (emit_expr _body)

let emit_toplevels (decls: network_toplevel list) : string =
  let topdefs, effdefs = List.partition_map (function
    | NDef (name, ps, ty, b) -> Left (name, ps, ty, b)
    | NEffect (name, ps, ty_in, ty_out) -> Right (name, ps, ty_in, ty_out))
    decls in
  let effs = List.map (fun (name, ps, ty_in, ty_out) -> emit_toplevel_effects name ps ty_in ty_out) effdefs in
  let defs = List.map (fun (name, ps, ty, b) -> emit_toplevel_def name ps ty b) topdefs in
  let header = 
{|open Effect
open Effect.Deep

type process = string

|} in
   header ^ String.concat "\n\n" (effs @ ["let rec bottom x = bottom x"] @ defs)

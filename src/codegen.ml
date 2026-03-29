(** Emit OCaml source from the AST. *)

open Ast

let rec emit_expr = function
  | Lit_int n  -> string_of_int n
  | Lit_bool b -> string_of_bool b
  | Var x      -> x
  | Lambda (xs, body) ->
      Printf.sprintf "(fun %s -> %s)" (String.concat " " xs) (emit_expr body)
  | App (f, args) ->
      Printf.sprintf "(%s %s)" (emit_expr f)
        (String.concat " " (List.map emit_expr args))
  | Let (x, e1, e2) ->
      Printf.sprintf "(let %s = %s in %s)" x (emit_expr e1) (emit_expr e2)
  | If (c, t, f) ->
      Printf.sprintf "(if %s then %s else %s)"
        (emit_expr c) (emit_expr t) (emit_expr f)

let emit_toplevel = function
  | Def (x, e) -> Printf.sprintf "let %s = %s" x (emit_expr e)
  | Expr e     -> Printf.sprintf "let () = ignore (%s)" (emit_expr e)

let emit program =
  String.concat "\n" (List.map emit_toplevel program)

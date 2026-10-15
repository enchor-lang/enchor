(* Patterns other than variables, tuples and data constructors: a constant
   pattern in a match on a located value, and handler cases whose effect
   argument is the pattern [()] and whose continuation is unused ([_]).  In
   [mixed], the case written [_] comes before one that resumes [k], with [C]
   outside the handled body. *)
open Runtime
open Effect
open Effect.Deep

[%%choreff
[@@@effects_check]

type _ Effect.t += Stop : (unit [@at P]) -> (int [@at P]) t [@procs (P, Q)]
type _ Effect.t += Ask : (unit [@at P]) -> (int [@at P]) t [@procs (P, Q)]

let [@effects [Stop(A, B)]] check (A, B) (n : int [@at A]) : int [@at A] =
  match n with
  | 0 -> (select (A, B) "zero"; perform ((Stop(A, B)) (() [@at A])))
  | _ -> (select (A, B) "other"; [%at A (n * 10)])

let guarded (A, B) (n : int [@at A]) : int [@at B] =
  match check (A, B) n with
  | effect (Stop ()), _ [@procs (A, B)] ->
      (select (A, B) "stopped"; [%at B (-1)])
  | v ->
      (select (A, B) "value"; com (A, B) v)

let [@effects [Stop(A, B); Ask(A, B)]] ask (A, B) (n : int [@at A]) : int [@at A] =
  if [%at A (n = 0)] then
    (select (A, B) "stop"; perform ((Stop(A, B)) (() [@at A])))
  else
    (select (A, B) "ask";
     let x = perform ((Ask(A, B)) (() [@at A])) in
     [%at A (x + n)])

let mixed (A, B, C) (n : int [@at A]) : int [@at C] =
  match ask (A, B) n with
  | effect (Stop ()), _ [@procs (A, B)] -> (select (A, C) "stopped"; [%at C (-1)])
  | effect (Ask ()), k [@procs (A, B)] -> (select (A, C) "asked"; k (100 [@at A]))
  | v -> (select (A, C) "value"; com (A, C) v)
]

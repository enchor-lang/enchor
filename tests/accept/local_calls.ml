(* Library functions called locally at one process, with choreographic
   functions as arguments: [M.f(P) args], [[%at P f] args], and a call inside
   [[%at P ...]] on let-bound arguments.  With [@@@effects_check], an effect
   performed by the function argument counts as raised by the call.  Also type
   variables and type arguments on located types and on choreographic ADTs. *)
open Runtime
open Effect
open Effect.Deep

[%%choreff
[@@@effects_check]
type _ Effect.t += Tick: (int [@at P]) -> (unit [@at P]) t [@procs P]

type [@procs (P, Q)] 'a tagged = Tagged of ('a [@at P]) * (string [@at Q])

let [@effects [Tick(P)]] tick_all(P) (xs : int list [@at P]) : unit [@at P] =
  List.iter(P) (fun (x : int [@at P]) -> perform ((Tick(P)) x)) xs

let [@effects [Tick(P)]] tick_all_at(P) (xs : int list [@at P]) : unit [@at P] =
  [%at P List.iter] (fun (x : int [@at P]) -> perform ((Tick(P)) x)) xs

let [@effects [Tick(P)]] tick_all_let(P) (xs : int list [@at P]) : unit [@at P] =
  let f = fun (x : int [@at P]) -> perform ((Tick(P)) x) in
  [%at P (List.iter f xs)]

(* The argument is computed choreographically: Q sends its string to P. *)
let len(P, Q) (s : string [@at Q]) : int [@at P] =
  String.length(P) (com (Q, P) s)

let ident(P) (x : 'a [@at P]) : 'a [@at P] = x

let sum(P, Q) (xs : int list [@at P]) (label : string [@at Q]) : int tagged [@procs (P, Q)] =
  let total = [%at P (ref 0)] in
  let n =
    match
      tick_all(P) xs;
      tick_all_at(P) xs;
      tick_all_let(P) (ident(P) xs)
    with
    | effect (Tick n), k [@procs P] ->
      [%at P (total := !total + n)];
      k (() [@at P])
    | _ -> [%at P !total]
  in
  (Tagged(P, Q)) (n, label)
]

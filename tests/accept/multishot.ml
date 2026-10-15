(* A [@multishot] handler resumes the continuation twice: the computation
   [coin] runs once with Flip returning true and once with false. *)
open Runtime
open Effect
open Effect.Deep

[%%choreff
[@@@effects_check]

type _ Effect.t += Flip : (unit [@at P]) -> (bool [@at P]) t [@procs P]

let [@effects [Flip(P)]] coin (P) : int [@at P] =
  let heads = perform ((Flip(P)) (() [@at P])) in
  if heads then (1 [@at P]) else (10 [@at P])

let both_outcomes (P, Q) : int [@at Q] =
  let total =
    match coin (P) with
    | effect (Flip _), k [@procs P] [@multishot] ->
        let a = k (true [@at P]) in
        let b = k (false [@at P]) in
        [%at P (a + b)]
    | n -> n
  in
  com (P, Q) total
]

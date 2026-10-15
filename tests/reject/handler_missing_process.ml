(* The handled computation involves P and Q, but the handler is declared only
   at P: Q would keep running the body while P jumps to the handler. *)
[%%choreff
type _ Effect.t += Ask : (unit [@at P]) -> (int [@at P]) t [@procs P]

let [@effects [Ask(P)]] body (P, Q) : int [@at Q] =
  let n = perform ((Ask(P)) (() [@at P])) in
  com (P, Q) n

let f (P, Q) : int [@at Q] =
  match body (P, Q) with
  | effect (Ask _), k [@procs P] -> k (0 [@at P])
  | v -> v
]

(* The processes of a performed effect go on its constructor,
   perform ((Fail(P)) msg), not in a [@procs] attribute. *)
[%%choreff
[@@@effects_check]

type _ Effect.t += Fail : (string [@at P]) -> (unit [@at P]) t [@procs P]

let [@effects [Fail(P)]] f (P) (msg : string [@at P]) : unit [@at P] =
  perform (Fail msg) [@procs P]
]

(* With effect checking on, f must declare that it may perform Fail(P). *)
[%%enchor
[@@@effects_check]

type _ Effect.t += Fail : (string [@at P]) -> (unit [@at P]) t [@procs P]

let f (P) (msg : string [@at P]) : unit [@at P] =
  perform ((Fail(P)) msg)
]

(* A definition needs at least one concrete process besides its censuses. *)
open Runtime

[%%choreff
let f ([Ws]) (x : unit [@at Ws]) : unit [@at Ws] =
  x
]

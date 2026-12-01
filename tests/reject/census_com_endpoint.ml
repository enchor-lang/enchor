(* A census may not be an endpoint of com: broadcast and gather over a census
   are not supported. *)
open Runtime

[%%choreff
let f (C, [Ws]) (x : int [@at C]) : unit [@at C] =
  let _ = com (C, Ws) x in
  () [@at C]
]

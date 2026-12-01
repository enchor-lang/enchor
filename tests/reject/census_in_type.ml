(* A census may not appear in a definition's parameter or return types: a
   value cannot be owned by a set of processes. *)
open Runtime

[%%choreff
let f (C, [Ws]) (x : int [@at Ws]) : unit [@at C] =
  () [@at C]
]

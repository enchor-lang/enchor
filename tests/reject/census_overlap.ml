(* The process and census arguments of a call must be disjoint: W1 cannot
   take part at two positions. *)
open Runtime

[%%choreff
let notify (C, [Ws]) (ok : bool [@at C]) : unit [@at C] =
  select (C, Ws) "done";
  () [@at C]

let driver (C, W1, W2) (ok : bool [@at C]) : unit [@at W1] =
  notify (W1, [W1; W2]) [%at W1 true]
]

(* A census may receive a selection but not send one: its members could
   disagree on the label. *)
open Runtime

[%%choreff
let f (C, [Ws]) (x : int [@at C]) : unit [@at C] =
  select (Ws, C) "go";
  () [@at C]
]

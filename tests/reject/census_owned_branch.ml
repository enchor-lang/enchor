(* A conditional owned by a census cannot steer other processes: a census may
   not send a selection, so C cannot learn which branch the workers took. *)
open Runtime

[%%choreff
let f (C, [Ws]) (x : unit [@at C]) : int [@at C] =
  select (C, Ws) "start";
  if [%at Ws (Random.bool ())] then [%at C 1] else [%at C 2]
]

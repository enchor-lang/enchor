(* Q's behaviour depends on P's choice, but P never tells Q which branch it took:
   the two projections at Q cannot be merged. *)
[%%choreff
let f (P, Q) (b : bool [@at P]) : int [@at Q] =
  if b then com (P, Q) (1 [@at P]) else (2 [@at Q])
]

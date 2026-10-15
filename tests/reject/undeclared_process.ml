(* R is not one of f's process parameters. *)
[%%choreff
let f (P, Q) (x : int [@at P]) : int [@at R] =
  com (P, R) x
]

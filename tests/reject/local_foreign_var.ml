(* A local computation at P may only use variables located at P. *)
[%%choreff
let f (P, Q) (x : int [@at Q]) : int [@at P] =
  [%at P (x + 1)]
]

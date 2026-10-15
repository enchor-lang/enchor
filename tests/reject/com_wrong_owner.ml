(* com (P, Q) needs a value located at P, but x is located at Q. *)
[%%choreff
let f (P, Q) (x : int [@at Q]) : int [@at Q] =
  com (P, Q) x
]

(* Only bad is rejected: an error in one definition must not be reported again
   for the definitions typechecked after it (regression test). *)
[%%enchor
let bad (P, Q) (x : int [@at Q]) : int [@at Q] =
  com (P, Q) x

let good (P, Q) (x : int [@at P]) : int [@at Q] =
  com (P, Q) x
]

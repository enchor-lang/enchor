(* A definition without a process-parameter list is not choreographic: it is
   passed through unchanged, with a warning, and fails later in OCaml. *)
[%%choreff
let f (x : int [@at P]) : int [@at Q] =
  com (P, Q) x
]

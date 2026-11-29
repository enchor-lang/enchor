(* A library function called locally at P only takes values at P; here the
   argument function also involves Q. *)
open Runtime

[%%choreff
let f(P, Q) (xs : int list [@at P]) : unit [@at P] =
  List.iter(P) (fun (x : int [@at P]) -> com (Q, P) (com (P, Q) x); () [@at P]) xs
]

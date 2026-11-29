(* Under the paper's subtyping (the default), the branches of an [if] that
   are functions must involve the same processes; only the first uses B.
   Accepted with [@@@flexible_subtyping] (tests/accept/flexible_subtyping.ml). *)
open Runtime

[%%choreff
let pick(A, B) (c : bool [@at A]) : int [@at A] =
  let f =
    if c then
      (select (A, B) "double";
       fun (x : int [@at A]) -> let y = com (A, B) x in com (B, A) [%at B (2 * y)])
    else
      (select (A, B) "same";
       fun (x : int [@at A]) -> x)
  in
  f (21 [@at A])
]

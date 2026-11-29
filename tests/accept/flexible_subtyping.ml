(* [@@@flexible_subtyping]: the branches of the [if] are functions that
   involve different processes (only the first one uses B), and their least
   common supertype involves both.  Rejected under the default, the paper's
   subtyping (tests/reject/strict_subtyping.ml). *)
open Runtime

[%%choreff
[@@@flexible_subtyping]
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

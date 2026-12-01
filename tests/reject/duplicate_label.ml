(* Both branches select the same label "l" from A, so B cannot tell them
   apart: merging two offers needs disjoint labels (the paper's merge
   operator, Section 5). *)
open Runtime

[%%choreff
let f(A, B) (x: bool [@at A]) : int [@at B] =
  if x then (select (A, B) "l"; [%at B 1])
  else (select (A, B) "l"; [%at B 2])
]

(* Merlin's parser, which editors use through ocamllsp, attaches merlin.*
   attributes to some expressions, such as [@merlin.loc] on a parenthesized
   one. The ppx must ignore them as the compiler's parser would never produce
   them; here one is written out by hand. *)
open Runtime

[%%choreff
let relay (P, Q) (x : int [@at P]) : int [@at Q] =
  (com (P, Q) x) [@merlin.loc]
]

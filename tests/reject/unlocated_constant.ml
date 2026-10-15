(* A constant needs a location: [true [@at P]], not [true].  The error must
   name the constant, not the variable that it fails to bind. *)
[%%choreff
let f (P) (x : int [@at P]) : bool [@at P] =
  let ok = if [%at P (x > 0)] then true else false [@at P] in
  ok
]

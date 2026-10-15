(* The function passed to twice also involves C, so twice's parameter type
   must declare C with [@via [C]] (as in tests/accept/proxy.ml). *)
[%%choreff
let twice (S, C) (f : (int [@at S]) -> (unit [@at S])) (x : int [@at S]) : unit [@at S] =
  f x

let notify (S, C) (x : int [@at S]) : unit [@at S] =
  twice (S, C)
    (fun (y : int [@at S]) ->
      let y_C = com (S, C) y in
      [%at C (print_int y_C)];
      () [@at S])
    x
]

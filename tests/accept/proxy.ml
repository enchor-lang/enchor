(* A function whose body involves a process that its type does not mention:
   [f] is called at S, but each call also sends to C, a proxy process.  The
   parameter's type declares it with [@via [C]] (tests/reject/missing_via.ml
   leaves it out). *)
open Runtime

[%%choreff
let twice (S, C) (f : ((int [@at S]) -> (unit [@at S])) [@via [C]]) (x : int [@at S]) : unit [@at S] =
  f x;
  f [%at S (x + 1)]

let notify (S, C) (x : int [@at S]) : unit [@at S] =
  twice (S, C)
    (fun (y : int [@at S]) ->
      let y_C = com (S, C) y in
      [%at C (Printf.printf "proxy: C receives %d\n%!" y_C)];
      () [@at S])
    x
]

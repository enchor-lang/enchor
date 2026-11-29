(* With effect checking, [List.iter f xs] at S may perform [Yield(S)], the
   effect of [f]: the definition must declare it. *)
open Effect

[%%choreff
[@@@effects_check]
type _ Effect.t += Yield: (int [@at S]) -> (unit [@at S]) t [@procs S]

let walk(S) (xs : int list [@at S]) : unit [@at S] =
  let f = fun (x : int [@at S]) -> perform ((Yield(S)) x) in
  [%at S (List.iter f xs)]
]

(* An effect instance Log(W, L) involves two processes: it is performed at W,
   and handled at W and L together.  The handler ships each message to L. *)
open Runtime
open Effect
open Effect.Deep

[%%choreff
[@@@effects_check]

type _ Effect.t += Log : (string [@at P]) -> (unit [@at P]) t [@procs (P, Q)]

let [@effects [Log(W, L)]] rec sum_to (W, L) (n : int [@at W]) : int [@at W] =
  if [%at W (n = 0)] then
    (select (W, L) "done"; 0 [@at W])
  else
    (select (W, L) "step";
     let _ = perform ((Log(W, L)) [%at W ("adding " ^ string_of_int n)]) in
     let rest = sum_to (W, L) [%at W (n - 1)] in
     [%at W (n + rest)])

let logged_sum (W, L) (n : int [@at W]) : int [@at W] =
  match sum_to (W, L) n with
  | effect (Log msg), k [@procs (W, L)] ->
      let m = com (W, L) msg in
      let _ = [%at L (print_endline ("L logs: " ^ m))] in
      k (() [@at W])
  | v -> v
]

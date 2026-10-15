(** Example 3: effects and handlers.

    [order] computes the price of an order at a process [W]. Whenever it needs
    a setting it performs the effect [Ask(W)], without saying where the answer
    comes from. Two handlers give two answers:

    - [with_defaults (W)] answers at [W] itself, from a table of defaults;
    - [with_config (W, C)] sends each question to a configuration server [C],
      and resumes [order] with [C]'s answer.

    [order] is the same in both: the handler alone decides whether, and with
    whom, [W] communicates. *)

open Runtime
open Effect
open Effect.Deep

let defaults = [ ("unit price", 10); ("quantity", 1) ]
let config = [ ("unit price", 12); ("quantity", 5) ]

[%%choreff
[@@@effects_check]

(* [Ask(P)] takes a key at [P] and returns an [int] at [P]. *)
type _ Effect.t += Ask : (string [@at P]) -> (int [@at P]) t [@procs P]

(* [order] may perform [Ask(W)], so it declares it. *)
let [@effects [Ask(W)]] order (W) : int [@at W] =
  let price = perform ((Ask(W)) [%at W "unit price"]) in
  let qty = perform ((Ask(W)) [%at W "quantity"]) in
  [%at W (price * qty)]

let with_defaults (W) : int [@at W] =
  match order (W) with
  | effect (Ask key), k [@procs W] -> k [%at W (List.assoc key defaults)]
  | total -> total

(* [@procs W] names the processes of the handled effect instance, [Ask(W)];
   they must include every process of the handled expression [order (W)].
   The handler cases may involve other processes, here [C]. [W] decides which
   case runs, so it tells [C], which waits for a question or for the end. *)
let with_config (W, C) : int [@at W] =
  match order (W) with
  | effect (Ask key), k [@procs W] ->
      select (W, C) "ask";
      let key_C = com (W, C) key in
      let v = [%at C (Printf.printf "C looks up %S\n%!" key_C; List.assoc key_C config)] in
      k (com (C, W) v)
  | total ->
      select (W, C) "done";
      total
]

let run () =
  Runtime.setup [ "W"; "C" ];
  Runtime.run "W" (fun () -> Printf.printf "with_defaults: %d\n%!" (with_defaults_0 ()));
  Runtime.wait_all ();
  Runtime.run "W" (fun () -> Printf.printf "with_config: %d\n%!" (with_config_0 "C"));
  Runtime.run "C" (fun () -> let (_ : Runtime.bot) = with_config_1 "W" in ());
  Runtime.wait_all ()

(** Case Study 1: Inversion of Control (Figure 16).

    A server [S] walks a database and [perform]s [Yield(S)] for every record;
    [search_db] knows nothing about the consumer.  [find_record] handles the
    effect: each yielded record is sent to the client [C], which decides
    whether to stop or to resume the search through the continuation, and
    returns whether it found the target.  The driver is [main.ml].

    [List.iter(S)] calls the library function [List.iter] locally at [S]; it
    is shorthand for [[%at S List.iter]].  Its arguments must be values at [S]
    only, which includes the choreographic function that performs [Yield(S)].

    Differences from Figure 16:
    - The block checks effects ([[@@@effects_check]]), so [search_db] declares
      the effect it raises, [[@effects [Yield(S)]]].
    - The figure omits [all_records(S)], defined below; it returns the ten
      records "Record 0" to "Record 9". *)

open Runtime
open Effect
open Effect.Deep

[%%choreff
[@@@effects_check]
type _ Effect.t += Yield: (string [@at S]) -> (unit [@at S]) t [@procs S]

let all_records(S) (_ : unit [@at S]) : string list [@at S] =
  [%at S (List.init 10 (Printf.sprintf "Record %d"))]

let [@effects [Yield(S)]] search_db(S) : unit [@at S] =
  List.iter(S)
    (fun (record: string [@at S]) -> perform ((Yield(S)) record))
    (all_records(S) (() [@at S]))

let find_record(S, C) (target: string [@at C]) : bool [@at C] =
  match search_db(S) with
  | effect (Yield record), cont [@procs S] ->
    select (S, C) "yield";
    let record_C = com (S, C) record in
    if [%at C (record_C = target)] then
      (select (C, S) "found";
      [%at C true])
    else
      (select (C, S) "continue";
      cont (() [@at S]))
  | _ ->
    select (S, C) "not_found";
    [%at C false]
]

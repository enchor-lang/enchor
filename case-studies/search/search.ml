(** Case Study 1: Inversion of Control (Figure 13).

    A server [S] walks a database and [perform]s [Yield(S)] for every record;
    [search_db] knows nothing about the consumer.  [find_record] handles the
    effect: each yielded record is sent to the client [C], which decides
    whether to stop or to resume the search through the continuation, and
    returns whether it found the target.  The driver is [main.ml].

    Differences from Figure 13:
    - [List.iter(S)] is [iter(S)], a choreographic definition below: the ppx
      cannot apply an OCaml library function such as [List.iter] to a
      choreographic function.  [all_records(S)] is defined below too, and
      returns the ten records "Record 0" to "Record 9".
    - Effects are performed as [perform ((Yield(S)) record)]: the ppx takes
      the processes on the effect constructor, not in a [[@procs]] attribute.
    - The argument of [all_records(S)] is located, [(() [@at S])]. *)

open Runtime
open Effect
open Effect.Deep

(* A list located at a process must be named by a type abbreviation
   ([string list [@at S]] is rejected). *)
type string_list = string list

[%%choreff
type _ Effect.t += Yield: (string [@at S]) -> (unit [@at S]) t [@procs S]

let all_records(S) (_ : unit [@at S]) : string_list [@at S] =
  [%at S (List.init 10 (Printf.sprintf "Record %d"))]

let rec iter(S) (f : (string [@at S]) -> (unit [@at S])) (records : string_list [@at S]) : unit [@at S] =
  if [%at S (records = [])] then () [@at S]
  else
    (f [%at S (List.hd records)];
     iter(S) f [%at S (List.tl records)])

let rec search_db(S) : unit [@at S] =
  iter(S)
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

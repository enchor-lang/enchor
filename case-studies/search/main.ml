open Runtime
open Effect
open Effect.Deep

let found (record: string) = Printf.printf "Found record: %s\n" record
let not_found () = Printf.printf "Record not found\n"

[%%choreff
[@@@effects_check]

type _ Effect.t += Yield: (string [@at A]) -> (unit [@at A]) t [@procs A]

let [@effects [Yield(P)]] rec search_helper(P) (i : int [@at P]) (n: int [@at P]): unit [@at P] =
    if [%at P (i < n)] then
        let record = [%at P (Printf.sprintf "Record %d" i)] in
        let _ = perform ((Yield(P)) record) in
        search_helper(P) [%at P (i + 1)] n
    else
        () [@at P]

let [@effects [Yield(P)]] search_db(P) : unit [@at P] =
    search_helper(P) (0 [@at P]) (10 [@at P])

let find_record(P, C) (target: string [@at C]): unit [@at C] =
    match search_db(P) with
    | effect (Yield record), cont [@procs (P)] ->
        select (P, C) "yield";
        let record_C = com(P, C) record in
        if [%at C (record_C = target)] then
            (select (C, P) "found"; 
            [%at C (found record_C)])
        else
            (select (C, P) "continue";
            cont (() [@at P]))
    | _ ->
        select (P, C) "not_found"; 
        [%at C (not_found ())]
]

let () =
  Runtime.setup [ "P"; "C" ];
  Runtime.run "P" (fun () -> ignore (find_record_0 "C" bottom));
  Runtime.run "C" (fun () -> ignore (find_record_1 "P" "Record 5"));
  Runtime.wait_all ();

  Runtime.run "P" (fun () -> ignore (find_record_0 "C" bottom));
  Runtime.run "C" (fun () -> ignore (find_record_1 "P" "Record 10"));
  Runtime.wait_all ()
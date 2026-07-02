open Runtime
open Effect
open Effect.Deep
(* open Multicont.Deep *)

[%%choreff
[@@@effects_check]

type _ Effect.t += 
  | Begin: (((unit [@at P]) -> (unit [@at P])) [@effects [Begin(P); Get(P); Set(P)]])
        -> (unit [@at P]) t [@procs P]
  | Get: (unit [@at P]) -> (int [@at P]) t [@procs P]
  | Set: (int [@at P]) -> (unit [@at P]) t [@procs P]
  | Commit: (unit [@at P]) -> (unit [@at P]) t [@procs P]


let server_state(C, S) (client: (unit [@at C]) -> (unit [@at C]) [@effects [Get(C); Set(C)]]): int [@at S] =
  let _ = [%at C (Printf.printf "Client entered server_state\n")] in
  let _ = [%at S (Printf.printf "Server entered server_state\n")] in

  (match client (() [@at C]) with
  | _ ->
      select (C, S) "return";
      (fun (s: int [@at S]) ->
          let _ = [%at C (Printf.printf "Client finished server_state\n")] in
          let _ = [%at S (Printf.printf "Server finished server_state (%d)\n" s)] in
          s)
  | effect (Get _), cont [@procs C] ->
      select (C, S) "get";
      (fun (s: int [@at S]) ->
          let _ = [%at S (Printf.printf "S: fetching value %d\n" s)] in
          cont (com(S, C) s) s)
  | effect (Set v), cont [@procs C] ->
      select (C, S) "set";
      (fun (s: int [@at S]) ->
          let v_S = com(C, S) v in
          let _ = [%at S (Printf.printf "S: storing value %d\n" v_S)] in
          cont (() [@at C]) v_S))
  (0 [@at S])

let server_ready(S) (string: (string [@at S])): bool [@at S] =
    let ready = [%at S (Random.self_init (); Random.float 1.0 < 0.8)] in
    let _ = [%at S (Printf.printf "%s: Server ready: %b\n" string ready)] in
    ready

let rec handle_with_commit(C, S1, S2) 
        (transaction: (unit [@at C]) -> (unit [@at C]) [@effects [Begin(C); Get(C); Set(C)]])
        : (int [@at C]) -> (int [@at S1]) -> (int [@at S2]) ->
            (int [@at C]) * (int [@at S1]) * (int [@at S2]) =
    (match transaction (() [@at C]) with
    | _ ->
        select (C, S1) "end"; select (C, S2) "end";
        (fun (sc: int [@at C]) (s1: int [@at S1]) (s2: int [@at S2])  ->
            let _ = [%at C (Printf.printf "C: Transaction complete (%d)\n" sc)] in
            (sc, s1, s2))

    | effect (Get _), _cont [@procs C] ->
        (* Return the current client state; state is unchanged. *)
        select (C, S1) "get"; select (C, S2) "get";
        fun (sc: int [@at C]) (s1: int [@at S1]) (s2: int [@at S2]) ->
            let _ = [%at C (Printf.printf "C: fetching value %d\n" sc)] in
            _cont sc sc s1 s2

    | effect (Set v), _cont [@procs C] ->
        (* Update client state to v. *)
        select (C, S1) "set"; select (C, S2) "set";
        fun (sc: int [@at C]) (s1: int [@at S1]) (s2: int [@at S2]) ->
            let _ = [%at C (Printf.printf "C: setting value %d\n" v)] in
            _cont (() [@at C]) v s1 s2

    | effect (Begin sub_body), _cont [@procs C] ->
        select (C, S1) "begin"; select (C, S2) "begin";
        fun (sc: int [@at C]) (s1: int [@at S1]) (s2: int [@at S2]) ->
            let _ = [%at C (Printf.printf "\nC: ---------- Begin (rollback state = %d) -----------\n\n" sc)] in
            let (sc', s1', s2') = try_commit_sub(C, S1, S2) sub_body sc s1 s2 (3 [@at C]) in
            _cont (() [@at C]) sc' s1' s2')

and try_commit_sub(C, S1, S2) 
        (transaction: (unit [@at C]) -> (unit [@at C]) [@effects [Begin(C); Get(C); Set(C)]])
        (sc: int [@at C]) (s1: int [@at S1]) (s2: int [@at S2])
        (retries: int [@at C])
        : (int [@at C]) * (int [@at S1]) * (int [@at S2]) =
    let (sc', _, _) = handle_with_commit(C, S1, S2) transaction sc s1 s2 in
    (* Commit *)
    let _ = [%at C (Printf.printf "C: initiating commit\n")] in
    select (C, S1) "commit"; select (C, S2) "commit";
    let ready_S1 = com (S1, C) (server_ready (S1) ("S1" [@at S1])) in
    let ready_S2 = com (S2, C) (server_ready (S2) ("S2" [@at S2])) in
    if [%at C (ready_S1 && ready_S2)] then
        (select (C, S1) "commit"; select (C, S2) "commit";
        let s1'' = com(C, S1) sc' in
        let s2'' = com(C, S2) sc' in
        let _ = [%at S1 (Printf.printf "S1: Committing... (%d)\n" s1'')] in
        let _ = [%at S2 (Printf.printf "S2: Committing... (%d)\n" s2'')] in
        let _ = [%at C (Printf.printf "\nC: ------------ Commit success ------------\n\n")] in
        (sc', s1'', s2''))
    else
        if [%at C (retries <= 0)] then
            (select (C, S1) "abort"; select (C, S2) "abort";
            let _ = [%at C (Printf.printf "\nC: ------------ Commit failed, abort ------------\n\n")] in
            (sc, s1, s2))
        else
            (select (C, S1) "retry"; select (C, S2) "retry";
            let retries_left = [%at C (retries - 1)] in
            let _ = [%at C (Printf.printf "\nC: ----- Commit failed, retrying (%d attempts left) -----\n\n" retries_left)] in
            try_commit_sub(C, S1, S2) transaction sc s1 s2 retries_left)

let two_phase(C, S1, S2)
        (transaction: (unit [@at C]) -> (unit [@at C]) [@effects [Begin(C)]])
        : (int [@at C]) * (int [@at S1]) * (int [@at S2]) =
    (match transaction (() [@at C]) with
    | _ ->
        select (C, S1) "end"; select (C, S2) "end";
        (fun (sc: int [@at C]) (s1: int [@at S1]) (s2: int [@at S2])  ->
            let _ = [%at C (Printf.printf "C: Transaction complete (%d)\n" sc)] in
            (sc, s1, s2))
    | effect (Begin sub_body), _cont [@procs C] ->
        select (C, S1) "begin"; select (C, S2) "begin";
        fun (sc: int [@at C]) (s1: int [@at S1]) (s2: int [@at S2]) ->
            let _ = [%at C (Printf.printf "\nC: ---------- Begin Transaction -----------\n\n")] in
            let (sc', s1', s2') = try_commit_sub(C, S1, S2) sub_body sc s1 s2 (3 [@at C]) in
            let _ = [%at C (Printf.printf "\nC: ---------- End Transaction -----------\n\n")] in
            _cont (() [@at C]) sc' s1' s2')
        (0 [@at C]) (0 [@at S1]) (0 [@at S2])



let main(A, B, C) : unit [@at A] =
  let _ = [%at A (Printf.printf "\n----------------- Begin server_state -------------\n\n")] in
  let test_client = fun (_v: unit [@at A]) ->

      let init = perform ((Get(A)) (() [@at A])) in
      let _ = [%at A (Printf.printf "%d\n" init)] in
      perform ((Set(A)) (1 [@at A]));
      let newv = perform ((Get(A)) (() [@at A])) in
      let _ = [%at A (Printf.printf "%d\n" newv)] in
      () [@at A]

  in
  let final_state = server_state(A, B) test_client in
  let _ = [%at B (Printf.printf "B final state: %d\n" final_state)] in




  

  let _ = [%at A (Printf.printf "\n----------------- Begin 2PC ------------------\n\n")] in
  let test_transaction = fun (_v: unit [@at A]) ->
    perform ((Begin (A)) (fun (_u: unit [@at A]) -> 
        perform ((Set(A)) (1 [@at A]));

        let v = perform ((Get(A)) (() [@at A])) in
        [%at A (Printf.printf "%d\n" v)];

        perform ((Set(A)) (2 [@at A]));

        let v = perform ((Get(A)) (() [@at A])) in
        [%at A (Printf.printf "%d\n" v)];

        perform ((Begin (A)) (fun (_u: unit [@at A]) ->
            let v = perform ((Get(A)) (() [@at A])) in
            [%at A (Printf.printf "%d\n" v)];

            perform ((Set(A)) (3 [@at A]));

            let v = perform ((Get(A)) (() [@at A])) in
            [%at A (Printf.printf "Sub-transaction value: %d\n" v)];
            () [@at A]
        ));

        let v = perform ((Get(A)) (() [@at A])) in
        [%at A (Printf.printf "%d\n" v)];

        perform ((Set(A)) (4 [@at A])))) 
  in
  let sa, sb, sc = two_phase(A, B, C) test_transaction in
  let _ = [%at A (Printf.printf "A final state: %d\n" sa)] in
  let _ = [%at B (Printf.printf "B final state: %d\n" sb)] in
  let _ = [%at C (Printf.printf "C final state: %d\n" sc)] in
  () [@at A]

]

let () =
  Runtime.setup [ "A"; "B"; "C" ];
  Runtime.run "A" (fun () -> ignore (main_0 "B" "C"));
  Runtime.run "B" (fun () -> ignore (main_1 "A" "C"));
  Runtime.run "C" (fun () -> ignore (main_2 "A" "B"));
  Runtime.wait_all ()
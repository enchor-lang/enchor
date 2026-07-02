open Runtime
open Effect
open Effect.Deep
open Multicont.Deep

[%%choreff

type _ Effect.t += 
    | Eff: (unit [@at P]) -> (unit [@at P]) t [@procs P]

let test_effect(P): unit [@at P] =
    match
        let _ = perform ((Eff(P)) (() [@at P])) in
        [%at P (Printf.printf "Continuation\n")]
    with
    | _ -> () [@at P]
    | effect (Eff _), cont [@procs P] [@multishot] ->
        let _ = [%at P (Printf.printf "Effect performed at P\n")] in
        let _ = cont (() [@at P]) in
        cont (() [@at P])

type[@procs (A, B)] distributed_pair = Pair of (int [@at A]) * (int [@at B])

let main_test (P, Q) : int [@at P] = 1 [@at P]

let test_2 (P, Q) : int [@at P] = 
  if com(Q, P) (true [@at Q]) then 1 [@at P] else 2 [@at P]

let test_3 (P, Q) : int [@at Q] =
    let x = (fun (y : int [@at Q]) -> [%at Q (y * 3)])
    in x (2 [@at Q])

let test_4 (P, Q, R) : bool [@at R] =
    let _x = [%at P 1] in
    let _y = [%at Q 2] in
    [%at R true]

let test_5 (P, Q) : bool [@at Q] =
    let x = [%at P false] in
    com (P, Q) x


and test_6 (P, Q) (x : bool [@at P]) : (int [@at Q]) -> (unit [@at Q]) [@via [P]] =
    fun (y : int [@at Q]) ->
        let res = (if x then
            (select (P, Q) "true";
            com (P, Q) [%at P 1])
        else
            (select (P, Q) "false";
            y)) in
        [%at Q (Printf.printf "%d\n" res)]

let test_distributed_pair(P, Q) : unit [@at P] =
    let pair = (Pair(P, Q)) (1 [@at P], 2 [@at Q]) in
    match pair with
    | Pair (x, y) ->
        let _ = [%at P (Printf.printf "First: %d\n" x)] in
        let _ = [%at Q (Printf.printf "Second: %d\n" y)] in
        () [@at P]


let main (P, Q, R) : unit [@at P] =
    let x = main_test(P, Q) in
    let y = test_2(P, Q) in
    let z = com(Q, P) (test_3 (P, Q)) in
    let _x = test_4(P, Q, R) in
    let _y = test_5(P, Q) in
    let _z = test_6(P, Q) [%at P true] [%at Q 42] in
    let _z1 = test_6(P, Q) [%at P false] in
    let _z2 = _z1 [%at Q 42] in
    let _ = test_distributed_pair(P, Q) in
    let _ = [%at P (Printf.printf "%d\n" (x + y + z))] in
    test_effect(P)

]

let () =
  Runtime.setup [ "P"; "Q"; "R" ];
  Runtime.run "P" (fun () -> ignore (main_0 "Q" "R"));
  Runtime.run "Q" (fun () -> ignore (main_1 "P" "R"));
  Runtime.run "R" (fun () -> ignore (main_2 "P" "Q"));
  Runtime.wait_all ()
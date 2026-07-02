open Runtime
open Effect
open Effect.Deep

(* type _ Effect.t += Test: (int * int) -> int t

let () = ignore(perform (Test (10, 20))) *)

(* let test((x: int): int) = x + 5
let test2 () =
  match Some (test 10) with
  | Some y -> y * 2
  | None -> 0
 

type[@procs (A)] testType = 
  | BaseTy 
  | Something of (int [@at A])

type pair = Pair of int * int

let pair = Pair (1, 2)

let testmatch (p: testType): unit = 
  (* let Something i = p in *)
  match p with
  | BaseTy -> Printf.printf "BaseTy\n"
  | Something i -> Printf.printf "Something: %d\n" i
  (* | Pair (x, y) -> Printf.printf "Pair: (%d, %d)\n" x y
  | (x, y) -> Printf.printf "Pair: (%s, %s)\n" (Obj.magic x : string) (Obj.magic y : string) *) *)

[%%choreff
(* [@@@effects_check] *)

(* type[@procs (A)] option_chor = 
  | None
  | Some of (int [@at A])

and[@procs (P, Q)] sum_chor = 
  | Left of (int [@at P])
  | Right of (int [@at Q])

type[@procs (P)] list_chor = 
  | Nil
  | Cons of (int [@at P]) * (list_chor [@procs P])

type[@procs (P, Q)] convoluted = 
  | Base
  | Something of (int [@at P]) * (convoluted [@procs (Q, P)]) *)

type _ Effect.t += Log: (string [@at P]) -> (unit [@at P]) t [@procs (P, Q)]

let [@effects [Log (B, A); Log (A, B)]] rec program(A, B) (n: int [@at A]) (i: int [@at A]): unit [@at A] =
  if [%at A (i < n)] then
    (select (A, B) "continue";
    let _ = perform ((Log (A, B)) [%at A (Int.to_string (2 * i + 1))]) in
    let _ = program (B, A) (com (A, B) n) (com (A, B) [%at A (i + 1)]) in
    [%at A ()])
  else
    (select (A, B) "done";
    [%at A ()])

let main(A, B, L): unit [@at A] =
    let (x1, x2) = (10 [@at A], 0 [@at B]) in

    let logA, logB = (match program(A, B) x1 (com (B, A) x2) with

    | effect (Log log), _cont [@procs (A, B)] ->
        select (A, L) "log A";
        let msg = com (A, L) log in
        fun (logA: string [@at L]) (logB: string [@at L]) ->
          let _logA = [%at L (Printf.sprintf "%s\n%s" logA msg)] in
          _cont (() [@at A]) _logA logB

    | effect (Log log), _cont [@procs (B, A)] ->
        select (A, L) "log B";
        let msg = com (B, L) log in
        fun (logA : string [@at L]) (logB: string [@at L]) ->
          let _logB = [%at L (Printf.sprintf "%s\n%s" logB msg)] in
          _cont (() [@at B]) logA _logB

    | _ -> select (A, L) "done"; fun (logA: string [@at L]) (logB: string [@at L]) -> (logA, logB))
    ("" [@at L]) ("" [@at L]) 
  
    in
    let _ = [%at L (Printf.printf "Log from A:%s\n\n" logA)] in
    let _ = [%at L (Printf.printf "Log from B:%s\n" logB)] in
    () [@at A]
        
]

let () =
  Runtime.setup [ "A"; "B"; "L" ];
  Runtime.run "A" (fun () -> ignore (main_0 "B" "L"));
  Runtime.run "B" (fun () -> ignore (main_1 "A" "L"));
  Runtime.run "L" (fun () -> ignore (main_2 "A" "B"));
  Runtime.wait_all ()

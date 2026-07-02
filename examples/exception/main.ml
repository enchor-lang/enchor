open Runtime
open Effect
open Effect.Deep

[%%choreff
[@@@effects_check]

type _ Effect.t += 
  | Exception: (int [@at P]) -> (unit [@at P]) t [@procs P]
  | Exception3: (int [@at P]) -> (unit [@at P]) t [@procs (P, Q, R)]
  | Yield: (int [@at P]) -> (unit [@at P]) t [@procs P]



let test1(A, B) : unit [@at B] = 
  let res = match
    let _ = perform ((Exception(A)) (5 [@at A])) in
    [%at A (Printf.printf "This will not be printed\n")]
  with
  | _ -> 
    select(A, B) "return";
    let _ = [%at A (Printf.printf "Return\n")] in
    0 [@at B]
  | effect (Exception x), _k [@procs (A)] -> 
    select(A, B) "exception";
    let _ = [%at A (Printf.printf "exception\n")] in
    com(A, B) x
  in [%at B (Printf.printf "Result: %d\n" res)]


let test2(A, B, C) : unit [@at B] = 
    let res = match 
      begin match perform ((Exception3(A, B, C)) (5 [@at A])) with
      | _ -> 0 [@at A]
      | effect (Exception3 x), _k [@procs (A, C, B)] -> 
          let _ = [%at A (Printf.printf "A, C, B\n")] in x
      end
    with
    | _ -> select(A, B) "return"; com(A, B) (0 [@at A])
    | effect (Exception3 x), _k [@procs (A, B, C)] -> 
        select(A, B) "raise";
        let _ = [%at B (Printf.printf "A, B, C\n")] in com(A, B) x
    in [%at B (Printf.printf "Result: %d\n" res)]

let test3(A, B): int [@at B] = 
  match perform((Exception(A)) (0 [@at A])); 0 [@at A] with 
  | v -> select(A, B) "success"; com(A, B) v
  | effect (Exception x), _k [@procs (A)] ->
      select(A, B) "fail";
      -1 [@at B]

let main(A, B, C): unit [@at B] = 
  let _ = test1(A, B) in
  let _ = test2(A, B, C) in
  let res = test3(A, B) in
  [%at B (Printf.printf "test3 result: %d\n" res)]

]

let () =
  Runtime.setup [ "A"; "B"; "C" ];
  Runtime.run "A" (fun () -> ignore (main_0 "B" "C"));
  Runtime.run "B" (fun () -> ignore (main_1 "A" "C"));
  Runtime.run "C" (fun () -> ignore (main_2 "A" "B"));
  Runtime.wait_all ()
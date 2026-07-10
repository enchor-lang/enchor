open Runtime
open Effect
open Effect.Deep


(* Case study 2 : Exception Propagation *)
[%%choreff
[@@@effects_check]


(* Without Effects *)
type [@procs (A, B)] result = Ok of (string [@at A]) | Error of (string [@at A])

let check_exists(C, S) (path: string [@at C]) : result [@procs (C, S)] = 
    let path_S = com (C, S) path in
    if [%at S (path_S = "/valid/path")] then
        (select (S, C) "exists";
        (Ok(C, S)) ("File exists\n" [@at C]))
    else
        (select (S, C) "not_found";
        (Error(C, S)) ("File does not exist\n" [@at C]))

let check_readable(C, S) (path: string [@at C]) : result [@procs (C, S)] = (Ok(C, S)) ("File is readable\n" [@at C])
let read_file(C, S) (path: string [@at C]) : result [@procs (C, S)] = (Ok(C, S)) ("File content\n" [@at C])

let print_file(C, S) (path: string [@at C]) : unit [@at C] =
    match check_exists(C, S) path with
    | Error err_msg -> [%at C (Printf.eprintf "%s" err_msg)]
    | Ok _ ->
        (match check_readable(C, S) path with
        | Error err_msg -> [%at C (Printf.eprintf "%s" err_msg)]
        | Ok _ ->
            (match read_file(C, S) path with
            | Error err_msg -> [%at C (Printf.eprintf "%s" err_msg)]
            | Ok content -> [%at C (Printf.printf "%s" content)]))

(* With Effects *)

type _ Effect.t += Error: (string [@at C]) -> (unit [@at C]) t [@procs (C, S)]

let [@effects [Error(C, S)]] check_exists2(C, S) (path: string [@at C]) : unit [@at C] = 
    let path_S = com (C, S) path in
    if [%at S (path_S = "/valid/path")] then
        (select (S, C) "exists"; () [@at C])
    else
        (select (S, C) "not_found"; 
        perform ((Error(C, S)) ("File does not exist\n" [@at C]));
        () [@at C])

let check_readable2(C, S) (path: string [@at C]) : unit [@at C] = () [@at C]
let read_file2(C, S) (path: string [@at C]) : string [@at C] = "File content\n" [@at C]


let print_file2(C, S) (path: string [@at C]) : unit [@at C] =
    match
        check_exists2(C, S) path;
        check_readable2(C, S) path;
        read_file2(C, S) path
    with
    | effect (Error err_msg), _j [@procs (C, S)] -> [%at C (Printf.eprintf "%s" err_msg)]
    | content -> [%at C (Printf.printf "%s" content)]

]

let () =
  Runtime.setup [ "C"; "S" ];
  Runtime.run "C" (fun () -> ignore (print_file_0 "S" "/valid/path"));
  Runtime.run "S" (fun () -> ignore (print_file_1 "C" bottom));
  Runtime.wait_all ();

  Runtime.run "C" (fun () -> ignore (print_file_0 "S" "/invalid/path"));
  Runtime.run "S" (fun () -> ignore (print_file_1 "C" bottom));
  Runtime.wait_all ();

  Runtime.run "C" (fun () -> ignore (print_file2_0 "S" "/valid/path"));
  Runtime.run "S" (fun () -> ignore (print_file2_1 "C" bottom));
  Runtime.wait_all ();

  Runtime.run "C" (fun () -> ignore (print_file2_0 "S" "/invalid/path"));
  Runtime.run "S" (fun () -> ignore (print_file2_1 "C" bottom));
  Runtime.wait_all ()
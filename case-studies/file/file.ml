(** Case Study 2: Exception Propagation.

    A client [C] asks a server [S] to check a file path and then read it.
    [print_file] propagates failures by hand: every step returns a choreographic
    [result] that the caller matches on.  [print_file2] instead raises the
    choreographic effect [Error(C, S)] from [check_exists2] and handles it once,
    around the whole sequence.  The driver is [main.ml].

    Differences from Figure 14:
    - The data type [result] carries a [string] in both constructors, where
      Figure 14 declares it with a type parameter, ['a result]. The ppx does
      not support type parameters on choreographic data types.
    - Both versions are in one file, so the names of the version with effects
      end in 2 ([print_file2], [check_exists2], ...). Otherwise [print_file2]
      is as in the figure.
    - The figure omits the auxiliary functions; they are defined here. *)

open Runtime
open Effect
open Effect.Deep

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
    | Error err_msg -> [%at C (prerr_string err_msg)]
    | Ok _ ->
        (match check_readable(C, S) path with
        | Error err_msg -> [%at C (prerr_string err_msg)]
        | Ok _ ->
            (match read_file(C, S) path with
            | Error err_msg -> [%at C (prerr_string err_msg)]
            | Ok content -> [%at C (print_string content)]))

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
    | effect (Error err_msg), _ [@procs (C, S)] -> [%at C (prerr_string err_msg)]
    | content -> [%at C (print_string content)]

]

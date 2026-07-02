open Runtime
open Effect
open Effect.Deep

[%%choreff
[@@@effects_check]

type [@procs (A, B)] result = Ok of (string [@at A]) | Error of (string [@at A])

let check_exists(C, S) (path: string [@at C]) : result [@procs (C, S)] = (Ok(C, S)) ("File exists" [@at C])
let check_readable(C, S) (path: string [@at C]) : result [@procs (C, S)] = (Ok(C, S)) ("File is readable" [@at C])
let read_file(C, S) (path: string [@at C]) : result [@procs (C, S)] = (Ok(C, S)) ("File content" [@at C])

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

type _ Effect.t += Error: (string [@at C]) -> (unit [@at C]) t [@procs (C, S)]

let check_exists(C, S) (path: string [@at C]) : unit [@at C] = () [@at C]
let check_readable(C, S) (path: string [@at C]) : unit [@at C] = () [@at C]
let read_file(C, S) (path: string [@at C]) : string [@at C] = "File content" [@at C]

let print_file(C, S) (path: string [@at C]) : unit [@at C] =
    match
        let _ = check_exists(C, S) path in
        let _ = check_readable(C, S) path in
        read_file(C, S) path
    with
    | effect (Error err_msg), _j [@procs (C, S)] -> [%at C (prerr_string err_msg)]
    | content -> [%at C (print_string content)]

]
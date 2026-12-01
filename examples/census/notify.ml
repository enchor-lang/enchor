(** A census whose size is not fixed: one coordinator [C] and a census [Ws]
    of workers.

    [C] decides whether a batch is acceptable and tells every worker with one
    [select (C, Ws)]; on a rejection, [C] and the workers perform the effect
    [Reject(C, Ws)], which [driver] handles.  Neither [notify] nor [Reject]
    names the workers one by one, so the same choreography serves any number
    of them.

    A census parameter projects to a single binding shared by all of its
    members: [notify_0] for [C] and [notify_1] for every worker.  [driver]
    instantiates the census with the literal set [[W1; W2]] of two of its own
    processes; [main.ml] also calls the projections directly from OCaml, with
    a census of [n] workers where [n] is chosen at run time.  A worker names
    itself with [Runtime.self ()], since all workers run the same code.

    The design and its restrictions are in [src/ppx/census.md]. *)

open Runtime
open Effect
open Effect.Deep

(* The workers run in parallel, so they log to a shared buffer, which the
   driver prints in sorted order after each run ([flush_log]). *)
let log_lock = Mutex.create ()
let log_lines = ref []
let log fmt =
  Printf.ksprintf (fun s -> Mutex.protect log_lock (fun () -> log_lines := s :: !log_lines)) fmt
let flush_log () =
  List.iter print_endline (List.sort compare !log_lines);
  log_lines := []

let log_reject msg = log "coordinator: rejected (%s)" msg

[%%choreff
[@@@effects_check]

type _ Effect.t += Reject: (string [@at C]) -> (unit [@at C]) t [@procs (C, [Ws])]

(* [Ws] is a census parameter: one binding, [notify_1], serves every worker. *)
let [@effects [Reject (C, Ws)]] notify (C, [Ws]) (ok : bool [@at C]) : unit [@at C] =
    if ok then
        (select (C, Ws) "accept";
         [%at Ws (log "worker %s: accepted" (self ()))];
         () [@at C])
    else
        (select (C, Ws) "reject";
         [%at Ws (log "worker %s: standing down" (self ()))];
         perform ((Reject (C, Ws)) ("batch too large" [@at C]));
         () [@at C])

(* A literal census set: W1 and W2 are concrete participants of [driver]. *)
let driver (C, W1, W2) (ok : bool [@at C]) : unit [@at C] =
    match notify (C, [W1; W2]) ok with
    | effect (Reject msg), _k [@procs (C, [W1; W2])] -> [%at C (log_reject msg)]
    | _ -> () [@at C]
]

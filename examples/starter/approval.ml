(** Starter code for the task in examples/README.md: an approval workflow.

    A worker [W] runs a batch of jobs. Jobs that cost more than [limit] need
    approval, so for each of them [W] performs the effect [Approve(W)] and runs
    the job only if the answer is [true]. [process_jobs] does not say who
    approves: that is up to the handler in [run_batch].

    As given, the handler approves at [W] itself, and the manager [M] takes no
    part. The task is to change the handler so that [M] decides. *)

open Runtime
open Effect
open Effect.Deep

(* Plain OCaml, outside the choreography: the batch, and what W has run. *)
let jobs = [| ("pens", 15); ("laptop", 1200); ("chair", 300); ("server", 8000); ("desk", 450) |]
let limit = 100
let job_count = Array.length jobs
let name i = fst jobs.(i)
let cost i = snd jobs.(i)
let done_jobs : string list ref = ref []
let run_job i = done_jobs := name i :: !done_jobs
let skip_job i = Printf.printf "W: skipping %s\n%!" (name i)

[%%choreff
[@@@effects_check]

(* [Approve(P)] asks whether a job of the given cost may run. *)
type _ Effect.t += Approve : (int [@at P]) -> (bool [@at P]) t [@procs P]

(* Runs jobs [i], [i + 1], ... at [W], asking for approval of costly ones. *)
let [@effects [Approve(W)]] rec process_jobs (W) (i : int [@at W]) : unit [@at W] =
  if [%at W (i < job_count)] then
    let c = [%at W (cost i)] in
    let ok =
      if [%at W (c <= limit)] then true [@at W]
      else perform ((Approve(W)) c)
    in
    let _ = if ok then [%at W (run_job i)] else [%at W (skip_job i)] in
    process_jobs (W) [%at W (i + 1)]
  else
    () [@at W]

let run_batch (W, M) : unit [@at W] =
  match process_jobs (W) (0 [@at W]) with
  | effect (Approve c), k [@procs W] ->
      (* TODO: send [c] to [M], let [M] decide, and resume with its answer. *)
      k [%at W (c <= 1000)]
  | () -> () [@at W]
]

(** Solution to part 2 of the task in examples/README.md. Only the
    handler in [run_batch] and the helpers [approves] and [cancels] differ
    from examples/starter/approval.ml. *)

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

(* M approves jobs that cost at most 2000. *)
let approves c =
  let ok = c <= 2000 in
  Printf.printf "M: %s a job of cost %d\n%!" (if ok then "approves" else "rejects") c;
  ok

(* M cancels the whole batch at a job that costs more than 5000. *)
let cancels c =
  let stop = c > 5000 in
  if stop then Printf.printf "M: cancels the batch at a job of cost %d\n%!" c;
  stop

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
      select (W, M) "approve";
      let c_M = com (W, M) c in
      if [%at M (cancels c_M)] then
        (* Not resuming [k] abandons the rest of [process_jobs]. *)
        (select (M, W) "cancel";
         () [@at W])
      else
        (select (M, W) "decide";
         let ok = [%at M (approves c_M)] in
         k (com (M, W) ok))
  | () ->
      select (W, M) "done";
      () [@at W]
]

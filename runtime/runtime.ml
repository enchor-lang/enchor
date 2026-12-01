(** Choreff runtime — OCaml 5, Domain-per-process, rendezvous channels.

    Replacing this file with a ZeroMQ or Eio backend requires no changes to
    the interface or to generated code.  The two extension points are:
      • [make_rendezvous] / the [rendezvous] type — swap for sockets
      • [setup]            — replace channel allocation with socket binding *)

type process = string
type label   = string
type bot = bot -> bot
let rec (bottom : bot) = fun _ -> bottom

(** A census: an opaque set of processes a choreography is parameterised over.

    Represented as a list, but *conceptually a set*.  The representation
    invariant is that a [census] is sorted and duplicate-free, established by
    {!census_of} and preserved by passing a census along unchanged.

    The invariant is load-bearing, not cosmetic: projected effect handlers
    dispatch on a runtime guard [when __procs = <expected>], and OCaml's
    structural [=] on lists is order-sensitive.  Canonical order is what makes
    that plain [=] correct for payloads mixing [process] and [census]. *)
type census = process list

let census_of (ps : process list) : census = List.sort_uniq compare ps

(* ---------------------------------------------------------------------- *)
(*  Rendezvous channel                                                     *)
(*                                                                         *)
(*  One-slot synchronous channel: the sender deposits a [bytes] value and  *)
(*  waits for the receiver to consume it before returning.  This gives the *)
(*  same synchronous semantics as a CML channel.                           *)
(* ---------------------------------------------------------------------- *)

type rendezvous = {
  mutex      : Mutex.t;
  not_full   : Condition.t;  (** signalled when the slot is free again     *)
  not_empty  : Condition.t;  (** signalled when a value has been deposited *)
  mutable slot : bytes option;
}

let make_rendezvous () = {
  mutex     = Mutex.create ();
  not_full  = Condition.create ();
  not_empty = Condition.create ();
  slot      = None;
}

let rdv_put (r : rendezvous) (b : bytes) =
  Mutex.lock r.mutex;
  while r.slot <> None do Condition.wait r.not_full r.mutex done;
  r.slot <- Some b;
  Condition.signal r.not_empty;
  (* wait until consumer has taken the value — enforces rendezvous *)
  while r.slot <> None do Condition.wait r.not_full r.mutex done;
  Mutex.unlock r.mutex

let rdv_get (r : rendezvous) : bytes =
  Mutex.lock r.mutex;
  while r.slot = None do Condition.wait r.not_empty r.mutex done;
  let b = Option.get r.slot in
  r.slot <- None;
  Condition.signal r.not_full;
  Mutex.unlock r.mutex;
  b

(* ---------------------------------------------------------------------- *)
(*  Channel table                                                          *)
(*                                                                         *)
(*  Two tables: one for value traffic, one for label traffic.  Keeping    *)
(*  them separate prevents a label message from racing with a value send   *)
(*  on the same (src, dst) pair.                                           *)
(* ---------------------------------------------------------------------- *)

let value_channels : (process * process, rendezvous) Hashtbl.t =
  Hashtbl.create 16

let label_channels : (process * process, rendezvous) Hashtbl.t =
  Hashtbl.create 16

let setup (procs : process list) =
  List.iter (fun src ->
    List.iter (fun dst ->
      if src <> dst then begin
        Hashtbl.replace value_channels (src, dst) (make_rendezvous ());
        Hashtbl.replace label_channels (src, dst) (make_rendezvous ())
      end)
      procs)
    procs

(* ---------------------------------------------------------------------- *)
(*  Process identity (domain-local)                                        *)
(* ---------------------------------------------------------------------- *)

let current_proc : process Domain.DLS.key =
  Domain.DLS.new_key (fun () -> "")

let self () = Domain.DLS.get current_proc

(* ---------------------------------------------------------------------- *)
(*  Lifecycle                                                              *)
(* ---------------------------------------------------------------------- *)

let spawned : (unit Domain.t * string) list ref = ref []
let spawned_mutex = Mutex.create ()

let run (proc : process) (f : unit -> unit) =
  let d = Domain.spawn (fun () ->
    try
      Domain.DLS.set current_proc proc;
      f ()
    with exn ->
      Printf.eprintf "Process %s raised an exception: %s\n" proc (Printexc.to_string exn))
  in
  Mutex.lock spawned_mutex;
  spawned := (d, proc) :: !spawned;
  Mutex.unlock spawned_mutex

let wait_all () =
  List.iter (fun (d, _proc) ->
    (* Domain.join re-raises any exception that escaped the domain *)
    Domain.join d)
    !spawned;
  spawned := []

(* ---------------------------------------------------------------------- *)
(*  Communication                                                          *)
(* ---------------------------------------------------------------------- *)

let get_channel tbl src dst =
  match Hashtbl.find_opt tbl (src, dst) with
  | Some ch -> ch
  | None ->
    failwith (Printf.sprintf "Runtime: no channel from '%s' to '%s' \
                              (was setup called with both processes?)" src dst)

let send (dst : process) (v : 'a) =
  let src = self () in
  let ch  = get_channel value_channels src dst in
  rdv_put ch (Marshal.to_bytes v []);
  bottom

let recv (src : process) (_: bot) : 'a =
  let dst = self () in
  let ch  = get_channel value_channels src dst in
  Marshal.from_bytes (rdv_get ch) 0

let select (dst : process) (lbl : label) =
  let src = self () in
  let ch  = get_channel label_channels src dst in
  rdv_put ch (Marshal.to_bytes lbl [])

let branch (src : process) : label =
  let dst = self () in
  let ch  = get_channel label_channels src dst in
  Marshal.from_bytes (rdv_get ch) 0

(** [select_all c lbl] selects [lbl] towards every member of the census [c].

    This is the projection of [select (P, Cs) "lbl"] for the sender [P]; each
    member of [Cs] projects to an ordinary [branch] from [P], so the receiving
    side is indistinguishable from the concrete-process case. *)
let select_all (c : census) (lbl : label) : unit =
  List.iter (fun dst -> select dst lbl) c

(* ---------------------------------------------------------------------- *)
(*  Multi-shot continuations                                               *)
(*                                                                         *)
(*  A handler case annotated [@multishot] projects to a call to            *)
(*  [clone_continuation], so that the continuation can be resumed more     *)
(*  than once.  OCaml's own continuations are linear, so we re-export the  *)
(*  primitive from the [multicont] library here: generated code already    *)
(*  has [Runtime] opened, and so needs no extra dependency of its own.     *)
(* ---------------------------------------------------------------------- *)

let clone_continuation = Multicont.Deep.clone_continuation

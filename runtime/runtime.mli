(** Runtime support library for generated Choreff code.

    Generated programs import this module for all inter-process communication.
    The current implementation uses OCaml 5 Domains with rendezvous channels
    (synchronous, local).  Swapping the backend (e.g. to ZeroMQ over TCP) only
    requires replacing [runtime.ml]; the interface — and all generated code —
    stays the same. *)

type process = string
type label   = string
type bot = bot -> bot
val bottom : bot

(** {1 Lifecycle}

    Typical usage:
    {[
      Runtime.setup ["Alice"; "Bob"; "Carol"];
      Runtime.run "Alice" (fun () -> alice_main ...);
      Runtime.run "Bob"   (fun () -> bob_main   ...);
      Runtime.run "Carol" (fun () -> carol_main ...);
      Runtime.wait_all ()
    ]}
*)

(** [setup procs] allocates communication channels for every ordered pair of
    processes in [procs].  Must be called once before any [run] call. *)
val setup : process list -> unit

(** [run proc f] spawns [f] in a new Domain, registering [proc] as that
    domain's identity so that [send]/[recv] know the caller's process name.
    Returns immediately; use [wait_all] to join. *)
val run : process -> (unit -> unit) -> unit

(** Block the calling thread until every domain spawned via [run] has
    terminated.  Raises any exception that escaped a child domain. *)
val wait_all : unit -> unit

(** {1 Value communication}

    [send] and [recv] are synchronous rendezvous: both sides block until the
    handshake completes.  This matches the semantics of [com] in the source
    language.

    Values are serialised with [Marshal]; the choreographic type checker
    guarantees that the static types on both sides are compatible. *)

(** [send dst v] sends value [v] to process [dst].  Blocks until [dst] calls
    [recv self_name_of_dst]. *)
val send : process -> 'a -> bot

(** [recv src] blocks until [src] calls [send self_name_of_src] and returns
    the transmitted value. *)
val recv : process -> bot -> 'a

(** {1 Label selection}

    Label selection projects to directed label messages.  [select]/[branch]
    are a thin wrapper over [send]/[recv] on a dedicated label channel so
    that label traffic never races with value traffic. *)

(** [select dst lbl] informs process [dst] of the chosen label. *)
val select : process -> label -> unit

(** [branch src] blocks until [src] calls [select self_name_of_src] and
    returns the chosen label. *)
val branch : process -> label

(** {1 Multi-shot continuations}

    A handler case annotated [[\@multishot]] projects to a call to
    [clone_continuation] on the captured continuation.  OCaml's effect
    continuations are linear — resuming one twice raises
    [Continuation_already_resumed] — so this re-exports the cloning
    primitive from the [multicont] library.  Generated code already has
    [Runtime] in scope, so a client needs no extra dependency. *)

(** [clone_continuation k] returns a copy of the deep continuation [k]
    without consuming [k], allowing both to be resumed. *)
val clone_continuation :
  ('a, 'b) Effect.Deep.continuation -> ('a, 'b) Effect.Deep.continuation

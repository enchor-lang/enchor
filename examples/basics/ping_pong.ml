(** Example 1: communication.

    [A] sends a number to [B]; [B] adds one and sends it back. Every value in
    the choreography has a location ([int [@at A]]), [com (A, B) e] moves a
    value from [A] to [B], and [[%at B e]] runs plain OCaml at [B].

    The second half of the file is the driver: plain OCaml that runs the
    projection of [ping_pong] at each process, one Domain per process. *)

open Runtime

[%%choreff
let ping_pong (A, B) (n : int [@at A]) : int [@at A] =
  let n_B = com (A, B) n in
  let m_B = [%at B (Printf.printf "B received %d\n%!" n_B; n_B + 1)] in
  com (B, A) m_B
]

(* The ppx replaced the block above with [ping_pong_0] (the projection at A)
   and [ping_pong_1] (at B). Each takes the names of the other processes, then
   the parameters; a parameter located elsewhere is [Runtime.bottom]. *)
let run () =
  Runtime.setup [ "A"; "B" ];
  Runtime.run "A" (fun () ->
      let m = ping_pong_0 "B" 41 in
      Printf.printf "A received %d\n%!" m);
  (* B's result is located at A, so B's projection returns [bottom]. *)
  Runtime.run "B" (fun () -> let (_ : Runtime.bot) = ping_pong_1 "A" Runtime.bottom in ());
  Runtime.wait_all ()

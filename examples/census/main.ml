(* Driver for the census examples.

     dune exec examples/census/main.exe

   1. The book-selling protocol of Section 2.6 ([Bookseller_census]), for the
      same three orders as examples/bookseller/main.exe, with the same results.
   2. [Notify.driver], whose census of workers is the literal set {W1, W2}.
   3. [Notify.notify] called directly: its worker projection [notify_1] is run
      at n workers, with n chosen here at run time, and the coordinator's
      projection [notify_0] receives them as one census value. *)

open Runtime

let order (title, budget) =
  let wallet = ref 0 in
  Bookseller_census.shipped := [];
  run "B" (fun () ->
      let (_ : bot) = Bookseller_census.bookseller_0 "S" "K" title budget bottom in ());
  run "S" (fun () ->
      let (_ : bot) = Bookseller_census.bookseller_1 "B" "K" bottom bottom bottom in ());
  run "K" (fun () -> wallet := Bookseller_census.bookseller_2 "B" "S" bottom bottom 1000);
  wait_all ();
  Printf.printf "%S with budget %d: %s, wallet 1000 -> %d\n" title budget
    (match !Bookseller_census.shipped with [] -> "aborted" | _ -> "shipped")
    !wallet

let run_bookseller () =
  print_endline "--- bookseller, Abort(B, [S]) ---";
  setup [ "B"; "S"; "K" ];
  List.iter order
    [ ("Types and Programming Languages", 100);
      ("Practical Foundations", 100);
      ("The Art of Computer Programming", 300) ]

let run_driver () =
  print_endline "--- driver (census fixed to {W1, W2}) ---";
  setup [ "C"; "W1"; "W2" ];
  List.iter (fun ok ->
    run "C"  (fun () -> let (_ : unit) = Notify.driver_0 "W1" "W2" ok in ());
    run "W1" (fun () -> let (_ : bot) = Notify.driver_1 "C" "W2" bottom in ());
    run "W2" (fun () -> let (_ : bot) = Notify.driver_2 "C" "W1" bottom in ());
    wait_all ();
    Notify.flush_log ())
    [ true; false ]

(* The handlers here are what the projections of a choreographic handler for
   [Reject(C, Ws)] would be, written by hand. *)
let run_notify n ok =
  Printf.printf "--- notify (census of %d workers, ok = %b) ---\n%!" n ok;
  let workers = List.init n (fun i -> Printf.sprintf "W%d" i) in
  setup ("C" :: workers);
  run "C" (fun () ->
    match Notify.notify_0 (census_of workers) ok with
    | effect Notify.Reject_0 (procs, msg), _ when procs = census_of workers ->
      Notify.log_reject msg
    | () -> ());
  List.iter (fun w ->
    run w (fun () ->
      let (_ : bot) =
        match Notify.notify_1 "C" bottom with
        | effect Notify.Reject_1 (procs, _), _ when procs = "C" -> bottom
        | v -> v
      in ()))
    workers;
  wait_all ();
  Notify.flush_log ()

let () =
  run_bookseller ();
  run_driver ();
  run_notify 4 false;
  run_notify 2 true

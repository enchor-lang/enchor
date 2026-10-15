(* Runs the accepted test programs and prints what each participant returns. *)

open Accept

let () =
  Runtime.setup [ "P"; "Q" ];
  Runtime.run "P" (fun () -> let (_ : Runtime.bot) = Multishot.both_outcomes_0 "Q" in ());
  Runtime.run "Q" (fun () -> Printf.printf "multishot: Q receives %d\n%!" (Multishot.both_outcomes_1 "P"));
  Runtime.wait_all ()

let () =
  Runtime.setup [ "W"; "L" ];
  Runtime.run "W" (fun () -> Printf.printf "two_party_effect: W computes %d\n%!" (Two_party_effect.logged_sum_0 "L" 3));
  Runtime.run "L" (fun () -> let (_ : Runtime.bot) = Two_party_effect.logged_sum_1 "W" Runtime.bottom in ());
  Runtime.wait_all ()

let () =
  Runtime.setup [ "A"; "B" ];
  List.iter
    (fun n ->
      Runtime.run "A" (fun () -> let (_ : Runtime.bot) = Patterns.guarded_0 "B" n in ());
      Runtime.run "B" (fun () ->
          Printf.printf "patterns: B receives %d for %d\n%!" (Patterns.guarded_1 "A" Runtime.bottom) n);
      Runtime.wait_all ())
    [ 0; 4 ]

let () =
  Runtime.setup [ "A"; "B"; "C" ];
  List.iter
    (fun n ->
      Runtime.run "A" (fun () -> let (_ : Runtime.bot) = Patterns.mixed_0 "B" "C" n in ());
      Runtime.run "B" (fun () -> let (_ : Runtime.bot) = Patterns.mixed_1 "A" "C" Runtime.bottom in ());
      Runtime.run "C" (fun () ->
          Printf.printf "patterns: C receives %d for %d\n%!" (Patterns.mixed_2 "A" "B" Runtime.bottom) n);
      Runtime.wait_all ())
    [ 0; 5 ]

let () =
  Runtime.setup [ "S"; "C" ];
  Runtime.run "S" (fun () -> Proxy.notify_0 "C" 41);
  Runtime.run "C" (fun () -> let (_ : Runtime.bot) = Proxy.notify_1 "S" Runtime.bottom in ());
  Runtime.wait_all ()

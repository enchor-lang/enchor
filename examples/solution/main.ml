(* Runs both solutions of the task in examples/README.md.

     dune exec examples/solution/main.exe *)

let () =
  Runtime.setup [ "W"; "M" ];
  print_endline "== part 1";
  Runtime.run "W" (fun () -> Task1.run_batch_0 "M");
  Runtime.run "M" (fun () -> let (_ : Runtime.bot) = Task1.run_batch_1 "W" in ());
  Runtime.wait_all ();
  Printf.printf "ran: %s\n" (String.concat ", " (List.rev !Task1.done_jobs));
  print_endline "== part 2";
  Runtime.run "W" (fun () -> Task2.run_batch_0 "M");
  Runtime.run "M" (fun () -> let (_ : Runtime.bot) = Task2.run_batch_1 "W" in ());
  Runtime.wait_all ();
  Printf.printf "ran: %s\n" (String.concat ", " (List.rev !Task2.done_jobs))

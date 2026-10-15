(* Driver for the approval workflow: runs the projections of
   [Approval.run_batch] at W and M, then prints the jobs that W ran.

     dune exec examples/starter/main.exe *)

let () =
  Runtime.setup [ "W"; "M" ];
  Runtime.run "W" (fun () -> Approval.run_batch_0 "M");
  Runtime.run "M" (fun () -> let (_ : Runtime.bot) = Approval.run_batch_1 "W" in ());
  Runtime.wait_all ();
  Printf.printf "ran: %s\n" (String.concat ", " (List.rev !Approval.done_jobs))

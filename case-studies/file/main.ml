(* Driver for Case Study 2: for every path, runs the projections of
   [File.print_file] (failures propagated by hand) and of [File.print_file2]
   (failures raised as an effect) at C and S.

     dune exec case-studies/file/main.exe                    # "/valid/path", "/invalid/path"
     dune exec case-studies/file/main.exe -- /some/path      # custom paths

   The server accepts only "/valid/path".  Success is printed on stdout and
   failure on stderr; both are flushed after each run, so the two streams
   interleave in program order. *)

let run_both ~name print_file_c print_file_s path =
  Printf.printf "%s %s: %!" name path;
  Runtime.run "C" (fun () -> ignore (print_file_c "S" path));
  Runtime.run "S" (fun () -> ignore (print_file_s "C" Runtime.bottom));
  Runtime.wait_all ();
  flush stdout;
  flush stderr

let () =
  let paths =
    match List.tl (Array.to_list Sys.argv) with
    | [] -> [ "/valid/path"; "/invalid/path" ]
    | ps -> ps
  in
  Runtime.setup [ "C"; "S" ];
  List.iter (run_both ~name:"print_file " File.print_file_0 File.print_file_1) paths;
  List.iter (run_both ~name:"print_file2" File.print_file2_0 File.print_file2_1) paths

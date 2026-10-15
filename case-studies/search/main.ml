(* Driver for Case Study 1: runs the projections of [Search.find_record] at S
   and C, once per target record, and prints C's result.

     dune exec case-studies/search/main.exe                  # "Record 5", "Record 10"
     dune exec case-studies/search/main.exe -- "Record 3"    # custom targets

   The database holds "Record 0" to "Record 9". *)

let find target =
  (* S's projection returns [bottom] : [Runtime.bot], a function type, so it is
     bound rather than passed to [ignore] (warning 5). *)
  Runtime.run "S" (fun () -> let (_ : Runtime.bot) = Search.find_record_0 "C" Runtime.bottom in ());
  Runtime.run "C" (fun () ->
      if Search.find_record_1 "S" target then Printf.printf "Found record: %s\n" target
      else Printf.printf "Record not found\n");
  Runtime.wait_all ();
  flush stdout

let () =
  let targets =
    match List.tl (Array.to_list Sys.argv) with
    | [] -> [ "Record 5"; "Record 10" ]
    | ts -> ts
  in
  Runtime.setup [ "S"; "C" ];
  List.iter find targets

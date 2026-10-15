(* Runs one of the basic examples, or all of them in order.

     dune exec examples/basics/main.exe                 # all three
     dune exec examples/basics/main.exe -- guess        # one of them *)

let examples = [ ("ping_pong", Ping_pong.run); ("guess", Guess.run); ("ask", Ask.run) ]

let () =
  match List.tl (Array.to_list Sys.argv) with
  | [] -> List.iter (fun (name, run) -> Printf.printf "== %s\n%!" name; run ()) examples
  | [ name ] when List.mem_assoc name examples -> (List.assoc name examples) ()
  | _ ->
      prerr_endline "usage: main.exe [ping_pong | guess | ask]";
      exit 2

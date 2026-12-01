(* Driver for Case Study 3: runs the projections of [Specdec.decode] at D and
   T, then checks the result against greedy decoding with the target model
   alone.  T prints each window it verifies.

     dune exec case-studies/specdec/main.exe                       # defaults
     WINDOW=3 PROMPT="a dog" dune exec case-studies/specdec/main.exe

   The defaults are WINDOW=4, MAX_LEN=20 and PROMPT="the cat".  The models
   know only the words of the corpus in [specdec.ml]. *)

let () =
  Runtime.setup [ "D"; "T" ];
  let result = ref [] in
  Runtime.run "D" (fun () ->
      match Specdec.decode_0 "T" Specdec.prompt with
      | Specdec.Finished_0 text -> result := text
      | Specdec.Reject_0 _ -> print_endline "D: unhandled rejection");
  Runtime.run "T" (fun () -> let (_ : Runtime.bot) = Specdec.decode_1 "D" Runtime.bottom in ());
  Runtime.wait_all ();
  let expected = Specdec.target_only Specdec.prompt in
  Printf.printf "result:      %s\n" (Specdec.show !result);
  Printf.printf "target only: %s\n" (Specdec.show expected);
  Printf.printf "draft only:  %s\n" (Specdec.show (Specdec.draft_only Specdec.prompt));
  Printf.printf "%s as the target alone; %d tokens with %d target-model passes (one per window, instead of one per token)\n"
    (if !result = expected then "same text" else "MISMATCH:")
    (List.length expected - List.length Specdec.prompt)
    !Specdec.verifications;
  Printf.printf "(the %d passes checked %d positions in all)\n" !Specdec.verifications !Specdec.target_calls

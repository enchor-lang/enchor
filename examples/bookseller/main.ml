(* Driver for the book-selling protocol of the paper's introduction: runs the
   projections of [Bookseller.bookseller] at B, S and K for each order.

     dune exec examples/bookseller/main.exe                    # three default orders
     dune exec examples/bookseller/main.exe -- "Practical Foundations" 150

   An order is a title and the buyer's budget. The bank's wallet starts at 1000
   for every order. The seller stocks "Types and Programming Languages" (90) and
   "Practical Foundations" (120). *)

let order (title, budget) =
  let wallet = ref 0 in
  Bookseller.shipped := [];
  Runtime.run "B" (fun () ->
      let (_ : Runtime.bot) = Bookseller.bookseller_0 "S" "K" title budget Runtime.bottom in ());
  Runtime.run "S" (fun () ->
      let (_ : Runtime.bot) =
        Bookseller.bookseller_1 "B" "K" Runtime.bottom Runtime.bottom Runtime.bottom in ());
  Runtime.run "K" (fun () ->
      wallet := Bookseller.bookseller_2 "B" "S" Runtime.bottom Runtime.bottom 1000);
  Runtime.wait_all ();
  Printf.printf "%S with budget %d: %s, wallet 1000 -> %d\n" title budget
    (match !Bookseller.shipped with [] -> "aborted" | _ -> "shipped")
    !wallet

let () =
  let orders =
    match List.tl (Array.to_list Sys.argv) with
    | [] ->
        [ ("Types and Programming Languages", 100);  (* in stock, affordable *)
          ("Practical Foundations", 100);            (* in stock, too expensive *)
          ("The Art of Computer Programming", 300) ] (* out of stock *)
    | [ title; budget ] -> [ (title, int_of_string budget) ]
    | _ -> prerr_endline "usage: main.exe [TITLE BUDGET]"; exit 2
  in
  Runtime.setup [ "B"; "S"; "K" ];
  List.iter order orders

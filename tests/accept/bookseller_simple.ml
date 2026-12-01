(* Figure 18 of the paper (§B.1): a simplified book-selling choreography that shows
   the surface syntax.  The local functions are stubs. *)
open Runtime
open Effect
open Effect.Deep

let checkInventory title = title <> "Out of Print"
let getPrice _ = 42
let pay price = Printf.printf "bookseller_simple: B pays %d\n%!" price
let refund () = print_endline "bookseller_simple: K refunds"
let settle () = print_endline "bookseller_simple: K settles"

[%%choreff
  [@@@effects_check]
  type _ Effect.t += Abort: (unit [@at B]) -> (unit [@at B]) t [@procs (B, S)]

  let bookseller(B, S, K) (title: string [@at B]) : unit [@at K] =
    match
      let title_S = com (B, S) title in
      if [%at S (checkInventory title_S)] then
        (select (S, B) "in_stock";
         let price = com (S, B) [%at S (getPrice title_S)] in
         [%at B (pay price)])
      else
        (select (S, B) "out_of_stock";
         perform ((Abort (B, S)) (() [@at B])))
    with
    | effect (Abort ()), _ [@procs (B, S)] ->
      select (B, K) "abort";
      [%at K (refund ())]
    | _ ->
      select (B, K) "deal";
      [%at K (settle ())]
]

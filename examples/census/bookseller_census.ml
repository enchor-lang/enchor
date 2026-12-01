(** The book-selling choreography of [examples/bookseller/bookseller.ml]
    (the paper's Figure 1), written in the census-polymorphic style of
    Section 2.6.

    The effect signature [Abort] takes a process parameter [A] and a census
    parameter [C], a set of any number of processes; the brackets in
    [[@procs (A, [C])]] declare [C] a census.  At the raise sites and the
    handler, the census is instantiated with the singleton set [[S]], as
    Section 2.6 writes [Abort(B | {S})].  So [Abort] no longer fixes the number
    of core processes, and could be raised in another choreography by a
    different set of them.

    Only those three lines differ from [bookseller.ml], and as Section 2.6
    says, the projections are the same, except that the effect's projected
    constructors carry a census ([census_of [proc_S]]) where they carried a
    process.  The driver is [main.ml]. *)

open Runtime
open Effect
open Effect.Deep

(* The seller's inventory: titles and prices. *)
let inventory = [ ("Types and Programming Languages", 90); ("Practical Foundations", 120) ]
let check_inventory title = List.mem_assoc title inventory
let get_price title = List.assoc title inventory

(* Titles shipped by the seller, for the driver to report. *)
let shipped : string list ref = ref []
let ship_product title = shipped := title :: !shipped

[%%choreff
[@@@effects_check]

(* [C] is a census parameter: written in brackets where it is declared. *)
type _ Effect.t += Abort : (unit [@at A]) -> (int [@at A]) t [@procs (A, [C])]

let bookseller (B, S, K) (title_B : string [@at B]) (budget_B : int [@at B])
    (wallet : int [@at K]) : int [@at K] =
  let budget_K = com (B, K) budget_B in
  let wallet = [%at K (wallet - budget_K)] in
  match
    let title_S = com (B, S) title_B in
    if [%at S (check_inventory title_S)] then
      (select (S, B) "in_stock";
       let price_S = [%at S (get_price title_S)] in
       let price_B = com (S, B) price_S in
       if [%at B (price_B <= budget_B)] then
         (select (B, S) "buy";
          [%at S (ship_product title_S)];
          price_B)
       else
         (select (B, S) "cancel";
          perform ((Abort(B, [S])) (() [@at B]))))
    else
      (select (S, B) "out_of_stock";
       perform ((Abort(B, [S])) (() [@at B])))
  with
  | effect (Abort _), _k [@procs (B, [S])] ->
      select (B, K) "abort";
      [%at K (wallet + budget_K)]
  | price_B ->
      select (B, K) "deal";
      let price_K = com (B, K) price_B in
      [%at K (wallet + (budget_K - price_K))]
]

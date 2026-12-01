(** The book-selling protocol of the paper's introduction (Section 2, Figure 1).

    A buyer [B] asks a seller [S] for a book, with a budget it first transfers
    to the bank [K]. If the book is in stock and within the budget, [B] buys it
    and [K] settles the payment; otherwise [B] or [S] performs the abortive
    effect [Abort(B, S)], and [K] refunds the budget. [K] takes no part in the
    handled transaction, only in the handler. The projections correspond to
    the local programs of Figure 1 (lines 29-73). The driver is [main.ml].

    Differences from Figure 1:
    - [Abort]'s result type is [int] at [B], where Figure 1 has [void], because
      the ppx has no empty type. [Abort] is never resumed, so no result is ever
      produced, and the type matches the [price_B] that the handled body
      otherwise returns.
    - The wallet is threaded functionally: [bookseller] returns [K]'s new
      balance, where Figure 1 updates [wallet] in place. *)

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

type _ Effect.t += Abort : (unit [@at B]) -> (int [@at B]) t [@procs (B, S)]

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
          perform ((Abort(B, S)) (() [@at B]))))
    else
      (select (S, B) "out_of_stock";
       perform ((Abort(B, S)) (() [@at B])))
  with
  | effect (Abort _), _k [@procs (B, S)] ->
      select (B, K) "abort";
      [%at K (wallet + budget_K)]
  | price_B ->
      select (B, K) "deal";
      let price_K = com (B, K) price_B in
      [%at K (wallet + (budget_K - price_K))]
]

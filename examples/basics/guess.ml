(** Example 2: choice.

    [A] picks a secret number between 1 and 100, and [B] finds it by binary
    search. After each guess, [A] decides whether it was correct, too low or
    too high. Only [A] can evaluate that condition, so in each branch [A]
    first tells [B] which branch it took, with [select (A, B) "label"]. Without
    the [select]s, [B] could not know whether to guess again, and the ppx
    rejects the program ("cannot merge branches"). *)

open Runtime

[%%choreff
let rec guess (A, B) (secret : int [@at A]) (lo : int [@at B]) (hi : int [@at B])
    : int [@at B] =
  let g = [%at B ((lo + hi) / 2)] in
  let _ = [%at B (Printf.printf "B guesses %d\n%!" g)] in
  let g_A = com (B, A) g in
  if [%at A (g_A = secret)] then
    (select (A, B) "correct"; g)
  else if [%at A (g_A < secret)] then
    (select (A, B) "higher"; guess (A, B) secret [%at B (g + 1)] hi)
  else
    (select (A, B) "lower"; guess (A, B) secret lo [%at B (g - 1)])
]

let run () =
  Runtime.setup [ "A"; "B" ];
  Runtime.run "A" (fun () ->
      let (_ : Runtime.bot) = guess_0 "B" 73 Runtime.bottom Runtime.bottom in ());
  Runtime.run "B" (fun () ->
      let n = guess_1 "A" Runtime.bottom 1 100 in
      Printf.printf "B found %d\n%!" n);
  Runtime.wait_all ()

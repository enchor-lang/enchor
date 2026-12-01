(** Case Study 3: Speculation with Rollback (Figure 18).

    Speculative decoding across a device [D] and a server [T]: a small draft
    model runs on [D], a large target model on [T].  [generate] is an
    ordinary greedy decoding loop on [D]: it asks the draft model for the next
    token and performs [Next(D)] with it.  It knows nothing about speculation
    or about [T].

    [speculate] handles [Next] at [D] alone, in a [[@multishot]] handler case.
    It resumes the continuation at once with the drafted token, so the draft
    model runs ahead, and at the end of every window of [window] tokens it
    performs [Check(D)] on the text so far.  If the target model rejects the
    token at position [i], the handler invocation for position [i] resumes its
    continuation a second time, with the target model's token, which rewinds
    the drafter to position [i].  A rejection found at a later invocation is
    returned as [Reject] through the nested resumptions until it reaches the
    invocation for position [i].

    [decode] handles [Check]: [D] sends the text to [T], whose target model
    checks the last window, and the verdict resumes the continuation.  [T] is
    a peripheral process of this handler, so it hears from [D] once per window
    rather than once per token.  The result is the target model's own greedy
    decoding.  The driver is [main.ml].

    The figure omits everything outside the [[%%choreff ...]] block, defined
    here: the two models (n-gram models over a tiny corpus), [verify], and the
    helpers [window_ends], [rejected_before] and [token_at].  The environment
    variables [WINDOW], [MAX_LEN] and [PROMPT] override the window size (4),
    the length of the text in words (20) and the prompt ("the cat"). *)

open Runtime
open Effect
open Effect.Deep

type words = string list
type fix = int * string            (* a rejected position and the target's token there *)
type fix_opt = fix option

(* ---- Two greedy n-gram models trained on a tiny corpus ---- *)

let corpus =
  String.split_on_char ' '
    "the cat sat on the mat . the dog sat on the rug . the cat chased the dog \
     around the garden . the dog chased the ball around the garden . the cat \
     sat on the rug by the fire . a dog sat by the door . the cat slept on the \
     mat by the door . the dog slept by the fire ."

(* The most frequent word after [context] in the corpus (ties: the smaller
   word), or [None] if [context] never occurs. *)
let most_frequent_after context =
  let n = List.length context in
  let rec go ws acc =
    if List.length ws <= n then acc
    else
      let acc =
        if List.filteri (fun i _ -> i < n) ws = context then List.nth ws n :: acc else acc
      in
      go (List.tl ws) acc
  in
  match go corpus [] with
  | [] -> None
  | nexts ->
    let count w = List.length (List.filter (( = ) w) nexts) in
    Some
      (List.fold_left
         (fun best w ->
           if count w > count best || (count w = count best && w < best) then w else best)
         (List.hd nexts) nexts)

let last k text = List.filteri (fun i _ -> i >= List.length text - k) text

(* Draft model: bigram.  Target model: trigram, backing off to bigram. *)
let draft_model text = Option.value ~default:"." (most_frequent_after (last 1 text))

let target_model text =
  match most_frequent_after (last 2 text) with
  | Some w -> w
  | None -> draft_model text

(* Defaults can be overridden with WINDOW, MAX_LEN and PROMPT. *)
let env name default = Option.value ~default (Sys.getenv_opt name)
let window = int_of_string (env "WINDOW" "4")
let max_len = int_of_string (env "MAX_LEN" "20")
let prompt = String.split_on_char ' ' (env "PROMPT" "the cat")

(* ---- Helpers of [speculate] (local at D) ---- *)

(* Whether the token at position [pos] ends a window (or the text). *)
let window_ends pos = (pos + 1) mod window = 0 || pos + 1 = max_len

(* Whether the verdict [v] rejects a position before [pos]. *)
let rejected_before pos = function Some (i, _) -> i < pos | None -> false

(* The token to resume position [pos] with: the target's if [v] rejects
   [pos], otherwise the drafted [tok]. *)
let token_at pos v tok = match v with Some (i, w) when i = pos -> w | _ -> tok

(* ---- Verification at T ---- *)

let verifications = ref 0  (* calls of [verify], i.e. batched target passes *)
let target_calls = ref 0   (* positions checked, i.e. unbatched target calls *)

(* Check the last window of [text] (never the prompt) against the target
   model; return the first disagreement and the target's token there. *)
let verify text =
  incr verifications;
  let from = max (List.length prompt) (List.length text - window) in
  let rec check i =
    if i >= List.length text then None
    else begin
      incr target_calls;
      let expected = target_model (List.filteri (fun j _ -> j < i) text) in
      if expected = List.nth text i then check (i + 1) else Some (i, expected)
    end
  in
  let v = check from in
  Printf.printf "  T: verify %-28s %s\n%!"
    (String.concat " " (List.filteri (fun j _ -> j >= from) text))
    (match v with
     | None -> "accept"
     | Some (i, w) -> Printf.sprintf "reject %S at %d, use %S" (List.nth text i) i w);
  v

(* Plain greedy decoding with one model alone, for comparison. *)
let rec target_only text =
  if List.length text >= max_len then text else target_only (text @ [ target_model text ])

let rec draft_only text =
  if List.length text >= max_len then text else draft_only (text @ [ draft_model text ])

let show text = String.concat " " text

[%%choreff
[@@@effects_check]

type _ Effect.t +=
  | Next: (words [@at P]) * (string [@at P])
      -> (string [@at P]) t [@procs P]
  | Check: (words [@at P])
      -> (fix_opt [@at P]) t [@procs P]
type [@procs A] verdict =
  | Finished of (words [@at A])
  | Reject of (fix [@at A])

let [@effects [Next(D)]] rec generate(D)
    (text: words [@at D]) : words [@at D] =
  if [%at D (List.length text >= max_len)]
  then text
  else
    (let tok = perform ((Next(D))
       (text, [%at D (draft_model text)])) in
     generate(D) [%at D (text @ [tok])])

let [@effects [Check(D)]] speculate(D)
    (prompt: words [@at D]) : verdict [@procs D] =
  match generate(D) prompt with
  | effect (Next (text, tok)), k
      [@procs D] [@multishot] ->
    let pos = [%at D (List.length text)] in
    let v = if [%at D (window_ends pos)] then
      perform ((Check(D)) [%at D (text @ [tok])])
      else [%at D None] in
    if [%at D (rejected_before pos v)]
    then (Reject(D)) [%at D (Option.get v)]
    else
      (match k [%at D (token_at pos v tok)] with
       | Reject fix ->
         if [%at D (fst fix = pos)]
         then k [%at D (snd fix)]
         else (Reject(D)) fix
       | Finished text -> (Finished(D)) text)
  | text -> (Finished(D)) text

let decode(D, T)
    (prompt: words [@at D]) : verdict [@procs D] =
  match speculate(D) prompt with
  | effect (Check text), k [@procs D] ->
    select (D, T) "check";
    let text_T = com (D, T) text in
    k (com (T, D) [%at T (verify text_T)])
  | v -> select (D, T) "done"; v
]

(** Prototype case study: speculative decoding across a device and a server.

    A small draft model runs on a device [D]; a large target model runs on a
    server [T].  [generate] is an ordinary greedy decoding loop on [D]: it
    asks the draft model for the next token and performs [Next(D)] with it.
    It knows nothing about speculation or about [T].

    Two handlers make the decoding speculative.

    - [speculate(D)] runs on the device only and never communicates.  At each
      [Next], it resumes the continuation at once with the drafted token, so
      the draft model runs ahead.  At the end of every window of [window]
      tokens, it performs [Check(D)] on the window.  If the window is
      rejected at position [i], the verdict [Reject (i, fix)] is returned up
      through the handler to the [Next] at position [i], which resumes its
      continuation a second time, with the target's token [fix].  That
      rewinds the drafter to position [i].  (What is rewound is the
      continuation; the drafter's only state is the immutable [text].)

    - [decode(D, T)] handles [Check(D)]: it sends the window to [T], whose
      target model checks it, and resumes with the verdict.  [T] is a
      peripheral process of this handler, so it hears from [D] once per
      window, not once per token.

    The result is the target model's own greedy decoding. *)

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

(* Verification at [T]: check the tokens of [text] from position [from] on
   against the target model; return the first disagreement. *)
let verifications = ref 0
let target_calls = ref 0   (* positions checked, i.e. unbatched target calls *)

let verify from text =
  incr verifications;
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

type [@procs A] verdict = Finished of (words [@at A]) | Reject of (fix [@at A])

type _ Effect.t +=
  | Next : (words [@at P]) * (string [@at P]) -> (string [@at P]) t [@procs P]
  | Check : (int [@at P]) * (words [@at P]) -> (fix_opt [@at P]) t [@procs P]

(* The drafter: ordinary greedy decoding with the draft model. *)
let [@effects [Next(D)]] rec generate(D) (text : words [@at D]) : words [@at D] =
  if [%at D (List.length text >= max_len)] then text
  else
    (let tok = perform ((Next(D)) (text, [%at D (draft_model text)])) in
     generate(D) [%at D (text @ [tok])])

(* Resume the checkpoint at position [pos] with [tok]; if the target later
   rejects position [pos], resume it again with the target's token. *)
let [@effects [Check(D)]] resume_at(D)
    (k : ((string [@at D]) -> (verdict [@procs D])) [@effects [Check(D)]])
    (pos : int [@at D]) (tok : string [@at D]) : verdict [@procs D] =
  match k tok with
  | Reject fix ->
    if [%at D (fst fix = pos)] then
      (let _ = [%at D (Printf.printf "D: rewind to %d, resume with %S\n%!" pos (snd fix))] in
       k [%at D (snd fix)])
    else (Reject(D)) fix
  | Finished text -> (Finished(D)) text

(* Speculation, on the device alone. *)
let [@effects [Check(D)]] speculate(D) (prompt : words [@at D]) : verdict [@procs D] =
  match generate(D) prompt with
  | effect (Next (text, tok)), k [@procs D] [@multishot] ->
    let pos = [%at D (List.length text)] in
    if [%at D ((pos + 1) mod window <> 0 && pos + 1 < max_len)] then resume_at(D) k pos tok
    else
      (let v = perform ((Check(D)) ([%at D (max (List.length prompt) (pos + 1 - window))],
                                     [%at D (text @ [tok])])) in
       if [%at D (v = None)] then resume_at(D) k pos tok
       else if [%at D (fst (Option.get v) = pos)] then resume_at(D) k pos [%at D (snd (Option.get v))]
       else (Reject(D)) [%at D (Option.get v)])
  | text -> (Finished(D)) text

(* Verification, on the server: one exchange per window. *)
let decode(D, T) (prompt : words [@at D]) : verdict [@procs D] =
  match speculate(D) prompt with
  | effect (Check (from, text)), k [@procs D] ->
    select (D, T) "check";
    let from_T = com (D, T) from in
    let text_T = com (D, T) text in
    k (com (T, D) [%at T (verify from_T text_T)])
  | v -> select (D, T) "done"; v
]

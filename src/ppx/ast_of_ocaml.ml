(** Helpers for deconstructing choreographic syntax within the ppxlib AST.

    The surface syntax for [let%choreff] uses two annotation mechanisms:

    {ul
      {li [[@at P]] attributes on types:  [n : int [@at A]]}
      {li [[%at P expr]] extensions on expressions: [[%at A (Int.to_string i)]]}
    }

    and special function-call idioms recognised by name:

    {ul
      {li [com (P, Q) e]              — value communication from P to Q}
      {li [select (P, Q) "lbl"; rest] — label selection from P to Q}
      {li [perform (Eff (P, Q) arg)]  — choreographic effect perform}
      {li [M.f (P) args]              — the OCaml function [M.f] called
                                         locally at P, i.e. [[%at P M.f] args]}
    }

    A full [let%choreff] binding looks like:

    {[
      let%choreff f (A, B) (n : int [@at A]) (i : int [@at A]) : unit [@at A] =
        body
    ]}

    Note: this code targets OCaml 5.x / ppxlib 0.38 (pinned in [flake.nix]),
    where functions are represented as [Pexp_function (params, constraint, body)]
    rather than the older [Pexp_fun (label, default, pat, body)].
*)

open Ppxlib
open Ast_pattern

exception Parse_error of string
let parse_error fmt = Printf.ksprintf (fun msg -> raise (Parse_error msg)) fmt

(* ------------------------------------------------------------------ *)
(** {1 Process and census arguments}

    See [census.md] for the design.  A *census* is an opaque set of processes a
    definition may be parameterised over; it projects to exactly one binding,
    shared by every member. *)

(** A census argument at a use site. *)
type census_arg =
  | CVar of string        (** a census parameter in scope, e.g. [Rest] *)
  | CSet of string list   (** a bracketed literal set of concrete processes,
                              e.g. [[B; C]]; kept sorted and duplicate-free *)

(** A process-argument list at a use site: concrete processes, then censuses.

    The two-field shape enforces the "concrete arguments before census
    arguments" convention structurally, so downstream code never re-checks it. *)
type proc_args = {
  pa_procs  : string list;
  pa_census : census_arg list;
}

(** A single slot of a process-argument list, as *parsed*.

    A bare capitalised name cannot be classified without scope — it denotes a
    census iff it is bound as one — so parsing yields slots and
    {!resolve_proc_slots} does the classification once the census variables in
    scope are known. *)
type proc_slot =
  | SName of string       (** a bare name: concrete process or census variable *)
  | SSet  of string list  (** a bracketed list: [[B; C]], or [[Rest]] at a binder *)

let no_census (ps : string list) : proc_args = { pa_procs = ps; pa_census = [] }

let proc_args_arity (a : proc_args) : int =
  List.length a.pa_procs + List.length a.pa_census

let census_arg_names = function CVar x -> [x] | CSet ps -> ps

(** Every name mentioned by [a], with literal sets flattened.  A [CVar] yields
    the census variable's own name, which is how a census appears in
    [Choreo_tc.tc_env.procs]. *)
let proc_args_names (a : proc_args) : string list =
  a.pa_procs @ List.concat_map census_arg_names a.pa_census

let compare_census_arg a b =
  match a, b with
  | CVar x, CVar y -> String.compare x y
  | CSet x, CSet y -> List.compare String.compare x y
  | CVar _, CSet _ -> -1
  | CSet _, CVar _ -> 1

let compare_proc_args a b =
  let c = List.compare String.compare a.pa_procs b.pa_procs in
  if c <> 0 then c else List.compare compare_census_arg a.pa_census b.pa_census

let string_of_census_arg = function
  | CVar x  -> x
  | CSet ps -> "[" ^ String.concat "; " ps ^ "]"

let string_of_proc_args (a : proc_args) : string =
  String.concat ", " (a.pa_procs @ List.map string_of_census_arg a.pa_census)

(** [resolve_proc_slots ~census_vars slots] classifies each slot at a *use*
    site.  Bare names in [census_vars] become [CVar]s; bracketed lists become
    [CSet]s.  Fails if a concrete argument follows a census argument. *)
let resolve_proc_slots ~(census_vars : string list) (slots : proc_slot list)
    : (proc_args, string) result =
  let bracketed_census =
    List.concat_map (function
      | SSet ps -> List.filter (fun p -> List.mem p census_vars) ps
      | SName _ -> []) slots in
  if bracketed_census <> [] then
    Error (Printf.sprintf
      "Choreff: %s is a census variable, not a process\n\
       Hint: at a use site a census variable is written bare, as in (C, %s);\n\
       brackets are for a literal set of concrete processes, as in (C, [B; D])"
      (String.concat ", " bracketed_census) (List.hd bracketed_census))
  else
  let classified = List.map (function
    | SName x when List.mem x census_vars -> Either.Right (CVar x)
    | SName x -> Either.Left x
    | SSet ps -> Either.Right (CSet (List.sort_uniq String.compare ps))
  ) slots in
  let rec split acc = function
    | Either.Left p :: rest -> split (p :: acc) rest
    | rest ->
      let census = List.map (function
        | Either.Right c -> Ok c
        | Either.Left p  -> Error p) rest in
      (match List.find_map (function Error p -> Some p | Ok _ -> None) census with
       | Some p ->
         Error (Printf.sprintf
           "Choreff: process argument %s appears after a census argument\n\
             Hint: write concrete processes first, then censuses, as in (A, B, [Cs])" p)
       | None ->
         Ok { pa_procs = List.rev acc;
              pa_census = List.filter_map (function Ok c -> Some c | Error _ -> None) census })
  in
  split [] classified

(** [split_proc_params slots] classifies a *binding* position — a definition's
    parameter list or an effect signature's [[\@procs]].  Here [[X]] declares
    [X] to be a census parameter, so every bracketed slot must be a singleton. *)
let split_proc_params (slots : proc_slot list) : (string list * string list, string) result =
  let rec go procs census = function
    | [] -> Ok (List.rev procs, List.rev census)
    | SName x :: rest ->
      if census <> [] then
        Error (Printf.sprintf
          "Choreff: process parameter %s appears after a census parameter\n\
           Hint: write concrete processes first, then censuses, as in (A, B, [Cs])" x)
      else go (x :: procs) census rest
    | SSet [x] :: rest -> go procs (x :: census) rest
    | SSet ps :: _ ->
      Error (Printf.sprintf
        "Choreff: [%s] is not a census parameter\n\
         Hint: a census parameter is declared as a one-element list, e.g. [Cs]"
        (String.concat "; " ps))
  in
  go [] [] slots

(** One participant slot of a use site, in projection-index order: the concrete
    processes first, then the censuses.  This is the unit that a projection
    index counts, so it is what both passes iterate over. *)
type participant =
  | PSProc   of string
  | PSCensus of census_arg

let participants_of_proc_args (a : proc_args) : participant list =
  List.map (fun p -> PSProc p) a.pa_procs
  @ List.map (fun c -> PSCensus c) a.pa_census

let participant_names = function
  | PSProc p   -> [p]
  | PSCensus c -> census_arg_names c

(** [resolve_participant ~census_vars slot] classifies a single slot, for the
    forms that take one participant at a time ([select]'s two endpoints). *)
let resolve_participant ~(census_vars : string list) (slot : proc_slot) : participant =
  match slot with
  | SName x when List.mem x census_vars -> PSCensus (CVar x)
  | SName x -> PSProc x
  | SSet ps -> PSCensus (CSet (List.sort_uniq String.compare ps))

(** [participant_index parts proc] is the projection index of [proc] among
    [parts], or [None] when [proc] takes no part.

    A process takes part in a census slot either by being a member of a literal
    set, or by *being* the census variable: inside a definition body a census
    parameter names its own generic member, which is the single projection every
    member of that census runs. *)
let participant_index (parts : participant list) (proc : string) : int option =
  List.find_index (fun part -> List.mem proc (participant_names part)) parts

(** A single choreographic effect call — an effect name applied to process and
    census arguments.  E.g. [Log(A, B)] becomes
    [{eff_name="Log"; eff_proc_args={pa_procs=["A";"B"]; pa_census=[]}}], and
    [Error(C, [Rest])] carries [pa_census = [CVar "Rest"]]. *)
type eff_call = {
  eff_name     : string;
  eff_proc_args: proc_args;
}

let compare_eff_call a b =
  let c = String.compare a.eff_name b.eff_name in
  if c <> 0 then c
  else compare_proc_args a.eff_proc_args b.eff_proc_args

let string_of_eff_call {eff_name; eff_proc_args} =
  if proc_args_arity eff_proc_args = 0 then eff_name
  else Printf.sprintf "%s(%s)" eff_name (string_of_proc_args eff_proc_args)

(** A declared or inferred effect set.  An absent [[@effects ...]] attribute
    and an explicitly empty one are both represented as [[]]; the [effects_check]
    flag, not this type, decides whether the distinction would matter. *)
type eff_set = eff_call list

type handler_branch_type =
  | Pattern of pattern * expression
  | Handle of string * proc_slot list * pattern * string * expression * bool
  (** [Handle (eff_name, procs, eff_arg_pat, cont_pat, handler_body, is_multishot)] represents a handler case of the form:
      | effect (Eff eff_arg_pat), cont cont_pat [@procs (P,...)] [@multishot]? -> handler_body
      where [is_multishot] is true if the optional [@multishot] attribute is present. *)

(* ------------------------------------------------------------------ *)
(** {1 Common sub-patterns}

    Reusable [Ast_pattern] fragments shared across the helpers below.
    Note: [pexp_construct] and friends extract [.txt] internally, so
    the longident sub-pattern is [(longident, ...)] not [(longident loc, ...)].
    Similarly, [extension] handles the name's location wrapper. *)

(** Matches a bare Lident constructor [P] with no argument — e.g. [A], [Alice].
    Captures the constructor name as a string.
    Defined as a function to avoid the value restriction: each call site gets a
    fresh type instantiation, allowing it to be used in different type contexts. *)
let lident_ctor () = pexp_construct (lident __) none

(** Matches a parameter pattern, capturing its pattern. *)
let p_param () = pparam_val nolabel none __

(** Matches a process parameter pattern, capturing its name. *)
let proc_param () = alt (ppat_var __) (ppat_construct (lident __) none)

(* ------------------------------------------------------------------ *)
(** {1 Attribute helpers} *)

(** [get_at_attribute attrs] searches [attrs] for [[@at P]] where [P] is a
    capitalised constructor name (e.g. [A], [Alice]).
    Returns [Some "A"] on success, [None] if no such attribute is present. *)
let get_at_attribute (attrs : attributes) : string option =
  List.find_map (fun attr ->
    if attr.attr_name.txt = "at" then
      parse (single_expr_payload (lident_ctor ())) attr.attr_name.loc attr.attr_payload
        ~on_error:(fun () -> None)
        (fun proc -> Some proc)
    else None
  ) attrs

(** [parse_proc_slot e] parses one slot of a process-argument list: a bare
    constructor [B], or a bracketed list of constructors [[B; C]]. *)
let parse_proc_slot (e : expression) : proc_slot option =
  if e.pexp_attributes <> [] then None
  else
  parse (lident_ctor ()) e.pexp_loc e
    (fun p -> Some (SName p))
    ~on_error:(fun () ->
  parse (elist (lident_ctor ())) e.pexp_loc e
    (fun ps -> Some (SSet ps))
    ~on_error:(fun () -> None))

(** [parse_proc_tuple expr] returns the slots of a process-argument list —
    [(A, B)], [A], [(C, [Rest])] or [(A, [B; C])].

    A bare list is deliberately *not* accepted as the whole argument.  That
    keeps an ordinary [f [Some; None]] from being read as a choreographic call,
    and it enforces the "at least one concrete process" rule at use sites. *)
let parse_proc_tuple (expr : expression) : proc_slot list option =
  (* pexp_* patterns assert empty attributes before matching; a process
     tuple can never carry attributes, so bail out early to avoid an
     unrecoverable Location.Error from assert_no_attributes. *)
  if expr.pexp_attributes <> [] then None
  else
  (* Tuple of slots *)
  parse (pexp_tuple __) expr.pexp_loc expr
    (fun elems ->
      let slots = List.filter_map parse_proc_slot elems in
      if List.length slots = List.length elems then Some slots else None)
    ~on_error:(fun () -> 
  
  (* Single constructor *)
  parse (lident_ctor ()) expr.pexp_loc expr
    ~on_error:(fun () -> None) (fun p -> Some [SName p]))

(** [parse_concrete_proc_tuple expr] is {!parse_proc_tuple} restricted to bare
    names, for the forms that admit no census ([com], ADT constructors).

    A bare name may still *resolve* to a census variable; that is a scope
    question, so the rejection happens in the typechecker, not here. *)
let parse_concrete_proc_tuple (expr : expression) : string list option =
  match parse_proc_tuple expr with
  | None -> None
  | Some slots ->
    let names = List.filter_map (function SName x -> Some x | SSet _ -> None) slots in
    if List.length names = List.length slots then Some names else None

(** [parse_single_eff_call ~census_vars e] parses a single effect call
    expression of the form [(Eff (P, Q, ...))] or [(Eff (C, [Rest]))] — a tuple
    whose first element is a constructor name and the rest are process
    arguments.  [census_vars] are the census parameters in scope, which is what
    decides whether a bare name denotes a process or a census. *)
let parse_single_eff_call ~(census_vars : string list) (e : expression) : eff_call option =
  parse (pexp_construct (lident __) (some __)) e.pexp_loc e ~on_error:(fun () -> None)
  (fun eff_name procs_expr ->
    let eff_name_str = eff_name in
    match parse_proc_tuple procs_expr with
    | Some slots ->
      (match resolve_proc_slots ~census_vars slots with
       | Ok pa -> Some { eff_name = eff_name_str; eff_proc_args = pa }
       | Error msg -> parse_error "%s" msg)
    | None -> None)

(** [get_effects_attribute ~census_vars attrs] parses [[@effects Eff(P, Q)]]
    (single) or [[@effects [Eff(P, Q); ...]]] (list) from [attrs].
    Returns the declared calls, or [[]] if no such attribute is present. *)
let get_effects_attribute ?(census_vars = []) (attrs : attributes) : eff_set =
  let eff_set_opt =List.find_map (fun attr ->
    if attr.attr_name.txt = "effects" then
      parse (single_expr_payload __) attr.attr_name.loc attr.attr_payload
        ~on_error:(fun () -> None)
        (fun expr ->
          (* List form: [(Eff, P, Q); ...] *)
          parse (elist __) expr.pexp_loc expr
            (fun elems ->
              let calls = List.filter_map (parse_single_eff_call ~census_vars) elems in
              if List.length calls = List.length elems then Some calls else None)
            ~on_error:(fun () ->
              (* Single tuple form: (Eff, P, Q) *)
              match parse_single_eff_call ~census_vars expr with
              | Some ec -> Some [ec]
              | None -> None))
    else None
  ) attrs in
  Option.value ~default:[] eff_set_opt

let get_via_attribute (attrs : attributes) : string list option =
  List.find_map (fun attr ->
    if attr.attr_name.txt = "via" then
      parse (single_expr_payload (elist (lident_ctor ()))) attr.attr_name.loc attr.attr_payload
        ~on_error:(fun () -> None)
        (fun procs -> if procs = [] then None else Some procs)
    else None
  ) attrs

(** [get_procs_attribute attrs] parses [[@procs P]], [[@procs (P, Q)]] or
    [[@procs (C, [Rest])]], returning the raw slots.  Callers resolve them:
    {!split_proc_params} at a binding position, {!resolve_proc_slots} at a use
    position. *)
let get_procs_attribute (attrs : attributes) : proc_slot list option =
  List.find_map (fun attr ->
    if attr.attr_name.txt = "procs" then
      parse (single_expr_payload __) attr.attr_name.loc attr.attr_payload
        ~on_error:(fun () -> None)
        (fun e ->
           (* An attribute payload cannot be confused with ordinary code, so a
              bare list is accepted here — unlike at a call site.  It is always
              malformed (an effect needs a concrete process), but parsing it
              lets the checker say so precisely. *)
           match parse_proc_tuple e with
           | Some [] -> None
           | None    -> Option.map (fun sl -> [sl]) (parse_proc_slot e)
           | slots   -> slots)
    else None
  ) attrs

(** [get_concrete_procs_attribute attrs] is {!get_procs_attribute} for the
    positions that admit no census (choreographic ADTs).  Returns [None] when a
    census slot is present, so the caller can report it precisely. *)
let get_concrete_procs_attribute (attrs : attributes) : string list option =
  match get_procs_attribute attrs with
  | None -> None
  | Some slots ->
    let names = List.filter_map (function SName x -> Some x | SSet _ -> None) slots in
    if List.length names = List.length slots then Some names else None

(** [procs_attribute_has_census attrs] is [true] when a [[@procs]] attribute is
    present and mentions a bracketed census slot. *)
let procs_attribute_has_census (attrs : attributes) : bool =
  match get_procs_attribute attrs with
  | None -> false
  | Some slots -> List.exists (function SSet _ -> true | SName _ -> false) slots

let get_multishot_attribute (attrs : attributes) : bool =
  List.exists (fun attr -> attr.attr_name.txt = "multishot") attrs

(* ------------------------------------------------------------------ *)
(** {1 Extension helpers} *)

(** [deconstruct_at_ext expr] matches [[%at P inner_expr]] and returns
    [Some ("P", inner_expr)], or [None] for any other expression.

    The payload of [[%at P body]] is parsed as the application [P body] when
    [body] is non-empty, or just the constructor [P] for [[%at P ()]] (unit). *)
let deconstruct_at_ext (expr : expression) : (string * expression) option =
  match expr.pexp_desc with
  | Pexp_extension ({ txt = "at"; _ }, PStr [{ pstr_desc = Pstr_eval (inner, _); _ }]) ->
    begin match inner.pexp_desc with
    (* [%at P body]  →  application "P body" *)
    | Pexp_apply
        ( { pexp_desc = Pexp_construct ({ txt = Lident proc; _ }, None); _ }
        , [(Nolabel, body)] ) ->
      Some (proc, body)
    (* [%at P ()]  →  just the constructor "P" with no body; treat body as unit *)
    | Pexp_construct ({ txt = Lident proc; _ }, None) ->
      Some (proc, Ast_builder.Default.eunit ~loc:inner.pexp_loc)
    | Pexp_construct ({ txt = Lident proc; _ }, Some expr) -> Some (proc, expr)
    | _ -> None
    end
  | _  -> 
    match get_at_attribute expr.pexp_attributes, expr.pexp_desc with
    | Some proc, _ ->
      let expr_without_at = { expr with pexp_attributes = List.filter (fun attr -> attr.attr_name.txt <> "at") expr.pexp_attributes } in
      Some (proc, expr_without_at)
    | _ -> None

(* ------------------------------------------------------------------ *)
(** {1 Choreographic call helpers} *)


(** [deconstruct_com expr] matches [com (P, Q) body] → [Some (P, Q, body)]. *)
let deconstruct_com (expr : expression) : (string * string * (arg_label * expression) list) option =
  (* First nolabel arg is the proc-tuple; remaining args are the value args. *)
  let p_com = pexp_apply (pexp_ident (lident (string "com")))
    (no_label __ ^:: __) in
  parse p_com expr.pexp_loc expr ~on_error:(fun () -> None)
    (fun procs_expr rest ->
      match parse_concrete_proc_tuple procs_expr with
      | Some [p; q] -> Some (p, q, rest)
      | _ -> None)

(** [deconstruct_select expr] matches [select (P, Q) "label"] →
    [Some (P, Q, lbl)].  The recipient slot may be a census ([select (P, Cs) "l"]
    or [select (P, [B; C]) "l"]); the sender may not, but that is a scope
    question, so both slots are returned raw and the typechecker rules on them.
    The continuation is a separate sequence expression handled by the caller. *)
let deconstruct_select (expr : expression) : (proc_slot * proc_slot * string) option =
  (* [estring __] is the convenient shorthand for matching a string constant. *)
  let p_select = pexp_apply (pexp_ident (lident (string "select")))
    (no_label __ ^:: no_label (estring __) ^:: nil) in
  parse p_select expr.pexp_loc expr ~on_error:(fun () -> None)
    (fun procs_expr lbl ->
      match parse_proc_tuple procs_expr with
      | Some [p; q] -> Some (p, q, lbl)
      | _ -> None)

(** [deconstruct_toplevel_fun expr] matches [[fun] (P...) (args...)] →
    [Some ([fun], (P...), args...)].  The process-argument slots may include
    censuses; they are resolved against the census variables in scope by the
    caller. *)
let deconstruct_toplevel_fun (expr : expression) : (string * proc_slot list * (arg_label * expression) list) option =
  let p_fun_app = pexp_apply (pexp_ident (lident __))
    (no_label __ ^:: __) in
  parse p_fun_app expr.pexp_loc expr ~on_error:(fun () -> None)
    (fun fun_name procs_expr rest ->
      match parse_proc_tuple procs_expr with
      | Some procs -> Some (fun_name, procs, rest)
      | None -> None)

(** [deconstruct_local_call expr] matches [M.f (P) args...], a library
    function [M.f] run locally at the single process [P], and returns
    [Some (P, M.f, args)].  It is shorthand for [[%at P M.f] args...].

    Only qualified names are recognised: an unqualified [f (P) ...] is a
    call to a choreographic definition (see {!deconstruct_toplevel_fun}). *)
let deconstruct_local_call (expr : expression)
    : (string * expression * (arg_label * expression) list) option =
  match expr.pexp_desc with
  | Pexp_apply ({ pexp_desc = Pexp_ident { txt = (Ldot _ | Lapply _); _ };
                  pexp_attributes = []; _ } as f,
                (Nolabel, procs_expr) :: rest) ->
    begin match parse_proc_tuple procs_expr with
    | Some [SName p] -> Some (p, f, rest)
    | _ -> None
    end
  | _ -> None

(** [deconstruct_perform expr] matches [perform (Eff (P, Q) args)] →
    [Some (("Eff", [SName "P"; SName "Q"]), args)].  Also handles single-process
    effects, and censuses as in [perform (Eff (C, Rest) args)]. *)
let deconstruct_perform (expr : expression) : ((string * proc_slot list) * expression list) option =
  let p_perform = pexp_apply (pexp_ident (lident (string "perform")))
    (no_label __ ^:: nil) in
  let p_eff_app = pexp_apply (pexp_construct (lident __) (some __))
    (no_label __ ^:: nil) in
  parse p_perform expr.pexp_loc expr ~on_error:(fun () -> None)
    (fun eff_app ->
      parse p_eff_app eff_app.pexp_loc eff_app ~on_error:(fun () -> None)
        (fun eff_name procs_exp args_expr ->
          let args = match args_expr.pexp_desc with
            | Pexp_tuple arg_list -> arg_list
            | _ -> [args_expr] in
          match parse_proc_tuple procs_exp with
          | Some procs -> Some ((eff_name, procs), args)
          | None -> None))

(** [deconstruct_ctor_app expr] matches [(Ctor(P1,...)) val_arg] →
    [Some ("Ctor", ["P1",...], val_arg)].  Handles constructors with exactly
    one (possibly tuple) value argument.  For zero-argument constructors —
    bare [(Ctor(P))] — use the [Pexp_construct] structural case in
    [typecheck_expr] instead. *)
let deconstruct_ctor_app (expr : expression) : (string * string list * expression list) option =
  let p = pexp_apply
    (pexp_construct (lident __) (some __))
    (no_label __ ^:: nil) in
  parse p expr.pexp_loc expr ~on_error:(fun () -> None)
    (fun ctor_name procs_expr val_arg ->
      match parse_concrete_proc_tuple procs_expr with
      | Some procs -> 
        (match val_arg.pexp_desc with
        | Pexp_tuple val_args -> Some (ctor_name, procs, val_args)
        | _ -> Some (ctor_name, procs, [val_arg]))
      | None -> None)

(** Name given to a continuation written [_]. The handler body cannot refer
    to it. *)
let wildcard_cont = "_choreff_cont"

(** The continuation name shared by a handler's effect cases: the first one
    that is not [_], or [wildcard_cont] if all are. A case that writes [_] does
    not use its continuation, so it is compatible with any name. *)
let common_cont_name (conts : string list) : string =
  match List.find_opt (fun c -> c <> wildcard_cont) conts with
  | Some c -> c
  | None -> wildcard_cont

let deconstruct_match_with (expr: expression) =
  match expr.pexp_desc with
  | Pexp_match (body, cases) ->
    let parsed_cases =
      List.map (fun cs ->
        let pat, case_expr = cs.pc_lhs, cs.pc_rhs in
          (* Effect handler case: (effect (Eff arg), cont) [@procs (P, Q)].
             An unused continuation may be written [_]; it gets a name that
             the handler body cannot refer to. *)
          parse (ppat_attributes __
              (ppat_effect (ppat_construct (lident __) (some (nil ** __)))
                 (ppat_var __ ||| map0 ppat_any ~f:wildcard_cont))) pat.ppat_loc pat
            (fun attrs eff_name eff_arg cont ->
              match get_procs_attribute attrs with
              | Some proc_args -> Some (Handle (eff_name, proc_args, eff_arg, cont, case_expr, (get_multishot_attribute attrs)))
              | None -> None)
            ~on_error:(fun () ->

          (* General pattern case *)
          parse __ pat.ppat_loc pat
            (fun pat -> Some (Pattern (pat, case_expr)))
            ~on_error:(fun () -> None))
      ) cases in
      if List.for_all (function Some _ -> true | None -> false) parsed_cases
        then Some (body, List.map Option.get parsed_cases)
        else None
  | _ -> None
    

(* ------------------------------------------------------------------ *)
(** {1 Top-level Choreff deconstruction} *)

type choreff_param = {
  param_pat  : pattern;
  param_type : core_type;       (** OCaml type, possibly carrying [[@at P]] *)
}

type choreff_def = {
  def_name     : string;
  def_procs    : string list;         (** Concrete process parameters, e.g. [["A"; "B"]] *)
  def_census   : string list;
  (** Census parameters, declared as [[Cs]] in the parameter list and always
      written after the concrete ones.  See [census.md]. *)
  def_params   : choreff_param list;
  def_ret_type : core_type;
  def_ret_proc : string option;
  def_body     : expression;
  def_loc      : location;
  def_effects  : eff_set;
  (** Effect set declared by [[@effects [Eff(P, Q); ...]]] on the binding,
      or [[]] when the attribute is absent. *)
}

type choreff_effect_def = {
  effect_name : string;
  effect_procs : string list;      (** Concrete process parameters. *)
  effect_census : string list;     (** Census parameters, from [[@procs (C, [Cs])]]. *)
  effect_arg_types : core_type list;
  effect_ret_type : core_type;
  effect_loc : location;
}

(** A single constructor in a choreographic ADT definition, as parsed from source. *)
type choreff_ctor_def = {
  ctor_name      : string;
  ctor_arg_types : core_type list;
  (** Raw OCaml argument types, possibly carrying [[@at P]] or [[@procs (P,...)]]
      annotations.  Converted to [choreo_ty] during typechecking. *)
}

(** A choreographic ADT definition, as parsed from source. *)
type choreff_adt_def = {
  adt_name        : string;
  adt_type_params : (core_type * (variance * injectivity)) list;
  (** OCaml type parameters (['a] in [type [\@procs (A, B)] 'a result]),
      kept as they are on every projected declaration. *)
  adt_proc_params : string list;
  adt_ctors       : choreff_ctor_def list;
  adt_loc         : location;
}


(** [parse_ctor_list_pat pat] matches a list *pattern* of bare constructors —
    [[Rest]], [[B; C]], [[]].  Written by hand because [Ast_pattern] has no
    list-pattern combinator to mirror [elist]. *)
let rec parse_ctor_list_pat (pat : pattern) : string list option =
  match pat.ppat_desc with
  | Ppat_construct ({ txt = Lident "[]"; _ }, None) -> Some []
  | Ppat_construct ({ txt = Lident "::"; _ },
                    Some (_, { ppat_desc = Ppat_tuple [hd; tl]; _ })) ->
    begin match hd.ppat_desc, parse_ctor_list_pat tl with
    | Ppat_construct ({ txt = Lident x; _ }, None), Some rest -> Some (x :: rest)
    | _ -> None
    end
  | _ -> None

(** [parse_proc_slot_pat pat] parses one slot of a process-parameter pattern. *)
let parse_proc_slot_pat (pat : pattern) : proc_slot option =
  match parse_ctor_list_pat pat with
  | Some ps -> Some (SSet ps)
  | None ->
    parse (proc_param ()) pat.ppat_loc pat
      (fun p -> Some (SName p))
      ~on_error:(fun () -> None)

(** [extract_procs_from_param param] returns [Some slots] if [param] looks like
    a process-parameter pattern [(A, B)], a single name [A], or one carrying
    census parameters [(A, [Cs])]. *)
let extract_procs_from_param (param : function_param) : proc_slot list option =
  parse (p_param ()) param.pparam_loc param
    ~on_error:(fun () -> None)
    (fun pat -> 
      parse (ppat_tuple __) pat.ppat_loc pat
        (fun pats ->
          let slots = List.filter_map parse_proc_slot_pat pats in
          if List.length slots = List.length pats then Some slots else None)
        ~on_error:(fun () -> 
          
      parse (ppat_construct (lident __) none) pat.ppat_loc pat
        (fun proc -> Some [SName proc])
        ~on_error:(fun () ->

      (* A bare list, [(\[Cs\])].  Always malformed — a definition needs a
         concrete process — but recognising it here means the definition is
         reported as a broken choreography rather than passed through. *)
      Option.map (fun ps -> [SSet ps]) (parse_ctor_list_pat pat))))


(** [vb_looks_choreographic vb] is [true] when [vb] is *shaped* like a
    choreographic definition: a function whose first parameter is a process
    list, as in [let f (A, B) ... = ...].

    This is the discriminator between an ordinary OCaml binding that merely
    shares the [[%%choreff ...]] block — which should be passed through — and a
    choreographic definition that is malformed in some other way — whose
    {!Parse_error} is a real error and must be reported.  It deliberately looks
    only at the process-parameter list, so a definition that has one still gets
    a precise message about whatever else is wrong with it (a missing return
    type annotation, say). *)
let vb_looks_choreographic (vb : value_binding) : bool =
  match vb.pvb_expr.pexp_desc with
  | Pexp_function (first_param :: _, _, _) ->
    Option.is_some (extract_procs_from_param first_param)
  | _ -> false

(** [param_to_choreff_param p] converts a single value [function_param] to a
    {!choreff_param}.  Raises {!Parse_error} for unsupported patterns. *)
let param_to_choreff_param (param : function_param) : choreff_param =
  parse (p_param()) param.pparam_loc param
    ~on_error:(fun () -> raise (Parse_error "Choreff: unsupported parameter pattern (only unlabelled value parameters are supported)"))
    (fun pat ->
      parse (ppat_constraint __ __) pat.ppat_loc pat
        ~on_error:(fun () -> raise (Parse_error "Choreff: unsupported parameter pattern (only constrained variable patterns are supported)")))
        (fun pat ty -> { param_pat = pat; param_type = ty })

(* [vb_to_choreff_def loc vb] converts a single [value_binding] to a
   [choreff_def].  [loc] is the enclosing structure item location. *)
let vb_to_choreff_def (loc : location) (vb : value_binding) : choreff_def =
  let def_name =
    parse (ppat_var __) vb.pvb_pat.ppat_loc vb.pvb_pat
      ~on_error:(fun () -> raise (Parse_error "Choreff: expected a plain function name"))
      (fun name -> name)
  in
  (* In OCaml 5.x, [fun p1 p2 ... -> body] is [Pexp_function ([p1;p2;...], constr, Pfunction_body body)] *)
  let (params, def_ret_type, def_ret_proc, def_body) =
    parse (pexp_function __ __ (pfunction_body __)) vb.pvb_expr.pexp_loc vb.pvb_expr
      ~on_error:(fun () -> raise (Parse_error "Choreff: expected a function body expression"))
      (fun params constr body -> 
        match constr with
        | Some (Pconstraint ret_ty) ->
          (params, ret_ty, get_at_attribute ret_ty.ptyp_attributes, body)
        | _ ->
          raise (Parse_error "Choreff: missing return type annotation"))
  in
  (* First parameter must be the process-list tuple (A, B) *)
  let (proc_param, rest_params) = match params with
    | [] -> raise (Parse_error "Choreff: missing process-list parameter, e.g. (A, B)")
    | first :: rest -> (first, rest)
  in
  let proc_slots = match extract_procs_from_param proc_param with
    | Some ps -> ps
    | None -> raise (Parse_error "Choreff: first parameter must be a process-name tuple, e.g. (A, B)")
  in
  let (def_procs, def_census) = match split_proc_params proc_slots with
    | Ok r -> r
    | Error msg -> raise (Parse_error msg)
  in
  if def_procs = [] then
    parse_error "Choreff: definition %s has only census parameters\n\
                 Hint: a definition needs at least one concrete process" def_name;

  let def_params = List.map param_to_choreff_param rest_params in
  (* The census parameters are what decide whether a bare name inside
     [[@effects ...]] denotes a process or a census. *)
  let def_effects = get_effects_attribute ~census_vars:def_census vb.pvb_attributes in
  { def_name; def_procs; def_census; def_params; def_ret_type; def_ret_proc; def_body;
    def_loc = loc; def_effects }


(* ------------------------------------------------------------------ *)
(** {1 Module-level [%%choreff] deconstruction} *)

(** An item inside a [[%%choreff ...]] block: either a choreographic
    let-group or a non-choreographic item that is passed through verbatim. *)
type choreff_item =
  | ChoreffDefs of rec_flag * choreff_def list
    (** A [let (rec)? f ... (and g ...)*] group, fully deconstructed. *)
  | ChoreffEffectDefs of choreff_effect_def list
    (** A [type _ Effect.t += Eff : (arg_ty [@at P]) -> (ret_ty [@at P]) t [@@procs P]] effect definition. *)
  | ChoreffADTDefs of rec_flag * choreff_adt_def list
    (** A [type[\@procs (P,...)] name = Ctor1 of ... | Ctor2] ADT definition. *)
  | ChoreffPassthrough of structure_item
    (** Anything else — type definitions, open statements, etc. — emitted
        verbatim into the output. *)

(** [deconstruct_choreff_module items] classifies each structure item in the
    [[%%choreff ...]] payload as either a {!ChoreffDefs} group or a
    {!ChoreffPassthrough}.  Raises {!Parse_error} on malformed let-bindings. *)
let deconstruct_choreff_module (items : structure_item list) : choreff_item list =
  List.map (fun item ->
    (* Let bindings *)
    parse (pstr_value __ __) item.pstr_loc item
      (fun flag bindings ->
        if bindings = [] then
          raise (Parse_error "Choreff: empty value binding group")
        else if not (List.exists vb_looks_choreographic bindings) then
          (* An ordinary OCaml binding sharing the block — pass it through
             rather than failing the whole block.  A group in which *some*
             binding carries a process list is treated as choreographic, so
             that errors in its siblings are still reported. *)
          ChoreffPassthrough item
        else
          ChoreffDefs (flag, List.map (vb_to_choreff_def item.pstr_loc) bindings))
      ~on_error:(fun () ->

        (* Effect definitions *)
        parse (pstr_typext (type_extension 
            ~path:(ldot (lident (string "Effect")) (string "t")) ~params:drop ~constructors:__ ~private_:public)) item.pstr_loc item
          (fun cstrs -> 
            let effdefs = List.map (fun cstr ->
              parse (extension_constructor_attributes __ (extension_constructor 
                  ~name:__ 
                  ~kind:(pext_decl nil (pcstr_tuple __) (some (ptyp_constr drop (__ ^:: nil)))))) cstr.pext_loc cstr
                (fun attrs effect_name effect_arg_types effect_ret_type -> 
                  let slots = match get_procs_attribute attrs with
                    | Some ps -> ps
                    | None -> parse_error "Choreff: effect definition %s missing process parameters\nHint: annotate with [@@procs (P1, P2, ...)]" cstr.pext_name.txt
                  in
                  let (effect_procs, effect_census) = match split_proc_params slots with
                    | Ok r -> r
                    | Error msg -> parse_error "%s" msg
                  in
                  if effect_procs = [] then
                    parse_error "Choreff: effect definition %s has only census parameters\n\
                                 Hint: an effect needs at least one concrete process" effect_name;
                  { effect_name; effect_procs; effect_census; effect_arg_types; effect_ret_type;
                    effect_loc = cstr.pext_loc; })
                ~on_error:(fun () -> raise (Parse_error "Choreff: malformed effect constructor definition"))
            ) cstrs in
            ChoreffEffectDefs effdefs)
          ~on_error:(fun () ->

        (* ADT type definitions: type[@procs (P,Q)] name = Ctor1 of ... | Ctor2 *)
        parse (pstr_type __ __) item.pstr_loc item
          (fun rec_flag type_decls ->
            let adt_defs = List.filter_map (fun (td : type_declaration) ->
              if procs_attribute_has_census td.ptype_attributes then
                parse_error "Choreff: choreographic ADT %s: censuses are not supported in ADTs"
                  td.ptype_name.txt;
              match get_concrete_procs_attribute td.ptype_attributes with
              | None -> None
              | Some proc_params ->
                match td.ptype_kind with
                | Ptype_variant cstrs ->
                  let adt_ctors = List.map (fun (cd : constructor_declaration) ->
                    let ctor_arg_types = match cd.pcd_args with
                      | Pcstr_tuple tys -> tys
                      | Pcstr_record _ ->
                        parse_error "Choreff: record constructors not supported in choreographic ADTs"
                    in
                    { ctor_name = cd.pcd_name.txt; ctor_arg_types }
                  ) cstrs in
                  Some { adt_name = td.ptype_name.txt; adt_type_params = td.ptype_params;
                         adt_proc_params = proc_params;
                         adt_ctors; adt_loc = td.ptype_loc }
                | _ ->
                  parse_error "Choreff: [@procs] is only valid on variant type definitions"
            ) type_decls in
            if adt_defs <> [] then
              ChoreffADTDefs (rec_flag, adt_defs)
            else
              ChoreffPassthrough item)
          ~on_error:(fun () ->
            (* Passthrough *)
            ChoreffPassthrough item)))
  ) items

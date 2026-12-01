# Census polymorphism in ChorEff

A *census* is a compile-time-opaque **set of processes** that a choreographic
definition can be parameterised over.  It lets one definition serve any number
of symmetric participants:

```ocaml
let [@effects [Error (C, Rest)]] example (C, [Rest]) : unit [@at C] =
    if [%at C (some_condition ())] then
        (select (C, Rest) "exists"; () [@at C])
    else
        (select (C, Rest) "not_found";
         perform ((Error (C, Rest)) ("error" [@at C]));
         () [@at C])
```

Without it, a choreography in which `n` servers act together needs `n` process
parameters on the effect signature, on every `perform`, and on every handler.

## The one idea

**A census parameter projects to exactly one binding.**

`example (C, [Rest])` produces two projections, not "one per member of Rest":
`example_0` for `C`, and `example_1` for *a generic member of* `Rest`.  Every
member of the census runs the same code.  That is what makes census
polymorphism cheap to implement, and it is also its defining restriction: a
census cannot contain participants that behave differently from one another.

## Surface syntax

`|` is a pattern-level construct.  `let f (A | R)` parses (as `Ppat_or`), but
call sites, `[@procs]` and `[@effects]` are all *expression* contexts, where
`(A | R)` is a hard syntax error and `{B, C}` is invalid without record fields.
So ChorEff uses one uniform expression-compatible convention instead:

> **Brackets mark a census.**

| Position | Syntax |
|---|---|
| Definition binder | `let example (C, [Rest]) : ...` |
| Effect signature | `... t [@procs (C, [Rest])]` |
| Effect set | `[@effects [Error (C, Rest)]]` |
| Call, literal set | `example (A, [B; C])` |
| Call / `select` / `perform`, census variable | `select (C, Rest) "l"` |
| Handler | `[@procs (A, [B; C])]` |

Disambiguation:

- In a **binding** position (definition binder, effect signature) `[X]` *declares*
  `X` to be a census parameter.
- In a **use** position (call, `select`, `perform`, handler `[@procs]`) a bare
  capitalised name is a census iff it is bound as one in scope; a bracketed list
  `[B; C]` is a literal set of concrete processes.

So brackets appear only at binders and at literal call sites; inside a body you
write the uncluttered `select (C, Rest) "l"`.

Concrete process arguments always come before census arguments, in both the
declaration and every use.

## Restrictions

These are what keep the change small.  Each is checked and reported.

1. **A census may not appear in a signature type.**  Neither a definition's
   parameter or return types nor an effect's argument or return types may
   mention a census parameter.

   This is the load-bearing one.  Substitution happens across definition
   boundaries: if `example (C, [Rest]) : unit [@at Rest]` were legal, then at
   `example (A, [B; C])` the result would be "a value owned jointly by B and C",
   which `choreo_ty` cannot express — it would need a `TyAtSet` threaded through
   subtyping, lub/glb, `project_type` and `project_pattern`.  With the
   restriction, censuses appear in types only *inside* a body, where they are
   formal and never substituted, so **`choreo_ty` needs no changes at all**.

   The practical consequence: census members compute locally, receive labels and
   perform effects, but do not return values to their caller.

2. **A census may only be a `select` recipient**, never a sender.  `select (Rest, A)`
   would be an all-gather of labels from members that may disagree.

3. **A census may not be a `com` endpoint.**  Broadcast and gather are future work.

4. **At least one concrete process** per definition and per use site.

5. **All process and census arguments at a use site must be pairwise disjoint.**
   `f (A, [B; C], [C; D])` would require `C` to be both `f_1` and `f_2`.

6. **Censuses are not supported in choreographic ADTs.**

A census-owned conditional (`if [%at Rest c] then ... else ...`, `tests/reject/census_owned_branch.ml`) is permitted but,
by restriction 2, is only usable when no other participant takes part in its branches
— the existing `merge` check enforces exactly that.  `merge_hint` specialises
the failure message for this case, since the usual "add a select" is unactionable
when the branch point is owned by a census.

## Naming and calling convention

Projection indices run **concrete processes first, then censuses**, in
declaration order.  Since censuses are written last anyway this is just source
order, and it keeps every pre-census definition's `_0`/`_1` names unchanged.

For `let f (A, B, [X], [Y]) v = ...`:

```ocaml
f_0 (proc_B : process) (census_X : census) (census_Y : census) v   (* A *)
f_1 (proc_A : process) (census_X : census) (census_Y : census) v   (* B *)
f_2 (proc_A : process) (proc_B : process) (census_Y : census) v    (* X *)
f_3 (proc_A : process) (proc_B : process) (census_X : census) v    (* Y *)
```

This is the existing rule — "the channel variables for the *other* participants,
in declaration order, then the value parameters" — with `census_X : census`
substituted for `proc_P : process` at census slots.  A census projection does
**not** receive its own census list: under the restrictions above it never needs
to know its peers.

A call `f (A, B, [C; D], R)` inside `g (A, B, C, D, [R])` projects to:

```ocaml
A ↦ f_0 proc_B (census_of [proc_C; proc_D]) census_R v
B ↦ f_1 proc_A (census_of [proc_C; proc_D]) census_R v
C ↦ f_2 proc_A proc_B census_R v
D ↦ f_2 proc_A proc_B census_R v        (* identical to C's *)
R ↦ f_3 proc_A proc_B (census_of [proc_C; proc_D]) v
```

One census argument slot holding `k` concrete processes emits `k` *identical*
projected calls, one into each of those processes' entries.  This needs no new
machinery at the call site: `make_epp` already keys projections by process name.

## Runtime support

```ocaml
type census = process list        (* invariant: sorted, duplicate-free *)
val census_of  : process list -> census
val select_all : census -> label -> unit
```

`census_of` is not cosmetic.  Handler dispatch is a runtime guard
`when __procs = <expected>`, and OCaml's `=` on lists is order-sensitive, so
`[proc_B; proc_C] <> [proc_C; proc_B]` even though a census is conceptually a
set.  Canonicalising at every construction site makes plain `=` correct for
payload tuples that mix `process` and `census` components, and makes
sorted-uniqueness an invariant, so a census variable passed along never needs
re-sorting.

## Projection rules

**`select (P, Cs) "l"; rest`**

```ocaml
P  ↦ select_all census_Cs "l"; rest
Cs ↦ match branch proc_P with "l" -> rest | _ -> failwith "..."
```

The receiver projection is identical in shape to the concrete-process case, so
[`merge`](ppx_helpers.ml) reconciles census branches with no changes.

**Effects.**  An effect `Eff (P1..Pm, [X1..Xk])` becomes `m + k` extension
constructors.  At slot `i` the `__procs` payload holds the *other* participants:
`process` for each other concrete process, `census` for each other census.  The
existing singleton-collapse and `unit`-for-none conventions are unchanged.

```ocaml
(* Error : (string [@at C]) -> (unit [@at C]) t [@procs (C, [Rest])] *)
type _ Effect.t +=
  | Error_0 : census * string -> unit t   (* C's view: the census is the other party *)
  | Error_1 : process * bot   -> bot  t   (* a member's view: C is the other party *)
```

Both `C` and each member of `Rest` perform their own projected effect and handle
it locally, exactly as the two concrete participants do today.

Note that from a census member's view the payload names only the concrete
participants, so two different censuses paired with the same process yield
identical guards.  This is the same coarseness the `__procs` scheme already has
for concrete processes and is not made worse by censuses.

## What is *not* changed

- `choreo_ty` — no new constructor, no census field on `TyFun` (restriction 1).
- `epp_res` — census names live in `env.procs` and get ordinary
  `epp_projections` entries; the syntactic `bottom` check that derives
  `epp_mentioned` works unmodified.  What is added is a `census_vars` field on
  `tc_env` / `epp_env`, so projection knows to emit `census_X : census` rather
  than `proc_X : process`.
- `merge` — see above.

## Worked example

`examples/census/` has two choreographies and a driver, `main.ml`.
`bookseller_census.ml` is the paper's §2.6 example: Figure 1's book-selling
protocol with `Abort : ... [@procs (A, [C])]`, raised and handled at
`Abort(B, [S])`.  `notify.ml` exercises both forms of census argument:
`driver` fixes the census to a literal `{W1, W2}` inside the language, and the
driver's `run_notify` spawns `notify_1` in `n` domains with `n` chosen at run
time, calling the projected bindings directly from ordinary OCaml.  Note `Runtime.self`, which is how a census member names
itself — every member runs the same projection, so there is no other way.

## Scope note: runtime-sized censuses

`[B; C]` at a call site requires `B` and `C` to be participants of the enclosing
definition, so the in-language form is limited to compile-time-known sets.  The
runtime-sized form — spawning `example_1 "A"` in `n` domains and calling
`example_0 (census_of ...)` once, with `n` read at run time — works today by
calling the projected bindings from plain OCaml, but composing runtime-sized
censuses *inside* the language would need census-valued expressions.  That is
deliberately out of scope.

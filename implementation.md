# Implementation

<!-- LAYOUT NOTE:
  This section follows the formalism sections and bridges them to practice.
  The goal is NOT to re-explain TC or EPP (those were already defined formally),
  but to describe the artifact: what tool we built, how it is structured,
  and a few non-obvious engineering choices that a reader might want to replicate.

  Proposed subsection order:
    1. Approach — why a PPX rewriter (embed in OCaml vs standalone compiler)
    2. Syntax — what the surface language looks like inside the host
    3. Pass structure — how TC and EPP are sequenced over the AST
    4. Annotation table — the concrete mechanism for TC→EPP information transfer
    5. Runtime — the thin shim the projected code depends on

  Subsections 3–4 are the engineering heart. 1–2 set context; 5 is brief.
  Avoid duplicating the formal rules already given; cite those instead.
-->

## Approach: PPX Rewriter

<!-- PARAGRAPH NOTE:
  Open by justifying the choice of implementation vehicle.
  A PPX rewriter is non-obvious; a reader might expect a standalone compiler
  or a deep embedding inside a proof assistant.
  Key points to hit:
    - A PPX rewriter transforms OCaml ASTs at compile time, before type-checking
    - This lets us *delegate* base-type checking to the OCaml compiler: we only
      track process ownership in our choreographic types; OCaml verifies that
      integer arithmetic, string formatting, etc. are well-typed
    - Choreographic code and host code coexist in the same file; no separate
      pipeline or build tool is needed
    - The cost: we must work within the OCaml AST representation, which is
      richer than the core calculus
-->

We implement ChorEff as a PPX rewriter for OCaml 5, using the ppxlib framework.
A PPX rewriter is a syntax extension that transforms OCaml abstract syntax trees
(ASTs) before the compiler's own type-checking pass.  This choice has a key
advantage: we need not implement a full type system for base types.  Our
choreographic type system (Section X) tracks only *process ownership*—which
process holds each value—while OCaml's own type checker verifies that the
projected programs are otherwise well-typed (e.g., that integers are passed
where integers are expected).  The programmer writes choreographic code inline
inside ordinary `.ml` files, and the standard OCaml build toolchain handles the
rest.


## Surface Syntax

<!-- PARAGRAPH NOTE:
  Describe the surface syntax informally so a reader can relate the formal
  calculus (previous sections) to actual source code.
  Organize as: block delimiters → local annotations → communication idioms
  → effect idioms → type/effect declarations.
  Do NOT give a grammar; a short table + examples suffice.
  Refer back to the formal rules for semantics.
-->

Choreographic code is enclosed in a `[%%choreff ...]` extension block.  Inside
this block, top-level definitions follow the usual OCaml `let` syntax but carry
a mandatory process-list parameter, e.g. `let f (A, B) (x : int [@at A]) : int
[@at B] = ...`.  The process list `(A, B)` declares the choreography's
participants; the parameter and return types carry `[@at P]` attributes that
indicate ownership.

Within a definition body, the following choreographic idioms are recognized:

| Syntax | Meaning |
|--------|---------|
| `[%at P expr]` | Local expression evaluated only at process P |
| `M.f (P) e₁ … eₙ` | Library function `M.f` applied locally at P, i.e. `[%at P M.f] e₁ … eₙ` |
| `com(P, Q) e` | Communicate value `e` from P to Q |
| `select(P, Q) "lbl"; rest` | P sends label to Q; both continue with `rest` |
| `perform ((Eff(P,...)) arg)` | Perform choreographic effect Eff at processes P,... |
| `(Ctor(P,...)) val` | Construct a choreographic ADT value |
| `match body with \| pat -> ... \| effect (Eff x), k [@procs (P,...)] -> ...` | Handle effect Eff |

Effect and ADT type definitions extend OCaml's own `type` declarations with
`[@procs (P,...)]` annotations identifying the owner processes.  For example:

```ocaml
type _ Effect.t +=
  | Yield : (int [@at P]) -> (unit [@at P]) t  [@procs P]

type [@procs (A, B)] distributed_pair =
  | Pair of (int [@at A]) * (int [@at B])
```

All other expressions—function application, let-bindings, conditionals, tuples,
sequences—follow standard OCaml syntax and are handled structurally by the type
checker.


## Pass Structure

<!-- PARAGRAPH NOTE:
  This is the architectural core. The key story is:
    - One PPX rewriter, two sequential passes over the same AST
    - TC traverses first, writing choreographic types and errors to an annotation table
    - EPP traverses second, reading the table to build per-process projected expressions
    - Both are written as recursive traversals of the ppxlib expression AST
  
  Emphasize that the passes are SEPARATED (TC does not produce projected code;
  EPP does not type-check), even though they share the same in-memory AST.
  Explain why separation matters: it mirrors the formal structure of the paper
  and makes each pass independently comprehensible.

  Also mention the front-end (ast_of_ocaml.ml) and the back-end (bindings_of_def).
  Name the files so a reader can find them.
-->

The PPX is organized into two sequential passes over the expression AST,
reflecting the formal distinction between type-checking and endpoint projection:

1. **Typechecking (TC).**  The TC pass (`choreo_tc.ml`) traverses the expression
   AST, enforcing the choreographic typing rules given in Section X.  It
   accumulates a set of *annotations*—keyed on source locations—that record
   the information EPP will need to project each expression form correctly.
   The TC pass does not produce any projected code.

2. **Endpoint projection (EPP).**  After TC completes for a single top-level
   definition, the EPP pass (`choreo_epp.ml`) makes a second traversal of the
   *same* AST, reading the annotation table to guide projection.  For each
   expression it produces one projected OCaml expression per participant.

A thin front-end module (`ast_of_ocaml.ml`) provides pattern-matching helpers
that recognize the choreographic idioms embedded in the OCaml AST—e.g.,
`deconstruct_com` identifies a `com(P, Q) e` call, `deconstruct_match_with`
classifies match cases as either ordinary pattern cases or effect-handler cases.
These helpers are shared by both passes.

The two passes are run per top-level definition.  For each `let f (A, B) ... =
body` group, TC first type-checks `body`, then EPP projects it into a
`let rec f_0 proc_B ... = body_A and f_1 proc_A ... = body_B` binding group.
The final assembly (`bindings_of_def`) wraps each projected body with the
appropriate process-channel parameters and return-type constraint.


## The Annotation Table

<!-- PARAGRAPH NOTE:
  This is the most novel engineering detail compared to a naive "one-pass" design.
  Explain:
    - Why we need it: EPP needs type-level information (ownership, scrut type,
      etc.) that is only computed during TC. Without the table we'd have to
      either (a) redo TC during EPP, or (b) do both in one pass (tightly coupled).
    - What it is: a hash table mapping source Location.t → tc_annot variant
    - What tc_annot covers and why each variant is needed
    - One subtlety: BindTy must be keyed on the *pattern* location of a let-
      binding, not on the RHS expression location, because the RHS may already
      carry a MatchScrut/HandlerScrut/CondOwner annotation at its own location.

  Keep this concrete but brief. One or two sentences per point.
-->

The two-pass architecture requires the TC pass to communicate type-level
information to the EPP pass.  We use a *side table*—a hash table from source
`Location.t` to a `tc_annot` discriminated union—for this purpose.  Each
expression node is identified by its source location, which is stable across
both passes since they operate on the same in-memory AST.

The `tc_annot` type covers exactly the cases where EPP's projection strategy
depends on type information:

- `VarProcs s` — keyed on a `Pexp_ident` node; records the set of processes
  that own the referenced variable, so EPP can emit `bottom` for non-owners
  without re-consulting the variable environment.
- `BindTy ty` — keyed on the *pattern* location of a `let`-binding; records
  the choreographic type of the RHS so EPP can project binding patterns correctly.
- `CondOwner p` — keyed on a `Pexp_ifthenelse` node; identifies which process
  owns the condition, determining whether a participant sees the branch or must
  merge the branches.
- `MatchScrut ty` — keyed on a `Pexp_match` node (pure pattern match); stores
  the scrutinee's choreographic type for pattern projection.
- `HandlerScrut { scrut_ty; handler_procs }` — keyed on the same `Pexp_match`
  node when the match includes effect-handler cases; additionally records the
  scope of handler participants so EPP can distinguish owners from bystanders.
- `HandlerArgTy ty` — keyed on an effect-handler argument pattern; stores the
  fully substituted type of the effect argument for pattern projection.
- `TCError msg` — keyed on any expression where TC detected an error; EPP
  replaces the expression with `[%ocaml.error]` nodes for all participants,
  allowing the remaining definitions to be projected and errors to be reported
  at their precise source location.

One subtle constraint governs how annotations are keyed.  A `BindTy`
annotation must use the *binding pattern*'s location (`vb.pvb_pat.ppat_loc`)
rather than the RHS expression's location (`vb.pvb_expr.pexp_loc`).  The reason
is that TC first traverses the RHS expression, which may itself be a match or
conditional, and writes a `MatchScrut`, `HandlerScrut`, or `CondOwner`
annotation at the RHS's location.  If `BindTy` were written at the same
location afterward, it would overwrite the earlier annotation and EPP would
fail to find it.  Using the pattern location avoids this collision entirely,
since pattern and expression locations in a `let x = e` binding are always
disjoint.


## Runtime Library

<!-- PARAGRAPH NOTE:
  Brief. The runtime is not a research contribution; it is glue.
  Just describe what it provides and why it is needed.
  Point out that it is thin by design: the projected code calls OCaml standard
  library for everything except the choreographic primitives.
-->

The projected OCaml programs depend on a small runtime library (`choreff_runtime`)
that implements the choreographic communication primitives:

- `send : process -> 'a -> bot` — serialize and transmit a value to another participant.
- `recv : process -> bot -> 'a` — block until a value arrives from another participant.
- `select : process -> string -> unit` — send a label string to a participant.
- `branch : process -> string` — receive a label from a participant.
- `bottom : 'a` — a diverging value emitted when an expression does not
  involve the current participant; used as a placeholder in the projected code
  so that OCaml's type checker can assign a polymorphic type to the absent branches.

The runtime also provides `setup`, `run`, and `wait_all` helpers for launching
the per-process threads, which are used in example programs but are not part of
the calculus.

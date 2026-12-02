# EnChor: Lean formalization

This directory holds the Lean 4 mechanization of the core calculus of EnChor and of every
result of the paper's §7 and Appendix A. It formalizes the choreographic language
(Figures 2–5), the network language (Figures 6–8), endpoint projection (Figure 9), the typing
of evaluation contexts (Figure 10), the prophecy relation (Figure 12) and the parallel
prophecy steps of the appendix (Figures 16–17). On top of these it proves type preservation
and progress for choreographies, the properties of endpoint projection, the Prophecy and
Projection Theorems, the weak bisimulation between a choreography and its projection, and
deadlock freedom.

The development has about 33,000 lines in 91 files and contains **no `sorry`**. Every result
depends only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Building

Requirements: [`elan`](https://github.com/leanprover/elan). It installs the Lean version
pinned in `lean-toolchain` (Lean 4.30.0), and Lake fetches Mathlib (v4.30.0, pinned in
`lake-manifest.json`).

```sh
cd formal
lake exe cache get   # download prebuilt Mathlib (avoids compiling Mathlib from source)
lake build
```

`lake build` should end with `Build completed successfully` and print no warnings. Before
that it prints the statements and axioms of the results (from `EnChor/Results.lean`; see
below), which is expected. Building the development itself takes about a minute on an
8-core machine; without the Mathlib cache, compiling Mathlib from source takes much longer.

## Checking the results

`EnChor/Results.lean` collects the results of the paper in paper order: those of §7, then
those of Appendix A. Run

```sh
lake env lean EnChor/Results.lean
```

For each result this prints its full Lean statement (`#check`) and its axioms
(`#print axioms`). Each axiom line should read

```
'…' depends on axioms: [propext, Classical.choice, Quot.sound]
```

A `sorry` anywhere a result depends on would show up there as `sorryAx`.

## Paper ↔ Lean

Names are relative to the namespace `EnChor`, and files to `EnChor/`.

### §7: the main results

| Paper | Lean | File |
|---|---|---|
| Lemma 1 (filling a typed evaluation context) | `Choreo.TypedEC.fill_typed` | `Choreo/Typing/EvalCtx.lean` |
| Lemma 2 (decomposing a typed `ℰ[M]`) | `Choreo.TypedC.decompose_fill` | `Choreo/Typing/EvalCtx.lean` |
| Theorem 1 (Preservation) | `Choreo.ChoreoStep.preservation` | `Choreo/Preservation.lean` |
| Theorem 2 (Progress with Effects) | `Choreo.TypedC.progress_eff` | `Choreo/Progress.lean` |
| Corollary 1 (Progress) | `Choreo.TypedC.progress` | `Choreo/Progress.lean` |
| Lemma 3 (normal forms exist) | `exists_normalForm` | `Choreo/NormalForm.lean` |
| Theorem 3 (Modularity of EPP) | `ProjCExp.modularity` | `Projection/Modularity.lean` |
| Theorem 4 (EPP preserves typing) | `proj_type_preservation` | `Projection/TypePreservation.lean` |
| Corollary 2 (`⟦𝔻⟧` is well-typed) | `proj_wfProcDefs` | `Projection/TypePreservation.lean` |
| Lemma 4 (`⟦𝔽⟧` is well-typed) | `proj_wfEffSigs` | `Projection/TypePreservation.lean` |
| Lemma 5 (normalizing steps: `⟦M₁⟧ ⇝* ⟦M₂⟧`) | `projection_normal` | `Projection/Completeness/Normal.lean` |
| Theorem 5 (Prophecy Theorem), completeness / soundness | `Prophecy.completeness` / `Prophecy.soundness` | `Prophecy/Completeness.lean`, `Prophecy/Soundness.lean` |
| Theorem 6 (Projection Theorem), completeness / soundness | `projection_completeness` / `projection_soundness` | `Projection/Completeness.lean`, `Bisim/Soundness.lean` |
| Theorem 7 (Bisimulation) | `weak_bisim_complete`, `weak_bisim_sound` | `Bisim/Bisimulation.lean` |
| Theorem 8 (Deadlock Freedom) | `deadlock_freedom` | `Bisim/DeadlockFreedom.lean` |

### Appendix A: completeness of the Prophecy Theorem

| Paper | Lean | File |
|---|---|---|
| Lemma 6 (`⇝* = ⇒*`) | `Prophecy.ParStar.ofProphecyStar`, `Prophecy.ParStar.toStar` | `Prophecy/Completeness/Retype.lean` |
| Lemma 7 (Substitution) | `Prophecy.ParRed.subst` | `Prophecy/Par/Basic.lean` |
| Lemma 8 (administrative step at the root, then a real step) | `Prophecy.ncStep_postpone`; labelled steps: `Prophecy.ncStep_postpone_label` | `Prophecy/Par/Internal.lean`, `Prophecy/Completeness/Postpone.lean` |
| Lemma 9 (Main Lemma) | `Prophecy.ParRed.toStrong` | `Prophecy/Par/ToStrong.lean` |
| Lemma 10 (Postponement) | `Prophecy.ParRedInt.postpone`; labelled steps: `Prophecy.ParRedInt.postpone_label` | `Prophecy/Par.lean`, `Prophecy/Completeness/Postpone.lean` |
| Lemma 11 (Raise Inversion) | `Prophecy.ParRedInt.raise_inv` | `Prophecy/Par.lean` |
| Corollary 3 | `Prophecy.ParRedInt.postpone_star` | `Prophecy/Par.lean` |
| Lemma 12 (Bifurcation) | `Prophecy.ParStar.bifurcate` | `Prophecy/Par.lean` |
| Lemma 13 | `Prophecy.ParIntStar.push` | `Prophecy/Completeness/Net.lean` |
| Theorem 9 (Single-Process Completeness) | `Prophecy.proc_completeness` | `Prophecy/Completeness/Net.lean` |

The relations of the appendix are `Prophecy.ParRed` (`⇒`, Figure 16), `Prophecy.ParRedInt`
(`⇒int`, Figure 17), `Prophecy.ProphecyRedNC` (`⇝n`, Definition 2) and `Prophecy.StrongPar`
(`⇛`, Definition 3).

### How the Lean statements relate to the paper's

The Lean statements spell out hypotheses that the paper leaves implicit.

- **Well-formed environments.** Results that rely on typing assume `hWFF : WFEffSigs 𝔽` and
  `hWFD : WFProcDefs 𝔽 𝔻`: the effect signatures and procedure definitions are well-typed
  in the sense of §3.2. Results about projected networks also assume
  `hDn : IsProjProcDefs 𝔽 𝔻 𝔻n` (`𝔻n` is `⟦𝔻⟧`) and `hWFFn : Network.WFEffSigs
  (projCEffSigs 𝔽)` (`⟦𝔽⟧` is well-typed, which Lemma 4 provides).
- **Projection is a relation.** `⟦M⟧ₚ = P` is the inductive relation `ProjCExp 𝔽 𝔻 p Γ M P`,
  and `Projection 𝔽 𝔻 M 𝒩` says that the network `𝒩` is `⟦M⟧`, so "`M` is projectable" is a
  hypothesis that a projection exists. The relation is deterministic (`ProjCExp.inj_eq`,
  `Projection/Determinism.lean`). As §6 says, Lean keeps projectability and well-typedness
  as separate hypotheses.
- **Networks** are total functions from process names to expressions, `⊥` at a process that
  takes no part (§4).
- **The prophecy relation `𝒩 ⇝* ⟦M⟧`** is `ProjStar`, pointwise at the types that Theorem 4
  gives the projection, as §7.3 describes. The weak bisimulation (Theorem 7) is stated for
  `BisimRel`, which is this relation together with the standing assumption of §4 that the
  labels of an offer are distinct. Theorem 5's soundness takes that assumption about `𝒩` as
  an explicit hypothesis (`hNodup`).
- **Normal forms.** Soundness in Theorems 5 and 6 assumes that `M` is in normal form
  (`NormalForm`, Definition 1), as in the paper; `weak_bisim_sound` normalizes first
  (Lemma 3).
- **Generality.** Some results are proved more generally than stated: completeness in
  Theorem 6 holds for any effect set, not only for effect-free choreographies, and Lemma 3
  needs no typing hypothesis.
- **Lemma 11** (`Prophecy.ParRedInt.raise_inv`, conclusion `RaiseInvConcl`) states its last
  clause for every type `τret` of the fresh variable `z` at which `z` has every type of the
  raise term, rather than for the effect's result type `τ₂`; this is the form the proof of
  Lemma 10 uses.
- **Lemmas 8 and 10** are stated for an arbitrary action `a` by `ncStep_postpone_label` and
  `ParRedInt.postpone_label`; `ncStep_postpone` and `ParRedInt.postpone` are their versions
  for silent steps.
- **De Bruijn indices.** Term variables are de Bruijn indices; the paper's `λx:τ. M` is
  `λ τ. M` with `x` the index 0.

### Differences from the paper

- **Conditionals** carry the owner of their condition, `if M@p then M₁ else M₂` (`CExp.ite
  p`), as §6 explains; the paper reads the owner off the type of the condition.
- **Well-formed definitions** (`WFEffSigs`, `WFProcDefs`) also require distinct names,
  distinct parameters, a non-empty parameter list for definitions, and distinct parameters in
  every effect of a type (`TyEffNodup`); [TAbs] asks the same of its parameter's type.
- **Projection of `handle`** at a process that is not a parameter of the handled effect
  requires, besides `p ∈ pn(H)`, that `p ∉ pn(M)` (`ProjCExp.handle_handler`). For a
  well-typed choreography this follows from [THandle], which types `M` with only the
  parameters in scope.
- **Evaluation-context typing** (Figure 10): [EIf] asks the owner `p` of the condition to be
  in the surrounding process context, where the paper writes `ℰ_p`.

Each of these is also explained next to the definition it concerns.

## Layout

```
EnChor.lean              imports every module
EnChor/
  Results.lean           the results of the paper, with the axiom check
  Common.lean            process names, labels, effects, effect sets, observables
  Choreo/                the choreographic language
    Syntax, Subst, Typing, Semantics       Figures 2–5
    Typing/              subtyping, evaluation-context typing (Figure 10, Lemmas 1–2),
                         weakening, inversion, substitution, renaming of process names
    Preservation         Theorem 1
    Progress             Theorem 2, Corollary 1
    NormalForm           normal forms, Lemma 3
  Network/               the network language (Figures 6–8): reduction, typing,
                         substitution, determinism of a single process
  Projection/            endpoint projection
    Defs                 Figure 9: projection of types, effects, terms, environments, networks
    Modularity           Theorem 3
    TypePreservation     Theorem 4, Corollary 2, Lemma 4
    Completeness         Theorem 6, completeness (Completeness/Normal: Lemma 5)
  Prophecy/              the prophecy relation (Figure 12) and the Prophecy Theorem
    Par, Par/            Figures 16–17 and Lemmas 6–12 (after Crary's standardization proof)
    Completeness         Theorem 5, completeness (Completeness/Net: Lemma 13, Theorem 9)
    Soundness            Theorem 5, soundness
  Bisim/                 Theorem 6 soundness, Theorem 7 and Theorem 8
  Examples/              what tight typing (§3.2) allows and rules out
```

Each file starts with a module docstring describing its contents.

## Conventions

- **Variables.** Term variables are de Bruijn indices; index 0 is the innermost binder.
  Process names are strings and are never bound.
- **Contexts.** `Θ : Finset PName` is the process context and `Γ : List Ty` the term context.
- **Effects.** An effect `F(p̄)` is `{ name := F, params := p̄ }`, and an effect set is a
  `Finset` of effects.
- **Judgments.** `TypedC 𝔽 𝔻 Θ Γ M τ ē` is `Θ;Γ ⊢ M : τ ∣ ē` for choreographies, and
  `Network.TypedN 𝔽 𝔻 Θ Γ P τ ē` is the network judgment. The handler judgments
  ([THandler], [NTHandler]) are inlined into [THandle] and [NTHandle].
- **Steps.** `ChoreoRed` is the choreographic notion of reduction `M →ᵃ M'` and `ChoreoStep`
  the evaluation strategy `M →ᵘ M'`; `Network.ProcRed`, `Network.ProcStep` and
  `Network.NetStep` are the network's. Actions are `CAction` and `Network.Action`, and
  observables `Observable`, shared by both languages.

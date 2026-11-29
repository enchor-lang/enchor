import Choreff.Choreo.NextStep

/-!
# Unique decomposition

`NormalForm.unique_decomp`: in a normal form, the decomposition exposing a redex shared by two participants is unique.
-/

namespace Choreff
open Choreo (pnTy pnCExp pnCHandler pnVal AnsCtx Frame EvalCtx TypedEC TypedC PCtx CEffSig CProcDef TyCtx Ty Val CExp CHandler ChoreoRed ChoreoNormStar ChoreoCommuteStar IsChoreoCommuteStep ChoreoStep Steppable SteppableAll CAction shiftFrame shiftAnsCtx shiftEvalCtx shiftCHandler shiftCExp shiftVal)

-- Frames and answering contexts never produce a bare value when filled: their
-- image is always headed by .app/.ite/.letIn/.handle/.select, never .val.
private lemma frame_fill_ne_val (ℱ : Frame) (X : CExp) (V : Val) : ℱ.fill X ≠ .val V := by
  cases ℱ <;> simp [Frame.fill]

private lemma ansCtx_fill_ne_val (𝒜 : AnsCtx) (X : CExp) (V : Val) : 𝒜.fill X ≠ .val V := by
  cases 𝒜 <;> simp [AnsCtx.fill]

-- An evaluation context can only fill to a value if the context itself is empty.
private lemma evalCtx_fill_eq_val {ℰ : EvalCtx} {Δ : CExp} {V : Val}
    (h : ℰ.fill Δ = .val V) : ℰ = .nil ∧ Δ = .val V := by
  cases ℰ with
  | nil => exact ⟨rfl, h⟩
  | frame ℱ rest => exact absurd h (frame_fill_ne_val ℱ _ V)
  | ans 𝒜 rest => exact absurd h (ansCtx_fill_ne_val 𝒜 _ V)

-- Values never reduce under ChoreoRed (no notion-of-reduction rule has a bare value on the left).
private lemma choreoRed_val_false {𝔽 : List CEffSig} {𝔻 : List CProcDef} {Γ : TyCtx}
    {V : Val} {a : CAction} {Δ' : CExp} (h : ChoreoRed 𝔽 𝔻 Γ (.val V) a Δ') : False := by
  generalize hEq : CExp.val V = Δ0 at h
  cases h with
  | commute ℱ 𝒜 M _ => exact absurd hEq.symm (frame_fill_ne_val ℱ _ V)
  | _ => simp_all

-- Values are never a redex (for any process).
private lemma redexAt_not_val {𝔽 : List CEffSig} {𝔻 : List CProcDef} {Γ : TyCtx} {p : PName} {V : Val}
    (h : RedexAt 𝔽 𝔻 Γ p (.val V)) : False := by
  cases h with
  | norm _ _ hRed => exact choreoRed_val_false hRed
  | step _ _ _ hRed _ => exact choreoRed_val_false hRed

-- A context filled by a redex is never (equal to) a value.
private lemma evalCtx_fill_not_val {𝔽 : List CEffSig} {𝔻 : List CProcDef} {Γ : TyCtx} {p : PName}
    {ℰ : EvalCtx} {Δ : CExp} (hRedex : RedexAt 𝔽 𝔻 Γ p Δ) {V : Val}
    (hv : ℰ.fill Δ = .val V) : False :=
  redexAt_not_val ((evalCtx_fill_eq_val hv).2 ▸ hRedex)

-- (val V).app Y stepping — (app) needs V = lam (norm-labeled, ruled out
-- via pnLbl), (com) needs Y to be a value.
private lemma choreoRed_valapp_step_false {𝔽 : List CEffSig} {𝔻 : List CProcDef} {Γ : TyCtx}
    {V : Val} {Y Δ' : CExp} {a : CAction} {p : PName}
    (hRed : ChoreoRed 𝔽 𝔻 Γ (.app V Y) a Δ') (hpLbl : p ∈ pnLbl a)
    (hNotVal : ∀ v, Y ≠ .val v) : False := by
  generalize hEq : CExp.app V Y = M0 at hRed
  cases hRed with
  | com _ _ _ => injection hEq with h1 h2; exact hNotVal _ h2
  | app _ _ _ => simp [pnLbl] at hpLbl
  | commute ℱ 𝒜 M _ => simp [pnLbl] at hpLbl
  | _ => injection hEq

private lemma choreoRed_valapp_redex_step_false {𝔽 : List CEffSig} {𝔻 : List CProcDef} {Γ : TyCtx}
    {V : Val} {ℰ : EvalCtx} {Δ2 Δ' : CExp} {a : CAction} {p : PName}
    (hRed : ChoreoRed 𝔽 𝔻 Γ (.app V (ℰ.fill Δ2)) a Δ') (hpLbl : p ∈ pnLbl a)
    (hRedex : RedexAt 𝔽 𝔻 (ℰ.boundVariables ++ Γ) p Δ2) : False :=
  choreoRed_valapp_step_false hRed hpLbl
    (fun _ hv => redexAt_not_val ((evalCtx_fill_eq_val hv).2 ▸ hRedex))

-- If (ite r X mt me) takes a labeled step in which p participates, and X is not a value,
-- the only possible rule is (commute) — ruled out via pnLbl exactly as above.
private lemma choreoRed_ite_step_false {𝔽 : List CEffSig} {𝔻 : List CProcDef} {Γ : TyCtx}
    {r : PName} {X mt me Δ' : CExp} {a : CAction} {p : PName}
    (hRed : ChoreoRed 𝔽 𝔻 Γ (CExp.ite r X mt me) a Δ') (hpLbl : p ∈ pnLbl a)
    (hNotVal : ∀ V, X ≠ .val V) : False := by
  generalize hEq : CExp.ite r X mt me = M0 at hRed
  cases hRed with
  | ifTrue _ _ _ => injection hEq with _ h _; exact hNotVal _ h
  | ifFalse _ _ _ => injection hEq with _ h _; exact hNotVal _ h
  | commute ℱ 𝒜 M _ => simp [pnLbl] at hpLbl
  | _ => injection hEq

private lemma choreoRed_ite_redex_step_false {𝔽 : List CEffSig} {𝔻 : List CProcDef} {Γ : TyCtx}
    {r : PName} {ℰ : EvalCtx} {Δ2 mt me Δ' : CExp} {a : CAction} {p : PName}
    (hRed : ChoreoRed 𝔽 𝔻 Γ (CExp.ite r (ℰ.fill Δ2) mt me) a Δ') (hpLbl : p ∈ pnLbl a)
    (hRedex : RedexAt 𝔽 𝔻 (ℰ.boundVariables ++ Γ) p Δ2) : False :=
  choreoRed_ite_step_false hRed hpLbl
    (fun _ hv => redexAt_not_val ((evalCtx_fill_eq_val hv).2 ▸ hRedex))

-- Every notion-of-reduction rule's label participants are already among the input
-- term's participants (checked against every ChoreoRed constructor: com/select include
-- their {p,q} directly, letVal/ifTrue/ifFalse/def_ embed the label verbatim in pnCExp,
-- handle/return_ go through pnCHandler ⊇ pnEff H.eff = H.eff.params.toFinset). The only
-- rules with label = .ε (app, commute) are vacuous since pnLbl .ε = ∅.
private lemma choreoRed_mem_of_label {𝔽 : List CEffSig} {𝔻 : List CProcDef} {Γ : TyCtx}
    {Δ Δ' : CExp} {a : CAction} {p : PName}
    (hRed : ChoreoRed 𝔽 𝔻 Γ Δ a Δ') (hp : p ∈ pnLbl a) : p ∈ pnCExp Γ Δ := by
  cases hRed with
  | com p' q' c =>
      simp only [pnLbl, Finset.mem_insert, Finset.mem_singleton] at hp
      simp only [pnCExp, pnVal, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
  | select p' q' l M =>
      simp only [pnLbl, Finset.mem_insert, Finset.mem_singleton] at hp
      simp only [pnCExp, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
  | app _ _ _ => simp [pnLbl] at hp
  | letVal ty V M =>
      simp only [pnLbl] at hp
      simp only [pnCExp, Finset.mem_union]
      tauto
  | ifTrue p' mt me =>
      simp only [pnLbl, Finset.mem_singleton] at hp
      simp only [pnCExp, Finset.mem_union, Finset.mem_singleton]
      tauto
  | ifFalse p' mt me =>
      simp only [pnLbl, Finset.mem_singleton] at hp
      simp only [pnCExp, Finset.mem_union, Finset.mem_singleton]
      tauto
  | def_ f ps qs t ē body hD hLen hNodup => simp only [pnLbl] at hp; simp only [pnCExp]; exact hp
  | commute ℱ 𝒜 M _ => simp [pnLbl] at hp
  | handle sig ℰ H V hSteppableAll hSig hName hNotBound =>
      simp only [pnLbl] at hp
      obtain ⟨eff, tx, tk, eb, tr, rb⟩ := H
      simp only [CHandler.eff] at hp
      simp only [pnCExp, pnCHandler, Choreo.pnEff, Finset.mem_union]
      tauto
  | return_ H V =>
      simp only [pnLbl] at hp
      obtain ⟨eff, tx, tk, eb, tr, rb⟩ := H
      simp only [CHandler.eff] at hp
      simp only [pnCExp, pnCHandler, Choreo.pnEff, Finset.mem_union]
      tauto
  | retEarly H M _ =>
      simp only [pnLbl, Finset.mem_sdiff] at hp
      obtain ⟨eff, tx, tk, eb, tr, rb⟩ := H
      simp only [CHandler.eff] at hp
      simp only [pnCExp, pnCHandler, Choreo.pnEff, Finset.mem_union]
      tauto

-- Every RedexAt witness that isn't the process-independent .ε case puts p among Δ's
-- participants: for .step this is choreoRed_mem_of_label; for the structural
-- .letIn/.ite/.handle constructors, p's membership condition is literally embedded in
-- (a superset of) pnCExp of the whole term.
private lemma redexAt_nonnorm_mem {Γ : TyCtx} {Δ : CExp} {p : PName} {Δ' : CExp}
    {𝔽 : List CEffSig} {𝔻 : List CProcDef} {a : CAction}
    (hStep : ChoreoRed 𝔽 𝔻 Γ Δ a Δ') (hp : p ∈ pnLbl a) : p ∈ pnCExp Γ Δ :=
  choreoRed_mem_of_label hStep hp

private lemma redexAt_ite_mem {Γ : TyCtx}
    {r : PName} {M M1 M2 : CExp} {p : PName}
    (hp : p ∈ (pnCExp Γ M1 ∪ pnCExp Γ M2) \ pnCExp Γ M) :
    p ∈ pnCExp Γ (CExp.ite r M M1 M2) := by
  simp only [Finset.mem_sdiff, Finset.mem_union] at hp
  simp only [pnCExp, Finset.mem_union]
  tauto

private lemma redexAt_handle_mem {Γ : TyCtx}
    {M : CExp} {H : CHandler} {p : PName}
    (hp : p ∈ pnCHandler Γ H \ pnCExp Γ M) :
    p ∈ pnCExp Γ (CExp.handle M H) := by
  simp only [Finset.mem_sdiff] at hp
  simp only [pnCExp, Finset.mem_union]
  tauto

-- Packages redexAt's five constructors into a clean dichotomy: either Δ norm-reduces
-- (ruled out separately via NormalForm), or p is among Δ's participants.
private lemma redexAt_mem_or_norm {𝔽 : List CEffSig} {𝔻 : List CProcDef} {Γ : TyCtx}
    {Δ : CExp} {p : PName} (h : RedexAt 𝔽 𝔻 Γ p Δ) :
    p ∈ pnCExp Γ Δ ∨ ∃ Δ', ChoreoRed 𝔽 𝔻 Γ Δ .ε Δ' := by
  cases h with
  | norm _ Δ' hRed => exact Or.inr ⟨Δ', hRed⟩
  | step _ _ _ hRed hp => exact Or.inl (redexAt_nonnorm_mem hRed hp)
  | ite _ _ _ _ hp => exact Or.inl (redexAt_ite_mem hp)
  | handle _ _ hp => exact Or.inl (redexAt_handle_mem hp)
  | app_com_recv q M₂ hp => exact Or.inl (by simp [pnCExp, pnVal])

-- Workhorse: inside a normal form, a redex at p forces p to be a participant of the whole
-- term.  (The .ε alternative of redexAt_mem_or_norm is exactly what NormalForm forbids.)
private lemma redexAt_mem_fill {𝔽 : List CEffSig} {𝔻 : List CProcDef} {Γ : TyCtx}
    {ℰ : EvalCtx} {Δ : CExp} {p : PName}
    (hNorm : NormalForm 𝔽 𝔻 Γ (ℰ.fill Δ))
    (hRed : RedexAt 𝔽 𝔻 (ℰ.boundVariables ++ Γ) p Δ) :
    p ∈ pnCExp Γ (ℰ.fill Δ) := by
  rcases redexAt_mem_or_norm hRed with hMem | ⟨Δ', hRedNorm⟩
  · exact (Choreo.evalCtx_fill_pn Γ ℰ Δ).2.2 hMem
  · exact absurd ⟨Δ', hRedNorm⟩ (hNorm ℰ Δ rfl)

-- NormalForm is inherited by the subterm underneath a single Frame layer: if nothing anywhere
-- in `f.fill X` admits a .ε step, the same holds for X alone (composing with `f`'s own
-- context reaches every position reachable from within X).
private lemma normalForm_frame_sub {𝔽 : List CEffSig} {𝔻 : List CProcDef} {Γ : TyCtx}
    {ℱ : Frame} {X : CExp} (hNorm : NormalForm 𝔽 𝔻 Γ (ℱ.fill X)) : NormalForm 𝔽 𝔻 Γ X := by
  intro ℰ' Δ' hEq'
  exact hNorm (.frame ℱ ℰ') Δ' (by simp [EvalCtx.fill, hEq'])

-- Same as normalForm_frame_sub, but for an AnsCtx layer: peeling it off shifts the
-- typing context by the layer's own binders (nonempty only for .letA).
private lemma normalForm_ans_sub {𝔽 : List CEffSig} {𝔻 : List CProcDef} {Γ : TyCtx}
    {𝒜 : AnsCtx} {X : CExp} (hNorm : NormalForm 𝔽 𝔻 Γ (𝒜.fill X)) :
    NormalForm 𝔽 𝔻 (𝒜.binders ++ Γ) X := by
  intro ℰ' Δ' hEq'
  have hb : (EvalCtx.ans 𝒜 ℰ').boundVariables = ℰ'.boundVariables ++ 𝒜.binders := by
    cases 𝒜 <;> simp [EvalCtx.boundVariables, AnsCtx.binders]
  have hthis := hNorm (.ans 𝒜 ℰ') Δ' (by simp [EvalCtx.fill, hEq'])
  rwa [hb, List.append_assoc] at hthis

-- ℰ.fill(raise eff V) is never a bare value, regardless of ℰ (Frame/AnsCtx.fill
-- never produce .val, and the raise-application itself is .app-shaped).
private lemma raise_ctx_not_val {ℰ : EvalCtx} {eff : Effect} {V : Val} {w : Val} :
    ℰ.fill (.raise eff V) ≠ .val w := by
  cases ℰ with
  | nil => simp [EvalCtx.fill]
  | frame ℱ rest => exact frame_fill_ne_val ℱ _ w
  | ans 𝒜 rest => exact ansCtx_fill_ne_val 𝒜 _ w

-- The bare raise-application never satisfies RedexAt (no rule reduces it, and it isn't
-- letIn/ite/handle shaped); its .ε case is excluded via NormalForm at the given position.
private lemma redexAt_not_raise {𝔽 : List CEffSig} {𝔻 : List CProcDef} {Γ : TyCtx} {p : PName}
    {eff : Effect} {V : Val}
    (hNormHere : NormalForm 𝔽 𝔻 Γ (CExp.raise eff V))
    (hRedex : RedexAt 𝔽 𝔻 Γ p (CExp.raise eff V)) :
    False := by
  cases hRedex with
  | norm _ _ hRed => exact absurd ⟨_, hRed⟩ (hNormHere .nil _ rfl)
  | step _ Δ' a hRed hp =>
    generalize hEq2 : CExp.raise eff V = M0 at hRed
    cases hRed with
    | commute ℱ 𝒜 M _ => simp [pnLbl] at hp
    | _ => simp at hEq2

-- Base case of the ℰ₀-induction below: ℰ₀ = nil, i.e. rest2.fill Δ2 = raise_term directly.
private lemma raise_base_absurd {𝔽 : List CEffSig} {𝔻 : List CProcDef} {Γ : TyCtx} {p : PName}
    {rest2 : EvalCtx} {Δ2 : CExp} {eff : Effect} {v : Val}
    (hEq : rest2.fill Δ2 = CExp.raise eff v)
    (hRed2p : RedexAt 𝔽 𝔻 (rest2.boundVariables ++ Γ) p Δ2)
    (hNormSub : NormalForm 𝔽 𝔻 Γ (rest2.fill Δ2)) : False := by
  cases rest2 with
  | nil =>
    simp only [EvalCtx.fill] at hEq
    subst hEq
    exact redexAt_not_raise hNormSub hRed2p
  | frame ℱ rest2' =>
    cases ℱ with
    | appR V => simp [EvalCtx.fill, Frame.fill] at hEq
    | ite _ _ _ => simp [EvalCtx.fill, Frame.fill] at hEq
    | letL _ _ => simp [EvalCtx.fill, Frame.fill] at hEq
    | handle _ => simp [EvalCtx.fill, Frame.fill] at hEq
  | ans 𝒜 rest2' =>
    cases 𝒜 with
    | letA _ _ => simp [EvalCtx.fill, AnsCtx.fill] at hEq
    | selA _ _ _ => simp [EvalCtx.fill, AnsCtx.fill] at hEq

-- Two INDEPENDENT raise-decompositions of the SAME term, for DIFFERENT target effects,
-- can never coexist. Structurally: either the two EvalCtx spines clash outright (app/ite/
-- letIn/handle shape mismatches, or one side collapsing to a bare value via
-- raise_ctx_not_val), or matching layers (appL/appL, appR/appR, ite/ite, letL/letL,
-- handle/handle) recurse via ih, or the spines "cross" at a letL/letA boundary — in which
-- case the frozen value/body slot on one side is already known (via
-- pn_raise_sub_pnCExp) to contain p as a participant, contradicting the other side's
-- Steppable requirement that this very slot be free of p.
private lemma raise_vs_raise_absurd
    {H H' : CHandler} {v v' : Val} {p : PName}
    (hHNe : H.eff ≠ H'.eff)
    (hpMem : p ∈ H.eff.params.toFinset) (hpMem' : p ∈ H'.eff.params.toFinset) :
    ∀ (ℰ₀ : EvalCtx) (Γ : TyCtx) (ℰ₀' : EvalCtx),
    SteppableAll H.eff.params Γ ℰ₀ → SteppableAll H'.eff.params Γ ℰ₀' →
    ℰ₀.fill (CExp.raise H.eff v) =
      ℰ₀'.fill (CExp.raise H'.eff v') →
    False := by
  intro ℰ₀
  induction ℰ₀ with
  | nil =>
    intro Γ ℰ₀' _ _ hEq
    cases ℰ₀' with
    | nil =>
      injection hEq with h1 _
      exact hHNe h1
    | frame ℱ' ℰ₀'' => cases ℱ' <;> simp [EvalCtx.fill, Frame.fill] at hEq
    | ans 𝒜' ℰ₀'' => cases 𝒜' <;> simp [EvalCtx.fill, AnsCtx.fill] at hEq
  | frame ℱ ℰ₀_smaller ih =>
    intro Γ ℰ₀' hSteppableAll hSteppableAll' hEq
    have hSA : SteppableAll H.eff.params Γ ℰ₀_smaller :=
      fun r hr => by cases hSteppableAll r hr with | frame _ _ _ h => exact h
    cases ℰ₀' with
    | nil => cases ℱ <;> simp [EvalCtx.fill, Frame.fill] at hEq
    | frame ℱ' ℰ₀'_smaller =>
      have hSA' : SteppableAll H'.eff.params Γ ℰ₀'_smaller :=
        fun r hr => by cases hSteppableAll' r hr with | frame _ _ _ h => exact h
      cases ℱ with
      | appR V =>
        cases ℱ' with
        | appR V' =>
          simp only [EvalCtx.fill, Frame.fill] at hEq
          injection hEq with _ h2
          exact ih Γ ℰ₀'_smaller hSA hSA' h2
        | _ => simp [EvalCtx.fill, Frame.fill] at hEq
      | ite r M1 M2 =>
        cases ℱ' with
        | ite r' M1' M2' =>
          simp only [EvalCtx.fill, Frame.fill] at hEq
          injection hEq with _ h2 _ _
          exact ih Γ ℰ₀'_smaller hSA hSA' h2
        | _ => simp [EvalCtx.fill, Frame.fill] at hEq
      | letL τ M2 =>
        cases ℱ' with
        | letL τ' M2' =>
          simp only [EvalCtx.fill, Frame.fill] at hEq
          injection hEq with _ h2 _
          exact ih Γ ℰ₀'_smaller hSA hSA' h2
        | _ => simp [EvalCtx.fill, Frame.fill] at hEq
      | handle Hf =>
        cases ℱ' with
        | handle Hf' =>
          simp only [EvalCtx.fill, Frame.fill] at hEq
          injection hEq with h1 _
          exact ih Γ ℰ₀'_smaller hSA hSA' h1
        | _ => simp [EvalCtx.fill, Frame.fill] at hEq
    | ans 𝒜' ℰ₀'_smaller =>
      cases ℱ with
      | letL τ M2 =>
        cases 𝒜' with
        | letA τ' M' =>
          simp only [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
          injection hEq with _ h2 _
          have hpInM' : p ∈ pnCExp Γ M' :=
            h2 ▸ pn_raise_sub_pnCExp Γ ℰ₀_smaller H.eff v hpMem
          cases hSteppableAll' p (List.mem_toFinset.mp hpMem') with
          | ans _ _ _ hPn _ =>
            simp only [AnsCtx.pn] at hPn
            exact hPn (Finset.mem_union_right _ hpInM')
        | selA _ _ _ => simp [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
      | _ =>
        cases 𝒜' with
        | letA _ _ => simp [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
        | selA _ _ _ => simp [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
  | ans 𝒜 ℰ₀_smaller ih =>
    intro Γ ℰ₀' hSteppableAll hSteppableAll' hEq
    cases 𝒜 with
    | selA r s l =>
      have hSA : SteppableAll H.eff.params Γ ℰ₀_smaller :=
        fun r' hr' => by cases hSteppableAll r' hr' with | ans _ _ _ _ h => simpa using h
      cases ℰ₀' with
      | nil => simp [EvalCtx.fill, AnsCtx.fill] at hEq
      | frame ℱ' ℰ₀'_smaller => cases ℱ' <;> simp [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
      | ans 𝒜' ℰ₀'_smaller =>
        cases 𝒜' with
        | selA r' s' l' =>
          simp only [EvalCtx.fill, AnsCtx.fill] at hEq
          injection hEq with _ _ _ h4
          have hSA' : SteppableAll H'.eff.params Γ ℰ₀'_smaller :=
            fun r'' hr'' => by cases hSteppableAll' r'' hr'' with | ans _ _ _ _ h => simpa using h
          exact ih Γ ℰ₀'_smaller hSA hSA' h4
        | letA _ _ => simp [EvalCtx.fill, AnsCtx.fill] at hEq
    | letA τ M =>
      have hSA : SteppableAll H.eff.params (τ :: Γ) ℰ₀_smaller :=
        fun r' hr' => by cases hSteppableAll r' hr' with | ans _ _ _ _ h => simpa using h
      cases ℰ₀' with
      | nil => simp [EvalCtx.fill, AnsCtx.fill] at hEq
      | frame ℱ' ℰ₀'_smaller =>
        cases ℱ' with
        | letL τ' M2' =>
          simp only [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
          injection hEq with _ h2 _
          have hpInM : p ∈ pnCExp Γ M := by
            rw [h2]; exact pn_raise_sub_pnCExp Γ ℰ₀'_smaller H'.eff v' hpMem'
          cases hSteppableAll p (List.mem_toFinset.mp hpMem) with
          | ans _ _ _ hPn _ =>
            simp only [AnsCtx.pn] at hPn
            exact hPn (Finset.mem_union_right _ hpInM)
        | _ => simp [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
      | ans 𝒜' ℰ₀'_smaller =>
        cases 𝒜' with
        | letA τ' M' =>
          simp only [EvalCtx.fill, AnsCtx.fill] at hEq
          injection hEq with h1 _ h3
          subst h1
          have hSA' : SteppableAll H'.eff.params (τ :: Γ) ℰ₀'_smaller :=
            fun r' hr' => by cases hSteppableAll' r' hr' with | ans _ _ _ _ h => simpa using h
          exact ih (τ :: Γ) ℰ₀'_smaller hSA hSA' h3
        | selA _ _ _ => simp [EvalCtx.fill, AnsCtx.fill] at hEq

-- If (letIn τ X M) takes a labeled step in which p participates, and X is not a value,
-- the only possible rule is (commute) — ruled out via pnLbl exactly as above.
private lemma choreoRed_letIn_step_false {𝔽 : List CEffSig} {𝔻 : List CProcDef} {Γ : TyCtx}
    {τ : Ty} {X M Δ' : CExp} {a : CAction} {p : PName}
    (hRed : ChoreoRed 𝔽 𝔻 Γ (CExp.letIn τ X M) a Δ') (hpLbl : p ∈ pnLbl a)
    (hNotVal : ∀ V, X ≠ .val V) : False := by
  generalize hEq : CExp.letIn τ X M = M0 at hRed
  cases hRed with
  | letVal _ _ _ => injection hEq with _ h _; exact hNotVal _ h
  | commute ℱ 𝒜 M _ => simp [pnLbl] at hpLbl
  | _ => injection hEq

private lemma choreoRed_letIn_redex_step_false {𝔽 : List CEffSig} {𝔻 : List CProcDef} {Γ : TyCtx}
    {τ : Ty} {ℰ : EvalCtx} {Δ2 M Δ' : CExp} {a : CAction} {p : PName}
    (hRed : ChoreoRed 𝔽 𝔻 Γ (CExp.letIn τ (ℰ.fill Δ2) M) a Δ') (hpLbl : p ∈ pnLbl a)
    (hRedex : RedexAt 𝔽 𝔻 (ℰ.boundVariables ++ Γ) p Δ2) : False :=
  choreoRed_letIn_step_false hRed hpLbl
    (fun _ hv => redexAt_not_val ((evalCtx_fill_eq_val hv).2 ▸ hRedex))

-- Inductive step of the ℰ₀-induction, "rest2 = nil" sub-case: Δ2 = f.fill(ctx0'.fill(raise))
-- directly. appL/appR/ite/letL all resolve via not-a-value (norm/step) plus, for ite/letL,
-- the structural RedexAt case is ruled out via pn_raise_sub_pnCExp + p,q ∈ H.eff.params.
-- The `handle H'` sub-case goes through raise_vs_raise_absurd: a `ChoreoRed.handle` step
-- there would give a second raise-decomposition of the same term for a *different* effect,
-- which the two `SteppableAll` hypotheses rule out.
private lemma raise_frame_direct_absurd {𝔽 : List CEffSig} {𝔻 : List CProcDef} {Γ : TyCtx}
    {H : CHandler} {V₀ : Val} {p: PName} {ℱ : Frame} {ℰ₀' : EvalCtx}
    (hpMem : p ∈ H.eff.params.toFinset)
    (hSteppableAll' : SteppableAll H.eff.params Γ ℰ₀')
    (hNotBound : H.eff ∉ (EvalCtx.frame ℱ ℰ₀').boundHandlers)
    (hRed2p : RedexAt 𝔽 𝔻 Γ p
      (ℱ.fill (ℰ₀'.fill (CExp.raise H.eff V₀))))
    (hNormSub : NormalForm 𝔽 𝔻 Γ
      (ℱ.fill (ℰ₀'.fill (CExp.raise H.eff V₀)))) :
    False := by
  cases ℱ with
  | appR V =>
    cases hRed2p with
    | norm _ _ hRed => exact absurd ⟨_, hRed⟩ (hNormSub .nil _ rfl)
    | step _ Δ' a hRed hp =>
      exact choreoRed_valapp_step_false hRed hp (fun _ => raise_ctx_not_val)
    | app_com_recv q M₂ hp =>
      -- p ∈ H.eff.params ⊆ pn(ctx0'[raise H.eff V]) = pn(M₂), contradicting p ∉ pn(M₂)
      exact hp (pn_raise_sub_pnCExp Γ ℰ₀' H.eff V₀ hpMem)
  | ite r M1 M2' =>
    cases hRed2p with
    | norm _ _ hRed => exact absurd ⟨_, hRed⟩ (hNormSub .nil _ rfl)
    | step _ Δ' a hRed hp =>
      exact choreoRed_ite_step_false hRed hp (fun _ => raise_ctx_not_val)
    | ite _ _ _ _ hp =>
      exact (Finset.mem_sdiff.mp hp).2 (pn_raise_sub_pnCExp Γ ℰ₀' H.eff V₀ hpMem)
  | letL τ M2' =>
    cases hRed2p with
    | norm _ _ hRed => exact absurd ⟨_, hRed⟩ (hNormSub .nil _ rfl)
    | step _ Δ' a hRed hp =>
      exact choreoRed_letIn_step_false hRed hp (fun _ => raise_ctx_not_val)
  | handle H' =>
    have hHNe : H.eff ≠ H'.eff := by
      simp only [EvalCtx.boundHandlers, Finset.mem_union, Finset.mem_singleton, not_or] at hNotBound
      exact hNotBound.2
    -- as in the appL case, generalize the hole so the structural RedexAt indices unify
    simp only [Frame.fill] at hRed2p
    generalize hX : ℰ₀'.fill (CExp.raise H.eff V₀) = X
      at hRed2p
    cases hRed2p with
    | norm _ _ hRed =>
      subst hX; exact absurd ⟨_, hRed⟩ (hNormSub .nil _ rfl)
    | step _ Δ' a hRed hp =>
      subst hX
      generalize hEq : CExp.handle (ℰ₀'.fill (CExp.raise H.eff V₀)) H' = M0 at hRed
      cases hRed with
      | return_ _ V'' =>
        injection hEq with h1 _
        exact raise_ctx_not_val h1
      | commute ℱ 𝒜 M _ => simp [pnLbl] at hp
      | handle sig ℰ₀'' H'' V'' hSteppableAll'' hSig hName hNotBound'' =>
        injection hEq with hEqFill hHeq
        subst hHeq
        simp only [pnLbl] at hp
        -- put the (value-argument) H'-side first so its disjunct is trivial
        exact raise_vs_raise_absurd (Ne.symm hHNe) hp hpMem ℰ₀'' Γ ℰ₀'
          hSteppableAll'' hSteppableAll' hEqFill.symm
      | retEarly H'' M'' hCond =>
        -- `p ∈ H.eff.params` puts `p` in the body's participants, but the early
        -- return acts exactly on the participants *outside* the body
        injection hEq with hEqFill hHeq
        simp only [pnLbl, Finset.mem_sdiff] at hp
        exact hp.2 (hEqFill ▸ pn_raise_sub_pnCExp Γ ℰ₀' H.eff V₀ hpMem)
      | _ => simp at hEq
    | handle M'' H''' hp'' =>
      exact (Finset.mem_sdiff.mp hp'').2
        (hX ▸ pn_raise_sub_pnCExp Γ ℰ₀' H.eff V₀ hpMem)

-- The full ℰ₀-induction: rest2.fill Δ2 = ℰ₀.fill(raise H.eff V) is impossible whenever
-- ℰ₀ is steppable throughout for H.eff.params, p and q both lie in H.eff.params, Δ2 is a
-- redex at both, rest2 is steppable at q, and nothing here is a norm-redex. Combines
-- raise_base_absurd (ℰ₀ = nil), raise_frame_direct_absurd (rest2 = nil at a deeper level),
-- matching-shape recursion via ih, value-forcing for mismatched app frames, and the
-- Steppable + pn_raise_sub_pnCExp argument for the letL/letA cross case.
private lemma raise_vs_ctx0_absurd
    {𝔽 : List CEffSig} {𝔻 : List CProcDef} {H : CHandler} {varg : Val} {p q : PName} :
    ∀ (ℰ₀ : EvalCtx) (Γ : TyCtx) (rest2 : EvalCtx) (Δ2 : CExp),
    SteppableAll H.eff.params Γ ℰ₀ →
    H.eff ∉ ℰ₀.boundHandlers →
    p ∈ H.eff.params.toFinset → q ∈ H.eff.params.toFinset →
    rest2.fill Δ2 = ℰ₀.fill (CExp.raise H.eff varg) →
    Steppable q Γ rest2 →
    RedexAt 𝔽 𝔻 (rest2.boundVariables ++ Γ) p Δ2 → RedexAt 𝔽 𝔻 (rest2.boundVariables ++ Γ) q Δ2 →
    NormalForm 𝔽 𝔻 Γ (rest2.fill Δ2) →
    False := by
  intro ℰ₀
  induction ℰ₀ with
  | nil =>
    intro Γ rest2 Δ2 _ _ _ _ hEq _ hRed2p _ hNormSub
    simp only [EvalCtx.fill] at hEq
    exact raise_base_absurd hEq hRed2p hNormSub
  | frame ℱ ℰ₀' ih =>
    intro Γ rest2 Δ2 hSteppableAll hNotBound hpMem hqMem hEq hSteppable2 hRed2p hRed2q hNormSub
    have hSteppableAll' : SteppableAll H.eff.params Γ ℰ₀' :=
      fun r hr => by cases (hSteppableAll r hr) with | frame _ _ _ h => exact h
    have hNotBound' : H.eff ∉ ℰ₀'.boundHandlers := by
      cases ℱ with
      | handle Hf =>
        simp only [EvalCtx.boundHandlers, Finset.mem_union, Finset.mem_singleton, not_or] at hNotBound
        exact hNotBound.1
      | _ => simpa only [EvalCtx.boundHandlers] using hNotBound
    cases rest2 with
    | nil =>
      simp only [EvalCtx.fill] at hEq
      subst hEq
      exact raise_frame_direct_absurd hpMem hSteppableAll' hNotBound hRed2p hNormSub
    | frame ℱ' rest2' =>
      have hSteppableRest2 : Steppable q Γ rest2' := by
        cases hSteppable2 with | frame _ _ _ h => exact h
      cases ℱ with
      | appR V =>
        cases ℱ' with
        | appR V' =>
          simp only [EvalCtx.fill, Frame.fill] at hEq
          injection hEq with h1 h2
          exact ih Γ rest2' Δ2 hSteppableAll' hNotBound' hpMem hqMem h2 hSteppableRest2 hRed2p hRed2q
            (normalForm_frame_sub (ℱ := Frame.appR V') hNormSub)
        | _ => simp [EvalCtx.fill, Frame.fill] at hEq
      | ite r M1 M2'' =>
        cases ℱ' with
        | ite r' M1' M2''' =>
          simp only [EvalCtx.fill, Frame.fill] at hEq
          injection hEq with h1 h2 h3 h4
          exact ih Γ rest2' Δ2 hSteppableAll' hNotBound' hpMem hqMem h2 hSteppableRest2 hRed2p hRed2q
            (normalForm_frame_sub (ℱ := Frame.ite r' M1' M2''') hNormSub)
        | _ => simp [EvalCtx.fill, Frame.fill] at hEq
      | letL τ M2'' =>
        cases ℱ' with
        | letL τ' M2''' =>
          simp only [EvalCtx.fill, Frame.fill] at hEq
          injection hEq with h1 h2 h3
          exact ih Γ rest2' Δ2 hSteppableAll' hNotBound' hpMem hqMem h2 hSteppableRest2 hRed2p hRed2q
            (normalForm_frame_sub (ℱ := Frame.letL τ' M2''') hNormSub)
        | _ => simp [EvalCtx.fill, Frame.fill] at hEq
      | handle H' =>
        cases ℱ' with
        | handle H'' =>
          simp only [EvalCtx.fill, Frame.fill] at hEq
          injection hEq with h1 h2
          exact ih Γ rest2' Δ2 hSteppableAll' hNotBound' hpMem hqMem h1 hSteppableRest2 hRed2p hRed2q
            (normalForm_frame_sub (ℱ := Frame.handle H'') hNormSub)
        | _ => simp [EvalCtx.fill, Frame.fill] at hEq
    | ans 𝒜' rest2' =>
      cases ℱ with
      | letL τ M2'' =>
        cases 𝒜' with
        | letA τ' M2''' =>
          -- rest2 = ans(letA τ' M2''') rest2': value-slot ↔ value-slot alignment gives
          -- M2''' = ctx0'.fill(raise), body-slot alignment gives M2'' = rest2'.fill Δ2.
          -- Steppable q Γ rest2 forces q ∉ pnCExp Γ M2''', contradicting
          -- H.eff.params ⊆ pnCExp Γ (ctx0'.fill(raise)) (pn_raise_sub_pnCExp) via q ∈ H.eff.params.
          simp only [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
          injection hEq with h1 h2 h3
          cases hSteppable2 with
          | ans _ _ _ hPn _ =>
            simp only [AnsCtx.pn] at hPn
            exact hPn (Finset.mem_union_right _ (by rw [h2]; exact pn_raise_sub_pnCExp Γ ℰ₀' H.eff varg hqMem))
        | selA _ _ _ => simp [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
      | _ =>
        cases 𝒜' with
        | letA _ _ => simp [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
        | selA _ _ _ => simp [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
  | ans 𝒜 ℰ₀' ih =>
    intro Γ rest2 Δ2 hSteppableAll hNotBound hpMem hqMem hEq hSteppable2 hRed2p hRed2q hNormSub
    have hNotBound' : H.eff ∉ ℰ₀'.boundHandlers := by simpa only [EvalCtx.boundHandlers] using hNotBound
    cases 𝒜 with
    | selA r s l =>
      -- selA binds nothing, so Γ is unchanged for ctx0' — same shape as the frame case above.
      have hSteppableAll' : SteppableAll H.eff.params Γ ℰ₀' := fun r' hr' => by
        cases hSteppableAll r' hr' with | ans _ _ _ _ h => simpa using h
      have hpNotRS : p ≠ r ∧ p ≠ s := by
        cases hSteppableAll p (List.mem_toFinset.mp hpMem) with
        | ans _ _ _ hPn _ => simpa [AnsCtx.pn, not_or] using hPn
      cases rest2 with
      | nil =>
        simp only [EvalCtx.fill, AnsCtx.fill] at hEq
        subst hEq
        cases hRed2p with
        | norm _ _ hRed => exact absurd ⟨_, hRed⟩ (hNormSub .nil _ rfl)
        | step _ Δ' a hRed hp =>
          generalize hEq2 : CExp.select r s l
              (ℰ₀'.fill (CExp.raise H.eff varg)) = M0 at hRed
          cases hRed with
          | select _ _ _ _ =>
            injection hEq2 with hr hs _ _
            simp only [pnLbl, Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with hp | hp
            · exact hpNotRS.1 (hr ▸ hp)
            · exact hpNotRS.2 (hs ▸ hp)
          | commute ℱ 𝒜 M _ => simp [pnLbl] at hp
          | _ => simp at hEq2
      | frame ℱ₂ rest2' => cases ℱ₂ <;> simp [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
      | ans 𝒜₂ rest2' =>
        cases 𝒜₂ with
        | selA r' s' l' =>
          simp only [EvalCtx.fill, AnsCtx.fill] at hEq
          injection hEq with h1 h2 h3 h4
          have hSteppableRest2 : Steppable q Γ rest2' := by
            cases hSteppable2 with | ans _ _ _ _ h => simpa using h
          exact ih Γ rest2' Δ2 hSteppableAll' hNotBound' hpMem hqMem h4 hSteppableRest2 hRed2p hRed2q
            (by simpa using normalForm_ans_sub (𝒜 := AnsCtx.selA r' s' l') hNormSub)
        | letA _ _ => simp [EvalCtx.fill, AnsCtx.fill] at hEq
    | letA τ M =>
      -- letA shifts Γ to τ :: Γ for ctx0' (per Steppable.ans's own unfolding).
      have hSteppableAll' : SteppableAll H.eff.params (τ :: Γ) ℰ₀' := fun r hr => by
        cases hSteppableAll r hr with | ans _ _ _ _ h => simpa using h
      have hpqNotInM : p ∉ pnCExp Γ M ∧ q ∉ pnCExp Γ M := by
        refine ⟨?_, ?_⟩
        · cases hSteppableAll p (List.mem_toFinset.mp hpMem) with
          | ans _ _ _ hPn _ => exact fun h => hPn (by simp [AnsCtx.pn, h])
        · cases hSteppableAll q (List.mem_toFinset.mp hqMem) with
          | ans _ _ _ hPn _ => exact fun h => hPn (by simp [AnsCtx.pn, h])
      cases rest2 with
      | nil =>
        simp only [EvalCtx.fill, AnsCtx.fill] at hEq
        subst hEq
        -- Δ2 = .letIn τ M (ctx0'.fill raise) directly: either M is a value contradicting
        -- p/q ∉ pnCExp Γ M (via letVal's label ⊆ pnVal Γ V = pnCExp Γ (.val V)), or
        -- the structural RedexAt.letIn case contradicts p/q ∉ pnCExp (τ::Γ) (ctx0'.fill raise)
        -- via pn_raise_sub_pnCExp at Γ' = τ :: Γ.
        cases hRed2p with
        | norm _ _ hRed => exact absurd ⟨_, hRed⟩ (hNormSub .nil _ rfl)
        | step _ Δ' a hRed hp =>
          generalize hEq2 : CExp.letIn τ M
              (ℰ₀'.fill (CExp.raise H.eff varg)) = M0 at hRed
          cases hRed with
          | letVal _ _ _ =>
            injection hEq2 with ht hm _
            simp [pnLbl, EvalCtx.boundVariables] at hp
            exact hpqNotInM.1 (by rw [hm]; simpa [pnCExp] using hp)
          | commute ℱ 𝒜 M _ => simp [pnLbl] at hp
          | _ => simp at hEq2
      | frame ℱ₂ rest2' =>
        cases ℱ₂ with
        | letL τ' M2' =>
          simp only [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
          injection hEq with h1 h2 h3
          rcases redexAt_mem_or_norm hRed2q with hMem | ⟨Δ2', hRedNorm⟩
          · have hMem' : q ∈ pnCExp Γ (rest2'.fill Δ2) := by
              have := (Choreo.evalCtx_fill_pn Γ rest2' Δ2).2.2
              simp only [EvalCtx.boundVariables] at hMem
              exact this hMem
            rw [h2] at hMem'
            exact hpqNotInM.2 hMem'
          · exact absurd ⟨_, hRedNorm⟩ (hNormSub (.frame (.letL τ' M2') rest2') Δ2 rfl)
        | _ => simp [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
      | ans 𝒜₂ rest2' =>
        cases 𝒜₂ with
        | letA τ' M' =>
          simp only [EvalCtx.fill, AnsCtx.fill] at hEq
          injection hEq with h1 h2 hEq'
          subst h1; subst h2
          cases hSteppable2 with
          | ans _ _ _ _ hSteppableRest2 =>
            have hNormSub' : NormalForm 𝔽 𝔻 (τ' :: Γ) (rest2'.fill Δ2) :=
              normalForm_ans_sub (𝒜 := AnsCtx.letA τ' M') hNormSub
            have hRed2p' : RedexAt 𝔽 𝔻 (rest2'.boundVariables ++ τ' :: Γ) p Δ2 := by
              simpa [EvalCtx.boundVariables, List.append_assoc] using hRed2p
            have hRed2q' : RedexAt 𝔽 𝔻 (rest2'.boundVariables ++ τ' :: Γ) q Δ2 := by
              simpa [EvalCtx.boundVariables, List.append_assoc] using hRed2q
            exact ih (τ' :: Γ) rest2' Δ2 hSteppableAll' hNotBound' hpMem hqMem hEq'
              (by simpa using hSteppableRest2) hRed2p' hRed2q' hNormSub'
        | selA _ _ _ => simp [EvalCtx.fill, AnsCtx.fill] at hEq

/-- In a `NormalForm` choreography `M`, the evaluation-context decomposition
exposing a redex shared by two participants `p` and `q` is unique: any two
such decompositions of `M` agree on both the context and the redex. -/
lemma NormalForm.unique_decomp
    {ℰ₁ ℰ₂ : EvalCtx} {Δ1 Δ2 : CExp}
    (hNorm : NormalForm 𝔽 𝔻 Γ M)
    (hDecomp1 : M = ℰ₁.fill Δ1 ∧ Steppable p Γ ℰ₁ ∧ RedexAt 𝔽 𝔻 (ℰ₁.boundVariables ++ Γ) p Δ1 ∧ RedexAt 𝔽 𝔻 (ℰ₁.boundVariables ++ Γ) q Δ1)
    (hDecomp2 : M = ℰ₂.fill Δ2 ∧ Steppable q Γ ℰ₂ ∧ RedexAt 𝔽 𝔻 (ℰ₂.boundVariables ++ Γ) p Δ2 ∧ RedexAt 𝔽 𝔻 (ℰ₂.boundVariables ++ Γ) q Δ2)
    : ℰ₁ = ℰ₂ ∧ Δ1 = Δ2 := by
  rcases hDecomp1 with ⟨hM1, hSteppable1, hRed1p, hRed1q⟩
  rcases hDecomp2 with ⟨hM2, hSteppable2, hRed2p, hRed2q⟩
  induction ℰ₁ generalizing ℰ₂ Δ2 M Γ with
  | nil =>
    simp [EvalCtx.fill] at hM1
    subst hM1
    cases hRed1p with
    | norm _ _ hRed1p => exact absurd ⟨_, hRed1p⟩ (hNorm .nil _ rfl)
    | step _ Δ a hRed1p hpLbl =>
      cases hRed1q with
      | norm _ _ hRed1q => exact absurd ⟨_, hRed1q⟩ (hNorm .nil _ rfl)
      | step _ Δ' a' hRed1q hpLbl' =>
        subst hM2
        cases ℰ₂ with
        | nil => simp [EvalCtx.fill]
        | frame ℱ₂ rest2 =>
          cases ℱ₂ with
          | appR V =>
            simp [EvalCtx.fill, Frame.fill, EvalCtx.boundVariables] at *
            exact choreoRed_valapp_redex_step_false hRed1p hpLbl hRed2p
          | ite r M1 M2 =>
            simp [EvalCtx.fill, Frame.fill, EvalCtx.boundVariables] at *
            exact choreoRed_ite_redex_step_false hRed1p hpLbl hRed2p
          | letL T M2 =>
            simp [EvalCtx.fill, Frame.fill, EvalCtx.boundVariables] at *
            exact choreoRed_letIn_redex_step_false hRed1p hpLbl hRed2p
          | handle H =>
            simp [EvalCtx.fill, Frame.fill, EvalCtx.boundVariables] at *
            generalize hEq : (rest2.fill Δ2).handle H = M0 at hRed1p
            cases hRed1p with
            | return_ _ v =>
              injection hEq with hXv _
              exact evalCtx_fill_not_val hRed2p hXv
            | retEarly H₂ M₂' hCond =>
              -- the early return acts outside the body, `p`'s redex is inside it
              injection hEq with hEqFill hHeq
              simp only [pnLbl, Finset.mem_sdiff] at hpLbl
              exact absurd (hEqFill ▸ redexAt_mem_fill
                (normalForm_frame_sub (ℱ := Frame.handle H) hNorm) hRed2p) hpLbl.2
            | commute ℱ 𝒜 m _ => simp [pnLbl] at hpLbl
            | handle sig ℰ₀ H₂ v hSteppableAll hSig hName hNotBound =>
              injection hEq with hEqFill hHeq
              subst hHeq
              simp only [pnLbl] at hpLbl
              generalize hEq3 : (rest2.fill Δ2).handle H = M0 at hRed1q
              cases hRed1q with
              | handle sig' ℰ₀' h' v' hSteppableAll' hSig' hName' hNotBound' =>
                injection hEq3 with _ hHeq'
                subst hHeq'
                simp only [pnLbl] at hpLbl'
                have hSteppableRest2 : Steppable q Γ rest2 := by
                  cases hSteppable2 with | frame _ _ _ h => exact h
                exact raise_vs_ctx0_absurd ℰ₀ Γ rest2 Δ2 hSteppableAll hNotBound hpLbl hpLbl'
                  hEqFill hSteppableRest2 hRed2p hRed2q
                  (normalForm_frame_sub (ℱ := Frame.handle H) hNorm)
              | return_ _ v' =>
                injection hEq3 with hXv _
                exact evalCtx_fill_not_val hRed2q hXv
              | retEarly H₂' M₂'' hCond' =>
                injection hEq3 with hEqFill' hHeq'
                simp only [pnLbl, Finset.mem_sdiff] at hpLbl'
                exact absurd (hEqFill' ▸ redexAt_mem_fill
                  (normalForm_frame_sub (ℱ := Frame.handle H) hNorm) hRed2q) hpLbl'.2
              | commute ℱ 𝒜 m _ => simp [pnLbl] at hpLbl'
              | _ => contradiction
            | _ => contradiction
        | ans 𝒜₂ rest2 =>
          cases 𝒜₂ with
          | letA T M2 =>
            simp [EvalCtx.fill, AnsCtx.fill] at *
            cases hSteppable2 with
            | ans _ _ _ hPn _ =>
              simp [AnsCtx.pn] at hPn
              generalize hEq : CExp.letIn T M2 (rest2.fill Δ2) = M0 at hRed1p
              cases hRed1p with
              | letVal ty v m =>
                obtain ⟨rfl, rfl, rfl⟩ := hEq
                generalize hEq' : CExp.letIn T (CExp.val v) (rest2.fill Δ2) = M0' at hRed1q
                cases hRed1q with
                | letVal _ v' _ =>
                  obtain ⟨_, _, _⟩ := hEq'
                  simp [pnLbl] at hpLbl'
                  simp only [pnCExp] at hPn
                  exact hPn.2 hpLbl'
                | commute ℱ 𝒜 m _ => simp [pnLbl] at hpLbl'
                | _ => contradiction
              | commute ℱ 𝒜 m _ => simp [pnLbl] at hpLbl
              | _ => contradiction
          | selA r s l =>
            simp [EvalCtx.fill, AnsCtx.fill] at *
            cases hSteppable2 with
            | ans _ _ _ hPn _ =>
              simp [AnsCtx.pn] at hPn
              generalize hΔ'' : CExp.select r s l (rest2.fill Δ2) = M0 at hRed1q
              cases hRed1q with
              | select _ _ _ _ =>
                obtain ⟨rfl, rfl, rfl, rfl⟩ := hΔ''
                simp [pnLbl] at hpLbl'
                rw [←not_or] at hPn
                contradiction
              | _ => contradiction
      | ite p' m M₁ M₂ hp =>
        cases ℰ₂ with
        | nil => simp [EvalCtx.fill] at hM2; exact ⟨rfl, hM2⟩
        | frame ℱ₂ rest2 =>
          cases ℱ₂ with
          | ite r M1' M2' =>
            simp [EvalCtx.fill, Frame.fill] at hM2
            obtain ⟨rfl, hEq, rfl, rfl⟩ := hM2
            rw [hEq] at hRed1p
            exact (choreoRed_ite_redex_step_false hRed1p hpLbl hRed2p).elim
          | _ => simp [EvalCtx.fill, Frame.fill] at hM2
        | ans 𝒜₂ rest2 => cases 𝒜₂ <;> simp [EvalCtx.fill, AnsCtx.fill] at hM2
      | handle m H hp =>
        cases ℰ₂ with
        | nil => simp [EvalCtx.fill] at hM2; exact ⟨rfl, hM2⟩
        | frame ℱ₂ rest2 =>
          cases ℱ₂ with
          | handle H' =>
            simp [EvalCtx.fill, Frame.fill] at hM2
            obtain ⟨hEq, rfl⟩ := hM2
            rw [hEq] at hRed1p
            generalize hEq2 : (rest2.fill Δ2).handle H = M0 at hRed1p
            cases hRed1p with
            | return_ _ v =>
              injection hEq2 with hXv _
              exact (evalCtx_fill_not_val hRed2p hXv).elim
            | commute ℱ 𝒜 M' _ => simp [pnLbl] at hpLbl
            | handle sig ℰ₀ H₂ v hSteppableAll hSig hName hNotBound =>
              rcases redexAt_mem_or_norm hRed2q with hMem | ⟨Δ2', hRedNorm⟩
              · -- q ∈ pnCExp [] Δ2 lifts to q ∈ pnCExp [] m = pnCExp [] (rest2.fill Δ2)
                -- via pnChoreo_mono_nil + evalCtx_fill_pn, contradicting hp's q ∉ pnCExp [] m.
                -- (No need to go through H.eff.params/pn_raise_sub_pnCExp at all here.)
                simp [EvalCtx.boundVariables] at hMem
                -- have h1 : q ∈ pnCExp rest2.boundVariables Δ2 := pnChoreo_mono_nil _ Δ2 hMem
                have h2 : q ∈ pnCExp Γ (rest2.fill Δ2) :=
                  (Choreo.evalCtx_fill_pn Γ rest2 Δ2).2.2 (by simpa using hMem)
                exact ((Finset.mem_sdiff.mp hp).2 (hEq ▸ h2)).elim
              · absurd hNorm
                simp [NormalForm]
                exists (EvalCtx.frame (Frame.handle H) rest2), Δ2
                simp [EvalCtx.fill, Frame.fill, hEq]
                exists Δ2'
            | retEarly H₂ M₂' hCond =>
              injection hEq2 with hEqFill hHeq
              simp only [pnLbl, Finset.mem_sdiff] at hpLbl
              refine absurd ?_ hpLbl.2
              refine hEqFill ▸ redexAt_mem_fill (𝔽 := 𝔽) (𝔻 := 𝔻) (ℰ := rest2)
                (normalForm_frame_sub (ℱ := Frame.handle H) (hEq ▸ hNorm))
                (by simpa [EvalCtx.boundVariables] using hRed2p)
            | _ => contradiction
          | _ => simp [EvalCtx.fill, Frame.fill] at hM2
        | ans 𝒜₂ rest2 => cases 𝒜₂ <;> simp [EvalCtx.fill, AnsCtx.fill] at hM2
      | app_com_recv r M₂ hq =>
        -- Δ1 = com_{r,q} M₂ with q ∉ pn(M₂); mirror of the hRed1p app_com_recv case.
        cases ℰ₂ with
        | nil => simp [EvalCtx.fill] at hM2; exact ⟨rfl, hM2⟩
        | frame ℱ₂ rest2 =>
          cases ℱ₂ with
          | appR V =>
            simp [EvalCtx.fill, Frame.fill] at hM2
            obtain ⟨rfl, hEq⟩ := hM2
            simp [EvalCtx.boundVariables] at hRed2q
            subst hEq
            exact absurd (redexAt_mem_fill
              (normalForm_frame_sub (ℱ := Frame.appR (Val.com r q)) hNorm) hRed2q) hq
          | _ => simp [EvalCtx.fill, Frame.fill] at hM2
        | ans 𝒜₂ rest2 => cases 𝒜₂ <;> simp [EvalCtx.fill, AnsCtx.fill] at hM2
    | ite p' m M₁ M₂ hp =>
      -- RedexAt.ite asserts p ∉ pn(m), so ℰ₂ cannot descend into the condition m.
      cases ℰ₂ with
      | nil => simp [EvalCtx.fill] at hM2; exact ⟨rfl, hM2⟩
      | frame ℱ₂ rest2 =>
        cases ℱ₂ with
        | ite r M1' M2' =>
          simp [EvalCtx.fill, Frame.fill] at hM2
          obtain ⟨rfl, hEq, rfl, rfl⟩ := hM2
          simp [EvalCtx.boundVariables] at hRed2p
          subst hEq
          exact absurd (redexAt_mem_fill (normalForm_frame_sub (ℱ := Frame.ite p' M₁ M₂) hNorm) hRed2p)
            (Finset.mem_sdiff.mp hp).2
        | _ => simp [EvalCtx.fill, Frame.fill] at hM2
      | ans 𝒜₂ rest2 => cases 𝒜₂ <;> simp [EvalCtx.fill, AnsCtx.fill] at hM2
    | handle m H hp =>
      -- RedexAt.handle asserts p ∉ pn(m), so ℰ₂ cannot descend into the handled body.
      cases ℰ₂ with
      | nil => simp [EvalCtx.fill] at hM2; exact ⟨rfl, hM2⟩
      | frame ℱ₂ rest2 =>
        cases ℱ₂ with
        | handle H'' =>
          simp [EvalCtx.fill, Frame.fill] at hM2
          obtain ⟨hEq, rfl⟩ := hM2
          simp [EvalCtx.boundVariables] at hRed2p
          subst hEq
          exact absurd (redexAt_mem_fill (normalForm_frame_sub (ℱ := Frame.handle H) hNorm) hRed2p)
            (Finset.mem_sdiff.mp hp).2
        | _ => simp [EvalCtx.fill, Frame.fill] at hM2
      | ans 𝒜₂ rest2 => cases 𝒜₂ <;> simp [EvalCtx.fill, AnsCtx.fill] at hM2
    | app_com_recv r M₂ hp1 =>
      -- Δ1 = com_{r,p} M₂ with p ∉ pn(M₂): ℰ₂ can descend neither into the com value
      -- (a redex never fills a value) nor into M₂ (that would put p in pn(M₂)).
      cases ℰ₂ with
      | nil => simp [EvalCtx.fill] at hM2; exact ⟨rfl, hM2⟩
      | frame ℱ₂ rest2 =>
        cases ℱ₂ with
        | appR V =>
          simp [EvalCtx.fill, Frame.fill] at hM2
          obtain ⟨rfl, hEq⟩ := hM2
          simp [EvalCtx.boundVariables] at hRed2p
          subst hEq
          exact absurd (redexAt_mem_fill
            (normalForm_frame_sub (ℱ := Frame.appR (Val.com r p)) hNorm) hRed2p) hp1
        | _ => simp [EvalCtx.fill, Frame.fill] at hM2
      | ans 𝒜₂ rest2 => cases 𝒜₂ <;> simp [EvalCtx.fill, AnsCtx.fill] at hM2
  | frame ℱ₁ rest1 ih =>
    cases ℱ₁ with
    | appR V =>
      simp [EvalCtx.fill, Frame.fill] at hM1
      subst hM1
      cases ℰ₂ with
      | nil =>
        simp [EvalCtx.fill] at hM2
        subst hM2
        cases hRed2p with
        | norm _ _ hRed2p => exact absurd ⟨_, hRed2p⟩ (hNorm .nil _ rfl)
        | step _ Δ' a hRed2p hpLbl =>
          generalize hΔ : CExp.app V (rest1.fill Δ1) = Δ at hRed2p
          cases hRed2p with
          | com p q c =>
            injection hΔ with _ h2
            exact (evalCtx_fill_not_val hRed1p h2).elim
          | app T body M' => simp [pnLbl] at hpLbl
          | _ => contradiction
        | app_com_recv r M₂ hp =>
          -- hp : p ∉ pn(rest1.fill Δ1), but Δ1 is a redex at p in a normal form
          exact absurd (redexAt_mem_fill
            (normalForm_frame_sub (ℱ := Frame.appR (Val.com r p)) hNorm) hRed1p) hp
      | frame ℱ₂ rest2 =>
        cases ℱ₂ with
        | appR V' =>
          simp [EvalCtx.fill, Frame.fill] at hM2
          obtain ⟨rfl, hEq⟩ := hM2
          cases hSteppable1 with
          | frame _ _ _ hSteppableRest1 =>
            cases hSteppable2 with
            | frame _ _ _ hSteppableRest2 =>
              obtain ⟨rfl, rfl⟩ :=
                ih (normalForm_frame_sub (ℱ := .appR V) hNorm) rfl hSteppableRest1 hRed1p hRed1q hEq
                  hSteppableRest2 hRed2p hRed2q
              simp
        | _ => simp [EvalCtx.fill, Frame.fill] at hM2
      | ans 𝒜 rest => cases 𝒜 <;> simp [EvalCtx.fill, AnsCtx.fill] at hM2
    | ite r M₁ M₂ =>
      simp [EvalCtx.fill, Frame.fill] at hM1
      subst hM1
      cases ℰ₂ with
      | nil =>
        simp [EvalCtx.fill] at hM2
        subst hM2
        cases hRed2p with
        | norm _ _ hRed2p => exact absurd ⟨_, hRed2p⟩ (hNorm .nil _ rfl)
        | step _ Δ' a hRed2p hpLbl =>
          generalize hΔ : CExp.ite r (rest1.fill Δ1) M₁ M₂ = Δ at hRed2p
          cases hRed2p with
          | ifTrue _ _ _ =>
            injection hΔ with _ h2 _
            exact (evalCtx_fill_not_val hRed1p h2).elim
          | ifFalse _ _ _ =>
            injection hΔ with _ h2 _
            exact (evalCtx_fill_not_val hRed1p h2).elim
          | _ => contradiction
        | ite p' M' M₁' M₂' hp' =>
          -- hp' : p ∉ pn(rest1.fill Δ1), contradicting the redex at p inside it
          exact absurd (redexAt_mem_fill (normalForm_frame_sub (ℱ := Frame.ite r M₁ M₂) hNorm) hRed1p)
            (Finset.mem_sdiff.mp hp').2
      | frame ℱ₂ rest2 =>
        cases ℱ₂ with
        | ite r' M1' M2' =>
          simp [EvalCtx.fill, Frame.fill] at hM2
          obtain ⟨rfl, hEq, rfl, rfl⟩ := hM2
          cases hSteppable1 with
          | frame _ _ _ hSteppableRest1 =>
            cases hSteppable2 with
            | frame _ _ _ hSteppableRest2 =>
              obtain ⟨rfl, rfl⟩ :=
                ih (normalForm_frame_sub (ℱ := .ite r M₁ M₂) hNorm) rfl hSteppableRest1 hRed1p hRed1q
                  hEq hSteppableRest2 hRed2p hRed2q
              simp
        | _ => simp [EvalCtx.fill, Frame.fill] at hM2
      | ans 𝒜 rest => cases 𝒜 <;> simp [EvalCtx.fill, AnsCtx.fill] at hM2
    | letL T M2 =>
      simp [EvalCtx.fill, Frame.fill] at hM1
      subst hM1
      cases ℰ₂ with
      | nil =>
        simp [EvalCtx.fill] at hM2
        subst hM2
        cases hRed2p with
        | norm _ _ hRed2p => exact absurd ⟨_, hRed2p⟩ (hNorm .nil _ rfl)
        | step _ Δ' a hRed2p hpLbl =>
          generalize hΔ : CExp.letIn T (rest1.fill Δ1) M2 = Δ at hRed2p
          cases hRed2p with
          | letVal _ _ _ =>
            injection hΔ with _ h2 _
            exact (evalCtx_fill_not_val hRed1p h2).elim
          | _ => contradiction
      | frame ℱ₂ rest2 =>
        cases ℱ₂ with
        | letL τ' M2' =>
          simp [EvalCtx.fill, Frame.fill] at hM2
          obtain ⟨rfl, hEq, rfl⟩ := hM2
          cases hSteppable1 with
          | frame _ _ _ hSteppableRest1 =>
            cases hSteppable2 with
            | frame _ _ _ hSteppableRest2 =>
              obtain ⟨rfl, rfl⟩ :=
                ih (normalForm_frame_sub (ℱ := .letL T M2) hNorm) rfl hSteppableRest1 hRed1p hRed1q
                  hEq hSteppableRest2 hRed2p hRed2q
              simp
        | _ => simp [EvalCtx.fill, Frame.fill] at hM2
      | ans 𝒜₂ rest2 =>
        cases 𝒜₂ with
        | letA τ' M2' =>
          simp [EvalCtx.fill, AnsCtx.fill] at hM2
          obtain ⟨rfl, hEq, rfl⟩ := hM2
          cases hSteppable2 with
          | ans _ _ _ hPn _ =>
            simp only [AnsCtx.pn] at hPn
            -- Δ1 is a redex at q inside M2' = rest1.fill Δ1, but Steppable q forces
            -- q ∉ pn(M2') (the let's bound expression is frozen for q).
            exact absurd (Finset.mem_union_right _ (hEq ▸ redexAt_mem_fill
              (normalForm_frame_sub (ℱ := Frame.letL T (rest2.fill Δ2)) hNorm) hRed1q)) hPn
        | selA r s l => simp [EvalCtx.fill, AnsCtx.fill] at hM2
    | handle H =>
      simp [EvalCtx.fill, Frame.fill] at hM1
      subst hM1
      cases ℰ₂ with
      | nil =>
        simp [EvalCtx.fill] at hM2
        subst hM2
        have hSteppableRest1 : Steppable p Γ rest1 := by
          cases hSteppable1 with | frame _ _ _ h => exact h
        have hNormSub : NormalForm 𝔽 𝔻 Γ (rest1.fill Δ1) :=
          normalForm_frame_sub (ℱ := Frame.handle H) hNorm
        -- generalize the handled body so the structural RedexAt indices can unify
        generalize hX : rest1.fill Δ1 = X at hRed2p
        cases hRed2p with
        | norm _ _ hRed2p => subst hX; exact absurd ⟨_, hRed2p⟩ (hNorm .nil _ rfl)
        | step _ Δ' a hRed2p hpLbl =>
          subst hX
          generalize hΔ : (rest1.fill Δ1).handle H = Δ at hRed2p
          cases hRed2p with
          | return_ _ v =>
            injection hΔ with h1 _
            exact (evalCtx_fill_not_val hRed1p h1).elim
          | commute ℱ 𝒜 m _ => simp [pnLbl] at hpLbl
          | handle sig ℰ₀ H₂ v hSteppableAll hSig hName hNotBound =>
            injection hΔ with hEqFill hHeq
            subst hHeq
            simp only [pnLbl] at hpLbl
            -- p plays both roles of raise_vs_ctx0_absurd: it is steppable in rest1 and
            -- Δ1 is a redex at it.
            exact (raise_vs_ctx0_absurd ℰ₀ Γ rest1 Δ1 hSteppableAll hNotBound hpLbl hpLbl
              hEqFill hSteppableRest1 hRed1p hRed1p hNormSub).elim
          | retEarly H₂ M₂' hCond =>
            injection hΔ with hEqFill hHeq
            simp only [pnLbl, Finset.mem_sdiff] at hpLbl
            refine absurd ?_ hpLbl.2
            refine hEqFill ▸ redexAt_mem_fill (𝔽 := 𝔽) (𝔻 := 𝔻) (ℰ := rest1) hNormSub ?_
            simpa [EvalCtx.boundVariables] using hRed1p
          | _ => contradiction
        | handle M'' H'' hp'' =>
          subst hX
          exact absurd (redexAt_mem_fill hNormSub hRed1p)
            (by simpa using (Finset.mem_sdiff.mp hp'').2)
      | frame ℱ₂ rest2 =>
        cases ℱ₂ with
        | handle H' =>
          simp [EvalCtx.fill, Frame.fill] at hM2
          obtain ⟨hEq, rfl⟩ := hM2
          cases hSteppable1 with
          | frame _ _ _ hSteppableRest1 =>
            cases hSteppable2 with
            | frame _ _ _ hSteppableRest2 =>
              obtain ⟨rfl, rfl⟩ :=
                ih (normalForm_frame_sub (ℱ := .handle H) hNorm) rfl hSteppableRest1 hRed1p hRed1q
                  hEq hSteppableRest2 hRed2p hRed2q
              simp
        | _ => simp [EvalCtx.fill, Frame.fill] at hM2
      | ans 𝒜 rest => cases 𝒜 <;> simp [EvalCtx.fill, AnsCtx.fill] at hM2
  | ans 𝒜 rest ih =>
    cases 𝒜 with
    | letA T M2 =>
      simp [EvalCtx.fill, AnsCtx.fill] at hM1
      cases hSteppable1 with
      | ans _ _ _ hPn hSteppableRest1 =>
        simp [AnsCtx.pn] at hPn
        cases ℰ₂ with
        | nil =>
          simp [EvalCtx.fill] at hM2
          subst hM2
          subst hM1
          cases hRed2p with
          | norm _ _ hRed2p => exact absurd ⟨_, hRed2p⟩ (hNorm .nil _ rfl)
          | step _ Δ' a hRed2p hpLbl =>
            generalize hΔ : CExp.letIn T M2 (rest.fill Δ1) = Δ at hRed2p
            cases hRed2p with
            | letVal t v m =>
              obtain ⟨rfl⟩ := hΔ
              simp [pnLbl] at hpLbl
              simp [pnCExp] at hPn
              absurd hpLbl; exact hPn.2
            | _ => contradiction
        | frame ℱ rest2 =>
          cases ℱ with
          | letL τ' M2' =>
            simp [EvalCtx.fill, Frame.fill] at hM2
            subst hM2
            obtain ⟨rfl⟩ := hM1
            absurd hPn
            simp [Choreo.evalCtx_fill_pnCExp]
            rcases redexAt_mem_or_norm hRed2p with hMem | ⟨Δ2', hRedNorm⟩
            · simp [EvalCtx.boundVariables] at hMem
              exact fun _ h => absurd hMem h
            · absurd hNorm
              simp [NormalForm]
              exists (EvalCtx.frame (Frame.letL T (rest.fill Δ1)) rest2), Δ2
              simp [EvalCtx.fill, Frame.fill]
              exists Δ2'
          | _ => simp [EvalCtx.fill, Frame.fill] at hM2; subst hM2; contradiction
        | ans 𝒜₂ rest2 =>
          cases 𝒜₂ with
          | letA τ' M2' =>
            simp [EvalCtx.fill, AnsCtx.fill] at hM2
            have hEqM : CExp.letIn T M2 (rest.fill Δ1) = CExp.letIn τ' M2' (rest2.fill Δ2) :=
              hM1 ▸ hM2
            injection hEqM with h1 h2 hEq
            subst h1; subst h2
            cases hSteppable2 with
            | ans _ _ _ hPn' hSteppableRest2 =>
              have hNormM : NormalForm 𝔽 𝔻 Γ (CExp.letIn T M2 (rest.fill Δ1)) := hM1 ▸ hNorm
              have hNorm' : NormalForm 𝔽 𝔻 (T :: Γ) (rest.fill Δ1) :=
                normalForm_ans_sub (𝒜 := AnsCtx.letA T M2) hNormM
              have hRed1p' : RedexAt 𝔽 𝔻 (rest.boundVariables ++ T :: Γ) p Δ1 := by
                simpa [EvalCtx.boundVariables, List.append_assoc] using hRed1p
              have hRed1q' : RedexAt 𝔽 𝔻 (rest.boundVariables ++ T :: Γ) q Δ1 := by
                simpa [EvalCtx.boundVariables, List.append_assoc] using hRed1q
              have hRed2p' : RedexAt 𝔽 𝔻 (rest2.boundVariables ++ T :: Γ) p Δ2 := by
                simpa [EvalCtx.boundVariables, List.append_assoc] using hRed2p
              have hRed2q' : RedexAt 𝔽 𝔻 (rest2.boundVariables ++ T :: Γ) q Δ2 := by
                simpa [EvalCtx.boundVariables, List.append_assoc] using hRed2q
              obtain ⟨rfl, rfl⟩ :=
                ih hNorm' rfl hSteppableRest1 hRed1p' hRed1q' hEq hSteppableRest2 hRed2p' hRed2q'
              simp
          | selA q l M2' => simp [EvalCtx.fill, AnsCtx.fill] at hM2; subst hM2; contradiction
    | selA r s l =>
      simp [EvalCtx.fill, AnsCtx.fill] at hM1
      cases hSteppable1 with
      | ans _ _ _ hPn hSteppableRest1 =>
        simp [AnsCtx.pn] at hPn
        cases ℰ₂ with
        | nil =>
          simp [EvalCtx.fill] at hM2; subst hM2
          subst hM1
          cases hRed2p with
          | norm _ _ hRed2p => exact absurd ⟨_, hRed2p⟩ (hNorm .nil _ rfl)
          | step _ Δ' a hRed2p hpLbl =>
            generalize hΔ : CExp.select r s l (rest.fill Δ1) = Δ at hRed2p
            cases hRed2p with
            | select _ _ _ _ =>
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hΔ
              simp [pnLbl] at hpLbl
              rw [←not_or] at hPn
              contradiction
            | _ => contradiction
        | frame ℱ₂ rest2 =>
          cases ℱ₂ with
          | _ => simp [EvalCtx.fill, Frame.fill] at hM2; subst hM2; contradiction
        | ans 𝒜₂ rest2 =>
          cases 𝒜₂ with
          | letA τ' M2' => simp [EvalCtx.fill, AnsCtx.fill] at hM2; subst hM2; contradiction
          | selA r' s' l' =>
            simp [EvalCtx.fill, AnsCtx.fill] at hM2
            subst hM2
            injection hM1 with h1 h2 h3 hEq
            subst h1; subst h2; subst h3
            cases hSteppable2 with
            | ans _ _ _ hPn2 hSteppableRest2 =>
              obtain ⟨rfl, rfl⟩ :=
                ih (normalForm_ans_sub (𝒜 := .selA r' s' l') hNorm) hEq hSteppableRest1 hRed1p hRed1q rfl
                  hSteppableRest2 hRed2p hRed2q
              simp

end Choreff

import Choreff.Choreo.NextStep

/-!
# Unique decomposition

`NormalForm.unique_decomp`: in a normal form, the decomposition exposing a redex shared by two participants is unique.
-/

namespace Choreff
open Choreo (pnTy pnChoreo pnCHandler pnVal AnsCtx Frame EvalCtx TypedEC TypedC PCtx CEffSig CProcDef TyCtx Ty Val Choreo CHandler ChoreoRed ChoreoNormRed ChoreoCommuteRed IsChoreoCommuteStep ChoreoStep Steppable SteppableAll CLabel shiftFrame shiftAnsCtx shiftEvalCtx shiftCHandler shiftChoreo shiftVal)

-- Frames and answering contexts never produce a bare value when filled: their
-- image is always headed by .app/.ite/.letIn/.handle/.select, never .val.
private lemma frame_fill_ne_val (f : Frame) (X : Choreo) (v : Val) : f.fill X ≠ .val v := by
  cases f <;> simp [Frame.fill]

private lemma ansCtx_fill_ne_val (a : AnsCtx) (X : Choreo) (v : Val) : a.fill X ≠ .val v := by
  cases a <;> simp [AnsCtx.fill]

-- An evaluation context can only fill to a value if the context itself is empty.
private lemma evalCtx_fill_eq_val {ctx : EvalCtx} {Δ : Choreo} {v : Val}
    (h : ctx.fill Δ = .val v) : ctx = .nil ∧ Δ = .val v := by
  cases ctx with
  | nil => exact ⟨rfl, h⟩
  | frame f rest => exact absurd h (frame_fill_ne_val f _ v)
  | ans a rest => exact absurd h (ansCtx_fill_ne_val a _ v)

-- Values never reduce under ChoreoRed (no notion-of-reduction rule has a bare value on the left).
private lemma choreoRed_val_false {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx}
    {v : Val} {lbl : CLabel} {Δ' : Choreo} (h : ChoreoRed F D Γ (.val v) lbl Δ') : False := by
  generalize hEq : Choreo.val v = Δ0 at h
  cases h with
  | commute f a m _ => exact absurd hEq.symm (frame_fill_ne_val f _ v)
  | _ => simp_all

-- Values are never a redex (for any process).
private lemma redexAt_not_val {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx} {p : PName} {v : Val}
    (h : RedexAt F D Γ p (.val v)) : False := by
  cases h with
  | norm _ _ hRed => exact choreoRed_val_false hRed
  | step _ _ _ hRed _ => exact choreoRed_val_false hRed

-- A context filled by a redex is never (equal to) a value.
private lemma evalCtx_fill_not_val {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx} {p : PName}
    {ctx : EvalCtx} {Δ : Choreo} (hRedex : RedexAt F D Γ p Δ) {v : Val}
    (hv : ctx.fill Δ = .val v) : False :=
  redexAt_not_val ((evalCtx_fill_eq_val hv).2 ▸ hRedex)

-- If (X.app Y) takes a labeled step in which p participates, and X is not a value,
-- the only possible rule is (commute), whose label is .norm — but pnLbl .norm = ∅,
-- contradicting p ∈ pnLbl lbl.
-- private lemma choreoRed_app_step_false {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx}
--     {X Y Δ' : Choreo} {lbl : CLabel} {p : PName}
--     (hRed : ChoreoRed F D Γ (X.app Y) lbl Δ') (hpLbl : p ∈ pnLbl lbl)
--     (hNotVal : ∀ v, X ≠ .val v) : False := by
--   generalize hEq : Choreo.app X Y = M0 at hRed
--   cases hRed with
--   | com _ _ _ => injection hEq with h1 h2; exact hNotVal _ h1
--   | app _ _ _ => injection hEq with h1 h2; exact hNotVal _ h1
--   | commute f a m _ => simp [pnLbl] at hpLbl
--   | _ => injection hEq

-- Convenience form of the above: the hole is filled by a redex, hence never a value.
-- private lemma choreoRed_app_redex_step_false {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx}
--     {ctx : EvalCtx} {Δ2 Y Δ' : Choreo} {lbl : CLabel} {p : PName}
--     (hRed : ChoreoRed F D Γ ((ctx.fill Δ2).app Y) lbl Δ') (hpLbl : p ∈ pnLbl lbl)
--     (hRedex : RedexAt F D (ctx.boundVariables ++ Γ) p Δ2) : False :=
--   choreoRed_app_step_false hRed hpLbl
--     (fun _ hv => redexAt_not_val ((evalCtx_fill_eq_val hv).2 ▸ hRedex))

-- Symmetric version: (val V).app Y stepping — (app) needs V = lam (norm-labeled, ruled out
-- via pnLbl), (com) needs Y to be a value.
private lemma choreoRed_valapp_step_false {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx}
    {V : Val} {Y Δ' : Choreo} {lbl : CLabel} {p : PName}
    (hRed : ChoreoRed F D Γ (.app V Y) lbl Δ') (hpLbl : p ∈ pnLbl lbl)
    (hNotVal : ∀ v, Y ≠ .val v) : False := by
  generalize hEq : Choreo.app V Y = M0 at hRed
  cases hRed with
  | com _ _ _ => injection hEq with h1 h2; exact hNotVal _ h2
  | app _ _ _ => simp [pnLbl] at hpLbl
  | commute f a m _ => simp [pnLbl] at hpLbl
  | _ => injection hEq

private lemma choreoRed_valapp_redex_step_false {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx}
    {V : Val} {ctx : EvalCtx} {Δ2 Δ' : Choreo} {lbl : CLabel} {p : PName}
    (hRed : ChoreoRed F D Γ (.app V (ctx.fill Δ2)) lbl Δ') (hpLbl : p ∈ pnLbl lbl)
    (hRedex : RedexAt F D (ctx.boundVariables ++ Γ) p Δ2) : False :=
  choreoRed_valapp_step_false hRed hpLbl
    (fun _ hv => redexAt_not_val ((evalCtx_fill_eq_val hv).2 ▸ hRedex))

-- If (ite r X mt me) takes a labeled step in which p participates, and X is not a value,
-- the only possible rule is (commute) — ruled out via pnLbl exactly as above.
private lemma choreoRed_ite_step_false {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx}
    {r : PName} {X mt me Δ' : Choreo} {lbl : CLabel} {p : PName}
    (hRed : ChoreoRed F D Γ (Choreo.ite r X mt me) lbl Δ') (hpLbl : p ∈ pnLbl lbl)
    (hNotVal : ∀ v, X ≠ .val v) : False := by
  generalize hEq : Choreo.ite r X mt me = M0 at hRed
  cases hRed with
  | ifTrue _ _ _ => injection hEq with _ h _; exact hNotVal _ h
  | ifFalse _ _ _ => injection hEq with _ h _; exact hNotVal _ h
  | commute f a m _ => simp [pnLbl] at hpLbl
  | _ => injection hEq

private lemma choreoRed_ite_redex_step_false {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx}
    {r : PName} {ctx : EvalCtx} {Δ2 mt me Δ' : Choreo} {lbl : CLabel} {p : PName}
    (hRed : ChoreoRed F D Γ (Choreo.ite r (ctx.fill Δ2) mt me) lbl Δ') (hpLbl : p ∈ pnLbl lbl)
    (hRedex : RedexAt F D (ctx.boundVariables ++ Γ) p Δ2) : False :=
  choreoRed_ite_step_false hRed hpLbl
    (fun _ hv => redexAt_not_val ((evalCtx_fill_eq_val hv).2 ▸ hRedex))

-- Every notion-of-reduction rule's label participants are already among the input
-- term's participants (checked against every ChoreoRed constructor: com/select include
-- their {p,q} directly, letVal/ifTrue/ifFalse/def_ embed the label verbatim in pnChoreo,
-- handle/return_ go through pnCHandler ⊇ pnEff h.eff = h.eff.params.toFinset). The only
-- rules with label = .norm (app, commute) are vacuous since pnLbl .norm = ∅.
private lemma choreoRed_mem_of_label {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx}
    {Δ Δ' : Choreo} {lbl : CLabel} {p : PName}
    (hRed : ChoreoRed F D Γ Δ lbl Δ') (hp : p ∈ pnLbl lbl) : p ∈ pnChoreo Γ Δ := by
  cases hRed with
  | com p' q' c =>
      simp only [pnLbl, Finset.mem_insert, Finset.mem_singleton] at hp
      simp only [pnChoreo, pnVal, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
  | select p' q' l m =>
      simp only [pnLbl, Finset.mem_insert, Finset.mem_singleton] at hp
      simp only [pnChoreo, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
  | app _ _ _ => simp [pnLbl] at hp
  | letVal ty v m =>
      simp only [pnLbl] at hp
      simp only [pnChoreo, Finset.mem_union]
      tauto
  | ifTrue p' mt me =>
      simp only [pnLbl, Finset.mem_singleton] at hp
      simp only [pnChoreo, Finset.mem_union, Finset.mem_singleton]
      tauto
  | ifFalse p' mt me =>
      simp only [pnLbl, Finset.mem_singleton] at hp
      simp only [pnChoreo, Finset.mem_union, Finset.mem_singleton]
      tauto
  | def_ f ps qs t ē body hD hLen hNodup => simp only [pnLbl] at hp; simp only [pnChoreo]; exact hp
  | commute f a m _ => simp [pnLbl] at hp
  | handle sig ctx h v hSteppableAll hSig hName hNotBound =>
      simp only [pnLbl] at hp
      obtain ⟨eff, tx, tk, eb, tr, rb⟩ := h
      simp only [CHandler.eff] at hp
      simp only [pnChoreo, pnCHandler, Choreo.pnEff, Finset.mem_union]
      tauto
  | return_ h v =>
      simp only [pnLbl] at hp
      obtain ⟨eff, tx, tk, eb, tr, rb⟩ := h
      simp only [CHandler.eff] at hp
      simp only [pnChoreo, pnCHandler, Choreo.pnEff, Finset.mem_union]
      tauto
  | retEarly h m _ =>
      simp only [pnLbl, Finset.mem_sdiff] at hp
      obtain ⟨eff, tx, tk, eb, tr, rb⟩ := h
      simp only [CHandler.eff] at hp
      simp only [pnChoreo, pnCHandler, Choreo.pnEff, Finset.mem_union]
      tauto

-- Every RedexAt witness that isn't the process-independent .norm case puts p among Δ's
-- participants: for .step this is choreoRed_mem_of_label; for the structural
-- .letIn/.ite/.handle constructors, p's membership condition is literally embedded in
-- (a superset of) pnChoreo of the whole term.
private lemma redexAt_nonnorm_mem {Γ : TyCtx} {Δ : Choreo} {p : PName} {Δ' : Choreo}
    {F : List CEffSig} {D : List CProcDef} {lbl : CLabel}
    (hStep : ChoreoRed F D Γ Δ lbl Δ') (hp : p ∈ pnLbl lbl) : p ∈ pnChoreo Γ Δ :=
  choreoRed_mem_of_label hStep hp

private lemma redexAt_ite_mem {Γ : TyCtx}
    {r : PName} {M M1 M2 : Choreo} {p : PName}
    (hp : p ∈ (pnChoreo Γ M1 ∪ pnChoreo Γ M2) \ pnChoreo Γ M) :
    p ∈ pnChoreo Γ (Choreo.ite r M M1 M2) := by
  simp only [Finset.mem_sdiff, Finset.mem_union] at hp
  simp only [pnChoreo, Finset.mem_union]
  tauto

private lemma redexAt_handle_mem {Γ : TyCtx}
    {M : Choreo} {H : CHandler} {p : PName}
    (hp : p ∈ pnCHandler Γ H \ pnChoreo Γ M) :
    p ∈ pnChoreo Γ (Choreo.handle M H) := by
  simp only [Finset.mem_sdiff] at hp
  simp only [pnChoreo, Finset.mem_union]
  tauto

-- Packages redexAt's five constructors into a clean dichotomy: either Δ norm-reduces
-- (ruled out separately via NormalForm), or p is among Δ's participants.
private lemma redexAt_mem_or_norm {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx}
    {Δ : Choreo} {p : PName} (h : RedexAt F D Γ p Δ) :
    p ∈ pnChoreo Γ Δ ∨ ∃ Δ', ChoreoRed F D Γ Δ .norm Δ' := by
  cases h with
  | norm _ Δ' hRed => exact Or.inr ⟨Δ', hRed⟩
  | step _ _ _ hRed hp => exact Or.inl (redexAt_nonnorm_mem hRed hp)
  | ite _ _ _ _ hp => exact Or.inl (redexAt_ite_mem hp)
  | handle _ _ hp => exact Or.inl (redexAt_handle_mem hp)
  | app_com_recv q m2 hp => exact Or.inl (by simp [pnChoreo, pnVal])

-- Workhorse: inside a normal form, a redex at p forces p to be a participant of the whole
-- term.  (The .norm alternative of redexAt_mem_or_norm is exactly what NormalForm forbids.)
private lemma redexAt_mem_fill {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx}
    {ctx : EvalCtx} {Δ : Choreo} {p : PName}
    (hNorm : NormalForm F D Γ (ctx.fill Δ))
    (hRed : RedexAt F D (ctx.boundVariables ++ Γ) p Δ) :
    p ∈ pnChoreo Γ (ctx.fill Δ) := by
  rcases redexAt_mem_or_norm hRed with hMem | ⟨Δ', hRedNorm⟩
  · exact (Choreo.evalCtx_fill_pn Γ ctx Δ).2.2 hMem
  · exact absurd ⟨Δ', hRedNorm⟩ (hNorm ctx Δ rfl)

-- NormalForm is inherited by the subterm underneath a single Frame layer: if nothing anywhere
-- in `f.fill X` admits a .norm step, the same holds for X alone (composing with `f`'s own
-- context reaches every position reachable from within X).
private lemma normalForm_frame_sub {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx}
    {f : Frame} {X : Choreo} (hNorm : NormalForm F D Γ (f.fill X)) : NormalForm F D Γ X := by
  intro ctx' Δ' hEq'
  exact hNorm (.frame f ctx') Δ' (by simp [EvalCtx.fill, hEq'])

-- Same as normalForm_frame_sub, but for an AnsCtx layer: peeling it off shifts the
-- typing context by the layer's own binders (nonempty only for .letA).
private lemma normalForm_ans_sub {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx}
    {a : AnsCtx} {X : Choreo} (hNorm : NormalForm F D Γ (a.fill X)) :
    NormalForm F D (a.binders ++ Γ) X := by
  intro ctx' Δ' hEq'
  have hb : (EvalCtx.ans a ctx').boundVariables = ctx'.boundVariables ++ a.binders := by
    cases a <;> simp [EvalCtx.boundVariables, AnsCtx.binders]
  have hthis := hNorm (.ans a ctx') Δ' (by simp [EvalCtx.fill, hEq'])
  rwa [hb, List.append_assoc] at hthis

-- ctx.fill(raise eff v) is never a bare value, regardless of ctx (Frame/AnsCtx.fill
-- never produce .val, and the raise-application itself is .app-shaped).
private lemma raise_ctx_not_val {ctx : EvalCtx} {eff : Effect} {v : Val} {w : Val} :
    ctx.fill (.raise eff v) ≠ .val w := by
  cases ctx with
  | nil => simp [EvalCtx.fill]
  | frame f rest => exact frame_fill_ne_val f _ w
  | ans a rest => exact ansCtx_fill_ne_val a _ w

-- The bare raise-application never satisfies RedexAt (no rule reduces it, and it isn't
-- letIn/ite/handle shaped); its .norm case is excluded via NormalForm at the given position.
private lemma redexAt_not_raise {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx} {p : PName}
    {eff : Effect} {v : Val}
    (hNormHere : NormalForm F D Γ (Choreo.raise eff v))
    (hRedex : RedexAt F D Γ p (Choreo.raise eff v)) :
    False := by
  cases hRedex with
  | norm _ _ hRed => exact absurd ⟨_, hRed⟩ (hNormHere .nil _ rfl)
  | step _ Δ' lbl hRed hp =>
    generalize hEq2 : Choreo.raise eff v = M0 at hRed
    cases hRed with
    | commute f a m _ => simp [pnLbl] at hp
    | _ => simp at hEq2

-- Base case of the ctx0-induction below: ctx0 = nil, i.e. rest2.fill Δ2 = raise_term directly.
private lemma raise_base_absurd {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx} {p : PName}
    {rest2 : EvalCtx} {Δ2 : Choreo} {eff : Effect} {v : Val}
    (hEq : rest2.fill Δ2 = Choreo.raise eff v)
    (hRed2p : RedexAt F D (rest2.boundVariables ++ Γ) p Δ2)
    (hNormSub : NormalForm F D Γ (rest2.fill Δ2)) : False := by
  cases rest2 with
  | nil =>
    simp only [EvalCtx.fill] at hEq
    subst hEq
    exact redexAt_not_raise hNormSub hRed2p
  | frame f rest2' =>
    cases f with
    -- | appL Y =>
    --   simp only [EvalCtx.fill, Frame.fill] at hEq
    --   injection hEq with h1 h2
    --   exact evalCtx_fill_not_val hRed2p h1
    | appR V => simp [EvalCtx.fill, Frame.fill] at hEq
    | ite _ _ _ => simp [EvalCtx.fill, Frame.fill] at hEq
    | letL _ _ => simp [EvalCtx.fill, Frame.fill] at hEq
    | handle _ => simp [EvalCtx.fill, Frame.fill] at hEq
  | ans a rest2' =>
    cases a with
    | letA _ _ => simp [EvalCtx.fill, AnsCtx.fill] at hEq
    | selA _ _ _ => simp [EvalCtx.fill, AnsCtx.fill] at hEq

-- Two INDEPENDENT raise-decompositions of the SAME term, for DIFFERENT target effects,
-- can never coexist. Structurally: either the two EvalCtx spines clash outright (app/ite/
-- letIn/handle shape mismatches, or one side collapsing to a bare value via
-- raise_ctx_not_val), or matching layers (appL/appL, appR/appR, ite/ite, letL/letL,
-- handle/handle) recurse via ih, or the spines "cross" at a letL/letA boundary — in which
-- case the frozen value/body slot on one side is already known (via
-- pn_raise_sub_pnChoreo) to contain p as a participant, contradicting the other side's
-- Steppable requirement that this very slot be free of p.
private lemma raise_vs_raise_absurd
    {H H' : CHandler} {v v' : Val} {p : PName}
    (hHNe : H.eff ≠ H'.eff)
    (hpMem : p ∈ H.eff.params.toFinset) (hpMem' : p ∈ H'.eff.params.toFinset) :
    ∀ (ctx0 : EvalCtx) (Γ : TyCtx) (ctx0' : EvalCtx),
    SteppableAll H.eff.params Γ ctx0 → SteppableAll H'.eff.params Γ ctx0' →
    ctx0.fill (Choreo.raise H.eff v) =
      ctx0'.fill (Choreo.raise H'.eff v') →
    False := by
  intro ctx0
  induction ctx0 with
  | nil =>
    intro Γ ctx0' _ _ hEq
    cases ctx0' with
    | nil =>
      injection hEq with h1 _
      exact hHNe h1
    | frame f' ctx0'' => cases f' <;> simp [EvalCtx.fill, Frame.fill] at hEq
    | ans a' ctx0'' => cases a' <;> simp [EvalCtx.fill, AnsCtx.fill] at hEq
  | frame f ctx0_smaller ih =>
    intro Γ ctx0' hSteppableAll hSteppableAll' hEq
    have hSA : SteppableAll H.eff.params Γ ctx0_smaller :=
      fun r hr => by cases hSteppableAll r hr with | frame _ _ _ h => exact h
    cases ctx0' with
    | nil => cases f <;> simp [EvalCtx.fill, Frame.fill] at hEq
    | frame f' ctx0'_smaller =>
      have hSA' : SteppableAll H'.eff.params Γ ctx0'_smaller :=
        fun r hr => by cases hSteppableAll' r hr with | frame _ _ _ h => exact h
      cases f with
      -- | appL Y =>
      --   cases f' with
      --   | appL Y' =>
      --     simp only [EvalCtx.fill, Frame.fill] at hEq
      --     injection hEq with h1 _
      --     exact ih Γ ctx0'_smaller hSA hSA' h1
      --   | appR V' =>
      --     simp only [EvalCtx.fill, Frame.fill] at hEq
      --     injection hEq with h1 _
      --     exact raise_ctx_not_val h1
      --   | _ => simp [EvalCtx.fill, Frame.fill] at hEq
      | appR V =>
        cases f' with
        | appR V' =>
          simp only [EvalCtx.fill, Frame.fill] at hEq
          injection hEq with _ h2
          exact ih Γ ctx0'_smaller hSA hSA' h2
        -- | appL Y' =>
        --   simp only [EvalCtx.fill, Frame.fill] at hEq
        --   injection hEq with h1 _
        --   exact raise_ctx_not_val h1.symm
        | _ => simp [EvalCtx.fill, Frame.fill] at hEq
      | ite r M1 M2 =>
        cases f' with
        | ite r' M1' M2' =>
          simp only [EvalCtx.fill, Frame.fill] at hEq
          injection hEq with _ h2 _ _
          exact ih Γ ctx0'_smaller hSA hSA' h2
        | _ => simp [EvalCtx.fill, Frame.fill] at hEq
      | letL t M2 =>
        cases f' with
        | letL t' M2' =>
          simp only [EvalCtx.fill, Frame.fill] at hEq
          injection hEq with _ h2 _
          exact ih Γ ctx0'_smaller hSA hSA' h2
        | _ => simp [EvalCtx.fill, Frame.fill] at hEq
      | handle Hf =>
        cases f' with
        | handle Hf' =>
          simp only [EvalCtx.fill, Frame.fill] at hEq
          injection hEq with h1 _
          exact ih Γ ctx0'_smaller hSA hSA' h1
        | _ => simp [EvalCtx.fill, Frame.fill] at hEq
    | ans a' ctx0'_smaller =>
      cases f with
      | letL t M2 =>
        cases a' with
        | letA t' m' =>
          simp only [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
          injection hEq with _ h2 _
          have hpInM' : p ∈ pnChoreo Γ m' :=
            h2 ▸ pn_raise_sub_pnChoreo Γ ctx0_smaller H.eff v hpMem
          cases hSteppableAll' p (List.mem_toFinset.mp hpMem') with
          | ans _ _ _ hPn _ =>
            simp only [AnsCtx.blk] at hPn
            exact hPn (Finset.mem_union_right _ hpInM')
        | selA _ _ _ => simp [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
      | _ =>
        cases a' with
        | letA _ _ => simp [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
        | selA _ _ _ => simp [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
  | ans a ctx0_smaller ih =>
    intro Γ ctx0' hSteppableAll hSteppableAll' hEq
    cases a with
    | selA r s l =>
      have hSA : SteppableAll H.eff.params Γ ctx0_smaller :=
        fun r' hr' => by cases hSteppableAll r' hr' with | ans _ _ _ _ h => simpa using h
      cases ctx0' with
      | nil => simp [EvalCtx.fill, AnsCtx.fill] at hEq
      | frame f' ctx0'_smaller => cases f' <;> simp [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
      | ans a' ctx0'_smaller =>
        cases a' with
        | selA r' s' l' =>
          simp only [EvalCtx.fill, AnsCtx.fill] at hEq
          injection hEq with _ _ _ h4
          have hSA' : SteppableAll H'.eff.params Γ ctx0'_smaller :=
            fun r'' hr'' => by cases hSteppableAll' r'' hr'' with | ans _ _ _ _ h => simpa using h
          exact ih Γ ctx0'_smaller hSA hSA' h4
        | letA _ _ => simp [EvalCtx.fill, AnsCtx.fill] at hEq
    | letA t m =>
      have hSA : SteppableAll H.eff.params (t :: Γ) ctx0_smaller :=
        fun r' hr' => by cases hSteppableAll r' hr' with | ans _ _ _ _ h => simpa using h
      cases ctx0' with
      | nil => simp [EvalCtx.fill, AnsCtx.fill] at hEq
      | frame f' ctx0'_smaller =>
        cases f' with
        | letL t' M2' =>
          simp only [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
          injection hEq with _ h2 _
          have hpInM : p ∈ pnChoreo Γ m := by
            rw [h2]; exact pn_raise_sub_pnChoreo Γ ctx0'_smaller H'.eff v' hpMem'
          cases hSteppableAll p (List.mem_toFinset.mp hpMem) with
          | ans _ _ _ hPn _ =>
            simp only [AnsCtx.blk] at hPn
            exact hPn (Finset.mem_union_right _ hpInM)
        | _ => simp [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
      | ans a' ctx0'_smaller =>
        cases a' with
        | letA t' m' =>
          simp only [EvalCtx.fill, AnsCtx.fill] at hEq
          injection hEq with h1 _ h3
          subst h1
          have hSA' : SteppableAll H'.eff.params (t :: Γ) ctx0'_smaller :=
            fun r' hr' => by cases hSteppableAll' r' hr' with | ans _ _ _ _ h => simpa using h
          exact ih (t :: Γ) ctx0'_smaller hSA hSA' h3
        | selA _ _ _ => simp [EvalCtx.fill, AnsCtx.fill] at hEq

-- If (letIn t X m) takes a labeled step in which p participates, and X is not a value,
-- the only possible rule is (commute) — ruled out via pnLbl exactly as above.
private lemma choreoRed_letIn_step_false {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx}
    {t : Ty} {X m Δ' : Choreo} {lbl : CLabel} {p : PName}
    (hRed : ChoreoRed F D Γ (Choreo.letIn t X m) lbl Δ') (hpLbl : p ∈ pnLbl lbl)
    (hNotVal : ∀ v, X ≠ .val v) : False := by
  generalize hEq : Choreo.letIn t X m = M0 at hRed
  cases hRed with
  | letVal _ _ _ => injection hEq with _ h _; exact hNotVal _ h
  | commute f a m _ => simp [pnLbl] at hpLbl
  | _ => injection hEq

private lemma choreoRed_letIn_redex_step_false {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx}
    {t : Ty} {ctx : EvalCtx} {Δ2 m Δ' : Choreo} {lbl : CLabel} {p : PName}
    (hRed : ChoreoRed F D Γ (Choreo.letIn t (ctx.fill Δ2) m) lbl Δ') (hpLbl : p ∈ pnLbl lbl)
    (hRedex : RedexAt F D (ctx.boundVariables ++ Γ) p Δ2) : False :=
  choreoRed_letIn_step_false hRed hpLbl
    (fun _ hv => redexAt_not_val ((evalCtx_fill_eq_val hv).2 ▸ hRedex))

-- Inductive step of the ctx0-induction, "rest2 = nil" sub-case: Δ2 = f.fill(ctx0'.fill(raise))
-- directly. appL/appR/ite/letL all resolve via not-a-value (norm/step) plus, for ite/letL,
-- the structural RedexAt case is ruled out via pn_raise_sub_pnChoreo + p,q ∈ H.eff.params.
-- The `handle H'` sub-case goes through raise_vs_raise_absurd: a `ChoreoRed.handle` step
-- there would give a second raise-decomposition of the same term for a *different* effect,
-- which the two `SteppableAll` hypotheses rule out.
private lemma raise_frame_direct_absurd {F : List CEffSig} {D : List CProcDef} {Γ : TyCtx}
    {H : CHandler} {v0 : Val} {p: PName} {f : Frame} {ctx0' : EvalCtx}
    (hpMem : p ∈ H.eff.params.toFinset)
    (hSteppableAll' : SteppableAll H.eff.params Γ ctx0')
    (hNotBound : H.eff ∉ (EvalCtx.frame f ctx0').boundHandlers)
    (hRed2p : RedexAt F D Γ p
      (f.fill (ctx0'.fill (Choreo.raise H.eff v0))))
    (hNormSub : NormalForm F D Γ
      (f.fill (ctx0'.fill (Choreo.raise H.eff v0)))) :
    False := by
  cases f with
  -- | appL Y =>
  --   -- generalize the hole content so that `app_com_recv`'s index `.app (.val (.com q p)) m2`
  --   -- can be unified away (dependent elimination cannot solve it in place)
  --   simp only [Frame.fill] at hRed2p
  --   generalize hX : ctx0'.fill (Choreo.app (Choreo.val (Val.raise H.eff)) M0) = X
  --     at hRed2p
  --   cases hRed2p with
  --   | norm _ _ hRed =>
  --     subst hX; exact absurd ⟨_, hRed⟩ (hNormSub .nil _ rfl)
  --   | step _ Δ' lbl hRed hp =>
  --     subst hX; exact choreoRed_app_step_false hRed hp (fun _ => raise_ctx_not_val)
  --   | app_com_recv q m2 hp => exact raise_ctx_not_val hX
  | appR V =>
    cases hRed2p with
    | norm _ _ hRed => exact absurd ⟨_, hRed⟩ (hNormSub .nil _ rfl)
    | step _ Δ' lbl hRed hp =>
      exact choreoRed_valapp_step_false hRed hp (fun _ => raise_ctx_not_val)
    | app_com_recv q m2 hp =>
      -- p ∈ H.eff.params ⊆ pn(ctx0'[raise H.eff v]) = pn(m2), contradicting p ∉ pn(m2)
      exact hp (pn_raise_sub_pnChoreo Γ ctx0' H.eff v0 hpMem)
  | ite r M1 M2' =>
    cases hRed2p with
    | norm _ _ hRed => exact absurd ⟨_, hRed⟩ (hNormSub .nil _ rfl)
    | step _ Δ' lbl hRed hp =>
      exact choreoRed_ite_step_false hRed hp (fun _ => raise_ctx_not_val)
    | ite _ _ _ _ hp =>
      exact (Finset.mem_sdiff.mp hp).2 (pn_raise_sub_pnChoreo Γ ctx0' H.eff v0 hpMem)
  | letL t M2' =>
    cases hRed2p with
    | norm _ _ hRed => exact absurd ⟨_, hRed⟩ (hNormSub .nil _ rfl)
    | step _ Δ' lbl hRed hp =>
      exact choreoRed_letIn_step_false hRed hp (fun _ => raise_ctx_not_val)
  | handle H' =>
    have hHNe : H.eff ≠ H'.eff := by
      simp only [EvalCtx.boundHandlers, List.mem_append, List.mem_singleton, not_or] at hNotBound
      exact hNotBound.2
    -- as in the appL case, generalize the hole so the structural RedexAt indices unify
    simp only [Frame.fill] at hRed2p
    generalize hX : ctx0'.fill (Choreo.raise H.eff v0) = X
      at hRed2p
    cases hRed2p with
    | norm _ _ hRed =>
      subst hX; exact absurd ⟨_, hRed⟩ (hNormSub .nil _ rfl)
    | step _ Δ' lbl hRed hp =>
      subst hX
      generalize hEq : Choreo.handle (ctx0'.fill (Choreo.raise H.eff v0)) H' = M0 at hRed
      cases hRed with
      | return_ _ v'' =>
        injection hEq with h1 _
        exact raise_ctx_not_val h1
      | commute f a m _ => simp [pnLbl] at hp
      | handle sig ctx0'' h'' v'' hSteppableAll'' hSig hName hNotBound'' =>
        injection hEq with hEqFill hHeq
        subst hHeq
        simp only [pnLbl] at hp
        -- put the (value-argument) H'-side first so its disjunct is trivial
        exact raise_vs_raise_absurd (Ne.symm hHNe) hp hpMem ctx0'' Γ ctx0'
          hSteppableAll'' hSteppableAll' hEqFill.symm
      | retEarly h'' m'' hCond =>
        -- `p ∈ H.eff.params` puts `p` in the body's participants, but the early
        -- return acts exactly on the participants *outside* the body
        injection hEq with hEqFill hHeq
        simp only [pnLbl, Finset.mem_sdiff] at hp
        exact hp.2 (hEqFill ▸ pn_raise_sub_pnChoreo Γ ctx0' H.eff v0 hpMem)
      | _ => simp at hEq
    | handle m'' H''' hp'' =>
      exact (Finset.mem_sdiff.mp hp'').2
        (hX ▸ pn_raise_sub_pnChoreo Γ ctx0' H.eff v0 hpMem)

-- The full ctx0-induction: rest2.fill Δ2 = ctx0.fill(raise H.eff v) is impossible whenever
-- ctx0 is steppable throughout for H.eff.params, p and q both lie in H.eff.params, Δ2 is a
-- redex at both, rest2 is steppable at q, and nothing here is a norm-redex. Combines
-- raise_base_absurd (ctx0 = nil), raise_frame_direct_absurd (rest2 = nil at a deeper level),
-- matching-shape recursion via ih, value-forcing for mismatched app frames, and the
-- Steppable + pn_raise_sub_pnChoreo argument for the letL/letA cross case.
private lemma raise_vs_ctx0_absurd
    {F : List CEffSig} {D : List CProcDef} {H : CHandler} {varg : Val} {p q : PName} :
    ∀ (ctx0 : EvalCtx) (Γ : TyCtx) (rest2 : EvalCtx) (Δ2 : Choreo),
    SteppableAll H.eff.params Γ ctx0 →
    H.eff ∉ ctx0.boundHandlers →
    p ∈ H.eff.params.toFinset → q ∈ H.eff.params.toFinset →
    rest2.fill Δ2 = ctx0.fill (Choreo.raise H.eff varg) →
    Steppable q Γ rest2 →
    RedexAt F D (rest2.boundVariables ++ Γ) p Δ2 → RedexAt F D (rest2.boundVariables ++ Γ) q Δ2 →
    NormalForm F D Γ (rest2.fill Δ2) →
    False := by
  intro ctx0
  induction ctx0 with
  | nil =>
    intro Γ rest2 Δ2 _ _ _ _ hEq _ hRed2p _ hNormSub
    simp only [EvalCtx.fill] at hEq
    exact raise_base_absurd hEq hRed2p hNormSub
  | frame f ctx0' ih =>
    intro Γ rest2 Δ2 hSteppableAll hNotBound hpMem hqMem hEq hSteppable2 hRed2p hRed2q hNormSub
    have hSteppableAll' : SteppableAll H.eff.params Γ ctx0' :=
      fun r hr => by cases (hSteppableAll r hr) with | frame _ _ _ h => exact h
    have hNotBound' : H.eff ∉ ctx0'.boundHandlers := by
      cases f with
      | handle Hf =>
        simp only [EvalCtx.boundHandlers, List.mem_append, List.mem_singleton, not_or] at hNotBound
        exact hNotBound.1
      | _ => simpa only [EvalCtx.boundHandlers] using hNotBound
    cases rest2 with
    | nil =>
      simp only [EvalCtx.fill] at hEq
      subst hEq
      exact raise_frame_direct_absurd hpMem hSteppableAll' hNotBound hRed2p hNormSub
    | frame f' rest2' =>
      have hSteppableRest2 : Steppable q Γ rest2' := by
        cases hSteppable2 with | frame _ _ _ h => exact h
      cases f with
      -- | appL Y =>
      --   cases f' with
      --   | appL Y' =>
      --     simp only [EvalCtx.fill, Frame.fill] at hEq
      --     injection hEq with h1 h2
      --     exact ih Γ rest2' Δ2 hSteppableAll' hNotBound' hpMem hqMem h1 hSteppableRest2 hRed2p hRed2q
      --       (normalForm_frame_sub (f := Frame.appL Y') hNormSub)
      --   | appR V' =>
      --     simp only [EvalCtx.fill, Frame.fill] at hEq
      --     injection hEq with h1 _
      --     exact raise_ctx_not_val h1.symm
      --   | _ => simp [EvalCtx.fill, Frame.fill] at hEq
      | appR V =>
        cases f' with
        | appR V' =>
          simp only [EvalCtx.fill, Frame.fill] at hEq
          injection hEq with h1 h2
          exact ih Γ rest2' Δ2 hSteppableAll' hNotBound' hpMem hqMem h2 hSteppableRest2 hRed2p hRed2q
            (normalForm_frame_sub (f := Frame.appR V') hNormSub)
        -- | appL Y' =>
        --   simp only [EvalCtx.fill, Frame.fill] at hEq
        --   injection hEq with h1 _
        --   exact evalCtx_fill_not_val hRed2p h1
        | _ => simp [EvalCtx.fill, Frame.fill] at hEq
      | ite r M1 M2'' =>
        cases f' with
        | ite r' M1' M2''' =>
          simp only [EvalCtx.fill, Frame.fill] at hEq
          injection hEq with h1 h2 h3 h4
          exact ih Γ rest2' Δ2 hSteppableAll' hNotBound' hpMem hqMem h2 hSteppableRest2 hRed2p hRed2q
            (normalForm_frame_sub (f := Frame.ite r' M1' M2''') hNormSub)
        | _ => simp [EvalCtx.fill, Frame.fill] at hEq
      | letL t M2'' =>
        cases f' with
        | letL t' M2''' =>
          simp only [EvalCtx.fill, Frame.fill] at hEq
          injection hEq with h1 h2 h3
          exact ih Γ rest2' Δ2 hSteppableAll' hNotBound' hpMem hqMem h2 hSteppableRest2 hRed2p hRed2q
            (normalForm_frame_sub (f := Frame.letL t' M2''') hNormSub)
        | _ => simp [EvalCtx.fill, Frame.fill] at hEq
      | handle H' =>
        cases f' with
        | handle H'' =>
          simp only [EvalCtx.fill, Frame.fill] at hEq
          injection hEq with h1 h2
          exact ih Γ rest2' Δ2 hSteppableAll' hNotBound' hpMem hqMem h1 hSteppableRest2 hRed2p hRed2q
            (normalForm_frame_sub (f := Frame.handle H'') hNormSub)
        | _ => simp [EvalCtx.fill, Frame.fill] at hEq
    | ans a' rest2' =>
      cases f with
      | letL t M2'' =>
        cases a' with
        | letA t' M2''' =>
          -- rest2 = ans(letA t' M2''') rest2': value-slot ↔ value-slot alignment gives
          -- M2''' = ctx0'.fill(raise), body-slot alignment gives M2'' = rest2'.fill Δ2.
          -- Steppable q Γ rest2 forces q ∉ pnChoreo Γ M2''', contradicting
          -- H.eff.params ⊆ pnChoreo Γ (ctx0'.fill(raise)) (pn_raise_sub_pnChoreo) via q ∈ H.eff.params.
          simp only [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
          injection hEq with h1 h2 h3
          cases hSteppable2 with
          | ans _ _ _ hPn _ =>
            simp only [AnsCtx.blk] at hPn
            exact hPn (Finset.mem_union_right _ (by rw [h2]; exact pn_raise_sub_pnChoreo Γ ctx0' H.eff varg hqMem))
        | selA _ _ _ => simp [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
      | _ =>
        cases a' with
        | letA _ _ => simp [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
        | selA _ _ _ => simp [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
  | ans a ctx0' ih =>
    intro Γ rest2 Δ2 hSteppableAll hNotBound hpMem hqMem hEq hSteppable2 hRed2p hRed2q hNormSub
    have hNotBound' : H.eff ∉ ctx0'.boundHandlers := by simpa only [EvalCtx.boundHandlers] using hNotBound
    cases a with
    | selA r s l =>
      -- selA binds nothing, so Γ is unchanged for ctx0' — same shape as the frame case above.
      have hSteppableAll' : SteppableAll H.eff.params Γ ctx0' := fun r' hr' => by
        cases hSteppableAll r' hr' with | ans _ _ _ _ h => simpa using h
      have hpNotRS : p ≠ r ∧ p ≠ s := by
        cases hSteppableAll p (List.mem_toFinset.mp hpMem) with
        | ans _ _ _ hPn _ => simpa [AnsCtx.blk, not_or] using hPn
      cases rest2 with
      | nil =>
        simp only [EvalCtx.fill, AnsCtx.fill] at hEq
        subst hEq
        cases hRed2p with
        | norm _ _ hRed => exact absurd ⟨_, hRed⟩ (hNormSub .nil _ rfl)
        | step _ Δ' lbl hRed hp =>
          generalize hEq2 : Choreo.select r s l
              (ctx0'.fill (Choreo.raise H.eff varg)) = M0 at hRed
          cases hRed with
          | select _ _ _ _ =>
            injection hEq2 with hr hs _ _
            simp only [pnLbl, Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with hp | hp
            · exact hpNotRS.1 (hr ▸ hp)
            · exact hpNotRS.2 (hs ▸ hp)
          | commute f a m _ => simp [pnLbl] at hp
          | _ => simp at hEq2
      | frame f2 rest2' => cases f2 <;> simp [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
      | ans a2 rest2' =>
        cases a2 with
        | selA r' s' l' =>
          simp only [EvalCtx.fill, AnsCtx.fill] at hEq
          injection hEq with h1 h2 h3 h4
          have hSteppableRest2 : Steppable q Γ rest2' := by
            cases hSteppable2 with | ans _ _ _ _ h => simpa using h
          exact ih Γ rest2' Δ2 hSteppableAll' hNotBound' hpMem hqMem h4 hSteppableRest2 hRed2p hRed2q
            (by simpa using normalForm_ans_sub (a := AnsCtx.selA r' s' l') hNormSub)
        | letA _ _ => simp [EvalCtx.fill, AnsCtx.fill] at hEq
    | letA t m =>
      -- letA shifts Γ to t :: Γ for ctx0' (per Steppable.ans's own unfolding).
      have hSteppableAll' : SteppableAll H.eff.params (t :: Γ) ctx0' := fun r hr => by
        cases hSteppableAll r hr with | ans _ _ _ _ h => simpa using h
      have hpqNotInM : p ∉ pnChoreo Γ m ∧ q ∉ pnChoreo Γ m := by
        refine ⟨?_, ?_⟩
        · cases hSteppableAll p (List.mem_toFinset.mp hpMem) with
          | ans _ _ _ hPn _ => exact fun h => hPn (by simp [AnsCtx.blk, h])
        · cases hSteppableAll q (List.mem_toFinset.mp hqMem) with
          | ans _ _ _ hPn _ => exact fun h => hPn (by simp [AnsCtx.blk, h])
      cases rest2 with
      | nil =>
        simp only [EvalCtx.fill, AnsCtx.fill] at hEq
        subst hEq
        -- Δ2 = .letIn t m (ctx0'.fill raise) directly: either m is a value contradicting
        -- p/q ∉ pnChoreo Γ m (via letVal's label ⊆ pnVal Γ v = pnChoreo Γ (.val v)), or
        -- the structural RedexAt.letIn case contradicts p/q ∉ pnChoreo (t::Γ) (ctx0'.fill raise)
        -- via pn_raise_sub_pnChoreo at Γ' = t :: Γ.
        cases hRed2p with
        | norm _ _ hRed => exact absurd ⟨_, hRed⟩ (hNormSub .nil _ rfl)
        | step _ Δ' lbl hRed hp =>
          generalize hEq2 : Choreo.letIn t m
              (ctx0'.fill (Choreo.raise H.eff varg)) = M0 at hRed
          cases hRed with
          | letVal _ _ _ =>
            injection hEq2 with ht hm _
            simp [pnLbl, EvalCtx.boundVariables] at hp
            exact hpqNotInM.1 (by rw [hm]; simpa [pnChoreo] using hp)
          | commute f a m _ => simp [pnLbl] at hp
          | _ => simp at hEq2
      | frame f2 rest2' =>
        cases f2 with
        | letL t' M2' =>
          simp only [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
          injection hEq with h1 h2 h3
          rcases redexAt_mem_or_norm hRed2q with hMem | ⟨Δ2', hRedNorm⟩
          · have hMem' : q ∈ pnChoreo Γ (rest2'.fill Δ2) := by
              have := (Choreo.evalCtx_fill_pn Γ rest2' Δ2).2.2
              simp only [EvalCtx.boundVariables] at hMem
              exact this hMem
            rw [h2] at hMem'
            exact hpqNotInM.2 hMem'
          · exact absurd ⟨_, hRedNorm⟩ (hNormSub (.frame (.letL t' M2') rest2') Δ2 rfl)
        | _ => simp [EvalCtx.fill, Frame.fill, AnsCtx.fill] at hEq
      | ans a2 rest2' =>
        cases a2 with
        | letA t' m' =>
          simp only [EvalCtx.fill, AnsCtx.fill] at hEq
          injection hEq with h1 h2 hEq'
          subst h1; subst h2
          cases hSteppable2 with
          | ans _ _ _ _ hSteppableRest2 =>
            have hNormSub' : NormalForm F D (t' :: Γ) (rest2'.fill Δ2) :=
              normalForm_ans_sub (a := AnsCtx.letA t' m') hNormSub
            have hRed2p' : RedexAt F D (rest2'.boundVariables ++ t' :: Γ) p Δ2 := by
              simpa [EvalCtx.boundVariables, List.append_assoc] using hRed2p
            have hRed2q' : RedexAt F D (rest2'.boundVariables ++ t' :: Γ) q Δ2 := by
              simpa [EvalCtx.boundVariables, List.append_assoc] using hRed2q
            exact ih (t' :: Γ) rest2' Δ2 hSteppableAll' hNotBound' hpMem hqMem hEq'
              (by simpa using hSteppableRest2) hRed2p' hRed2q' hNormSub'
        | selA _ _ _ => simp [EvalCtx.fill, AnsCtx.fill] at hEq

/-- In a `NormalForm` choreography `M`, the evaluation-context decomposition
exposing a redex shared by two participants `p` and `q` is unique: any two
such decompositions of `M` agree on both the context and the redex. -/
lemma NormalForm.unique_decomp
    {ctx1 ctx2 : EvalCtx} {Δ1 Δ2 : Choreo}
    (hNorm : NormalForm F D Γ M)
    (hDecomp1 : M = ctx1.fill Δ1 ∧ Steppable p Γ ctx1 ∧ RedexAt F D (ctx1.boundVariables ++ Γ) p Δ1 ∧ RedexAt F D (ctx1.boundVariables ++ Γ) q Δ1)
    (hDecomp2 : M = ctx2.fill Δ2 ∧ Steppable q Γ ctx2 ∧ RedexAt F D (ctx2.boundVariables ++ Γ) p Δ2 ∧ RedexAt F D (ctx2.boundVariables ++ Γ) q Δ2)
    : ctx1 = ctx2 ∧ Δ1 = Δ2 := by
  rcases hDecomp1 with ⟨hM1, hSteppable1, hRed1p, hRed1q⟩
  rcases hDecomp2 with ⟨hM2, hSteppable2, hRed2p, hRed2q⟩
  induction ctx1 generalizing ctx2 Δ2 M Γ with
  | nil =>
    simp [EvalCtx.fill] at hM1
    subst hM1
    cases hRed1p with
    | norm _ _ hRed1p => exact absurd ⟨_, hRed1p⟩ (hNorm .nil _ rfl)
    | step _ Δ lbl hRed1p hpLbl =>
      cases hRed1q with
      | norm _ _ hRed1q => exact absurd ⟨_, hRed1q⟩ (hNorm .nil _ rfl)
      | step _ Δ' lbl' hRed1q hpLbl' =>
        subst hM2
        cases ctx2 with
        | nil => simp [EvalCtx.fill]
        | frame f2 rest2 =>
          cases f2 with
          -- | appL M2 =>
          --   simp [EvalCtx.fill, Frame.fill, EvalCtx.boundVariables] at *
          --   exact choreoRed_app_redex_step_false hRed1p hpLbl hRed2p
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
            | retEarly h2 m2' hCond =>
              -- the early return acts outside the body, `p`'s redex is inside it
              injection hEq with hEqFill hHeq
              simp only [pnLbl, Finset.mem_sdiff] at hpLbl
              exact absurd (hEqFill ▸ redexAt_mem_fill
                (normalForm_frame_sub (f := Frame.handle H) hNorm) hRed2p) hpLbl.2
            | commute f a m _ => simp [pnLbl] at hpLbl
            | handle sig ctx0 h2 v hSteppableAll hSig hName hNotBound =>
              injection hEq with hEqFill hHeq
              subst hHeq
              simp only [pnLbl] at hpLbl
              generalize hEq3 : (rest2.fill Δ2).handle H = M0 at hRed1q
              cases hRed1q with
              | handle sig' ctx0' h' v' hSteppableAll' hSig' hName' hNotBound' =>
                injection hEq3 with _ hHeq'
                subst hHeq'
                simp only [pnLbl] at hpLbl'
                have hSteppableRest2 : Steppable q Γ rest2 := by
                  cases hSteppable2 with | frame _ _ _ h => exact h
                exact raise_vs_ctx0_absurd ctx0 Γ rest2 Δ2 hSteppableAll hNotBound hpLbl hpLbl'
                  hEqFill hSteppableRest2 hRed2p hRed2q
                  (normalForm_frame_sub (f := Frame.handle H) hNorm)
              | return_ _ v' =>
                injection hEq3 with hXv _
                exact evalCtx_fill_not_val hRed2q hXv
              | retEarly h2' m2'' hCond' =>
                injection hEq3 with hEqFill' hHeq'
                simp only [pnLbl, Finset.mem_sdiff] at hpLbl'
                exact absurd (hEqFill' ▸ redexAt_mem_fill
                  (normalForm_frame_sub (f := Frame.handle H) hNorm) hRed2q) hpLbl'.2
              | commute f a m _ => simp [pnLbl] at hpLbl'
              | _ => contradiction
            | _ => contradiction
        | ans a2 rest2 =>
          cases a2 with
          | letA T M2 =>
            simp [EvalCtx.fill, AnsCtx.fill] at *
            cases hSteppable2 with
            | ans _ _ _ hPn _ =>
              simp [AnsCtx.blk] at hPn
              generalize hEq : Choreo.letIn T M2 (rest2.fill Δ2) = M0 at hRed1p
              cases hRed1p with
              | letVal ty v m =>
                obtain ⟨rfl, rfl, rfl⟩ := hEq
                generalize hEq' : Choreo.letIn T (Choreo.val v) (rest2.fill Δ2) = M0' at hRed1q
                cases hRed1q with
                | letVal _ v' _ =>
                  obtain ⟨_, _, _⟩ := hEq'
                  simp [pnLbl] at hpLbl'
                  simp only [pnChoreo] at hPn
                  exact hPn.2 hpLbl'
                | commute f a m _ => simp [pnLbl] at hpLbl'
                | _ => contradiction
              | commute f a m _ => simp [pnLbl] at hpLbl
              | _ => contradiction
          | selA r s l =>
            simp [EvalCtx.fill, AnsCtx.fill] at *
            cases hSteppable2 with
            | ans _ _ _ hPn _ =>
              simp [AnsCtx.blk] at hPn
              generalize hΔ'' : Choreo.select r s l (rest2.fill Δ2) = M0 at hRed1q
              cases hRed1q with
              | select _ _ _ _ =>
                obtain ⟨rfl, rfl, rfl, rfl⟩ := hΔ''
                simp [pnLbl] at hpLbl'
                rw [←not_or] at hPn
                contradiction
              | _ => contradiction
      | ite p' m m1 m2 hp =>
        cases ctx2 with
        | nil => simp [EvalCtx.fill] at hM2; exact ⟨rfl, hM2⟩
        | frame f2 rest2 =>
          cases f2 with
          | ite r M1' M2' =>
            simp [EvalCtx.fill, Frame.fill] at hM2
            obtain ⟨rfl, hEq, rfl, rfl⟩ := hM2
            rw [hEq] at hRed1p
            exact (choreoRed_ite_redex_step_false hRed1p hpLbl hRed2p).elim
          | _ => simp [EvalCtx.fill, Frame.fill] at hM2
        | ans a2 rest2 => cases a2 <;> simp [EvalCtx.fill, AnsCtx.fill] at hM2
      | handle m H hp =>
        cases ctx2 with
        | nil => simp [EvalCtx.fill] at hM2; exact ⟨rfl, hM2⟩
        | frame f2 rest2 =>
          cases f2 with
          | handle H' =>
            simp [EvalCtx.fill, Frame.fill] at hM2
            obtain ⟨hEq, rfl⟩ := hM2
            rw [hEq] at hRed1p
            generalize hEq2 : (rest2.fill Δ2).handle H = M0 at hRed1p
            cases hRed1p with
            | return_ _ v =>
              injection hEq2 with hXv _
              exact (evalCtx_fill_not_val hRed2p hXv).elim
            | commute f a m' _ => simp [pnLbl] at hpLbl
            | handle sig ctx0 h2 v hSteppableAll hSig hName hNotBound =>
              rcases redexAt_mem_or_norm hRed2q with hMem | ⟨Δ2', hRedNorm⟩
              · -- q ∈ pnChoreo [] Δ2 lifts to q ∈ pnChoreo [] m = pnChoreo [] (rest2.fill Δ2)
                -- via pnChoreo_mono_nil + evalCtx_fill_pn, contradicting hp's q ∉ pnChoreo [] m.
                -- (No need to go through H.eff.params/pn_raise_sub_pnChoreo at all here.)
                simp [EvalCtx.boundVariables] at hMem
                -- have h1 : q ∈ pnChoreo rest2.boundVariables Δ2 := pnChoreo_mono_nil _ Δ2 hMem
                have h2 : q ∈ pnChoreo Γ (rest2.fill Δ2) :=
                  (Choreo.evalCtx_fill_pn Γ rest2 Δ2).2.2 (by simpa using hMem)
                exact ((Finset.mem_sdiff.mp hp).2 (hEq ▸ h2)).elim
              · absurd hNorm
                simp [NormalForm]
                exists (EvalCtx.frame (Frame.handle H) rest2), Δ2
                simp [EvalCtx.fill, Frame.fill, hEq]
                exists Δ2'
            | retEarly h2 m2' hCond =>
              injection hEq2 with hEqFill hHeq
              simp only [pnLbl, Finset.mem_sdiff] at hpLbl
              refine absurd ?_ hpLbl.2
              refine hEqFill ▸ redexAt_mem_fill (F := F) (D := D) (ctx := rest2)
                (normalForm_frame_sub (f := Frame.handle H) (hEq ▸ hNorm))
                (by simpa [EvalCtx.boundVariables] using hRed2p)
            | _ => contradiction
          | _ => simp [EvalCtx.fill, Frame.fill] at hM2
        | ans a2 rest2 => cases a2 <;> simp [EvalCtx.fill, AnsCtx.fill] at hM2
      | app_com_recv r m2 hq =>
        -- Δ1 = com_{r,q} m2 with q ∉ pn(m2); mirror of the hRed1p app_com_recv case.
        cases ctx2 with
        | nil => simp [EvalCtx.fill] at hM2; exact ⟨rfl, hM2⟩
        | frame f2 rest2 =>
          cases f2 with
          -- | appL Y =>
          --   simp [EvalCtx.fill, Frame.fill] at hM2
          --   obtain ⟨hEq, rfl⟩ := hM2
          --   exact (evalCtx_fill_not_val hRed2p hEq.symm).elim
          | appR V =>
            simp [EvalCtx.fill, Frame.fill] at hM2
            obtain ⟨rfl, hEq⟩ := hM2
            simp [EvalCtx.boundVariables] at hRed2q
            subst hEq
            exact absurd (redexAt_mem_fill
              (normalForm_frame_sub (f := Frame.appR (Val.com r q)) hNorm) hRed2q) hq
          | _ => simp [EvalCtx.fill, Frame.fill] at hM2
        | ans a2 rest2 => cases a2 <;> simp [EvalCtx.fill, AnsCtx.fill] at hM2
    | ite p' m m1 m2 hp =>
      -- RedexAt.ite asserts p ∉ pn(m), so ctx2 cannot descend into the condition m.
      cases ctx2 with
      | nil => simp [EvalCtx.fill] at hM2; exact ⟨rfl, hM2⟩
      | frame f2 rest2 =>
        cases f2 with
        | ite r M1' M2' =>
          simp [EvalCtx.fill, Frame.fill] at hM2
          obtain ⟨rfl, hEq, rfl, rfl⟩ := hM2
          simp [EvalCtx.boundVariables] at hRed2p
          subst hEq
          exact absurd (redexAt_mem_fill (normalForm_frame_sub (f := Frame.ite p' m1 m2) hNorm) hRed2p)
            (Finset.mem_sdiff.mp hp).2
        | _ => simp [EvalCtx.fill, Frame.fill] at hM2
      | ans a2 rest2 => cases a2 <;> simp [EvalCtx.fill, AnsCtx.fill] at hM2
    | handle m H hp =>
      -- RedexAt.handle asserts p ∉ pn(m), so ctx2 cannot descend into the handled body.
      cases ctx2 with
      | nil => simp [EvalCtx.fill] at hM2; exact ⟨rfl, hM2⟩
      | frame f2 rest2 =>
        cases f2 with
        | handle H'' =>
          simp [EvalCtx.fill, Frame.fill] at hM2
          obtain ⟨hEq, rfl⟩ := hM2
          simp [EvalCtx.boundVariables] at hRed2p
          subst hEq
          exact absurd (redexAt_mem_fill (normalForm_frame_sub (f := Frame.handle H) hNorm) hRed2p)
            (Finset.mem_sdiff.mp hp).2
        | _ => simp [EvalCtx.fill, Frame.fill] at hM2
      | ans a2 rest2 => cases a2 <;> simp [EvalCtx.fill, AnsCtx.fill] at hM2
    | app_com_recv r m2 hp1 =>
      -- Δ1 = com_{r,p} m2 with p ∉ pn(m2): ctx2 can descend neither into the com value
      -- (a redex never fills a value) nor into m2 (that would put p in pn(m2)).
      cases ctx2 with
      | nil => simp [EvalCtx.fill] at hM2; exact ⟨rfl, hM2⟩
      | frame f2 rest2 =>
        cases f2 with
        -- | appL Y =>
        --   simp [EvalCtx.fill, Frame.fill] at hM2
        --   obtain ⟨hEq, rfl⟩ := hM2
        --   exact (evalCtx_fill_not_val hRed2p hEq.symm).elim
        | appR V =>
          simp [EvalCtx.fill, Frame.fill] at hM2
          obtain ⟨rfl, hEq⟩ := hM2
          simp [EvalCtx.boundVariables] at hRed2p
          subst hEq
          exact absurd (redexAt_mem_fill
            (normalForm_frame_sub (f := Frame.appR (Val.com r p)) hNorm) hRed2p) hp1
        | _ => simp [EvalCtx.fill, Frame.fill] at hM2
      | ans a2 rest2 => cases a2 <;> simp [EvalCtx.fill, AnsCtx.fill] at hM2
  | frame f1 rest1 ih =>
    cases f1 with
    -- | appL M2 =>
    --   simp [EvalCtx.fill, Frame.fill] at hM1
    --   subst hM1
    --   cases ctx2 with
    --   | nil =>
    --     simp [EvalCtx.fill] at hM2
    --     subst hM2
    --     -- generalize the function position so app_com_recv's `.val (.com _ p)` index unifies
    --     generalize hX : rest1.fill Δ1 = X at hRed2p
    --     cases hRed2p with
    --     | norm _ _ hRed2p => subst hX; exact absurd ⟨_, hRed2p⟩ (hNorm .nil _ rfl)
    --     | step _ Δ' lbl hRed2p hpLbl =>
    --       subst hX
    --       generalize hΔ : Choreo.app (rest1.fill Δ1) M2 = Δ at hRed2p
    --       cases hRed2p with
    --       | com p q c =>
    --         injection hΔ with h1 _
    --         exact (evalCtx_fill_not_val hRed1p h1).elim
    --       | app T body m' =>
    --         injection hΔ with h1 _
    --         exact (evalCtx_fill_not_val hRed1p h1).elim
    --       | _ => contradiction
    --     | app_com_recv r m2 hp => exact (evalCtx_fill_not_val hRed1p hX).elim
    --   | frame f2 rest2 =>
    --     cases f2 with
    --     | appL M2' =>
    --       simp [EvalCtx.fill, Frame.fill] at hM2
    --       obtain ⟨hEq, rfl⟩ := hM2
    --       cases hSteppable1 with
    --       | frame _ _ _ hSteppableRest1 =>
    --         cases hSteppable2 with
    --         | frame _ _ _ hSteppableRest2 =>
    --           obtain ⟨rfl, rfl⟩ :=
    --             ih (normalForm_frame_sub (f := .appL M2) hNorm) rfl hSteppableRest1 hRed1p hRed1q hEq
    --               hSteppableRest2 hRed2p hRed2q
    --           simp
    --     | appR V =>
    --       simp [EvalCtx.fill, Frame.fill] at hM2
    --       exact (evalCtx_fill_not_val hRed1p hM2.1).elim
    --     | _ => simp [EvalCtx.fill, Frame.fill] at hM2
    --   | ans a rest => cases a <;> simp [EvalCtx.fill, AnsCtx.fill] at hM2
    | appR V =>
      simp [EvalCtx.fill, Frame.fill] at hM1
      subst hM1
      cases ctx2 with
      | nil =>
        simp [EvalCtx.fill] at hM2
        subst hM2
        cases hRed2p with
        | norm _ _ hRed2p => exact absurd ⟨_, hRed2p⟩ (hNorm .nil _ rfl)
        | step _ Δ' lbl hRed2p hpLbl =>
          generalize hΔ : Choreo.app V (rest1.fill Δ1) = Δ at hRed2p
          cases hRed2p with
          | com p q c =>
            injection hΔ with _ h2
            exact (evalCtx_fill_not_val hRed1p h2).elim
          | app T body m' => simp [pnLbl] at hpLbl
          | _ => contradiction
        | app_com_recv r m2 hp =>
          -- hp : p ∉ pn(rest1.fill Δ1), but Δ1 is a redex at p in a normal form
          exact absurd (redexAt_mem_fill
            (normalForm_frame_sub (f := Frame.appR (Val.com r p)) hNorm) hRed1p) hp
      | frame f2 rest2 =>
        cases f2 with
        -- | appL M2' =>
        --   simp [EvalCtx.fill, Frame.fill] at hM2
        --   obtain ⟨h1, _⟩ := hM2
        --   exact (evalCtx_fill_not_val hRed2p h1.symm).elim
        | appR V' =>
          simp [EvalCtx.fill, Frame.fill] at hM2
          obtain ⟨rfl, hEq⟩ := hM2
          cases hSteppable1 with
          | frame _ _ _ hSteppableRest1 =>
            cases hSteppable2 with
            | frame _ _ _ hSteppableRest2 =>
              obtain ⟨rfl, rfl⟩ :=
                ih (normalForm_frame_sub (f := .appR V) hNorm) rfl hSteppableRest1 hRed1p hRed1q hEq
                  hSteppableRest2 hRed2p hRed2q
              simp
        | _ => simp [EvalCtx.fill, Frame.fill] at hM2
      | ans a rest => cases a <;> simp [EvalCtx.fill, AnsCtx.fill] at hM2
    | ite r m1 m2 =>
      simp [EvalCtx.fill, Frame.fill] at hM1
      subst hM1
      cases ctx2 with
      | nil =>
        simp [EvalCtx.fill] at hM2
        subst hM2
        cases hRed2p with
        | norm _ _ hRed2p => exact absurd ⟨_, hRed2p⟩ (hNorm .nil _ rfl)
        | step _ Δ' lbl hRed2p hpLbl =>
          generalize hΔ : Choreo.ite r (rest1.fill Δ1) m1 m2 = Δ at hRed2p
          cases hRed2p with
          | ifTrue _ _ _ =>
            injection hΔ with _ h2 _
            exact (evalCtx_fill_not_val hRed1p h2).elim
          | ifFalse _ _ _ =>
            injection hΔ with _ h2 _
            exact (evalCtx_fill_not_val hRed1p h2).elim
          | _ => contradiction
        | ite p' m' m1' m2' hp' =>
          -- hp' : p ∉ pn(rest1.fill Δ1), contradicting the redex at p inside it
          exact absurd (redexAt_mem_fill (normalForm_frame_sub (f := Frame.ite r m1 m2) hNorm) hRed1p)
            (Finset.mem_sdiff.mp hp').2
      | frame f2 rest2 =>
        cases f2 with
        | ite r' M1' M2' =>
          simp [EvalCtx.fill, Frame.fill] at hM2
          obtain ⟨rfl, hEq, rfl, rfl⟩ := hM2
          cases hSteppable1 with
          | frame _ _ _ hSteppableRest1 =>
            cases hSteppable2 with
            | frame _ _ _ hSteppableRest2 =>
              obtain ⟨rfl, rfl⟩ :=
                ih (normalForm_frame_sub (f := .ite r m1 m2) hNorm) rfl hSteppableRest1 hRed1p hRed1q
                  hEq hSteppableRest2 hRed2p hRed2q
              simp
        | _ => simp [EvalCtx.fill, Frame.fill] at hM2
      | ans a rest => cases a <;> simp [EvalCtx.fill, AnsCtx.fill] at hM2
    | letL T M2 =>
      simp [EvalCtx.fill, Frame.fill] at hM1
      subst hM1
      cases ctx2 with
      | nil =>
        simp [EvalCtx.fill] at hM2
        subst hM2
        cases hRed2p with
        | norm _ _ hRed2p => exact absurd ⟨_, hRed2p⟩ (hNorm .nil _ rfl)
        | step _ Δ' lbl hRed2p hpLbl =>
          generalize hΔ : Choreo.letIn T (rest1.fill Δ1) M2 = Δ at hRed2p
          cases hRed2p with
          | letVal _ _ _ =>
            injection hΔ with _ h2 _
            exact (evalCtx_fill_not_val hRed1p h2).elim
          | _ => contradiction
      | frame f2 rest2 =>
        cases f2 with
        | letL T' M2' =>
          simp [EvalCtx.fill, Frame.fill] at hM2
          obtain ⟨rfl, hEq, rfl⟩ := hM2
          cases hSteppable1 with
          | frame _ _ _ hSteppableRest1 =>
            cases hSteppable2 with
            | frame _ _ _ hSteppableRest2 =>
              obtain ⟨rfl, rfl⟩ :=
                ih (normalForm_frame_sub (f := .letL T M2) hNorm) rfl hSteppableRest1 hRed1p hRed1q
                  hEq hSteppableRest2 hRed2p hRed2q
              simp
        | _ => simp [EvalCtx.fill, Frame.fill] at hM2
      | ans a2 rest2 =>
        cases a2 with
        | letA T' M2' =>
          simp [EvalCtx.fill, AnsCtx.fill] at hM2
          obtain ⟨rfl, hEq, rfl⟩ := hM2
          cases hSteppable2 with
          | ans _ _ _ hPn _ =>
            simp only [AnsCtx.blk] at hPn
            -- Δ1 is a redex at q inside M2' = rest1.fill Δ1, but Steppable q forces
            -- q ∉ pn(M2') (the let's bound expression is frozen for q).
            exact absurd (Finset.mem_union_right _ (hEq ▸ redexAt_mem_fill
              (normalForm_frame_sub (f := Frame.letL T (rest2.fill Δ2)) hNorm) hRed1q)) hPn
        | selA r s l => simp [EvalCtx.fill, AnsCtx.fill] at hM2
    | handle H =>
      simp [EvalCtx.fill, Frame.fill] at hM1
      subst hM1
      cases ctx2 with
      | nil =>
        simp [EvalCtx.fill] at hM2
        subst hM2
        have hSteppableRest1 : Steppable p Γ rest1 := by
          cases hSteppable1 with | frame _ _ _ h => exact h
        have hNormSub : NormalForm F D Γ (rest1.fill Δ1) :=
          normalForm_frame_sub (f := Frame.handle H) hNorm
        -- generalize the handled body so the structural RedexAt indices can unify
        generalize hX : rest1.fill Δ1 = X at hRed2p
        cases hRed2p with
        | norm _ _ hRed2p => subst hX; exact absurd ⟨_, hRed2p⟩ (hNorm .nil _ rfl)
        | step _ Δ' lbl hRed2p hpLbl =>
          subst hX
          generalize hΔ : (rest1.fill Δ1).handle H = Δ at hRed2p
          cases hRed2p with
          | return_ _ v =>
            injection hΔ with h1 _
            exact (evalCtx_fill_not_val hRed1p h1).elim
          | commute f a m _ => simp [pnLbl] at hpLbl
          | handle sig ctx0 h2 v hSteppableAll hSig hName hNotBound =>
            injection hΔ with hEqFill hHeq
            subst hHeq
            simp only [pnLbl] at hpLbl
            -- p plays both roles of raise_vs_ctx0_absurd: it is steppable in rest1 and
            -- Δ1 is a redex at it.
            exact (raise_vs_ctx0_absurd ctx0 Γ rest1 Δ1 hSteppableAll hNotBound hpLbl hpLbl
              hEqFill hSteppableRest1 hRed1p hRed1p hNormSub).elim
          | retEarly h2 m2' hCond =>
            injection hΔ with hEqFill hHeq
            simp only [pnLbl, Finset.mem_sdiff] at hpLbl
            refine absurd ?_ hpLbl.2
            refine hEqFill ▸ redexAt_mem_fill (F := F) (D := D) (ctx := rest1) hNormSub ?_
            simpa [EvalCtx.boundVariables] using hRed1p
          | _ => contradiction
        | handle m'' H'' hp'' =>
          subst hX
          exact absurd (redexAt_mem_fill hNormSub hRed1p)
            (by simpa using (Finset.mem_sdiff.mp hp'').2)
      | frame f2 rest2 =>
        cases f2 with
        | handle H' =>
          simp [EvalCtx.fill, Frame.fill] at hM2
          obtain ⟨hEq, rfl⟩ := hM2
          cases hSteppable1 with
          | frame _ _ _ hSteppableRest1 =>
            cases hSteppable2 with
            | frame _ _ _ hSteppableRest2 =>
              obtain ⟨rfl, rfl⟩ :=
                ih (normalForm_frame_sub (f := .handle H) hNorm) rfl hSteppableRest1 hRed1p hRed1q
                  hEq hSteppableRest2 hRed2p hRed2q
              simp
        | _ => simp [EvalCtx.fill, Frame.fill] at hM2
      | ans a rest => cases a <;> simp [EvalCtx.fill, AnsCtx.fill] at hM2
  | ans a rest ih =>
    cases a with
    | letA T M2 =>
      simp [EvalCtx.fill, AnsCtx.fill] at hM1
      cases hSteppable1 with
      | ans _ _ _ hPn hSteppableRest1 =>
        simp [AnsCtx.blk] at hPn
        cases ctx2 with
        | nil =>
          simp [EvalCtx.fill] at hM2
          subst hM2
          subst hM1
          cases hRed2p with
          | norm _ _ hRed2p => exact absurd ⟨_, hRed2p⟩ (hNorm .nil _ rfl)
          | step _ Δ' lbl hRed2p hpLbl =>
            generalize hΔ : Choreo.letIn T M2 (rest.fill Δ1) = Δ at hRed2p
            cases hRed2p with
            | letVal t v m =>
              obtain ⟨rfl⟩ := hΔ
              simp [pnLbl] at hpLbl
              simp [pnChoreo] at hPn
              absurd hpLbl; exact hPn.2
            | _ => contradiction
        | frame f rest2 =>
          cases f with
          | letL T' M2' =>
            simp [EvalCtx.fill, Frame.fill] at hM2
            subst hM2
            obtain ⟨rfl⟩ := hM1
            absurd hPn
            simp [Choreo.evalCtx_fill_pnChoreo]
            rcases redexAt_mem_or_norm hRed2p with hMem | ⟨Δ2', hRedNorm⟩
            · simp [EvalCtx.boundVariables] at hMem
              exact fun _ h => absurd hMem h
            · absurd hNorm
              simp [NormalForm]
              exists (EvalCtx.frame (Frame.letL T (rest.fill Δ1)) rest2), Δ2
              simp [EvalCtx.fill, Frame.fill]
              exists Δ2'
          | _ => simp [EvalCtx.fill, Frame.fill] at hM2; subst hM2; contradiction
        | ans a2 rest2 =>
          cases a2 with
          | letA T' M2' =>
            simp [EvalCtx.fill, AnsCtx.fill] at hM2
            have hEqM : Choreo.letIn T M2 (rest.fill Δ1) = Choreo.letIn T' M2' (rest2.fill Δ2) :=
              hM1 ▸ hM2
            injection hEqM with h1 h2 hEq
            subst h1; subst h2
            cases hSteppable2 with
            | ans _ _ _ hPn' hSteppableRest2 =>
              have hNormM : NormalForm F D Γ (Choreo.letIn T M2 (rest.fill Δ1)) := hM1 ▸ hNorm
              have hNorm' : NormalForm F D (T :: Γ) (rest.fill Δ1) :=
                normalForm_ans_sub (a := AnsCtx.letA T M2) hNormM
              have hRed1p' : RedexAt F D (rest.boundVariables ++ T :: Γ) p Δ1 := by
                simpa [EvalCtx.boundVariables, List.append_assoc] using hRed1p
              have hRed1q' : RedexAt F D (rest.boundVariables ++ T :: Γ) q Δ1 := by
                simpa [EvalCtx.boundVariables, List.append_assoc] using hRed1q
              have hRed2p' : RedexAt F D (rest2.boundVariables ++ T :: Γ) p Δ2 := by
                simpa [EvalCtx.boundVariables, List.append_assoc] using hRed2p
              have hRed2q' : RedexAt F D (rest2.boundVariables ++ T :: Γ) q Δ2 := by
                simpa [EvalCtx.boundVariables, List.append_assoc] using hRed2q
              obtain ⟨rfl, rfl⟩ :=
                ih hNorm' rfl hSteppableRest1 hRed1p' hRed1q' hEq hSteppableRest2 hRed2p' hRed2q'
              simp
          | selA q l M2' => simp [EvalCtx.fill, AnsCtx.fill] at hM2; subst hM2; contradiction
    | selA r s l =>
      simp [EvalCtx.fill, AnsCtx.fill] at hM1
      cases hSteppable1 with
      | ans _ _ _ hPn hSteppableRest1 =>
        simp [AnsCtx.blk] at hPn
        cases ctx2 with
        | nil =>
          simp [EvalCtx.fill] at hM2; subst hM2
          subst hM1
          cases hRed2p with
          | norm _ _ hRed2p => exact absurd ⟨_, hRed2p⟩ (hNorm .nil _ rfl)
          | step _ Δ' lbl hRed2p hpLbl =>
            generalize hΔ : Choreo.select r s l (rest.fill Δ1) = Δ at hRed2p
            cases hRed2p with
            | select _ _ _ _ =>
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hΔ
              simp [pnLbl] at hpLbl
              rw [←not_or] at hPn
              contradiction
            | _ => contradiction
        | frame f2 rest2 =>
          cases f2 with
          | _ => simp [EvalCtx.fill, Frame.fill] at hM2; subst hM2; contradiction
        | ans a2 rest2 =>
          cases a2 with
          | letA T' M2' => simp [EvalCtx.fill, AnsCtx.fill] at hM2; subst hM2; contradiction
          | selA r' s' l' =>
            simp [EvalCtx.fill, AnsCtx.fill] at hM2
            subst hM2
            injection hM1 with h1 h2 h3 hEq
            subst h1; subst h2; subst h3
            cases hSteppable2 with
            | ans _ _ _ hPn2 hSteppableRest2 =>
              obtain ⟨rfl, rfl⟩ :=
                ih (normalForm_ans_sub (a := .selA r' s' l') hNorm) hEq hSteppableRest1 hRed1p hRed1q rfl
                  hSteppableRest2 hRed2p hRed2q
              simp

end Choreff

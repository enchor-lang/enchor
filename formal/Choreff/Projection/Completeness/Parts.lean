import Choreff.Projection.Completeness.Redex

/-!
# Redex level, part 2

Early return, `proj_parts_redex`, and the communication / selection redexes.
-/

namespace Choreff
open Choreo (CExp ChoreoRed pnCExp pnVal pnTy)
open Network (Exp Ty TypedN ProcDef WFEffSigs WFProcDefs)
open Prophecy (ProphecyProcRed ProphecyProcRedStar)

section Redex
variable {𝔽 : List Choreo.CEffSig} {𝔻 : List Choreo.CProcDef}

/-- A `retEarly` step whose result `let` is tight at the absent participants: its
return annotation mentions none of them.  The step-by-step `projection_completeness` needs
it; every handler-free step satisfies it vacuously, and typing gives it for every step
(`stepRetTight_of_typed`). -/
def RetTightHole (Γ : Choreo.TyCtx) (M : CExp) (a : Choreo.CAction) (M' : CExp) : Prop :=
  ∀ (H : Choreo.CHandler) (M₀ : CExp), M = .handle M₀ H → M' = .letIn H.retVarTy M₀ H.retBody →
    ¬ (H.eff.params.toFinset ⊆ pnCExp Γ M₀) →
    a = .parts (H.eff.params.toFinset \ pnCExp Γ M₀) →
    ∀ s ∈ H.eff.params, s ∉ pnCExp Γ M₀ → s ∉ pnTy H.retVarTy

/-- `RetTightHole` at every decomposition of a step. -/
def StepRetTight (M M' : CExp) : Prop :=
  ∀ (ℰ : Choreo.EvalCtx) (m m' : CExp) (a : Choreo.CAction), M = ℰ.fill m → M' = ℰ.fill m' →
    RetTightHole (ℰ.boundVariables ++ []) m a m'

/-- (return-early)  `handle M with H_{F(p̄)} →^{p̄ ∖ pn(M)} let y:τ' = M in M₂`.

* a participant with no part in the body has `handle ⊥ with ⟦H⟧`, which `pReturn`s
  to exactly the projection of the `let` (the annotation is tight, so the `let` is
  projected as an observer's);
* a participant *in* the body keeps its `handle`, and reaches the projection of the
  `let` — `(λ x. ⟦H.retBody⟧) ⟦M⟧` — by the `handleRet` prophecy rule, whose side
  condition is the choreography's own "the body cannot raise `H.eff`";
* a participant outside `p̄` sees the out-of-scope handler `fix …`, which unrolls and
  prunes to the return clause (`outScope_handler_chain`). -/
theorem proj_retEarly_redex (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hWFFn : Network.WFEffSigs (projCEffSigs 𝔽))
    {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} (hΓ : Choreo.WFTyCtx Γ)
    {T : Choreo.Ty} {ē : EffSet} {r : PName} {H : Choreo.CHandler} {M : CExp}
    {Q Q' : Exp}
    (hT : Choreo.TypedC 𝔽 𝔻 Θ Γ (.handle M H) T ē)
    (hCond : ¬ (H.eff.params.toFinset ⊆ pnCExp Γ M))
    (hTight : ∀ s ∈ H.eff.params, s ∉ pnCExp Γ M → s ∉ pnTy H.retVarTy)
    (hQ : ProjCExp 𝔽 𝔻 r Γ (.handle M H) Q)
    (hQ' : ProjCExp 𝔽 𝔻 r Γ (.letIn H.retVarTy M H.retBody) Q') :
    (r ∈ H.eff.params.toFinset \ pnCExp Γ M →
        ∃ X, Network.ProcRed (projCEffSigs 𝔽) 𝔻n Q .ε X ∧
          ProphecyProcRedStar (projCEffSigs 𝔽) 𝔻n (Θ \ {r}) (projCtx Γ r)
            (projTy T r) (projEffSet ē r) X Q') ∧
    (r ∉ H.eff.params.toFinset \ pnCExp Γ M →
        ProphecyProcRedStar (projCEffSigs 𝔽) 𝔻n (Θ \ {r}) (projCtx Γ r)
          (projTy T r) (projEffSet ē r) Q Q') := by
  have hWFDn := proj_wfProcDefs hWFF hWFD hDn
  have hQty := proj_type_preservation 𝔽 𝔻 hWFF hWFD hΓ 𝔻n hDn hT r Q hQ
  obtain ⟨t0, ē0, qs, rs, sig, hSubT, hSubE, hNdTx, hNdTr, hNdTk, hSigMem, hSigName, hSigPs,
    hLen, hNodup, hTx, hTk, hIn, hTkPn, hEffB, hRetB, hBody, -⟩ :=
    Choreo.TypedC.inv_handle hWFF hWFD hΓ hT
  have hmPn := Choreo.TypedC.pn_subset_pctx hWFF hWFD hBody
  have hΘsub : H.eff.params.toFinset ⊆ Θ := Finset.Subset.trans hIn hTkPn
  -- the handler is inert, so the body types without `H.eff`
  have hNeq : pnCExp Γ M ≠ H.eff.params.toFinset := fun heq => hCond (heq ▸ Finset.Subset.refl _)
  have hErased := Choreo.TypedC.effectErase_row hWFF hWFD hΓ hBody ⟨hmPn.1, hNeq⟩
  cases hQ with
  | handle_in _ _ _ PM Hn hps hM hh =>
      obtain ⟨eff', bodyEff, bodyRet, hEff', rfl, hEb, hRb⟩ := ProjHandlerInScope.inv hh
      by_cases hrm : r ∈ pnCExp Γ M
      · -- `r` has a part in the body: it keeps the handler, and the `handleRet`
        -- prophecy rule takes it to the projection of the `let`
        refine ⟨fun hact => absurd hrm (by simpa using (Finset.mem_sdiff.mp hact).2), fun _ => ?_⟩
        rcases proj_letIn_shape hQ' with ⟨P1, P2, rfl, h1, h2, hp⟩ | ⟨hp, h2⟩
        · rw [ProjCExp.inj_eq h1 hM, ProjCExp.inj_eq h2 hRb]
          have hside : ∃ ē'' : EffSet, ē'' ⊆ projEffSet ē r ∧
              (Network.Handler.mk eff' (projTy H.effVarTy r) (projTy H.contVarTy r)
                bodyEff (projTy H.retVarTy r) bodyRet).eff ∉ ē'' ∧
              Network.TypedN (projCEffSigs 𝔽) 𝔻n (Θ \ {r}) (projCtx Γ r) PM
                (Network.Handler.mk eff' (projTy H.effVarTy r) (projTy H.contVarTy r)
                  bodyEff (projTy H.retVarTy r) bodyRet).retVarTy ē'' := by
            refine ⟨projEffSet (Choreo.eraseEffSet H.eff (insert H.eff ē0)) r, ?_, ?_, ?_⟩
            · -- the erased row is below the ambient one
              intro x hx
              obtain ⟨e, he, hpe⟩ := mem_projEffSet_iff.mp hx
              refine mem_projEffSet_iff.mpr ⟨e, ?_, hpe⟩
              have : e ∈ ē0 := by
                have h1 := (Finset.mem_filter.mp he).1
                refine (EffSet.mem_insert.mp h1).resolve_left ?_
                have := (Finset.mem_filter.mp he).2; simpa using this
              exact hSubE.2.1 this
            · -- distinct choreography effects project to distinct local ones
              intro hmem
              obtain ⟨e, he, hpe⟩ := mem_projEffSet_iff.mp hmem
              have hne : e ≠ H.eff := by
                have := (Finset.mem_filter.mp he).2; simpa using this
              exact hne (projEffect_injective hpe hEff')
            · -- the body, typed without the handled effect, projects at `r`
              have := proj_type_preservation 𝔽 𝔻 hWFF hWFD hΓ 𝔻n hDn hErased r PM hM
              exact Network.TypedN.mono_pctx _ _ _ _ _ _ _ _ this
                (Finset.sdiff_subset_sdiff hΘsub (Finset.Subset.refl _))
          exact .head (.step _ _ .hole _ _ (.hole _ _ _)
            (by simpa [Network.Context.tyCtx] using hQty)
            (Prophecy.ProphecyRed.handleRet PM _ hside)) (.refl)
        · exact absurd (Or.inr hrm) hp
      · -- `r` is a handler participant with no part in the body: it returns now
        have hrTy : r ∉ pnTy H.retVarTy := hTight r (by simpa using hps) hrm
        obtain ⟨rfl⟩ := (ProjCExp.eq_bot_iff hM).mpr hrm
        rcases proj_letIn_shape hQ' with ⟨P1, P2, rfl, h1, h2, hp⟩ | ⟨hp, h2⟩
        · exact absurd hp (by simp [hrTy, hrm])
        · have hRetEq : bodyRet = Network.shiftExp 0 1 Q' := ProjCExp.inj_eq hRb h2
          refine ⟨fun _ => ⟨_, Network.ProcRed.pReturn _ _, ?_⟩, fun hno => ?_⟩
          · simp only [Network.Handler.retBody, hRetEq, Network.subst_shift_cancel]
            exact .refl
          · exact absurd (Finset.mem_sdiff.mpr ⟨by simpa using hps, hrm⟩) hno
  | handle_handler _ _ _ muP hps hpm hpn hh =>
      -- out of scope: the recursive offer unrolls and prunes to the return clause
      have hrm : r ∉ pnCExp Γ M := hpm
      have hrTy : r ∉ pnTy H.retVarTy := fun hc => hps (by
        simpa using List.mem_toFinset.mp (hmPn.2.1 hc))
      refine ⟨fun hact => absurd (by simpa using (Finset.mem_sdiff.mp hact).1) hps, fun _ => ?_⟩
      rcases proj_letIn_shape hQ' with ⟨P1, P2, rfl, h1, h2, hp⟩ | ⟨hp, h2⟩
      · exact absurd hp (by simp [hrTy, hrm])
      · obtain ⟨bodyEff, bodyRet, hEb, hRb, hChain, -⟩ :=
          outScope_handler_chain hWFF hWFD (𝔻n := 𝔻n) (Θn := Θ \ {r}) hDn hWFFn hh
        have hRetEq : bodyRet = Network.shiftExp 0 1 Q' := ProjCExp.inj_eq hRb h2
        have hch := hChain (projCtx Γ r) (projTy T r) (projEffSet ē r)
          (by simpa [Network.Context.tyCtx] using hQty)
        simpa [hRetEq, Network.subst_shift_cancel] using hch
  | handle_bot _ _ _ hps hpn =>
      -- `r` is nowhere in the term: both sides are `⊥`
      have hrm : r ∉ pnCExp Γ M := fun hc => hpn (Finset.mem_union_left _ hc)
      refine ⟨fun hact => absurd (by simpa using (Finset.mem_sdiff.mp hact).1) hps, fun _ => ?_⟩
      have hbot : Q' = .val .bot := by
        refine (ProjCExp.eq_bot_iff hQ').mpr ?_
        intro hc
        simp only [pnCExp, Finset.mem_union] at hc
        rcases hc with (hc | hc) | hc
        · refine hpn (Finset.mem_union_right _ ?_)
          cases H
          simp only [Choreo.pnCHandler, Choreo.CHandler.retVarTy, Finset.mem_union] at hc ⊢
          tauto
        · exact hrm hc
        · refine hpn (Finset.mem_union_right _ ?_)
          cases H
          simp only [Choreo.pnCHandler, Choreo.CHandler.retBody, Choreo.CHandler.retVarTy,
            Finset.mem_union] at hc ⊢
          tauto
      rw [hbot]

/-- All `.parts` redexes at once, at the pinned indices: at a process of the label
the projection takes a real silent step and then `⇝*`-reaches the contractum's
projection; at every process the two projections are `⇝*`-related. -/
theorem proj_parts_redex (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hWFFn : Network.WFEffSigs (projCEffSigs 𝔽))
    {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} (hΓ : Choreo.WFTyCtx Γ)
    {M M' : CExp} {ps : Finset PName} {T : Choreo.Ty} {ē : EffSet} {r : PName}
    {Q Q' : Exp}
    (hT : Choreo.TypedC 𝔽 𝔻 Θ Γ M T ē) (hRed : ChoreoRed 𝔽 𝔻 Γ M (.parts ps) M')
    (hRT : RetTightHole Γ M (.parts ps) M') (hr : r ∈ pnCExp Γ M)
    (hQ : ProjCExp 𝔽 𝔻 r Γ M Q) (hQ' : ProjCExp 𝔽 𝔻 r Γ M' Q') :
    (r ∈ ps → ∃ X, Network.ProcStep (projCEffSigs 𝔽) 𝔻n Q .ε X ∧
        ProphecyProcRedStar (projCEffSigs 𝔽) 𝔻n (Θ \ {r}) (projCtx Γ r)
          (projTy T r) (projEffSet ē r) X Q') ∧
    ProphecyProcRedStar (projCEffSigs 𝔽) 𝔻n (Θ \ {r}) (projCtx Γ r)
      (projTy T r) (projEffSet ē r) Q Q' := by
  have hWFDn := proj_wfProcDefs hWFF hWFD hDn
  have hQty := proj_type_preservation 𝔽 𝔻 hWFF hWFD hΓ 𝔻n hDn hT r Q hQ
  -- pin a `RedStarAt`-shaped redex lemma at `Q`'s indices
  have pin : ((r ∈ ps → ∃ X, Network.ProcRed (projCEffSigs 𝔽) 𝔻n Q .ε X ∧
        RedStarAt (projCEffSigs 𝔽) 𝔻n (Θ \ {r}) X Q') ∧
      (r ∉ ps → RedStarAt (projCEffSigs 𝔽) 𝔻n (Θ \ {r}) Q Q')) →
      (r ∈ ps → ∃ X, Network.ProcStep (projCEffSigs 𝔽) 𝔻n Q .ε X ∧
        ProphecyProcRedStar (projCEffSigs 𝔽) 𝔻n (Θ \ {r}) (projCtx Γ r)
          (projTy T r) (projEffSet ē r) X Q') ∧
      ProphecyProcRedStar (projCEffSigs 𝔽) 𝔻n (Θ \ {r}) (projCtx Γ r)
        (projTy T r) (projEffSet ē r) Q Q' := by
    rintro ⟨hin, hout⟩
    have hstep : r ∈ ps → ∃ X, Network.ProcStep (projCEffSigs 𝔽) 𝔻n Q .ε X ∧
        ProphecyProcRedStar (projCEffSigs 𝔽) 𝔻n (Θ \ {r}) (projCtx Γ r)
          (projTy T r) (projEffSet ē r) X Q' := by
      intro h
      obtain ⟨X, hX, hXQ⟩ := hin h
      exact ⟨X, .step _ _ [] _ hX, hXQ _ _ _
        (Network.ProcRed.preservation _ _ hWFFn hWFDn _ _ _ _ _ _ hQty hX)⟩
    refine ⟨hstep, ?_⟩
    by_cases h : r ∈ ps
    · obtain ⟨X, hX, hXQ⟩ := hin h
      exact .head (.step _ _ .hole _ _ (.hole _ _ _)
        (by simpa [Network.Context.tyCtx] using hQty) (.compute _ _ hX))
        (hXQ _ _ _ (Network.ProcRed.preservation _ _ hWFFn hWFDn _ _ _ _ _ _ hQty hX))
    · exact hout h _ _ _ hQty
  cases hRed with
  | letVal ty V M₀ =>
      obtain ⟨hin, hout⟩ := proj_letVal_redex hWFF hWFD hDn hΓ hT hQ hQ'
      refine pin ⟨fun h => hin (Finset.mem_union_right _ h), fun h => ?_⟩
      by_cases hty : r ∈ pnTy ty
      · -- slack in the annotation: `r` β-reduces `(λ x. ⟦M⟧_r) ⊥`, a prophecy step
        obtain ⟨X, hX, hXQ⟩ := hin (Finset.mem_union_left _ hty)
        intro Γn τ ēn hQt
        exact .head (.step _ _ .hole _ _ (.hole _ _ _)
          (by simpa [Network.Context.tyCtx] using hQt) (.compute _ _ hX))
          (hXQ _ _ _ (Network.ProcRed.preservation _ _ hWFFn hWFDn _ _ _ _ _ _ hQt hX))
      · exact hout (by simp [hty, h])
  | ifTrue p mt me => exact pin (proj_ite_redex (b := true) hQ (by simpa using hQ'))
  | ifFalse p mt me => exact pin (proj_ite_redex (b := false) hQ (by simpa using hQ'))
  | def_ f ps qs t ē' body hD hLen hNodup => exact pin (proj_def_redex hWFF hWFD hDn hD hLen hNodup hr hQ hQ')
  | return_ H V => exact pin (proj_return_redex hWFF hWFD hDn hWFFn hΓ hT hr hQ hQ')
  | retEarly H M hCond =>
      obtain ⟨hin, hout⟩ := proj_retEarly_redex hWFF hWFD hDn hWFFn hΓ hT hCond (hRT H M rfl rfl hCond rfl) hQ hQ'
      refine ⟨fun hp => ?_, ?_⟩
      · obtain ⟨X, hX, hXQ⟩ := hin hp
        exact ⟨X, .step _ _ [] _ hX, hXQ⟩
      · by_cases hp : r ∈ H.eff.params.toFinset \ pnCExp Γ M
        · obtain ⟨X, hX, hXQ⟩ := hin hp
          exact .head (.step _ _ .hole _ _ (.hole _ _ _)
            (by simpa [Network.Context.tyCtx] using hQty) (.compute _ _ hX)) hXQ
        · exact hout hp
  | handle sig ℰ H V hStep hSig hName hNB =>
      obtain ⟨hin, hout⟩ := proj_handle_redex hWFF hWFD hDn hWFFn hΓ hT hStep hSig hName hNB hr hQ hQ'
      refine ⟨fun hp => ?_, ?_⟩
      · obtain ⟨X, hX, hXQ⟩ := hin hp
        exact ⟨X, .step _ _ [] _ hX, hXQ⟩
      · by_cases hp : r ∈ H.eff.params.toFinset
        · obtain ⟨X, hX, hXQ⟩ := hin hp
          exact .head (.step _ _ .hole _ _ (.hole _ _ _)
            (by simpa [Network.Context.tyCtx] using hQty) (.compute _ _ hX)) hXQ
        · exact hout hp

/-- (com)  `com_{p,q} (c@p) ↦ c@q`: a `send` at `p`, a `recv` at `q`; no other
process occurs in the redex, so its projection is `⊥` on both sides.  (A
projection at `p` exists only if `p ≠ q`.) -/
theorem proj_com_redex {Γ : Choreo.TyCtx} {p q r : PName} {c : Bool} {Q Q' : Exp}
    (hQ : ProjCExp 𝔽 𝔻 r Γ (.app (.com p q) (.val (.const c p))) Q)
    (hQ' : ProjCExp 𝔽 𝔻 r Γ (.val (.const c q)) Q') :
    (r = p → p ≠ q ∧ Network.ProcRed (projCEffSigs 𝔽) 𝔻n Q (.send q c) Q') ∧
      (r = q → Network.ProcRed (projCEffSigs 𝔽) 𝔻n Q (.recv p c) Q') ∧
      (r ≠ p → r ≠ q → Q = Q') := by
  cases hQ with
  | app_in _ _ _ _ _ hp h1 h2 =>
      cases h1 with
      | com_send _ _ hpq =>
          cases h2 with
          | val _ _ _ hv =>
              cases hv with
              | const_in =>
                  rw [ProjCExp.inj_eq hQ' (.val _ _ _ (.const_bot _ q c hpq))]
                  exact ⟨fun _ => ⟨hpq, .send q c⟩, fun h => absurd h hpq, fun h => absurd rfl h⟩
              | const_bot _ _ _ h => exact absurd rfl h
      | com_recv _ _ hpq =>
          cases h2 with
          | val _ _ _ hv =>
              cases hv with
              | const_in => exact absurd rfl hpq
              | const_bot _ _ _ _ =>
                  rw [ProjCExp.inj_eq hQ' (.val _ _ _ (.const_in _ c))]
                  exact ⟨fun h => absurd h hpq, fun _ => .recv p c, fun _ h => absurd rfl h⟩
      | com_bot _ _ _ h1 h2 =>
          simp [pnVal, pnCExp] at hp; tauto
  | app_bot _ _ _ _ _ hp _ _ =>
      simp only [pnVal, pnCExp, Finset.mem_insert, Finset.mem_singleton,
        not_or] at hp
      rw [ProjCExp.inj_eq hQ' (.val _ _ _ (.const_bot _ q c hp.1.2))]
      exact ⟨fun h => absurd h hp.1.1, fun h => absurd h hp.1.2, fun _ _ => rfl⟩

/-- (select)  `select_{p,q} l M ↦ M`: `⊕` at `p`, `&` at `q`, and every other
process already projects to `⟦M⟧`. -/
theorem proj_sel_redex {Γ : Choreo.TyCtx} {p q r : PName} {l : BrLabel} {M : CExp}
    {Q Q' : Exp}
    (hQ : ProjCExp 𝔽 𝔻 r Γ (.select p q l M) Q)
    (hQ' : ProjCExp 𝔽 𝔻 r Γ M Q') :
    (r = p → p ≠ q ∧ Network.ProcRed (projCEffSigs 𝔽) 𝔻n Q (.select q l) Q') ∧
      (r = q → Network.ProcRed (projCEffSigs 𝔽) 𝔻n Q (.offer p l) Q') ∧
      (r ≠ p → r ≠ q → Q = Q') := by
  cases hQ with
  | select_sender _ _ _ _ PM hpq hM =>
      rw [ProjCExp.inj_eq hQ' hM]
      exact ⟨fun _ => ⟨hpq, .choice q l PM⟩, fun h => absurd h hpq, fun h => absurd rfl h⟩
  | select_receiver _ _ _ _ PM hpq hM =>
      rw [ProjCExp.inj_eq hQ' hM]
      exact ⟨fun h => absurd h hpq, fun _ => .offer p l _ PM (by simp), fun _ h => absurd rfl h⟩
  | select_obs _ _ _ _ _ PM hpq hpr hM =>
      rw [ProjCExp.inj_eq hQ' hM]
      exact ⟨fun h => absurd h hpq, fun h => absurd h hpr, fun _ _ => rfl⟩

end Redex


-- ═══ Network level ═══════════════════════════════════════════════════════════

/-- A `.parts` label only names processes of the redex. -/
theorem Choreo.ChoreoRed.parts_sub_pn {𝔽 : List Choreo.CEffSig} {𝔻 : List Choreo.CProcDef}
    {Γ : Choreo.TyCtx} {M M' : CExp} {ps : Finset PName}
    (h : ChoreoRed 𝔽 𝔻 Γ M (.parts ps) M') : ps ⊆ pnCExp Γ M := by
  cases h with
  | letVal ty V M₀ => intro x hx; simp only [pnCExp, Finset.mem_union] at hx ⊢; tauto
  | ifTrue p mt me => simp [pnCExp]
  | ifFalse p mt me => simp [pnCExp]
  | def_ f ps qs t ē body _ _ _ => simp [pnCExp]
  | handle sig ℰ H V _ _ _ _ =>
      intro x hx
      simp only [pnCExp, Finset.mem_union]
      exact Or.inr (Choreo.pnEff_sub_pnCHandler Γ H (by simpa [Choreo.pnEff] using hx))
  | return_ H V =>
      intro x hx
      simp only [pnCExp, Finset.mem_union]
      exact Or.inr (Choreo.pnEff_sub_pnCHandler Γ H (by simpa [Choreo.pnEff] using hx))
  | retEarly H M _ =>
      intro x hx
      simp only [Finset.mem_sdiff] at hx
      simp only [pnCExp, Finset.mem_union]
      exact Or.inr (Choreo.pnEff_sub_pnCHandler Γ H (by simpa [Choreo.pnEff] using hx.1))

end Choreff

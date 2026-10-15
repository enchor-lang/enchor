import Choreff.Projection.Completeness.Redex

/-!
# Redex level, part 2

Early return, `proj_parts_redex`, and the communication / selection redexes.
-/

namespace Choreff
open Choreo (Choreo ChoreoRed pnChoreo pnVal pnTy)
open Network (Proc Ty TypedN ProcDef WFEffSigs WFProcDefs)
open Prophecy (ProphecyProcRed ProphecyProcRedStar)

section Redex
variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}

/-- A `retEarly` step whose result `let` is tight at the absent participants: its
return annotation mentions none of them.  The rule no longer requires this (branch
`global-tight`: the choreography after a step is re-tightened instead); the
step-by-step `projection_completeness` still needs it, and every handler-free step
satisfies it vacuously. -/
def RetTightHole (Γ : Choreo.TyCtx) (m : Choreo) (lbl : Choreo.CLabel) (m' : Choreo) : Prop :=
  ∀ (h : Choreo.CHandler) (m0 : Choreo), m = .handle m0 h → m' = .letIn h.retVarTy m0 h.retBody →
    ¬ (h.eff.params.toFinset ⊆ pnChoreo Γ m0) →
    lbl = .parts (h.eff.params.toFinset \ pnChoreo Γ m0) →
    ∀ s ∈ h.eff.params, s ∉ pnChoreo Γ m0 → s ∉ pnTy h.retVarTy

/-- `RetTightHole` at every decomposition of a step. -/
def StepRetTight (M M' : Choreo) : Prop :=
  ∀ (ctx : Choreo.EvalCtx) (m m' : Choreo) (lbl : Choreo.CLabel), M = ctx.fill m → M' = ctx.fill m' →
    RetTightHole (ctx.boundVariables ++ []) m lbl m'

/-- (return-early)  `handle_p̄ M with H ↦^{p̄ \ pn(M)} let x = M in H.retBody`.

* a participant with no part in the body has `handle ⊥ with ⟦H⟧`, which `pReturn`s
  to exactly the projection of the `let` (the annotation is tight, so the `let` is
  projected as an observer's);
* a participant *in* the body keeps its `handle`, and reaches the projection of the
  `let` — `(λ x. ⟦H.retBody⟧) ⟦M⟧` — by the `handleRet` prophecy rule, whose side
  condition is the choreography's own "the body cannot raise `H.eff`";
* a participant outside `p̄` sees the out-of-scope handler `fix …`, which unrolls and
  prunes to the return clause (`outScope_handler_chain`). -/
theorem proj_retEarly_redex (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) (hDn : IsProjProcDefs F D D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} (hΓ : Choreo.WFTyCtx Γ)
    {T : Choreo.Ty} {ē : List Effect} {r : PName} {h : Choreo.CHandler} {m : Choreo}
    {Q Q' : Proc}
    (hT : Choreo.TypedC F D Θ Γ (.handle m h) T ē)
    (hCond : ¬ (h.eff.params.toFinset ⊆ pnChoreo Γ m))
    (hTight : ∀ s ∈ h.eff.params, s ∉ pnChoreo Γ m → s ∉ pnTy h.retVarTy)
    (hQ : ProjChoreo F D r Γ (.handle m h) Q)
    (hQ' : ProjChoreo F D r Γ (.letIn h.retVarTy m h.retBody) Q') :
    (r ∈ h.eff.params.toFinset \ pnChoreo Γ m →
        ∃ X, Network.ProcRed (projCEffSigs F) D_n Q .silent X ∧
          ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r)
            (projTy T r) (projEffSet ē r) X Q') ∧
    (r ∉ h.eff.params.toFinset \ pnChoreo Γ m →
        ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r)
          (projTy T r) (projEffSet ē r) Q Q') := by
  have hWFDn := proj_wfProcDefs hWFF hWFD hDn
  have hQty := proj_type_preservation F D hWFF hWFD hΓ D_n hDn hT r Q hQ
  obtain ⟨t0, ē0, qs, rs, sig, hSubT, hSubE, hNdTx, hNdTr, hNdTk, hSigMem, hSigName, hSigPs,
    hLen, hNodup, hTx, hTk, hIn, hTkPn, hEffB, hRetB, hBody, -⟩ :=
    Choreo.TypedC.inv_handle hWFF hWFD hΓ hT
  have hmPn := Choreo.TypedC.pn_subset_pctx hWFF hWFD hBody
  have hΘsub : h.eff.params.toFinset ⊆ Θ := Finset.Subset.trans hIn hTkPn
  -- the handler is inert, so the body types without `h.eff`
  have hNeq : pnChoreo Γ m ≠ h.eff.params.toFinset := fun heq => hCond (heq ▸ Finset.Subset.refl _)
  have hErased := Choreo.TypedC.effectErase_row hWFF hWFD hΓ hBody ⟨hmPn.1, hNeq⟩
  cases hQ with
  | handle_in _ _ _ PM nh hps hM hh =>
      obtain ⟨eff', bodyEff, bodyRet, hEff', rfl, hEb, hRb⟩ := ProjHandlerInScope.inv hh
      by_cases hrm : r ∈ pnChoreo Γ m
      · -- `r` has a part in the body: it keeps the handler, and the `handleRet`
        -- prophecy rule takes it to the projection of the `let`
        refine ⟨fun hact => absurd hrm (by simpa using (Finset.mem_sdiff.mp hact).2), fun _ => ?_⟩
        rcases proj_letIn_shape hQ' with ⟨P1, P2, rfl, h1, h2, hp⟩ | ⟨hp, h2⟩
        · rw [ProjChoreo.inj_eq h1 hM, ProjChoreo.inj_eq h2 hRb]
          have hside : ∃ ē'' : List Effect, ē'' ⊆ projEffSet ē r ∧
              (Network.Handler.mk eff' (projTy h.effVarTy r) (projTy h.contVarTy r)
                bodyEff (projTy h.retVarTy r) bodyRet).eff ∉ ē'' ∧
              Network.TypedN (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r) PM
                (Network.Handler.mk eff' (projTy h.effVarTy r) (projTy h.contVarTy r)
                  bodyEff (projTy h.retVarTy r) bodyRet).retVarTy ē'' := by
            refine ⟨projEffSet (Choreo.eraseEffSet h.eff (h.eff :: ē0)) r, ?_, ?_, ?_⟩
            · -- the erased row is below the ambient one
              intro x hx
              obtain ⟨e, he, hpe⟩ := mem_projEffSet_iff.mp hx
              refine mem_projEffSet_iff.mpr ⟨e, ?_, hpe⟩
              have : e ∈ ē0 := by
                have h1 := (List.mem_filter.mp he).1
                refine (List.mem_cons.mp h1).resolve_left ?_
                have := (List.mem_filter.mp he).2; simpa using this
              exact hSubE.2.1 this
            · -- distinct choreography effects project to distinct local ones
              intro hmem
              obtain ⟨e, he, hpe⟩ := mem_projEffSet_iff.mp hmem
              have hne : e ≠ h.eff := by
                have := (List.mem_filter.mp he).2; simpa using this
              exact hne (projEffect_injective hpe hEff')
            · -- the body, typed without the handled effect, projects at `r`
              have := proj_type_preservation F D hWFF hWFD hΓ D_n hDn hErased r PM hM
              exact Network.TypedN.mono_pctx _ _ _ _ _ _ _ _ this
                (Finset.sdiff_subset_sdiff hΘsub (Finset.Subset.refl _))
          exact .trans _ _ _ (.step _ _ .hole _ _ (.hole _ _ _)
            (by simpa [Network.Context.tyCtx] using hQty)
            (Prophecy.ProphecyRed.handleRet PM _ hside)) (.refl _)
        · exact absurd (Or.inr hrm) hp
      · -- `r` is a handler participant with no part in the body: it returns now
        have hrTy : r ∉ pnTy h.retVarTy := hTight r (by simpa using hps) hrm
        obtain ⟨rfl⟩ := (ProjChoreo.eq_bot_iff hM).mpr hrm
        rcases proj_letIn_shape hQ' with ⟨P1, P2, rfl, h1, h2, hp⟩ | ⟨hp, h2⟩
        · exact absurd hp (by simp [hrTy, hrm])
        · have hRetEq : bodyRet = Network.shiftProc 0 1 Q' := ProjChoreo.inj_eq hRb h2
          refine ⟨fun _ => ⟨_, Network.ProcRed.pReturn _ _, ?_⟩, fun hno => ?_⟩
          · simp only [Network.Handler.retBody, hRetEq, Network.subst_shift_cancel]
            exact .refl _
          · exact absurd (Finset.mem_sdiff.mpr ⟨by simpa using hps, hrm⟩) hno
  | handle_handler _ _ _ muP hps hpm hpn hh =>
      -- out of scope: the recursive offer unrolls and prunes to the return clause
      have hrm : r ∉ pnChoreo Γ m := hpm
      have hrTy : r ∉ pnTy h.retVarTy := fun hc => hps (by
        simpa using List.mem_toFinset.mp (hmPn.2.1 hc))
      refine ⟨fun hact => absurd (by simpa using (Finset.mem_sdiff.mp hact).1) hps, fun _ => ?_⟩
      rcases proj_letIn_shape hQ' with ⟨P1, P2, rfl, h1, h2, hp⟩ | ⟨hp, h2⟩
      · exact absurd hp (by simp [hrTy, hrm])
      · obtain ⟨bodyEff, bodyRet, hEb, hRb, hChain, -⟩ :=
          outScope_handler_chain hWFF hWFD (D_n := D_n) (Θn := Θ \ {r}) hDn hWFFn hh
        have hRetEq : bodyRet = Network.shiftProc 0 1 Q' := ProjChoreo.inj_eq hRb h2
        have hch := hChain (projCtx Γ r) (projTy T r) (projEffSet ē r)
          (by simpa [Network.Context.tyCtx] using hQty)
        simpa [hRetEq, Network.subst_shift_cancel] using hch
  | handle_bot _ _ _ hps hpn =>
      -- `r` is nowhere in the term: both sides are `⊥`
      have hrm : r ∉ pnChoreo Γ m := fun hc => hpn (Finset.mem_union_left _ hc)
      refine ⟨fun hact => absurd (by simpa using (Finset.mem_sdiff.mp hact).1) hps, fun _ => ?_⟩
      have hbot : Q' = .val .bot := by
        refine (ProjChoreo.eq_bot_iff hQ').mpr ?_
        intro hc
        simp only [pnChoreo, Finset.mem_union] at hc
        rcases hc with (hc | hc) | hc
        · refine hpn (Finset.mem_union_right _ ?_)
          cases h
          simp only [Choreo.pnCHandler, Choreo.CHandler.retVarTy, Finset.mem_union] at hc ⊢
          tauto
        · exact hrm hc
        · refine hpn (Finset.mem_union_right _ ?_)
          cases h
          simp only [Choreo.pnCHandler, Choreo.CHandler.retBody, Choreo.CHandler.retVarTy,
            Finset.mem_union] at hc ⊢
          tauto
      rw [hbot]
      exact .refl _

/-- All `.parts` redexes at once, at the pinned indices: at a process of the label
the projection takes a real silent step and then `⇝*`-reaches the contractum's
projection; at every process the two projections are `⇝*`-related. -/
theorem proj_parts_redex (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) (hDn : IsProjProcDefs F D D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} (hΓ : Choreo.WFTyCtx Γ)
    {m m' : Choreo} {ps : Finset PName} {T : Choreo.Ty} {ē : List Effect} {r : PName}
    {Q Q' : Proc}
    (hT : Choreo.TypedC F D Θ Γ m T ē) (hRed : ChoreoRed F D Γ m (.parts ps) m')
    (hRT : RetTightHole Γ m (.parts ps) m') (hr : r ∈ pnChoreo Γ m)
    (hQ : ProjChoreo F D r Γ m Q) (hQ' : ProjChoreo F D r Γ m' Q') :
    (r ∈ ps → ∃ X, Network.ProcStep (projCEffSigs F) D_n Q .silent X ∧
        ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r)
          (projTy T r) (projEffSet ē r) X Q') ∧
    ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r)
      (projTy T r) (projEffSet ē r) Q Q' := by
  have hWFDn := proj_wfProcDefs hWFF hWFD hDn
  have hQty := proj_type_preservation F D hWFF hWFD hΓ D_n hDn hT r Q hQ
  -- pin a `RedStarAt`-shaped redex lemma at `Q`'s indices
  have pin : ((r ∈ ps → ∃ X, Network.ProcRed (projCEffSigs F) D_n Q .silent X ∧
        RedStarAt (projCEffSigs F) D_n (Θ \ {r}) X Q') ∧
      (r ∉ ps → RedStarAt (projCEffSigs F) D_n (Θ \ {r}) Q Q')) →
      (r ∈ ps → ∃ X, Network.ProcStep (projCEffSigs F) D_n Q .silent X ∧
        ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r)
          (projTy T r) (projEffSet ē r) X Q') ∧
      ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r)
        (projTy T r) (projEffSet ē r) Q Q' := by
    rintro ⟨hin, hout⟩
    have hstep : r ∈ ps → ∃ X, Network.ProcStep (projCEffSigs F) D_n Q .silent X ∧
        ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r)
          (projTy T r) (projEffSet ē r) X Q' := by
      intro h
      obtain ⟨X, hX, hXQ⟩ := hin h
      exact ⟨X, .step _ _ [] _ hX, hXQ _ _ _
        (Network.ProcRed.preservation _ _ hWFFn hWFDn _ _ _ _ _ _ hQty hX)⟩
    refine ⟨hstep, ?_⟩
    by_cases h : r ∈ ps
    · obtain ⟨X, hX, hXQ⟩ := hin h
      exact .trans _ _ _ (.step _ _ .hole _ _ (.hole _ _ _)
        (by simpa [Network.Context.tyCtx] using hQty) (.compute _ _ hX))
        (hXQ _ _ _ (Network.ProcRed.preservation _ _ hWFFn hWFDn _ _ _ _ _ _ hQty hX))
    · exact hout h _ _ _ hQty
  cases hRed with
  | letVal ty v m0 =>
      obtain ⟨hin, hout⟩ := proj_letVal_redex hWFF hWFD hDn hΓ hT hQ hQ'
      refine pin ⟨fun h => hin (Finset.mem_union_right _ h), fun h => ?_⟩
      by_cases hty : r ∈ pnTy ty
      · -- slack in the annotation: `r` β-reduces `(λ x. ⟦M⟧_r) ⊥`, a prophecy step
        obtain ⟨X, hX, hXQ⟩ := hin (Finset.mem_union_left _ hty)
        intro Γn τ ēn hQt
        exact .trans _ _ _ (.step _ _ .hole _ _ (.hole _ _ _)
          (by simpa [Network.Context.tyCtx] using hQt) (.compute _ _ hX))
          (hXQ _ _ _ (Network.ProcRed.preservation _ _ hWFFn hWFDn _ _ _ _ _ _ hQt hX))
      · exact hout (by simp [hty, h])
  | ifTrue p mt me => exact pin (proj_ite_redex (b := true) hQ (by simpa using hQ'))
  | ifFalse p mt me => exact pin (proj_ite_redex (b := false) hQ (by simpa using hQ'))
  | def_ f ps qs t ē' body hD hLen hNodup => exact pin (proj_def_redex hWFF hWFD hDn hD hLen hNodup hr hQ hQ')
  | return_ h v => exact pin (proj_return_redex hWFF hWFD hDn hWFFn hΓ hT hr hQ hQ')
  | retEarly h m hCond =>
      obtain ⟨hin, hout⟩ := proj_retEarly_redex hWFF hWFD hDn hWFFn hΓ hT hCond (hRT h m rfl rfl hCond rfl) hQ hQ'
      refine ⟨fun hp => ?_, ?_⟩
      · obtain ⟨X, hX, hXQ⟩ := hin hp
        exact ⟨X, .step _ _ [] _ hX, hXQ⟩
      · by_cases hp : r ∈ h.eff.params.toFinset \ pnChoreo Γ m
        · obtain ⟨X, hX, hXQ⟩ := hin hp
          exact .trans _ _ _ (.step _ _ .hole _ _ (.hole _ _ _)
            (by simpa [Network.Context.tyCtx] using hQty) (.compute _ _ hX)) hXQ
        · exact hout hp
  | handle sig ctx h v hStep hSig hName hNB =>
      obtain ⟨hin, hout⟩ := proj_handle_redex hWFF hWFD hDn hWFFn hΓ hT hStep hSig hName hNB hr hQ hQ'
      refine ⟨fun hp => ?_, ?_⟩
      · obtain ⟨X, hX, hXQ⟩ := hin hp
        exact ⟨X, .step _ _ [] _ hX, hXQ⟩
      · by_cases hp : r ∈ h.eff.params.toFinset
        · obtain ⟨X, hX, hXQ⟩ := hin hp
          exact .trans _ _ _ (.step _ _ .hole _ _ (.hole _ _ _)
            (by simpa [Network.Context.tyCtx] using hQty) (.compute _ _ hX)) hXQ
        · exact hout hp

/-- (com)  `com_{p,q} (c@p) ↦ c@q`: a `send` at `p`, a `recv` at `q`; no other
process occurs in the redex, so its projection is `⊥` on both sides.  (A
projection at `p` exists only if `p ≠ q`.) -/
theorem proj_com_redex {Γ : Choreo.TyCtx} {p q r : PName} {c : Const} {Q Q' : Proc}
    (hQ : ProjChoreo F D r Γ (.app (.com p q) (.val (.const c p))) Q)
    (hQ' : ProjChoreo F D r Γ (.val (.const c q)) Q') :
    (r = p → p ≠ q ∧ Network.ProcRed (projCEffSigs F) D_n Q (.sendL q c) Q') ∧
      (r = q → Network.ProcRed (projCEffSigs F) D_n Q (.recvL p c) Q') ∧
      (r ≠ p → r ≠ q → Q = Q') := by
  cases hQ with
  | app_in _ _ _ _ _ hp h1 h2 =>
      cases h1 with
      | com_send _ _ hpq =>
          cases h2 with
          | val _ _ _ hv =>
              cases hv with
              | const_in =>
                  rw [ProjChoreo.inj_eq hQ' (.val _ _ _ (.const_bot _ q c hpq))]
                  exact ⟨fun _ => ⟨hpq, .send q c⟩, fun h => absurd h hpq, fun h => absurd rfl h⟩
              | const_bot _ _ _ h => exact absurd rfl h
      | com_recv _ _ hpq =>
          cases h2 with
          | val _ _ _ hv =>
              cases hv with
              | const_in => exact absurd rfl hpq
              | const_bot _ _ _ _ =>
                  rw [ProjChoreo.inj_eq hQ' (.val _ _ _ (.const_in _ c))]
                  exact ⟨fun h => absurd h hpq, fun _ => .recv p c, fun _ h => absurd rfl h⟩
      | com_bot _ _ _ h1 h2 =>
          simp [pnVal, pnChoreo] at hp; tauto
  | app_bot _ _ _ _ _ hp _ _ =>
      simp only [pnVal, pnChoreo, Finset.mem_insert, Finset.mem_singleton,
        not_or] at hp
      rw [ProjChoreo.inj_eq hQ' (.val _ _ _ (.const_bot _ q c hp.1.2))]
      exact ⟨fun h => absurd h hp.1.1, fun h => absurd h hp.1.2, fun _ _ => rfl⟩

/-- (select)  `select_{p,q} l M ↦ M`: `⊕` at `p`, `&` at `q`, and every other
process already projects to `⟦M⟧`. -/
theorem proj_sel_redex {Γ : Choreo.TyCtx} {p q r : PName} {l : BrLabel} {m : Choreo}
    {Q Q' : Proc}
    (hQ : ProjChoreo F D r Γ (.select p q l m) Q)
    (hQ' : ProjChoreo F D r Γ m Q') :
    (r = p → p ≠ q ∧ Network.ProcRed (projCEffSigs F) D_n Q (.selectL q l) Q') ∧
      (r = q → Network.ProcRed (projCEffSigs F) D_n Q (.offerL p l) Q') ∧
      (r ≠ p → r ≠ q → Q = Q') := by
  cases hQ with
  | select_sender _ _ _ _ PM hpq hM =>
      rw [ProjChoreo.inj_eq hQ' hM]
      exact ⟨fun _ => ⟨hpq, .choice q l PM⟩, fun h => absurd h hpq, fun h => absurd rfl h⟩
  | select_receiver _ _ _ _ PM hpq hM =>
      rw [ProjChoreo.inj_eq hQ' hM]
      exact ⟨fun h => absurd h hpq, fun _ => .offer p l _ PM (by simp), fun _ h => absurd rfl h⟩
  | select_obs _ _ _ _ _ PM hpq hpr hM =>
      rw [ProjChoreo.inj_eq hQ' hM]
      exact ⟨fun h => absurd h hpq, fun h => absurd h hpr, fun _ _ => rfl⟩

end Redex


-- ═══ Network level ═══════════════════════════════════════════════════════════

/-- A `.parts` label only names processes of the redex. -/
theorem Choreo.ChoreoRed.parts_sub_pn {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
    {Γ : Choreo.TyCtx} {m m' : Choreo} {ps : Finset PName}
    (h : ChoreoRed F D Γ m (.parts ps) m') : ps ⊆ pnChoreo Γ m := by
  cases h with
  | letVal ty v m0 => intro x hx; simp only [pnChoreo, Finset.mem_union] at hx ⊢; tauto
  | ifTrue p mt me => simp [pnChoreo]
  | ifFalse p mt me => simp [pnChoreo]
  | def_ f ps qs t ē body _ _ _ => simp [pnChoreo]
  | handle sig ctx h v _ _ _ _ =>
      intro x hx
      simp only [pnChoreo, Finset.mem_union]
      exact Or.inr (Choreo.pnEff_sub_pnCHandler Γ h (by simpa [Choreo.pnEff] using hx))
  | return_ h v =>
      intro x hx
      simp only [pnChoreo, Finset.mem_union]
      exact Or.inr (Choreo.pnEff_sub_pnCHandler Γ h (by simpa [Choreo.pnEff] using hx))
  | retEarly h m _ =>
      intro x hx
      simp only [Finset.mem_sdiff] at hx
      simp only [pnChoreo, Finset.mem_union]
      exact Or.inr (Choreo.pnEff_sub_pnCHandler Γ h (by simpa [Choreo.pnEff] using hx.1))

end Choreff

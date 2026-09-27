import Choreff.Bisim.Global

/-!
# `retEarly` with a tight successor

Branch `global-tight`.  `retEarly` no longer requires its return annotation to avoid the
absent handler participants (`Choreo/Semantics.lean`).  Its literal result
`let x : T_ret = m in N` can then be slack: an absent participant `r` still occurs in
`T_ret`, so `⟦let …⟧_r = (λx:⟦T_ret⟧_r. …) ⊥`, while the network has already returned
(`pReturn` β-reduces).  Since EPP reads the type of the bound expression, the successor
the network is related to is the *tight* one, `let x : eraseAll A T_ret = m in N` (`A` the
absent participants, `Choreo.absentOf`).

- `proj_retEarly_redex_tight`: the redex-level matching step (`handleRet` + `narrow`
  at a participant of the body; `pReturn` + collapse at an absent one).
- `projection_completeness_retEarly`: the network step for a whole `retEarly` step.
- `global_simulation_tight`: `global_simulation` without its `StepRetTight` premise; the
  successor is the tight one.
-/

namespace Choreff

open Choreo (CtxAgree pnTy pnChoreo pnVal pnCHandler)
open Prophecy (ProphecyProcRedStar)

section RetEarly

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D} {D_n : List Network.ProcDef}

/-- The tight `retEarly` result mentions no process the handler did not. -/
theorem pn_retEarly_tight_sub {Γ : Choreo.TyCtx} {h : Choreo.CHandler} {m : Choreo.Choreo}
    (A : List PName) :
    pnChoreo Γ (.letIn (Choreo.eraseAll A h.retVarTy) m h.retBody) ⊆
      pnChoreo Γ (.handle m h) := by
  intro x hx
  have hb := Choreo.pnChoreo_mono (Γ' := Choreo.eraseAll A h.retVarTy :: Γ)
    (Γ := h.retVarTy :: Γ) h.retBody (.cons (Choreo.pnTy_eraseAll_sub A) (Choreo.CtxPnSub.refl Γ))
  have ht := Choreo.pnTy_eraseAll_sub (T := h.retVarTy) A
  cases h with
  | mk eff tx tk eb tr rb =>
    simp only [Choreo.CHandler.retVarTy, Choreo.CHandler.retBody] at hb ht hx
    simp only [pnChoreo, pnCHandler, Finset.mem_union] at hx ⊢
    rcases hx with (hx | hx) | hx
    · exact Or.inr (Or.inl (Or.inr (ht hx)))
    · exact Or.inl hx
    · exact Or.inr (Or.inr (hb hx))

/-- **The `retEarly` redex, tight successor.**  A handler participant with no part in
the body returns now (`pReturn`, then the `let` it no longer takes part in collapses);
one with a part keeps the handler, which `handleRet` dissolves and `narrow` re-annotates;
anyone else catches up by prophecy steps. -/
theorem proj_retEarly_redex_tight (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    {T : Choreo.Ty} {ē : List Effect} {r : PName} {h : Choreo.CHandler} {m : Choreo.Choreo}
    {Q Q' : Network.Proc}
    (hT : Choreo.TypedC F D Θ Γ (.handle m h) T ē)
    (hCond : ¬ (h.eff.params.toFinset ⊆ pnChoreo Γ m))
    (hQ : ProjChoreo F D hWFF hWFD r Γ (.handle m h) Q)
    (hQ' : ProjChoreo F D hWFF hWFD r Γ
      (.letIn (Choreo.eraseAll (Choreo.absentOf Γ h m) h.retVarTy) m h.retBody) Q') :
    (r ∈ h.eff.params.toFinset \ pnChoreo Γ m →
        ∃ X, Network.ProcRed (projCEffSigs F) D_n Q .silent X ∧
          ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r)
            (projTy T r) (projEffRow ē r) X Q') ∧
    (r ∉ h.eff.params.toFinset \ pnChoreo Γ m →
        ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r)
          (projTy T r) (projEffRow ē r) Q Q') := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  have hQty := proj_type_preservation F D hWFF hWFD hΓ D_n hDn hT r Q hQ
  obtain ⟨t0, ē0, qs, rs, sig, hSubT, hSubE, hNdTx, hNdTr, hNdTk, hSigMem, hSigName, hSigPs,
    hLen, hNodup, hTx, hTk, hIn, hTkPn, hEffB, hRetB, hBody⟩ :=
    Choreo.lem_inv_handle hWFF hWFD hΓ hT
  have hmPn := Choreo.lem_pn_in_pctx hWFF hWFD hBody
  have hΘsub : h.eff.params.toFinset ⊆ Θ := Finset.Subset.trans hIn hTkPn
  have hRetΘ : pnTy h.retVarTy ⊆ Θ := hmPn.2.1.trans hΘsub
  set A := Choreo.absentOf Γ h m with hA
  set E := Choreo.eraseAll A h.retVarTy with hE
  have hmemA : ∀ {x}, x ∈ A ↔ x ∈ h.eff.params ∧ x ∉ pnChoreo Γ m := by
    intro x; simp [A, Choreo.absentOf]
  have hAm : ∀ q ∈ A, q ∉ pnChoreo Γ m := fun q hq => (hmemA.mp hq).2
  obtain ⟨hSubE', hAE⟩ := Choreo.eraseAll_props hWFF hWFD hBody hNdTr hmPn.2.1 A hAm
  have hEpn : pnTy E ⊆ pnTy h.retVarTy := Choreo.pnTy_eraseAll_sub A
  have hNdE : Choreo.TyEffNodup E := Choreo.eraseAll_nodup hNdTr A
  have hSubC : Choreo.TySub Θ E h.retVarTy := Choreo.TySub.rebase hSubE' hRetΘ
  have agreeOut : r ∉ A → CtxAgree r (E :: Γ) (h.retVarTy :: Γ) := fun hr =>
    List.Forall₂.cons (Choreo.mem_pnTy_eraseAll A hr) (Choreo.CtxAgree.refl r Γ)
  cases hQ with
  | handle_in _ _ _ PM nh hps hM hh =>
      obtain ⟨eff', bodyEff, bodyRet, hEff', rfl, hEb, hRb⟩ := ProjHandlerInScope.inv hh
      by_cases hrm : r ∈ pnChoreo Γ m
      · -- `r` has a part in the body: `handleRet`, then `narrow` to the tight annotation
        have hrA : r ∉ A := fun hc => (hmemA.mp hc).2 hrm
        refine ⟨fun hact => absurd hrm (by simpa using (Finset.mem_sdiff.mp hact).2), fun _ => ?_⟩
        rcases proj_letIn_shape hQ' with ⟨P1, P2, rfl, h1, h2, hp⟩ | ⟨hp, h2⟩
        · rw [ProjChoreo.inj_eq h1 hM, ProjChoreo.inj_eq (ProjChoreo.agree (agreeOut hrA) h2) hRb]
          have hNeq : pnChoreo Γ m ≠ h.eff.params.toFinset :=
            fun heq => hCond (heq ▸ Finset.Subset.refl _)
          have hErased := Choreo.lem_effectErase_row hWFF hWFD hΓ hBody ⟨hmPn.1, hNeq⟩
          have hside : ∃ ē'' : List Effect, ē'' ⊆ projEffRow ē r ∧
              (Network.Handler.mk eff' (projTy h.effVarTy r) (projTy h.contVarTy r)
                bodyEff (projTy h.retVarTy r) bodyRet).eff ∉ ē'' ∧
              Network.TypedN (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r) PM
                (Network.Handler.mk eff' (projTy h.effVarTy r) (projTy h.contVarTy r)
                  bodyEff (projTy h.retVarTy r) bodyRet).retVarTy ē'' := by
            refine ⟨projEffRow (Choreo.eraseEffRow h.eff (h.eff :: ē0)) r, ?_, ?_, ?_⟩
            · intro x hx
              obtain ⟨e, he, hpe⟩ := mem_projEffRow_iff.mp hx
              refine mem_projEffRow_iff.mpr ⟨e, ?_, hpe⟩
              have : e ∈ ē0 := by
                have h1 := (List.mem_filter.mp he).1
                refine (List.mem_cons.mp h1).resolve_left ?_
                have := (List.mem_filter.mp he).2; simpa using this
              exact hSubE.2.1 this
            · intro hmem
              obtain ⟨e, he, hpe⟩ := mem_projEffRow_iff.mp hmem
              have hne : e ≠ h.eff := by
                have := (List.mem_filter.mp he).2; simpa using this
              exact hne (projEffect_injective hpe hEff')
            · have := proj_type_preservation F D hWFF hWFD hΓ D_n hDn hErased r PM hM
              exact Network.lem_pctx_extend _ _ _ _ _ _ _ _ this
                (Finset.sdiff_subset_sdiff hΘsub (Finset.Subset.refl _))
          have s1 := Prophecy.ProphecyRed.handleRet (FSig := projCEffSigs F) (D := D_n) PM _ hside
          -- the narrowing: the body types at the tight type, without the handled effect
          obtain ⟨s, hs, hsn⟩ := Finset.not_subset.mp hCond
          have hsA : s ∈ A := hmemA.mpr ⟨by simpa using hs, hsn⟩
          obtain ⟨ē', hē'sub, hē'no, hBodyE⟩ := Choreo.strengthenAll hWFF hWFD hBody A hAm
          have hē'0 : ē' ⊆ ē := by
            intro e he
            rcases List.mem_cons.mp (hē'sub he) with heq | he0
            · exact absurd (by rw [heq]; simpa using hs) (hē'no s hsA e he)
            · exact hSubE.2.1 he0
          have hsub := lem_projTy_TySub Θ r hSubC hNdE hNdTr
          have hPME := proj_type_preservation F D hWFF hWFD hΓ D_n hDn hBodyE r PM hM
          have s2 : Prophecy.ProphecyRed (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r)
              (projEffRow ē r)
              (.app (.val (.lam (projTy h.retVarTy r) bodyRet)) PM)
              (.app (.val (.lam (projTy E r) bodyRet)) PM) :=
            .narrow _ _ _ _ hsub (Network.lem_TySub_pn_both _ hsub).1
              ⟨projEffRow ē' r, projEffRow_mono hē'0 r,
                Network.lem_pctx_extend _ _ _ _ _ _ _ _ hPME
                  (Finset.sdiff_subset_sdiff hΘsub (Finset.Subset.refl _))⟩
          have hQty' : Network.TypedN (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r)
              (.handle PM (Network.Handler.mk eff' (projTy h.effVarTy r) (projTy h.contVarTy r)
                bodyEff (projTy h.retVarTy r) bodyRet)) (projTy T r) (projEffRow ē r) := hQty
          have hMid := prophecyRed_preservation hWFFn hWFDn hQty' s1
          exact .trans _ _ _ (.step _ _ .hole _ _ (.hole _ _ _)
            (by simpa [Prophecy.DegenerateCtx.tyCtx] using hQty') s1)
            (.trans _ _ _ (.step _ _ .hole _ _ (.hole _ _ _)
              (by simpa [Prophecy.DegenerateCtx.tyCtx] using hMid) s2) (.refl _))
        · exact absurd (Or.inr hrm) hp
      · -- `r` is absent from the body: it returns now, and the `let` collapses
        have hrA : r ∈ A := hmemA.mpr ⟨by simpa using hps, hrm⟩
        have hrE : r ∉ pnTy E := hAE r hrA
        obtain ⟨rfl⟩ := (lem_proj_bot hM).mpr hrm
        rcases proj_letIn_shape hQ' with ⟨P1, P2, rfl, h1, h2, hp⟩ | ⟨hp, h2⟩
        · exact absurd hp (by rw [not_or]; exact ⟨hrE, hrm⟩)
        · refine ⟨fun _ => ⟨_, Network.ProcRed.pReturn _ _, ?_⟩, fun hno => ?_⟩
          · have hEΘ : pnTy E ⊆ Θ := hEpn.trans hRetΘ
            have hVty : Choreo.TypedC F D Θ (E :: Γ) (.val (.var 0)) h.retVarTy [] :=
              .sub _ _ _ _ h.retVarTy [] [] (.var _ _ 0 _ rfl hEΘ) hSubC
                ⟨by simp [Choreo.pnEffRow], List.Subset.refl _, by simp [Choreo.EffRowNodup]⟩
            have hVp : ProjVal F D hWFF hWFD r (E :: Γ) (.var 0) .bot := .var_bot _ 0 rfl hrE
            have h2s := ProjChoreo.shift (Γ := Γ) [E] [h.retVarTy] (M := h.retBody)
              (by simpa using hRb)
            simp only [List.length_singleton, List.cons_append] at h2s
            obtain ⟨X, hX, -⟩ := proj_choreo_subst_total F D hWFF hWFD Θ (E :: Γ) h.retVarTy
              (.var 0) r hVty .bot hVp [] _ _ (by simpa using h2s)
            have rX := (proj_choreo_subst_red (FSig := projCEffSigs F) (D := D_n) (Θ := Θ \ {r})
              F D hWFF hWFD hWFFn hWFDn Θ (E :: Γ) h.retVarTy (.var 0) r hVty .bot hVp [] _ _
              (by simpa using h2s) X hX).1
            simp only [List.length_nil, List.nil_append] at hX rX
            rw [Choreo.substChoreo_var_shift 0 h.retBody] at hX
            obtain rfl := ProjChoreo.inj_eq hX h2
            have rQ : RedStarAt (projCEffSigs F) D_n (Θ \ {r})
                (Network.substProc 0 .bot bodyRet) Q' := by
              refine RedStarAt.unshiftBot hWFDn ?_
              rw [← Network.substProc_bot_shift 0 bodyRet]
              exact rX
            have hXty := Network.procRed_preservation _ _ hWFFn hWFDn _ _ _ _ _ _ hQty
              (Network.ProcRed.pReturn _ _)
            exact rQ _ _ _ (by simpa [Network.Handler.retBody] using hXty)
          · exact absurd (Finset.mem_sdiff.mpr ⟨by simpa using hps, hrm⟩) hno
  | handle_handler _ _ _ PM fixProc hps hpn hM hh =>
      -- out of scope: the `fix` unrolls and prunes to the return clause
      have hrm : r ∉ pnChoreo Γ m := fun hc => hps (by
        simpa using List.mem_toFinset.mp (hmPn.1 hc))
      have hrTy : r ∉ pnTy h.retVarTy := fun hc => hps (by
        simpa using List.mem_toFinset.mp (hmPn.2.1 hc))
      have hrA : r ∉ A := fun hc => hps (by simpa using (hmemA.mp hc).1)
      obtain ⟨rfl⟩ := (lem_proj_bot hM).mpr hrm
      refine ⟨fun hact => absurd (by simpa using (Finset.mem_sdiff.mp hact).1) hps, fun _ => ?_⟩
      rcases proj_letIn_shape hQ' with ⟨P1, P2, rfl, h1, h2, hp⟩ | ⟨hp, h2⟩
      · exact absurd hp (by rw [not_or]; exact ⟨fun hc => hrTy (hEpn hc), hrm⟩)
      · obtain ⟨bodyEff, bodyRet, hEb, hRb, hChain, -⟩ :=
          outScope_handler_chain (D_n := D_n) (Θn := Θ \ {r}) hDn hWFFn hh .bot
        have hRetEq : bodyRet = Network.shiftProc 0 1 Q' :=
          ProjChoreo.inj_eq hRb (ProjChoreo.agree (agreeOut hrA) h2)
        have hch := hChain (projCtx Γ r) (projTy T r) (projEffRow ē r)
          (by simpa [Prophecy.DegenerateCtx.tyCtx] using hQty)
        simpa [hRetEq, Network.lem_subst_shift_cancel] using hch
  | handle_bot _ _ _ hps hpn =>
      refine ⟨fun hact => absurd (by simpa using (Finset.mem_sdiff.mp hact).1) hps, fun _ => ?_⟩
      rw [(lem_proj_bot hQ').mpr (fun hc => hpn (pn_retEarly_tight_sub A hc))]
      exact .refl _

/-- `proj_retEarly_redex_tight`, with the acting processes' real step read as a
prophecy (`compute`) step: every process `⇝*`-reaches the tight successor. -/
theorem proj_retEarly_redex_tight_star (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    {T : Choreo.Ty} {ē : List Effect} {r : PName} {h : Choreo.CHandler} {m : Choreo.Choreo}
    {Q Q' : Network.Proc}
    (hT : Choreo.TypedC F D Θ Γ (.handle m h) T ē)
    (hCond : ¬ (h.eff.params.toFinset ⊆ pnChoreo Γ m))
    (hQ : ProjChoreo F D hWFF hWFD r Γ (.handle m h) Q)
    (hQ' : ProjChoreo F D hWFF hWFD r Γ
      (.letIn (Choreo.eraseAll (Choreo.absentOf Γ h m) h.retVarTy) m h.retBody) Q') :
    ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r)
      (projTy T r) (projEffRow ē r) Q Q' := by
  have hR := proj_retEarly_redex_tight (D_n := D_n) hDn hWFFn hΓ hT hCond hQ hQ'
  by_cases hin : r ∈ h.eff.params.toFinset \ pnChoreo Γ m
  · obtain ⟨X, hX, hc⟩ := hR.1 hin
    have hQty := proj_type_preservation F D hWFF hWFD hΓ D_n hDn hT r Q hQ
    exact .trans _ _ _ (.step _ _ .hole _ _ (.hole _ _ _)
      (by simpa [Prophecy.DegenerateCtx.tyCtx] using hQty) (.compute _ _ hX)) hc
  · exact hR.2 hin

/-- A silent step of one process is a network step. -/
theorem NetStep.of_procStep_at {N : Network.Network} {p : PName} {P Y : Network.Proc}
    (h : N.lookup p = some P) (hs : Network.ProcStep (projCEffSigs F) D_n P .silent Y) :
    Network.NetStep (projCEffSigs F) D_n N .silent (N.insert p Y) := by
  cases hs with
  | step R R' ctx _ hR => exact .tau p ctx R R' N h hR

/-- **Projection completeness for a `retEarly` step, tight successor.**  The acting
process `p` (an absent handler participant, steppable in `ctx`) returns; every other
process `⇝*`-reaches its projection of the tight successor. -/
theorem projection_completeness_retEarly (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect}
    {ctx : Choreo.EvalCtx} {h : Choreo.CHandler} {m : Choreo.Choreo} {p : PName}
    {ps : Finset PName} {N₁ N₂ : Network.Network}
    (hT : Choreo.TypedC F D Θ [] (ctx.fill (.handle m h)) T ē)
    (hCond : ¬ (h.eff.params.toFinset ⊆ pnChoreo (ctx.boundVariables ++ []) m))
    (hp : p ∈ h.eff.params.toFinset \ pnChoreo (ctx.boundVariables ++ []) m)
    (hStp : Choreo.SteppableA p [] ctx)
    (hN₁ : Projection F D hWFF hWFD ps (ctx.fill (.handle m h)) N₁)
    (hN₂ : Projection F D hWFF hWFD ps (ctx.fill (.letIn (Choreo.eraseAll
      (Choreo.absentOf (ctx.boundVariables ++ []) h m) h.retVarTy) m h.retBody)) N₂)
    (hps : pnChoreo [] (ctx.fill (.handle m h)) ⊆ ps) :
    ∃ P Y, N₁.lookup p = some P ∧ Network.ProcStep (projCEffSigs F) D_n P .silent Y ∧
      Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
        (fun r => (projTy T r, projEffRow ē r)) (N₁.insert p Y) N₂ := by
  have hΓ : ∀ t ∈ ([] : Choreo.TyCtx), Choreo.TyEffNodup t := by simp
  have hHT := Choreo.retEarly_tight_holeTyped hWFF hWFD (G := ctx.boundVariables ++ []) hCond
  have hpm : p ∈ pnChoreo (ctx.boundVariables ++ []) (.handle m h) :=
    (Choreo.ChoreoRed.retEarly (F := F) (D := D) h m hCond).parts_sub_pn hp
  have hmem : p ∈ ps := hps ((Choreo.evalCtx_fill_pn [] ctx _).2.2 hpm)
  obtain ⟨P₁, h1⟩ := hN₁.exists_lookup hmem
  obtain ⟨P₂, h2⟩ := hN₂.exists_lookup hmem
  obtain ⟨Y, hY, hYs⟩ := proj_ctx_lift_step_H hDn hWFFn ctx hΓ hT hHT trivial hStp hpm
    (fun {_ _ _ _ _} hΓ' hT' hQ hQ' => by
      obtain ⟨X, hX, hc⟩ := (proj_retEarly_redex_tight hDn hWFFn hΓ' hT' hCond hQ hQ').1 hp
      exact ⟨X, .step _ _ [] _ hX, hc⟩)
    (hN₁.lookup_some h1).2 (hN₂.lookup_some h2).2
  refine ⟨P₁, Y, h1, hY, ?_⟩
  intro r
  by_cases hrp : r = p
  · subst hrp; exact Or.inr ⟨_, _, Finmap.lookup_insert _, h2, hYs⟩
  · rw [Finmap.lookup_insert_of_ne _ hrp]
    cases g1 : N₁.lookup r with
    | none =>
        refine Or.inl ⟨rfl, ?_⟩
        rw [hN₂.lookup_none_iff]; exact (hN₁.lookup_none_iff r).mp g1
    | some Q₁ =>
        obtain ⟨Q₂, g2⟩ := hN₂.exists_lookup (hN₁.lookup_some g1).1
        refine Or.inr ⟨Q₁, Q₂, rfl, g2, ?_⟩
        by_cases hrm : r ∈ pnChoreo (ctx.boundVariables ++ []) (.handle m h)
        · exact proj_ctx_lift_star_H hDn hWFFn ctx hΓ hT hHT trivial hrm
            (fun {_ _ _ _ _} hΓ' hT' hQ hQ' =>
              proj_retEarly_redex_tight_star hDn hWFFn hΓ' hT' hCond hQ hQ')
            (hN₁.lookup_some g1).2 (hN₂.lookup_some g2).2
        · rw [proj_evalCtx_modularity ctx hrm (fun hc => hrm (pn_retEarly_tight_sub _ hc))
            (hN₁.lookup_some g1).2 (hN₂.lookup_some g2).2]
          exact .refl _

/-- Re-annotating a `let` without processes absent from its bound term keeps it
projectable (at an erased process, the variable projects to `⊥` and the body is
re-projected by substitution). -/
theorem proj_letIn_eraseAll_exists {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx}
    (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t) {t T : Choreo.Ty} {ē : List Effect}
    {m1 m2 : Choreo.Choreo} {r : PName} {P : Network.Proc}
    (hT : Choreo.TypedC F D Θ Γ (.letIn t m1 m2) T ē) (A : List PName)
    (hA : ∀ q ∈ A, q ∉ pnChoreo Γ m1)
    (hP : ProjChoreo F D hWFF hWFD r Γ (.letIn t m1 m2) P) :
    ∃ P', ProjChoreo F D hWFF hWFD r Γ (.letIn (Choreo.eraseAll A t) m1 m2) P' := by
  obtain ⟨ht, hNd, hT1, -⟩ := Choreo.lem_inv_letIn hWFF hWFD hΓ hT
  obtain ⟨hSubA, hAE⟩ := Choreo.eraseAll_props hWFF hWFD hT1 hNd ht A hA
  by_cases hrA : r ∈ A
  · have hrE : r ∉ pnTy (Choreo.eraseAll A t) := hAE r hrA
    have hrm : r ∉ pnChoreo Γ m1 := hA r hrA
    have hP2 : ∃ P2, ProjChoreo F D hWFF hWFD r (t :: Γ) m2 P2 := by
      rcases proj_letIn_shape hP with ⟨_, P2, -, -, h2, -⟩ | ⟨-, h2⟩
      exacts [⟨P2, h2⟩, ⟨_, h2⟩]
    obtain ⟨P2, h2⟩ := hP2
    set E := Choreo.eraseAll A t
    have hEΘ : pnTy E ⊆ Θ := (Choreo.pnTy_eraseAll_sub A).trans ht
    have hVty : Choreo.TypedC F D Θ (E :: Γ) (.val (.var 0)) t [] :=
      .sub _ _ _ _ t [] [] (.var _ _ 0 _ rfl hEΘ) hSubA
        ⟨by simp [Choreo.pnEffRow], List.Subset.refl _, by simp [Choreo.EffRowNodup]⟩
    have hVp : ProjVal F D hWFF hWFD r (E :: Γ) (.var 0) .bot := .var_bot _ 0 rfl hrE
    have h2s := ProjChoreo.shift (Γ := Γ) [E] [t] (M := m2) (by simpa using h2)
    simp only [List.length_singleton, List.cons_append] at h2s
    obtain ⟨X, hX, -⟩ := proj_choreo_subst_total F D hWFF hWFD Θ (E :: Γ) t
      (.var 0) r hVty .bot hVp [] _ _ (by simpa using h2s)
    simp only [List.length_nil, List.nil_append] at hX
    rw [Choreo.substChoreo_var_shift 0 m2] at hX
    obtain ⟨Y, rfl⟩ := lem_proj_shift_recover hX hrE
    exact ⟨Y, .letIn_obs _ _ _ _ Y (by rw [not_or]; exact ⟨hrE, hrm⟩) hX⟩
  · have hmem := Choreo.mem_pnTy_eraseAll (T := t) A hrA
    have a : CtxAgree r (t :: Γ) (Choreo.eraseAll A t :: Γ) :=
      List.Forall₂.cons hmem.symm (Choreo.CtxAgree.refl r Γ)
    cases hP with
    | letIn_in _ _ _ _ P1 P2 hp h1 h2 =>
        exact ⟨_, .letIn_in _ _ _ _ _ _ (by rwa [hmem]) h1 (ProjChoreo.agree a h2)⟩
    | letIn_obs _ _ _ _ P2 hp h2 =>
        exact ⟨_, .letIn_obs _ _ _ _ _ (by rwa [hmem]) (ProjChoreo.agree a h2)⟩

end RetEarly


-- ─── the completeness half with a tight successor ──────────────────────────

section GlobalSimTight

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D} {D_n : List Network.ProcDef}

/-- The shape shared by every case of `global_simulation_tight`: a typed successor
`Mt`, projectable wherever `M` is, whose projection the network step reaches. -/
theorem gsim_core (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M Mt : Choreo.Choreo}
    {μ : Choreo.EvalLabel} {N : Network.Network}
    (hR : GRel F D hWFF hWFD D_n Θ T ē M N)
    (hTt : Choreo.TypedC F D Θ [] Mt T ē)
    (hProj : ∀ r Q, ProjChoreo F D hWFF hWFD r [] M Q → ∃ Q', ProjChoreo F D hWFF hWFD r [] Mt Q')
    (hComp : ∀ N₁ N₂, Projection F D hWFF hWFD Θ M N₁ → Projection F D hWFF hWFD Θ Mt N₂ →
      (∃ N', Network.NetStep (projCEffSigs F) D_n N₁ μ.toNLabel N' ∧
        Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
          (fun r => (projTy T r, projEffRow ē r)) N' N₂) ∨
      (μ = .tau ∧ Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
          (fun r => (projTy T r, projEffRow ē r)) N₁ N₂)) :
    GOfficial F D Θ T ē (Choreo.spineRetightAll Θ.toList Mt) ∧
    ((∃ N₂ N', Network.NetStepSilent_Star (projCEffSigs F) D_n N N₂ ∧
      Network.NetStep (projCEffSigs F) D_n N₂ μ.toNLabel N' ∧
      GRel F D hWFF hWFD D_n Θ T ē (Choreo.spineRetightAll Θ.toList Mt) N') ∨
    (μ = .tau ∧ GRel F D hWFF hWFD D_n Θ T ē (Choreo.spineRetightAll Θ.toList Mt) N)) := by
  have hT'' := Choreo.spineRetightAll_typed hWFF hWFD Θ.toList hTt
  have hO'' : GOfficial F D Θ T ē (Choreo.spineRetightAll Θ.toList Mt) := by
    refine ⟨hT'', fun r => ?_⟩
    by_cases hr : r ∈ Θ
    · exact Choreo.spineRetightAll_tight hWFF hWFD _ hTt r (Finset.mem_toList.mpr hr)
    · exact Choreo.SpineTight.of_not_pn _
        (fun h => hr ((Choreo.lem_pn_in_pctx hWFF hWFD hT'').1 h))
  refine ⟨hO'', ?_⟩
  have hProjM : ∀ r ∈ Θ, ∃ Q, ProjChoreo F D hWFF hWFD r [] M Q := by
    intro r hr
    cases hN : N.lookup r with
    | none => exact absurd ((hR.1 r).mp hN) (not_not.mpr hr)
    | some P => obtain ⟨Q, hQ, -⟩ := hR.2 r P hN; exact ⟨Q, hQ⟩
  obtain ⟨N₁, hN₁⟩ := Projection.exists Θ hProjM
  obtain ⟨N₂', hN₂'⟩ := Projection.exists (M := Mt) Θ (fun r hr => by
    obtain ⟨Q, hQ⟩ := hProjM r hr
    exact hProj r Q hQ)
  have hRel : Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
      (fun r => (projTy T r, projEffRow ē r)) N N₁ := by
    intro r
    cases hN : N.lookup r with
    | none =>
        exact Or.inl ⟨rfl, (hN₁.lookup_none_iff r).mpr ((hR.1 r).mp hN)⟩
    | some P =>
        obtain ⟨Q, hQ, hc⟩ := hR.2 r P hN
        have hr : r ∈ Θ := by
          by_contra h; rw [(hR.1 r).mpr h] at hN; cases hN
        obtain ⟨Q₁, hQ₁⟩ := hN₁.exists_lookup hr
        obtain rfl := ProjChoreo.inj_eq hQ (hN₁.lookup_some hQ₁).2
        exact Or.inr ⟨P, Q, rfl, hQ₁, hc⟩
  have hPost : GRel F D hWFF hWFD D_n Θ T ē (Choreo.spineRetightAll Θ.toList Mt) N₂' := by
    refine ⟨hN₂'.lookup_none_iff, fun r P hP => ?_⟩
    exact retightAll_chain hDn hWFFn hTt Θ.toList (hN₂'.lookup_some hP).2
  rcases hComp N₁ N₂' hN₁ hN₂' with ⟨Ñ, hNS, hStar⟩ | ⟨hτ, hStar⟩
  · exact Or.inl (gfinish hDn hWFFn hO''.1 hN₁.lookup_none_iff hRel hNS (GRel.pre hStar hPost))
  · exact Or.inr ⟨hτ, GRel.pre hRel (GRel.pre hStar hPost)⟩

/-- The tight successor of a step `M → M'`: `M'` itself, or — for a `retEarly` step —
`M'` with its `let` annotated without the absent participants. -/
def TightSucc (M M' Mt : Choreo.Choreo) : Prop :=
  Mt = M' ∨ ∃ (ctx : Choreo.EvalCtx) (h : Choreo.CHandler) (m : Choreo.Choreo),
    M = ctx.fill (.handle m h) ∧ M' = ctx.fill (.letIn h.retVarTy m h.retBody) ∧
    Mt = ctx.fill (.letIn (Choreo.eraseAll (Choreo.absentOf (ctx.boundVariables ++ []) h m)
      h.retVarTy) m h.retBody)

variable (F D hWFF hWFD D_n) in
/-- What the network side needs of a successor `Mt` of `M` under label `μ`: it is typed,
projectable wherever `M` is, and `⟦M⟧ →μ 𝒩' ⇝* ⟦Mt⟧` (or `⟦M⟧ ⇝* ⟦Mt⟧` for a `.norm`
step). -/
def StepMatched (Θ : Choreo.PCtx) (T : Choreo.Ty) (ē : List Effect) (M : Choreo.Choreo)
    (μ : Choreo.EvalLabel) (Mt : Choreo.Choreo) : Prop :=
  Choreo.TypedC F D Θ [] Mt T ē ∧
  (∀ r Q, ProjChoreo F D hWFF hWFD r [] M Q → ∃ Q', ProjChoreo F D hWFF hWFD r [] Mt Q') ∧
  (∀ N₁ N₂, Projection F D hWFF hWFD Θ M N₁ → Projection F D hWFF hWFD Θ Mt N₂ →
    (∃ N', Network.NetStep (projCEffSigs F) D_n N₁ μ.toNLabel N' ∧
      Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
        (fun r => (projTy T r, projEffRow ē r)) N' N₂) ∨
    (μ = .tau ∧ Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
        (fun r => (projTy T r, projEffRow ē r)) N₁ N₂))

/-- **Every step of an official term has a matched tight successor.** -/
theorem tight_successor (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M M' : Choreo.Choreo}
    {μ : Choreo.EvalLabel}
    (hM : GOfficial F D Θ T ē M) (hStep : Choreo.ChoreoStep F D [] M μ M') :
    ∃ Mt, TightSucc M M' Mt ∧ StepMatched F D hWFF hWFD D_n Θ T ē M μ Mt := by
  have hps : pnChoreo [] M ⊆ Θ := (Choreo.lem_pn_in_pctx hWFF hWFD hM.1).1
  have hT' := Choreo.thm_preservation hWFF hWFD (by simp) M M' μ hM.1 hStep
  have plain : (∀ N₁ N₂, Projection F D hWFF hWFD Θ M N₁ → Projection F D hWFF hWFD Θ M' N₂ →
      (∃ N', Network.NetStep (projCEffSigs F) D_n N₁ μ.toNLabel N' ∧
        Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
          (fun r => (projTy T r, projEffRow ē r)) N' N₂) ∨
      (μ = .tau ∧ Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
          (fun r => (projTy T r, projEffRow ē r)) N₁ N₂)) →
      ∃ Mt, TightSucc M M' Mt ∧ StepMatched F D hWFF hWFD D_n Θ T ē M μ Mt :=
    fun hC => ⟨M', Or.inl rfl, hT',
      fun r Q hQ => proj_step_preserves (by simp) hDn.2.1 hM.1 hStep hQ, hC⟩
  have tc := fun ctx m r (h : M = Choreo.EvalCtx.fill ctx m) =>
    (Choreo.SpineTight.fill r ctx [] m (h ▸ hM.2 r)).1
  cases hStep with
  | tau p qs ctx m m' hRed hp hStp =>
      by_cases hRT : RetTightHole (ctx.boundVariables ++ []) m (.parts qs) m'
      · exact plain (fun N₁ N₂ h1 h2 => Or.inl (projection_completeness_red hDn hWFFn hM.1 hRed hRT
          ⟨p, hp, hStp.toA (tc ctx m p rfl)⟩ (by simp) h1 h2 hps))
      · -- a `retEarly` step whose result is slack: use the tight successor
        simp only [RetTightHole, not_forall] at hRT
        obtain ⟨hd, m0, rfl, rfl, hCond, hlbl, -⟩ := hRT
        injection hlbl with hq
        subst hq
        have hΓ : ∀ t ∈ ([] : Choreo.TyCtx), Choreo.TyEffNodup t := by simp
        have hHT := Choreo.retEarly_tight_holeTyped hWFF hWFD (G := ctx.boundVariables ++ []) hCond
        have hTt := Choreo.fill_holeTyped hWFF hWFD hΓ ctx hM.1 hHT
        refine ⟨_, Or.inr ⟨ctx, hd, m0, rfl, rfl, rfl⟩, hTt, ?_,
          fun N₁ N₂ h1 h2 => Or.inl (by
            obtain ⟨P, Y, hl, hs, hc⟩ := projection_completeness_retEarly hDn hWFFn hM.1 hCond hp
              (hStp.toA (tc ctx _ p rfl)) h1 h2 hps
            exact ⟨_, NetStep.of_procStep_at hl hs, hc⟩)⟩
        intro r Q hQ
        obtain ⟨Qh, hQh⟩ := proj_evalCtx_hole ctx hΓ hM.1 hQ
        obtain ⟨Θ', T', ē', -, hTm, hbvNd⟩ := Choreo.lem_effectsToContexts hWFF hWFD hΓ hM.1
        have hΓ' : ∀ t ∈ ctx.boundVariables ++ [], Choreo.TyEffNodup t := by
          intro t ht
          rcases List.mem_append.mp ht with h | h
          exacts [hbvNd t h, by simp at h]
        have hRedE := Choreo.ChoreoRed.retEarly (F := F) (D := D) hd m0 hCond
        obtain ⟨Ql, hQl⟩ := (proj_red_preserves hΓ' hDn.2.1 hTm hRedE hQh).1
        have hTl := Choreo.lem_preservationSmall F D hWFF hWFD hΓ' _ _ _ hTm hRedE
        obtain ⟨Qt, hQt⟩ := proj_letIn_eraseAll_exists hΓ' hTl
          (Choreo.absentOf (ctx.boundVariables ++ []) hd m0)
          (fun q hq => by simpa [Choreo.absentOf] using (List.mem_filter.mp hq).2) hQl
        exact (proj_evalCtx_congr ctx hΓ hM.1 hQ hQt (pn_retEarly_tight_sub _)).1
  | com p q ctx m m' hRed hSp hSq =>
      exact plain (fun N₁ N₂ h1 h2 => Or.inl (projection_completeness_red hDn hWFFn hM.1 hRed
        (fun _ _ _ _ _ hl => by cases hl)
        ⟨hSp.toA (tc ctx m p rfl), hSq.toA (tc ctx m q rfl)⟩ (by simp) h1 h2 hps))
  | sel p q l ctx m m' hRed hSp hSq =>
      exact plain (fun N₁ N₂ h1 h2 => Or.inl (projection_completeness_red hDn hWFFn hM.1 hRed
        (fun _ _ _ _ _ hl => by cases hl)
        ⟨hSp.toA (tc ctx m p rfl), hSq.toA (tc ctx m q rfl)⟩ (by simp) h1 h2 hps))
  | tau_norm p ctx m m' hRed =>
      refine plain (fun N₁ N₂ hN₁ hN₂ => Or.inr ⟨rfl, fun r => ?_⟩)
      cases h1 : N₁.lookup r with
      | none =>
          refine Or.inl ⟨rfl, ?_⟩
          rw [hN₂.lookup_none_iff]; exact (hN₁.lookup_none_iff r).mp h1
      | some P₁ =>
          obtain ⟨P₂, h2⟩ := hN₂.exists_lookup (hN₁.lookup_some h1).1
          exact Or.inr ⟨P₁, P₂, rfl, h2, projection_normal (by simp) hM.1
            (.step [] ctx m m' _ hRed (.base _ _)) (hN₁.lookup_some h1).2
            (hN₂.lookup_some h2).2 hDn hWFFn⟩


/-- **Weak simulation with one official term, handlers included, no side condition.**
A step `M → M'` of the official choreography is matched by `→τ* →μ` of the network (or by
nothing, for a `.norm` step), and the relation is re-established with the
spine-re-tightened *tight successor* `Mt`: `M'` itself, or — for a `retEarly` step whose
return annotation still mentions absent participants — `M'` with that annotation
erased at them (the type EPP reads off the bound term). -/
theorem global_simulation_tight (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M M' : Choreo.Choreo}
    {μ : Choreo.EvalLabel} {N : Network.Network}
    (hM : GOfficial F D Θ T ē M) (hR : GRel F D hWFF hWFD D_n Θ T ē M N)
    (hStep : Choreo.ChoreoStep F D [] M μ M') :
    ∃ Mt, TightSucc M M' Mt ∧
    GOfficial F D Θ T ē (Choreo.spineRetightAll Θ.toList Mt) ∧
    ((∃ N₂ N', Network.NetStepSilent_Star (projCEffSigs F) D_n N N₂ ∧
      Network.NetStep (projCEffSigs F) D_n N₂ μ.toNLabel N' ∧
      GRel F D hWFF hWFD D_n Θ T ē (Choreo.spineRetightAll Θ.toList Mt) N') ∨
    (μ = .tau ∧ GRel F D hWFF hWFD D_n Θ T ē (Choreo.spineRetightAll Θ.toList Mt) N)) := by
  obtain ⟨Mt, hS, hTt, hProj, hComp⟩ := tight_successor hDn hWFFn hM hStep
  exact ⟨Mt, hS, gsim_core hDn hWFFn hR hTt hProj hComp⟩

end GlobalSimTight

end Choreff

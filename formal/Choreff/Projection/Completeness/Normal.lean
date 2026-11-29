import Choreff.Projection.Completeness.Ctx
import Choreff.Projection.EvalCtxShift
import Choreff.Projection.Preservation

namespace Choreff

open Choreo (CExp ChoreoRed ChoreoNormStar pnCExp pnVal pnTy)
open Network (Exp Ty TypedN EffSig ProcDef WFProcDefs WFEffSigs)
open Prophecy (ProphecyRed ProphecyProcRed ProphecyProcRedStar)

-- A silent `ProcRed` under a network evaluation context is a prophecy step:
-- `compute` at the hole, then one `ProphecyProcRed.under` per frame.
theorem prophecy_of_procRed_under (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻) :
    ∀ (ℰ : Network.EvalCtx) {Γ : Network.TyCtx} {τ : Ty} {ē : EffSet} {R R' : Exp},
      TypedN 𝔽 𝔻 Θ Γ (ℰ.fill R) τ ē →
      Network.ProcRed 𝔽 𝔻 R .ε R' →
      ProphecyProcRed 𝔽 𝔻 Θ Γ τ ē (ℰ.fill R) (ℰ.fill R') := by
  intro ℰ
  induction ℰ using List.reverseRecOn with
  | nil =>
      intro Γ τ ē R R' hT hRed
      rw [Network.EvalCtx.fill_nil] at hT ⊢
      exact .step _ _ .hole τ ē (.hole _ τ ē) (by simpa [Network.Context.tyCtx] using hT)
        (.compute _ _ hRed)
  | append_singleton ℰ₀ ℱ' ih =>
      intro Γ τ ē R R' hT hRed
      simp only [Network.EvalCtx.fill_snoc] at hT ⊢
      obtain ⟨τ', ē', hEC, hInner⟩ :=
        Network.TypedN.decompose_fill 𝔽 𝔻 hWFF hWFD Θ Γ [ℱ'] τ ē _ hT
      exact ProphecyProcRed.under (O := .frame ℱ' .hole) hWFF hWFD
        (.frame Γ ℱ' .hole τ' τ' τ ē' ē' ē (.hole _ τ' ē') hEC)
        (by simpa [Network.Context.tyCtx] using ih hInner hRed)

theorem prophecy_of_procEpsStar (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {Γ : Network.TyCtx} {τ : Ty} {ē : EffSet} {X Y : Exp}
    (hX : TypedN 𝔽 𝔻 Θ Γ X τ ē) (h : Network.ProcEpsStar 𝔽 𝔻 X Y) :
    ProphecyProcRedStar 𝔽 𝔻 Θ Γ τ ē X Y := by
  induction h using Relation.ReflTransGen.head_induction_on generalizing τ ē with
  | refl => exact .refl
  | head hStep _ ih =>
      cases hStep with
      | step R0 R0' ℰ a hRed =>
          exact .head (prophecy_of_procRed_under hWFF hWFD ℰ hX hRed)
            (ih (Network.ProcStep.preservation 𝔽 𝔻 hWFF hWFD Θ Γ _ _ τ ē hX
              (.step R0 R0' ℰ .ε hRed)))

-- Erase a whole *list* of effects from a row at once.  `TypedC.effectErase_strong`
-- also rewrites the type, but under the same `pn` hypothesis
-- `typeEffectErase` puts it back, so the type is stable along the fold.

-- Same, but with `TypedC.effectErase_row`: no hypothesis on `τ` at all.
lemma effectErase_row_many {𝔽 : List Choreo.CEffSig} {𝔻 : List Choreo.CProcDef}
    (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻)
    {Γ : Choreo.TyCtx} (hΓ : Choreo.WFTyCtx Γ)
    {Θ : Choreo.PCtx} {M : Choreo.CExp} {τ : Choreo.Ty} {ē : EffSet}
    (effs : EffSet)
    (hPnM : ∀ e ∈ effs, Choreo.pnCExp Γ M ⊆ e.params.toFinset ∧
      Choreo.pnCExp Γ M ≠ e.params.toFinset)
    (hM : Choreo.TypedC 𝔽 𝔻 Θ Γ M τ ē) :
    ∃ ē' : EffSet, ē' ⊆ ē ∧ (∀ e ∈ effs, e ∉ ē') ∧
      Choreo.TypedC 𝔽 𝔻 Θ Γ M τ ē' := by
  induction effs using Finset.induction_on with
  | empty => exact ⟨ē, Finset.Subset.refl _, by simp, hM⟩
  | @insert e rest _ ih =>
      obtain ⟨ē', hsub, hnotin, hT⟩ := ih (fun x hx => hPnM x (by simp [hx]))
      have hE := Choreo.TypedC.effectErase_row (eff := e) hWFF hWFD hΓ hT (hPnM e (by simp))
      refine ⟨Choreo.eraseEffSet e ē', ?_, ?_, hE⟩
      · exact fun x hx => hsub (Finset.mem_of_mem_filter _ hx)
      · intro x hx hmem
        simp only [Choreo.eraseEffSet, Finset.mem_filter] at hmem
        rcases EffSet.mem_insert.mp hx with rfl | hx'
        · exact hmem.2 rfl
        · exact hnotin x hx' hmem.1

-- Two effects that project to the *same* local effect at `p` have the same
-- participant set.  Only the `params` component of `projEffect`'s result is
-- used, so this needs no reasoning about the generated effect *names*.
theorem projEffect_params_toFinset_eq {e e' x : Effect} {p : PName}
    (hNd : e.params.Nodup) (hNd' : e'.params.Nodup)
    (hsub : e.params.toFinset ⊆ e'.params.toFinset)
    (h : projEffect e p = some x) (h' : projEffect e' p = some x) :
    e.params.toFinset = e'.params.toFinset := by
  obtain ⟨i, hi, hxi⟩ := projEffect_eq_some_iff.mp h
  obtain ⟨j, hj, hxj⟩ := projEffect_eq_some_iff.mp h'
  obtain ⟨hilt, -, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
  obtain ⟨hjlt, -, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
  have hpar : e.params.eraseIdx i = e'.params.eraseIdx j := by
    rw [hxi] at hxj; simpa using congrArg Effect.params hxj
  have hlen : e.params.length = e'.params.length := by
    have := congrArg List.length hpar
    rw [List.length_eraseIdx, List.length_eraseIdx, if_pos hilt, if_pos hjlt] at this
    omega
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [List.toFinset_card_of_nodup hNd, List.toFinset_card_of_nodup hNd', hlen]

-- `ProphecyRed.commute`'s effect-based side condition, for the case the Choreo
-- frame is a handler and the answering context is a `let`.  Choreo's
-- `hNotHandle` says some `q ∈ H.eff.params` is outside `𝒜.pn`; the handle rule
-- types the body at `Θ = H.eff.params.toFinset`, so `pn(M₁) ⊆ H.eff.params` as
-- well — exactly `TypedC.effectErase_strong`'s hypotheses.  Erasing *every* effect
-- that projects to the handler's local effect (not just `H.eff`) avoids having
-- to know that `projEffect` is injective.
theorem commute_side_letA
    {𝔽 : List Choreo.CEffSig} {𝔻 : List Choreo.CProcDef}
    (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻)
    {p : PName} {Γ : Choreo.TyCtx} {Θ : Choreo.PCtx} {𝔻n : List ProcDef}
    (hΓ : Choreo.WFTyCtx Γ)
    (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    {t T : Choreo.Ty} {M₁ mbody : Choreo.CExp} {H : Choreo.CHandler}
    {ē : EffSet} {Hn : Network.Handler} {P1 : Exp}
    (hTyped : Choreo.TypedC 𝔽 𝔻 Θ Γ (.handle (.letIn t M₁ mbody) H) T ē)
    (hNotHandle : ¬(H.eff.params.toFinset ⊆ pnCExp Γ M₁))
    (hEffH : projEffect H.eff p = some Hn.eff)
    (h1 : ProjCExp 𝔽 𝔻 p Γ M₁ P1) :
    ∃ ē' : EffSet, ē' ⊆ projEffSet ē p ∧ Hn.eff ∉ ē' ∧
      Network.TypedN (projCEffSigs 𝔽) 𝔻n (Θ \ {p}) (projCtx Γ p) P1 (projTy t p) ē' := by
      -- the participant `q` that `hNotHandle` provides
      simp only [Finset.subset_iff, not_forall] at hNotHandle
      obtain ⟨q, hqIn, hqOut⟩ := hNotHandle
      -- the handled body, typed at Θ = H.eff.params.toFinset
      obtain ⟨-, ē₀, -, -, -, -, hEffSub, -, -, -, -, -, -, -, hNdH, -, -,
        hSubCont, hContΘ, -, -, hBody, -⟩ :=
        Choreo.TypedC.inv_handle hWFF hWFD hΓ hTyped
      obtain ⟨-, -, hm1, -⟩ := Choreo.TypedC.inv_letIn hWFF hWFD hΓ hBody
      have hPn1 := Choreo.TypedC.pn_subset_pctx hWFF hWFD hm1
      -- every effect of the row sits inside H.eff's participants
      have hRowSub : ∀ e ∈ insert H.eff ē₀, e.params.toFinset ⊆
          H.eff.params.toFinset := by
        intro e he x hx
        exact hPn1.2.2 ((Choreo.pnEffSet_mem_iff' _ x).mpr ⟨e, he, hx⟩)
      have hRowNd : ∀ e ∈ insert H.eff ē₀, e.params.Nodup := by
        intro e he
        rcases EffSet.mem_insert.mp he with rfl | he'
        · exact hNdH
        · exact hEffSub.2.2 e (hEffSub.2.1 he')
      -- the effects that collide with the handler's local effect
      set effs := (insert H.eff ē₀).filter
        (fun e => decide (projEffect e p = some Hn.eff)) with hEffs
      have hEffsMem : ∀ e ∈ effs, e ∈ insert H.eff ē₀ ∧
          projEffect e p = some Hn.eff := by
        intro e he
        simpa [hEffs] using he
      have hSame : ∀ e ∈ effs, e.params.toFinset = H.eff.params.toFinset := by
        intro e he
        obtain ⟨heMem, heProj⟩ := hEffsMem e he
        exact projEffect_params_toFinset_eq (hRowNd e heMem)
          (hRowNd _ EffSet.mem_insert_self) (hRowSub e heMem) heProj hEffH
      have hqInF : q ∈ H.eff.params.toFinset := hqIn
      obtain ⟨ē₁, hsub₁, hnot₁, hT₁⟩ :=
        effectErase_row_many hWFF hWFD hΓ effs
          (fun e he => ⟨(hSame e he) ▸ hPn1.1,
            fun hEq => hqOut (hEq ▸ ((hSame e he) ▸ hqInF))⟩)
          hm1
      -- `H.eff` itself is erased, so the surviving row sits in ē₀
      have hHeffEffs : H.eff ∈ effs := by
        simp [hEffs, hEffH]
      have hsubē : ē₁ ⊆ ē := by
        intro x hx
        rcases EffSet.mem_insert.mp (hsub₁ hx) with rfl | hx'
        · exact absurd hx (hnot₁ _ hHeffEffs)
        · exact hEffSub.2.1 hx'
      refine ⟨projEffSet ē₁ p, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨e, he, hpe⟩ := mem_projEffSet_iff.mp hx
        exact mem_projEffSet_iff.mpr ⟨e, hsubē he, hpe⟩
      · intro hx
        obtain ⟨e, he, hpe⟩ := mem_projEffSet_iff.mp hx
        refine hnot₁ e ?_ he
        simp [hEffs, hpe, hsub₁ he]
      · refine Network.TypedN.mono_pctx _ _ _ _ _ _ _ _
          (proj_type_preservation 𝔽 𝔻 hWFF hWFD hΓ 𝔻n hDn hT₁ p _ h1) ?_
        intro x hx
        simp only [Finset.mem_sdiff] at hx ⊢
        exact ⟨hContΘ (hSubCont hx.1), hx.2⟩

-- `ProphecyProcRed` is a *typed* relation, so the indices cannot be arbitrary:
-- `ProphecyProcRed.step` needs a `Network.TypedContext` and a `TypedN` for the
-- redex, and there is no way to produce those at an unrelated `τ_n | ē_n`.  The
-- indices `proj_type_preservation` gives `P` are the only ones that can work,
-- so the choreography's typing derivation is a hypothesis and they are pinned
-- to `(Θ \ {p}) ; projCtx Γ p ⊢ P : projTy T p | projEffSet ē p`.
theorem projection_normal_step (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻)
    (hΓ : Choreo.WFTyCtx Γ)
    (hTyped : Choreo.TypedC 𝔽 𝔻 Θ Γ M T ē)
    (hRed: ChoreoRed 𝔽 𝔻 Γ M .ε M')
    (hMProj: ProjCExp 𝔽 𝔻 p Γ M P)
    (hM'Proj: ProjCExp 𝔽 𝔻 p Γ M' P')
    (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    -- `Network.WFEffSigs (projCEffSigs 𝔽)` is the Nodup-ness of the *projected*
    -- effect-signature names (`mangle sig.name i`).  It is not
    -- derivable from `hWFF`: it needs a naming-hygiene fact about those generated
    -- names, so it is taken as a hypothesis here.
    (hWFFn : Network.WFEffSigs (projCEffSigs 𝔽)) :
    ProphecyProcRedStar (projCEffSigs 𝔽) 𝔻n (Θ \ {p}) (projCtx Γ p)
      (projTy T p) (projEffSet ē p) P P' := by
  -- `P` is well typed at exactly the indices the goal is stated at; that is what
  -- lets any of the cases below build a `ProphecyProcRed.step`.
  have hPty := proj_type_preservation 𝔽 𝔻 hWFF hWFD hΓ 𝔻n hDn hTyped p P hMProj
  -- one prophecy step at the top level (`O = •`)
  have hstep : ∀ {Q Q' : Exp},
      Network.TypedN (projCEffSigs 𝔽) 𝔻n (Θ \ {p}) (projCtx Γ p) Q (projTy T p)
        (projEffSet ē p) →
      ProphecyRed (projCEffSigs 𝔽) 𝔻n (Θ \ {p}) (projCtx Γ p) (projEffSet ē p) Q Q' →
      ProphecyProcRedStar (projCEffSigs 𝔽) 𝔻n (Θ \ {p}) (projCtx Γ p) (projTy T p)
        (projEffSet ē p) Q Q' := by
    intro Q Q' hQ hRedQ
    exact Relation.ReflTransGen.single
      (.step Q Q' .hole _ _ (.hole _ _ _)
        (by simpa [Network.Context.tyCtx] using hQ)
        (by simpa [Network.Context.tyCtx] using hRedQ))
  cases hRed with
  | app t body m =>
    -- M = (λ x:t. body) m  ↦  M' = let t = m in body.  Which of the six shapes
    -- arises is decided by the projection derivations, not by `by_cases`.
    cases hMProj with
    | app_bot _ _ _ _ Pm hpApp hLam hPm =>
        -- `p` is in neither the λ nor `m`, so `M'` can only project by
        -- `letIn_obs`, and the body's projection is `⊥` too.
        cases hM'Proj with
        | letIn_in _ _ _ _ P1 P2 hp _ _ =>
            exact absurd hp (by simp only [Choreo.pnVal, Finset.mem_union, not_or] at hpApp; tauto)
        | letIn_obs _ _ _ _ _ hp h2 =>
            have hb : Network.shiftExp 0 1 P' = .val .bot := by
              refine (ProjCExp.eq_bot_iff h2).mpr ?_
              simp only [Choreo.pnVal, Finset.mem_union, not_or] at hpApp
              tauto
            have hP2 : P' = .val .bot := by
              have hc := Network.subst_shift_cancel 0 Network.Val.bot P'
              rw [hb] at hc
              simpa [Network.substExp, Network.substVal] using hc.symm
            rw [hP2]
    | app_in _ _ _ vlam Pm hpApp hLam hPm =>
        cases hLam with
        | lam_in _ _ _ bodyP hpLam hbody =>
            cases hM'Proj with
            | letIn_in _ _ _ _ P1 P2 hp h1 h2 =>
                -- both sides are `(λ x:projTy t p. body_p) m_p`
                rw [ProjCExp.inj_eq hPm h1, ProjCExp.inj_eq hbody h2]
            | letIn_obs _ _ _ _ _ hp h2 =>
                -- `p ∉ pn(t) ∪ pn(m)`: the annotation and the argument are both
                -- `⊥` and the body ignores the binder, so one β step gets there.
                simp only [not_or] at hp
                have hPm' : Pm = .val .bot := (ProjCExp.eq_bot_iff hPm).mpr hp.2
                have hTb : projTy t p = .bot := projTy_bot_of_not_mem hp.1
                have hbodyEq : bodyP = Network.shiftExp 0 1 P' := ProjCExp.inj_eq hbody h2
                subst hPm'; subst hbodyEq
                rw [hTb]
                refine hstep (by rw [hTb] at hPty; exact hPty) (.compute _ _ ?_)
                have hBeta := Network.ProcRed.pApp (𝔽 := projCEffSigs 𝔽) (𝔻 := 𝔻n)
                  .bot (Network.shiftExp 0 1 P') .bot
                rwa [Network.subst_shift_cancel] at hBeta
        | lam_bot _ _ _ bodyP hpLam hbody =>
            -- the λ projects to `⊥`, so `p` must be in `m`; `M'` projects by
            -- `letIn_in` to `(λ x:⊥. ⊥) m_p` — a `bottom` step.
            simp only [not_or] at hpLam
            cases hM'Proj with
            | letIn_in _ _ _ _ P1 P2 hp h1 h2 =>
                have hTb : projTy t p = .bot := projTy_bot_of_not_mem hpLam.1
                have hP2 : P2 = .val .bot := by
                  rw [← ProjCExp.inj_eq hbody h2]
                  exact (ProjCExp.eq_bot_iff hbody).mpr hpLam.2
                rw [← ProjCExp.inj_eq hPm h1, hTb, hP2]
                exact hstep hPty (.bottom _)
            | letIn_obs _ _ _ _ _ hp h2 =>
                simp only [not_or] at hp
                refine absurd hpApp ?_
                simp only [Choreo.pnVal, Finset.mem_union, not_or]
                tauto
  | commute ℱ 𝒜 m hNotHandle =>
    -- M = ℱ[𝒜[m]]  ↦  M' = 𝒜[(shift ℱ)[m]].
    --
    -- `proj_frame` turns ℱ into a single `Network.Frame` `ℱn` that does not
    -- depend on the hole's contents, and `proj_ansCtx_pair_typed` turns 𝒜 into a
    -- `Network.DegenerateFrame` `B` (`lamapp` for `letA`, `select`/`offer` for `selA`).
    -- So `P = ℱn.fill (B.fill Pm)` and `P' = B.fill (nf'.fill Pm)`, which is
    -- exactly `ProphecyRed.commute` once `nf' = shiftFrame 0 B.binderCount ℱn`.
    --
    -- Splitting on 𝒜 first, because `selA` binds nothing (`binderCount = 0`),
    -- so there `nf' = ℱn` and no shift reasoning is needed at all.
    have hProjf := proj_frame hWFF hWFD hΓ (projCEffSigs 𝔽) 𝔻n hMProj
    obtain ⟨ℱn, hBh, hProjf⟩ := hProjf
    by_cases hpa : p ∈ 𝒜.pn Γ
    · -- `p` is blocked at the answering context: 𝒜 survives projection as `B`,
      -- and this is the `ProphecyRed.commute` step.
      by_cases hpm : p ∈ pnCExp (𝒜.binders ++ Γ) m
      · obtain ⟨Θ', T', ē', -, hTypedInner, -⟩ :=
          Choreo.TypedC.decompose_fill (ℰ := Choreo.EvalCtx.frame ℱ Choreo.EvalCtx.nil)
            hWFF hWFD hΓ (by simpa [Choreo.EvalCtx.fill] using hTyped)
        simp only [Choreo.EvalCtx.boundVariables, List.nil_append] at hTypedInner
        cases 𝒜 with
        | selA q r l =>
            -- 𝒜 binds nothing: the frame is unshifted and B is `select`/`offer`,
            -- so `commute`'s side condition is vacuous.
            simp only [Choreo.AnsCtx.binders, List.nil_append] at hpm
            simp only [Choreo.AnsCtx.pn, Finset.mem_insert, Finset.mem_singleton] at hpa
            have hfz : Choreo.shiftFrame 0 (Choreo.AnsCtx.binderCount (.selA q r l)) ℱ = ℱ := by
              cases ℱ <;>
                simp [Choreo.shiftFrame, Choreo.AnsCtx.binderCount, Choreo.shiftCExp_zero,
                  Choreo.shiftVal_zero, Choreo.shiftCHandler_zero]
            rw [hfz] at hM'Proj
            simp only [Choreo.AnsCtx.fill] at hMProj hM'Proj hTypedInner
            obtain ⟨-, -, hTypedm⟩ := Choreo.TypedC.inv_sel hTypedInner
            obtain ⟨nN, hnNProj, hEqIn, -⟩ :=
              hProjf (Choreo.CExp.select q r l m) P Θ' T' ē' hTypedInner hMProj
            have hPeq : P = ℱn.fill nN := hEqIn (by simp [pnCExp]; tauto)
            rw [hPeq] at hPty
            cases hnNProj with
            | select_sender _ _ _ _ Pm hpq hPm =>
                cases hM'Proj with
                | select_sender _ _ _ _ Q _ hQ =>
                    obtain ⟨Pm2, hPm2, hEq2, -⟩ := hProjf m Q Θ' T' ē' hTypedm hQ
                    obtain rfl : Pm2 = Pm := ProjCExp.inj_eq hPm2 hPm
                    rw [hPeq, hEq2 hpm]
                    refine hstep hPty ?_
                    have hc := ProphecyRed.commute (𝔽 := projCEffSigs 𝔽) (𝔻 := 𝔻n)
                      (Θ := Θ \ {p}) (Γ := projCtx Γ p) (ē := projEffSet ē p)
                      ℱn (Network.DegenerateFrame.select r l) Pm2
                      (by intro h _ _ _ hB; exact absurd hB (by simp))
                    simpa [Network.DegenerateFrame.fill, Network.DegenerateFrame.binderCount,
                      Network.shiftFrame_zero] using hc
                | select_receiver _ _ _ _ _ _ _ => exact absurd rfl hpq
                | select_obs _ _ _ _ _ _ hpq' _ _ => exact absurd rfl hpq'
            | select_receiver _ _ _ _ Pm hpq hPm =>
                cases hM'Proj with
                | select_receiver _ _ _ _ Q _ hQ =>
                    obtain ⟨Pm2, hPm2, hEq2, -⟩ := hProjf m Q Θ' T' ē' hTypedm hQ
                    obtain rfl : Pm2 = Pm := ProjCExp.inj_eq hPm2 hPm
                    rw [hPeq, hEq2 hpm]
                    refine hstep hPty ?_
                    have hc := ProphecyRed.commute (𝔽 := projCEffSigs 𝔽) (𝔻 := 𝔻n)
                      (Θ := Θ \ {p}) (Γ := projCtx Γ p) (ē := projEffSet ē p)
                      ℱn (Network.DegenerateFrame.offer q l) Pm2
                      (by intro h _ _ _ hB; exact absurd hB (by simp))
                    simpa [Network.DegenerateFrame.fill, Network.DegenerateFrame.binderCount,
                      Network.shiftFrame_zero] using hc
                | select_sender _ _ _ _ _ _ _ => exact absurd rfl hpq
                | select_obs _ _ _ _ _ _ _ hpq' _ => exact absurd rfl hpq'
            | select_obs _ _ _ _ _ _ hpq hpr _ =>
                -- `p` is neither endpoint, contradicting `p ∈ 𝒜.pn`
                rcases hpa with rfl | rfl
                · exact absurd rfl hpq
                · exact absurd rfl hpr
        | letA t M₁ =>
            -- 𝒜 = `let t = M₁ in •`, which projects to the `lamapp` degenerate
            -- frame; the frame moves under one binder, so `proj_frame_shift`
            -- is what identifies the inner network frame as `shiftFrame 0 1 ℱn`.
            simp only [Choreo.AnsCtx.binders, List.singleton_append] at hpm
            simp only [Choreo.AnsCtx.pn, Finset.mem_union] at hpa
            simp only [Choreo.AnsCtx.fill] at hTypedInner
            obtain ⟨nN, hnNProj, hEqIn, -⟩ :=
              hProjf (Choreo.CExp.letIn t M₁ m) P Θ' T' ē' hTypedInner hMProj
            have hpBig : p ∈ pnCExp Γ (Choreo.CExp.letIn t M₁ m) := by
              simp only [pnCExp, Finset.mem_union]; tauto
            have hPeq : P = ℱn.fill nN := hEqIn hpBig
            have hnNProj' := hnNProj
            cases hnNProj with
            | letIn_obs _ _ _ _ _ hp _ =>
                exact absurd hpa (by simpa only [Finset.mem_union] using hp)
            | letIn_in _ _ _ _ P1 Pm hp h1 h2 =>
                cases hM'Proj with
                | letIn_obs _ _ _ _ _ hp' _ =>
                    exact absurd hpa (by simpa only [Finset.mem_union] using hp')
                | letIn_in _ _ _ _ P1' Q hp' h1' h2' =>
                    obtain rfl : P1' = P1 := ProjCExp.inj_eq h1' h1
                    obtain ⟨ℱn₀, hPeqIn, -, hQeqIn, -, hHandleId⟩ :=
                      proj_frame_shift (Δ := [t]) (projCEffSigs 𝔽) 𝔻n hnNProj'
                        hMProj h2 (by simpa using h2')
                    have hPeq₀ := hPeqIn hpBig
                    have hQeq := hQeqIn hpm
                    rw [hPeq₀, hQeq]
                    refine hstep (by rw [hPeq₀] at hPty; exact hPty) ?_
                    have hc := ProphecyRed.commute (𝔽 := projCEffSigs 𝔽) (𝔻 := 𝔻n)
                      (Θ := Θ \ {p}) (Γ := projCtx Γ p) (ē := projEffSet ē p)
                      ℱn₀ (Network.DegenerateFrame.lamapp (projTy t p) P1') Pm ?_
                    · simpa [Network.DegenerateFrame.fill, Network.DegenerateFrame.binderCount] using hc
                    · -- `commute`'s effect-based side condition (see
                      -- `commute_side_letA`)
                      rintro Hn hEqFrame t' Q' hB
                      simp only [Network.DegenerateFrame.lamapp.injEq] at hB
                      obtain ⟨rfl, rfl⟩ := hB
                      obtain ⟨H, rfl, hpH, hEffH⟩ := hHandleId Hn hEqFrame
                      refine commute_side_letA hWFF hWFD hΓ hDn hTyped ?_ hEffH h1
                      simp only [not_exists, not_and, Choreo.Frame.handle.injEq] at hNotHandle
                      exact fun hc => hNotHandle H rfl
                        (hc.trans Finset.subset_union_right)
      · -- `m` projects to ⊥, so `proj_frame_shift` only gives silent steps:
        -- commute first, then replay those steps under the degenerate frame.
        obtain ⟨Θ', T', ē', -, hTypedInner, -⟩ :=
          Choreo.TypedC.decompose_fill (ℰ := Choreo.EvalCtx.frame ℱ Choreo.EvalCtx.nil)
            hWFF hWFD hΓ (by simpa [Choreo.EvalCtx.fill] using hTyped)
        simp only [Choreo.EvalCtx.boundVariables, List.nil_append] at hTypedInner
        have hWFDn := proj_wfProcDefs hWFF hWFD hDn
        cases 𝒜 with
        | selA q r l =>
            simp only [Choreo.AnsCtx.binders, List.nil_append] at hpm
            simp only [Choreo.AnsCtx.pn, Finset.mem_insert, Finset.mem_singleton] at hpa
            have hfz0 : Choreo.shiftFrame 0 0 ℱ = ℱ := by
              cases ℱ <;>
                simp [Choreo.shiftFrame, Choreo.shiftCExp_zero,
                  Choreo.shiftVal_zero, Choreo.shiftCHandler_zero]
            simp only [Choreo.AnsCtx.fill, Choreo.AnsCtx.binderCount, hfz0] at hMProj hM'Proj hTypedInner
            obtain ⟨nN, hnNProj, hEqIn, -⟩ :=
              hProjf (Choreo.CExp.select q r l m) P Θ' T' ē' hTypedInner hMProj
            have hpBig : p ∈ pnCExp Γ (Choreo.CExp.select q r l m) := by
              simp only [pnCExp, Finset.mem_union, Finset.mem_insert,
                Finset.mem_singleton]; tauto
            have hPeq : P = ℱn.fill nN := hEqIn hpBig
            have hnNProj' := hnNProj
            cases hnNProj with
            | select_sender _ _ _ _ Pm hpq hPm =>
                cases hM'Proj with
                | select_sender _ _ _ _ Q _ hQ =>
                    obtain ⟨ℱn₀, hPeqIn, -, -, hSteps, -⟩ :=
                      proj_frame_shift (Δ := []) (projCEffSigs 𝔽) 𝔻n hnNProj'
                        hMProj (by simpa using hPm)
                        (by rw [show Choreo.shiftFrame 0 ([] : List Choreo.Ty).length ℱ = ℱ from
                              by simpa using hfz0]; simpa using hQ)
                    have hPeq₀ := hPeqIn hpBig
                    rw [hPeq₀] at hPty
                    have hc := ProphecyRed.commute (𝔽 := projCEffSigs 𝔽) (𝔻 := 𝔻n)
                      (Θ := Θ \ {p}) (Γ := projCtx Γ p) (ē := projEffSet ē p)
                      ℱn₀ (Network.DegenerateFrame.select r l) Pm
                      (by intro h _ _ _ hB; exact absurd hB (by simp))
                    simp only [Network.DegenerateFrame.fill, Network.DegenerateFrame.binderCount,
                      Network.shiftFrame_zero] at hc
                    have hSilent : Network.ProcEpsStar (projCEffSigs 𝔽) 𝔻n (ℱn₀.fill Pm) Q := by
                      have := hSteps (by simpa using hpm)
                      simpa [Network.shiftFrame_zero] using this
                    have hMid := prophecyRed_preservation hWFFn hWFDn hPty hc
                    obtain ⟨hrΘ, hFiller⟩ :=
                      Network.TypedN.inv_choose _ _ r l _ _ _ hMid
                    rw [hPeq₀]
                    refine (hstep hPty hc).trans ?_
                    have hUnder := ProphecyProcRedStar.under hWFFn hWFDn
                      (O := .degFrame (Network.DegenerateFrame.select r l) .hole)
                      (.dfSelect _ r l .hole _ _ _ _ hrΘ (.hole _ _ _))
                      (by simpa [Network.Context.tyCtx] using
                        prophecy_of_procEpsStar hWFFn hWFDn hFiller hSilent)
                    simpa [Network.Context.fill, Network.DegenerateFrame.fill] using hUnder
                | select_receiver _ _ _ _ _ _ _ => exact absurd rfl hpq
                | select_obs _ _ _ _ _ _ hpq' _ _ => exact absurd rfl hpq'
            | select_receiver _ _ _ _ Pm hpq hPm =>
                cases hM'Proj with
                | select_receiver _ _ _ _ Q _ hQ =>
                    obtain ⟨ℱn₀, hPeqIn, -, -, hSteps, -⟩ :=
                      proj_frame_shift (Δ := []) (projCEffSigs 𝔽) 𝔻n hnNProj'
                        hMProj (by simpa using hPm)
                        (by rw [show Choreo.shiftFrame 0 ([] : List Choreo.Ty).length ℱ = ℱ from
                              by simpa using hfz0]; simpa using hQ)
                    have hPeq₀ := hPeqIn hpBig
                    rw [hPeq₀] at hPty
                    have hc := ProphecyRed.commute (𝔽 := projCEffSigs 𝔽) (𝔻 := 𝔻n)
                      (Θ := Θ \ {p}) (Γ := projCtx Γ p) (ē := projEffSet ē p)
                      ℱn₀ (Network.DegenerateFrame.offer q l) Pm
                      (by intro h _ _ _ hB; exact absurd hB (by simp))
                    simp only [Network.DegenerateFrame.fill, Network.DegenerateFrame.binderCount,
                      Network.shiftFrame_zero] at hc
                    have hSilent : Network.ProcEpsStar (projCEffSigs 𝔽) 𝔻n (ℱn₀.fill Pm) Q := by
                      have := hSteps (by simpa using hpm)
                      simpa [Network.shiftFrame_zero] using this
                    have hMid := prophecyRed_preservation hWFFn hWFDn hPty hc
                    obtain ⟨hqΘ, -, hBrs⟩ :=
                      Network.TypedN.inv_offer _ _ _ _ q _ _ _ hMid
                    have hFiller := hBrs l (ℱn₀.fill Pm) (by simp)
                    rw [hPeq₀]
                    refine (hstep hPty hc).trans ?_
                    have hUnder := ProphecyProcRedStar.under hWFFn hWFDn
                      (O := .degFrame (Network.DegenerateFrame.offer q l) .hole)
                      (.dfOffer _ q l .hole _ _ _ _ hqΘ (.hole _ _ _))
                      (by simpa [Network.Context.tyCtx] using
                        prophecy_of_procEpsStar hWFFn hWFDn hFiller hSilent)
                    simpa [Network.Context.fill, Network.DegenerateFrame.fill] using hUnder
                | select_sender _ _ _ _ _ _ _ => exact absurd rfl hpq
                | select_obs _ _ _ _ _ _ _ hpq' _ => exact absurd rfl hpq'
            | select_obs _ _ _ _ _ _ hpq hpr _ =>
                rcases hpa with rfl | rfl
                · exact absurd rfl hpq
                · exact absurd rfl hpr
        | letA t M₁ =>
            simp only [Choreo.AnsCtx.binders, List.singleton_append] at hpm
            simp only [Choreo.AnsCtx.pn, Finset.mem_union] at hpa
            simp only [Choreo.AnsCtx.fill] at hTypedInner
            obtain ⟨nN, hnNProj, hEqIn, -⟩ :=
              hProjf (Choreo.CExp.letIn t M₁ m) P Θ' T' ē' hTypedInner hMProj
            have hpBig : p ∈ pnCExp Γ (Choreo.CExp.letIn t M₁ m) := by
              simp only [pnCExp, Finset.mem_union]; tauto
            have hPeq : P = ℱn.fill nN := hEqIn hpBig
            have hnNProj' := hnNProj
            cases hnNProj with
            | letIn_obs _ _ _ _ _ hp _ =>
                exact absurd hpa (by simpa only [Finset.mem_union] using hp)
            | letIn_in _ _ _ _ P1 Pm hp h1 h2 =>
                cases hM'Proj with
                | letIn_obs _ _ _ _ _ hp' _ =>
                    exact absurd hpa (by simpa only [Finset.mem_union] using hp')
                | letIn_in _ _ _ _ P1' Q hp' h1' h2' =>
                    obtain rfl : P1' = P1 := ProjCExp.inj_eq h1' h1
                    obtain ⟨ℱn₀, hPeqIn, -, -, hSteps, hHandleId⟩ :=
                      proj_frame_shift (Δ := [t]) (projCEffSigs 𝔽) 𝔻n hnNProj'
                        hMProj h2 (by simpa using h2')
                    have hPeq₀ := hPeqIn hpBig
                    have hSilent : Network.ProcEpsStar (projCEffSigs 𝔽) 𝔻n
                        ((Network.shiftFrame 0 1 ℱn₀).fill Pm) Q := by
                      have hs := hSteps (by simpa using hpm)
                      simpa using hs
                    rw [hPeq₀] at hPty
                    have hSide : ∀ (Hn : Network.Handler), ℱn₀ = Network.Frame.handle Hn →
                        ∀ (t'' : Ty) (Q'' : Exp),
                          Network.DegenerateFrame.lamapp (projTy t p) P1'
                            = Network.DegenerateFrame.lamapp t'' Q'' →
                          ∃ ē₂, ē₂ ⊆ projEffSet ē p ∧ Hn.eff ∉ ē₂ ∧
                            Network.TypedN (projCEffSigs 𝔽) 𝔻n (Θ \ {p}) (projCtx Γ p)
                              Q'' t'' ē₂ := by
                      rintro Hn hEqFrame t'' Q'' hB
                      simp only [Network.DegenerateFrame.lamapp.injEq] at hB
                      obtain ⟨rfl, rfl⟩ := hB
                      obtain ⟨H, rfl, hpH, hEffH⟩ := hHandleId Hn hEqFrame
                      refine commute_side_letA hWFF hWFD hΓ hDn hTyped ?_ hEffH h1
                      simp only [not_exists, not_and, Choreo.Frame.handle.injEq] at hNotHandle
                      exact fun hc => hNotHandle H rfl
                        (hc.trans Finset.subset_union_right)
                    have hc := ProphecyRed.commute (𝔽 := projCEffSigs 𝔽) (𝔻 := 𝔻n)
                      (Θ := Θ \ {p}) (Γ := projCtx Γ p) (ē := projEffSet ē p)
                      ℱn₀ (Network.DegenerateFrame.lamapp (projTy t p) P1') Pm hSide
                    simp only [Network.DegenerateFrame.fill, Network.DegenerateFrame.binderCount] at hc
                    have hMid := prophecyRed_preservation hWFFn hWFDn hPty hc
                    -- split the commute target so the silent steps can run under
                    -- the λ
                    obtain ⟨t₀, hLam, hP1ty⟩ :=
                      Network.TypedN.inv_app_val _ _ hWFFn hWFDn _ _ _ _ _ _ hMid
                    obtain ⟨ēb, τb, hSubArrow, hX⟩ :=
                      Network.TypedN.inv_lam _ _ _ _ _ _ _ _ hLam
                    obtain ⟨t2, e2, t2', hArrEq, hDom, hCod, hEff⟩ :=
                      Network.TySub.inv_arrow_left hSubArrow
                    simp only [Ty.arrow.injEq] at hArrEq
                    obtain ⟨rfl, rfl, rfl⟩ := hArrEq
                    have hX' : Network.TypedN (projCEffSigs 𝔽) 𝔻n (Θ \ {p})
                        (projTy t p :: projCtx Γ p) _ (projTy T p) (projEffSet ē p) :=
                      .sub _ _ _ _ _ _ _ hX hCod hEff
                    have hP1ty' : Network.TypedN (projCEffSigs 𝔽) 𝔻n (Θ \ {p})
                        (projCtx Γ p) P1' (projTy t p) (projEffSet ē p) :=
                      .sub _ _ _ _ _ _ _ hP1ty hDom
                        ⟨EffSet.subset_refl _,
                          (Network.TypedN.pn_subset_pctx _ _ hWFFn hWFDn _ _ _ _ _ hPty).2⟩
                    have hPnArrow : Network.pnTy
                        (.arrow (projTy t p) (projEffSet ē p) (projTy T p)) ⊆ Θ \ {p} := by
                      have h₁ := Network.TypedN.pn_subset_pctx _ _ hWFFn hWFDn _ _ _ _ _ hP1ty'
                      have h₂ := Network.TypedN.pn_subset_pctx _ _ hWFFn hWFDn _ _ _ _ _ hPty
                      simp only [Network.pnTy]
                      exact Finset.union_subset (Finset.union_subset h₁.1 h₂.1) h₁.2
                    rw [hPeq₀]
                    refine (hstep hPty hc).trans ?_
                    have hUnder := ProphecyProcRedStar.under hWFFn hWFDn
                      (O := .degFrame (Network.DegenerateFrame.lamapp (projTy t p) P1') .hole)
                      (.dfLamapp _ (projTy t p) P1' .hole _ _ _ _ (.hole _ _ _) hP1ty' hPnArrow)
                      (by simpa [Network.Context.tyCtx] using
                        prophecy_of_procEpsStar hWFFn hWFDn hX' hSilent)
                    simpa [Network.Context.fill, Network.DegenerateFrame.fill] using hUnder
    · -- 𝒜 projects away for `p` (`proj_ansCtx_out`), so the commute is
      -- invisible: `P = P'`.
      by_cases hpm : p ∈ pnCExp (𝒜.binders ++ Γ) m
      · obtain ⟨Θ', T', ē', -, hTypedInner, -⟩ :=
          Choreo.TypedC.decompose_fill (ℰ := Choreo.EvalCtx.frame ℱ Choreo.EvalCtx.nil)
            hWFF hWFD hΓ (by simpa [Choreo.EvalCtx.fill] using hTyped)
        simp only [Choreo.EvalCtx.boundVariables, List.nil_append] at hTypedInner
        have hbLen : 𝒜.binders.length = 𝒜.binderCount := by
          cases 𝒜 <;> rfl
        have hpBig : p ∈ pnCExp Γ (𝒜.fill m) := by
          cases 𝒜 <;> simp only [Choreo.AnsCtx.binders, pnCExp,
            Finset.mem_union, List.nil_append, List.singleton_append] at hpm ⊢ <;> tauto
        obtain ⟨nN, hnN, hEqIn, -⟩ := hProjf (𝒜.fill m) P Θ' T' ē' hTypedInner hMProj
        have hOutM := proj_ansCtx_out 𝔽 𝔻 Γ p 𝒜 hpa hnN
        have hOutM' := proj_ansCtx_out 𝔽 𝔻 Γ p 𝒜 hpa hM'Proj
        rw [← hbLen] at hOutM hOutM'
        obtain ⟨ℱn₀, hPIn, -, hP'In, -, -⟩ :=
          proj_frame_shift (Δ := 𝒜.binders) (projCEffSigs 𝔽) 𝔻n hnN hMProj
            hOutM hOutM'
        have hP := hPIn hpBig
        have hP' := hP'In hpm
        rw [← Network.shiftExp_frame_fill, ← hP] at hP'
        -- shifting is injective, so the two projections agree
        have hEq : P' = P := by
          revert hP'
          cases 𝒜 <;>
            simp only [Choreo.AnsCtx.binders, List.length_cons, List.length_nil,
              Nat.zero_add, Network.shiftExp_zero]
          · intro h
            have := congrArg (Network.substExp 0 Network.Val.bot) h
            rwa [Network.subst_shift_cancel, Network.subst_shift_cancel] at this
          · exact fun h => h
        rw [hEq]
      · -- Neither 𝒜 nor `m` mentions `p`, so 𝒜 projects away and the frame's
        -- own projection is the same on both sides up to the shift: `P = P'`.
        have hbLen : 𝒜.binders.length = 𝒜.binderCount := by cases 𝒜 <;> rfl
        have hpAfill : p ∉ pnCExp Γ (𝒜.fill m) := by
          cases 𝒜 <;>
            simp only [Choreo.AnsCtx.binders, Choreo.AnsCtx.pn,
              pnCExp, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
              List.nil_append, List.singleton_append, not_or] at hpa hpm ⊢ <;> tauto
        have hOutM' := proj_ansCtx_out 𝔽 𝔻 Γ p 𝒜 hpa hM'Proj
        rw [← hbLen] at hOutM'
        have hEqShift :=
          proj_frame_shift_bot (Δ := 𝒜.binders) hpAfill hpm hMProj hOutM'
        have hEq : P' = P := by
          revert hEqShift
          cases 𝒜 <;>
            simp only [Choreo.AnsCtx.binders, List.length_cons, List.length_nil,
              Nat.zero_add, Network.shiftExp_zero]
          · intro h
            have := congrArg (Network.substExp 0 Network.Val.bot) h
            rwa [Network.subst_shift_cancel, Network.subst_shift_cancel] at this
          · exact fun h => h
        rw [hEq]

-- Step congruence: a step at the hole of any evaluation context is matched by
-- prophecy steps on the projections, provided `p` occurs in the redex (otherwise
-- the two projections coincide, `proj_evalCtx_modularity`) and the redex's own
-- projections are related (`hBase`, at the hole's pinned indices).  Any label:
-- `HoleTyped` is what keeps the after-step term typed at the same indices.
--
-- Layer by layer from the outside, at indices pinned to the projected Choreo
-- typings (see `Projection/Completeness/Ctx.lean` for why `RedStarAt` cannot be used):
-- * a frame projects to a typed network frame (`proj_frame_pair_typed`), lifted
--   by `under`; if `p` leaves the hole, `proj_frame`'s silent steps follow;
-- * a kept answering context projects to a typed degenerate frame
--   (`proj_ansCtx_pair_typed`), lifted by `under`;
-- * a dropped one only shifts, under a `⊥` binder (`prophecyStar_unshiftBot`).
theorem proj_ctx_lift_star_of_holeTyped
    {𝔽 : List Choreo.CEffSig} {𝔻 : List Choreo.CProcDef}
    (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻)
    {p : PName} {𝔻n : List ProcDef}
    (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hWFFn : Network.WFEffSigs (projCEffSigs 𝔽)) (ℰ : Choreo.EvalCtx) :
    ∀ {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} {T : Choreo.Ty} {ē : EffSet}
      {M₀ M₀' : CExp} {P P' : Exp},
      (Choreo.WFTyCtx Γ) →
      Choreo.TypedC 𝔽 𝔻 Θ Γ (ℰ.fill M₀) T ē →
      Choreo.HoleTyped 𝔽 𝔻 (ℰ.boundVariables ++ Γ) M₀ M₀' →
      p ∈ pnCExp (ℰ.boundVariables ++ Γ) M₀ →
      (∀ {Θ' : Choreo.PCtx} {T' : Choreo.Ty} {ē' : EffSet} {Q Q' : Exp},
        (Choreo.WFTyCtx (ℰ.boundVariables ++ Γ)) →
        Choreo.TypedC 𝔽 𝔻 Θ' (ℰ.boundVariables ++ Γ) M₀ T' ē' →
        ProjCExp 𝔽 𝔻 p (ℰ.boundVariables ++ Γ) M₀ Q →
        ProjCExp 𝔽 𝔻 p (ℰ.boundVariables ++ Γ) M₀' Q' →
        ProphecyProcRedStar (projCEffSigs 𝔽) 𝔻n (Θ' \ {p})
          (projCtx (ℰ.boundVariables ++ Γ) p) (projTy T' p) (projEffSet ē' p) Q Q') →
      ProjCExp 𝔽 𝔻 p Γ (ℰ.fill M₀) P →
      ProjCExp 𝔽 𝔻 p Γ (ℰ.fill M₀') P' →
      ProphecyProcRedStar (projCEffSigs 𝔽) 𝔻n (Θ \ {p}) (projCtx Γ p)
        (projTy T p) (projEffSet ē p) P P' := by
  have hWFDn := proj_wfProcDefs hWFF hWFD hDn
  induction ℰ with
  | nil =>
      intro Θ Γ T ē M₀ M₀' P P' hΓ hT _ _ hBase hP hP'
      simp only [Choreo.EvalCtx.fill, Choreo.EvalCtx.boundVariables, List.nil_append]
        at hT hP hP' hBase
      exact hBase hΓ hT hP hP'
  | frame ℱ rest ih =>
      intro Θ Γ T ē M₀ M₀' P P' hΓ hT hRed hpm hBase hP hP'
      simp only [Choreo.EvalCtx.fill, Choreo.EvalCtx.boundVariables] at hT hRed hpm hP hP' hBase
      -- the hole's contents on both sides, and their projections
      obtain ⟨Θ₁, T₁, ē₁, -, hTin, -⟩ :=
        Choreo.TypedC.decompose_fill (ℰ := .frame ℱ .nil) hWFF hWFD hΓ
          (by simpa [Choreo.EvalCtx.fill] using hT)
      simp only [Choreo.EvalCtx.boundVariables, List.nil_append] at hTin
      have hTin' := Choreo.fill_holeTyped hWFF hWFD hΓ rest hTin hRed
      obtain ⟨nN, hN⟩ := proj_frame_hole hWFF hWFD hΓ ℱ hTin hP
      obtain ⟨nN', hN'⟩ := proj_frame_hole hWFF hWFD hΓ ℱ hTin' hP'
      have hpN : p ∈ pnCExp Γ (rest.fill M₀) := (Choreo.evalCtx_fill_pn Γ rest M₀).2.2 hpm
      obtain ⟨ℱn, T', ē', hTN, hEC, rfl, hSil⟩ :=
        proj_frame_pair_typed hWFF hWFD hΓ hDn hWFFn hT hpN hP hP' hN hN'
      have hIn := ih hΓ hTN hRed hpm hBase hN hN'
      have hU := ProphecyProcRedStar.under hWFFn hWFDn (.frame ℱn .hole)
        (.frame _ ℱn .hole _ _ _ _ _ _ (.hole _ _ _) hEC)
        (by simpa [Network.Context.tyCtx] using hIn)
      simp only [Network.Context.fill] at hU
      have hPT := proj_type_preservation 𝔽 𝔻 hWFF hWFD hΓ 𝔻n hDn hT p _ hP
      exact hU.trans (prophecy_of_procEpsStar hWFFn hWFDn
        (preservation_prophecy_star hWFFn hWFDn hU hPT) hSil)
  | ans 𝒜 rest ih =>
      intro Θ Γ T ē M₀ M₀' P P' hΓ hT hRed hpm hBase hP hP'
      have hbv : (Choreo.EvalCtx.ans 𝒜 rest).boundVariables
          = rest.boundVariables ++ 𝒜.binders := by
        cases 𝒜 <;> simp [Choreo.EvalCtx.boundVariables, Choreo.AnsCtx.binders]
      simp only [Choreo.EvalCtx.fill] at hT hP hP'
      rw [hbv, List.append_assoc] at hRed hpm hBase
      obtain ⟨nN, hN⟩ := proj_ans_body 𝒜 hP
      obtain ⟨nN', hN'⟩ := proj_ans_body 𝒜 hP'
      by_cases hpa : p ∈ 𝒜.pn Γ
      · -- 𝒜 survives projection as a degenerate frame
        obtain ⟨B, hTN, hNdb, hCtx, hTyEq, rfl, rfl⟩ :=
          proj_ansCtx_pair_typed hWFF hWFD hΓ hDn hWFFn hT hpa hP hP' hN hN'
        have hΓ' : Choreo.WFTyCtx (𝒜.binders ++ Γ) := Choreo.WFTyCtx.append hNdb hΓ
        have hIn := ih hΓ' hTN hRed hpm hBase hN hN'
        rw [← hTyEq] at hIn
        simpa [Network.Context.fill] using
          ProphecyProcRedStar.under hWFFn hWFDn (.degFrame B .hole) hCtx hIn
      · -- 𝒜 projects away: the hole's projections are the outer ones, shifted
        have hOut := proj_ansCtx_out 𝔽 𝔻 Γ p 𝒜 hpa hP
        have hOut' := proj_ansCtx_out 𝔽 𝔻 Γ p 𝒜 hpa hP'
        cases 𝒜 with
        | letA t M₁ =>
            simp only [Choreo.AnsCtx.fill, Choreo.AnsCtx.binders, Choreo.AnsCtx.binderCount,
              Choreo.AnsCtx.pn, Finset.mem_union, not_or, List.singleton_append]
              at hT hpa hOut hOut' hRed hpm hBase
            obtain ⟨-, hNdt, -, hTN⟩ := Choreo.TypedC.inv_letIn hWFF hWFD hΓ hT
            have hΓ' : Choreo.WFTyCtx (t :: Γ) := hΓ.cons hNdt
            have hIn := ih hΓ' hTN hRed hpm hBase hOut hOut'
            simp only [projCtx, List.map_cons, projTy_bot_of_not_mem hpa.1] at hIn
            exact prophecyStar_unshiftBot hWFDn (by simpa [projCtx] using hIn)
        | selA q r l =>
            simp only [Choreo.AnsCtx.fill, Choreo.AnsCtx.binders, Choreo.AnsCtx.binderCount,
              List.nil_append, Network.shiftExp_zero] at hT hOut hOut' hRed hpm hBase
            obtain ⟨-, -, hTN⟩ := Choreo.TypedC.inv_sel hT
            exact ih hΓ hTN hRed hpm hBase hOut hOut'

theorem proj_ctx_lift_star
    {𝔽 : List Choreo.CEffSig} {𝔻 : List Choreo.CProcDef}
    (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻)
    {p : PName} {𝔻n : List ProcDef}
    (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hWFFn : Network.WFEffSigs (projCEffSigs 𝔽)) (ℰ : Choreo.EvalCtx) :
    ∀ {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} {T : Choreo.Ty} {ē : EffSet}
      {M₀ M₀' : CExp} {P P' : Exp} {a : Choreo.CAction},
      (Choreo.WFTyCtx Γ) →
      Choreo.TypedC 𝔽 𝔻 Θ Γ (ℰ.fill M₀) T ē →
      ChoreoRed 𝔽 𝔻 (ℰ.boundVariables ++ Γ) M₀ a M₀' →
      p ∈ pnCExp (ℰ.boundVariables ++ Γ) M₀ →
      (∀ {Θ' : Choreo.PCtx} {T' : Choreo.Ty} {ē' : EffSet} {Q Q' : Exp},
        (Choreo.WFTyCtx (ℰ.boundVariables ++ Γ)) →
        Choreo.TypedC 𝔽 𝔻 Θ' (ℰ.boundVariables ++ Γ) M₀ T' ē' →
        ProjCExp 𝔽 𝔻 p (ℰ.boundVariables ++ Γ) M₀ Q →
        ProjCExp 𝔽 𝔻 p (ℰ.boundVariables ++ Γ) M₀' Q' →
        ProphecyProcRedStar (projCEffSigs 𝔽) 𝔻n (Θ' \ {p})
          (projCtx (ℰ.boundVariables ++ Γ) p) (projTy T' p) (projEffSet ē' p) Q Q') →
      ProjCExp 𝔽 𝔻 p Γ (ℰ.fill M₀) P →
      ProjCExp 𝔽 𝔻 p Γ (ℰ.fill M₀') P' →
      ProphecyProcRedStar (projCEffSigs 𝔽) 𝔻n (Θ \ {p}) (projCtx Γ p)
        (projTy T p) (projEffSet ē p) P P' :=
  fun hΓ hT hRed hpm hBase hP hP' =>
    proj_ctx_lift_star_of_holeTyped hWFF hWFD hDn hWFFn ℰ hΓ hT (Choreo.HoleTyped.ofRed hWFF hWFD hRed) hpm hBase hP hP'

-- `.ε` step congruence: the `.ε` instance of `proj_ctx_lift_star`, with
-- `projection_normal_step` at the hole.
theorem projection_normal_ctx
    {𝔽 : List Choreo.CEffSig} {𝔻 : List Choreo.CProcDef}
    (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻)
    {p : PName} {𝔻n : List ProcDef}
    (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hWFFn : Network.WFEffSigs (projCEffSigs 𝔽)) (ℰ : Choreo.EvalCtx) :
    ∀ {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} {T : Choreo.Ty} {ē : EffSet}
      {M₀ M₀' : CExp} {P P' : Exp},
      (Choreo.WFTyCtx Γ) →
      Choreo.TypedC 𝔽 𝔻 Θ Γ (ℰ.fill M₀) T ē →
      ChoreoRed 𝔽 𝔻 (ℰ.boundVariables ++ Γ) M₀ .ε M₀' →
      p ∈ pnCExp (ℰ.boundVariables ++ Γ) M₀ →
      ProjCExp 𝔽 𝔻 p Γ (ℰ.fill M₀) P →
      ProjCExp 𝔽 𝔻 p Γ (ℰ.fill M₀') P' →
      ProphecyProcRedStar (projCEffSigs 𝔽) 𝔻n (Θ \ {p}) (projCtx Γ p)
        (projTy T p) (projEffSet ē p) P P' :=
  fun hΓ hT hRed hpm hP hP' =>
    proj_ctx_lift_star hWFF hWFD hDn hWFFn ℰ hΓ hT hRed hpm
      (fun hΓ' hT' hQ hQ' => projection_normal_step hWFF hWFD hΓ' hT' hRed hQ hQ' hDn hWFFn) hP hP'

theorem projection_normal (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻)
    (hΓ : Choreo.WFTyCtx Γ)
    (hTyped : Choreo.TypedC 𝔽 𝔻 Θ Γ M τ ē)
    (hRed: ChoreoNormStar 𝔽 𝔻 Γ M M')
    (hMProj: ProjCExp 𝔽 𝔻 p Γ M P)
    (hM'Proj: ProjCExp 𝔽 𝔻 p Γ M' P')
    (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hWFFn : Network.WFEffSigs (projCEffSigs 𝔽)) :
    ProphecyProcRedStar (projCEffSigs 𝔽) 𝔻n (Θ \ {p}) (projCtx Γ p)
      (projTy τ p) (projEffSet ē p) P P'
     := by
  induction hRed using Relation.ReflTransGen.head_induction_on generalizing P P' τ ē with
  | refl => rw [ProjCExp.inj_eq hMProj hM'Proj]
  | head hNorm _ ih =>
      obtain ⟨ℰ, M₀, M₀', hStep⟩ := hNorm
      -- (2) The intermediate `ℰ.fill M₀'` is projectable: projectability is
      -- preserved by `.ε` steps (`Projection/Preservation.lean`), and it
      -- stays well typed.
      obtain ⟨Θ', τ', ē', -, hTm, hbv⟩ := Choreo.TypedC.decompose_fill hWFF hWFD hΓ hTyped
      have hΓ' : Choreo.WFTyCtx (ℰ.boundVariables ++ Γ) := Choreo.WFTyCtx.append hbv hΓ
      obtain ⟨Qm, hQm⟩ := proj_evalCtx_hole hWFF hWFD ℰ hΓ hTyped hMProj
      obtain ⟨⟨Qm', hQm'⟩, hpn⟩ := proj_norm_red_preserves hWFF hWFD hΓ' hTm hStep hQm
      obtain ⟨⟨P1, hP1⟩, -⟩ := proj_evalCtx_congr hWFF hWFD ℰ hΓ hTyped hMProj hQm' hpn
      have hT' := Choreo.ChoreoStep.preservation hWFF hWFD hΓ _ _ _ hTyped
        (Choreo.ChoreoStep.tau_norm ℰ M₀ M₀' hStep)
      refine Relation.ReflTransGen.trans ?_ (ih hT' hP1 hM'Proj)
      -- (1) Congruence.  If `p` occurs in the redex, lift `projection_normal_step`
      -- through `ℰ`; if not, the two projections coincide.
      by_cases hpm : p ∈ pnCExp (ℰ.boundVariables ++ Γ) M₀
      · exact projection_normal_ctx hWFF hWFD hDn hWFFn ℰ hΓ hTyped hStep hpm hMProj hP1
      · rw [proj_evalCtx_modularity ℰ hpm (fun h => hpm (hpn h)) hMProj hP1]

end Choreff

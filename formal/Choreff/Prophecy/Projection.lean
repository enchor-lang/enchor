import Choreff.Choreo.Semantics
import Choreff.Choreo.Typing
import Choreff.Choreo.Properties
import Choreff.Network.Semantics
import Choreff.Network.Typing
import Choreff.Network.Properties
import Choreff.Projection.Properties
import Choreff.Projection.Preservation
import Choreff.Prophecy.Defs
import Choreff.Prophecy.Ctx
import Choreff.Prophecy.Preservation
import Choreff.Prophecy.ProjCtx

namespace Choreff

open Choreo (Choreo ChoreoRed ChoreoNormRed pnChoreo pnVal pnTy)
open Network (Proc Ty TypedN pnProc pnBranches pnHandler EffSig ProcDef WFProcDefs WFEffSigs)
open Prophecy (DegenerateCtx DegenerateFrame DegenerateHdlCtx ProphecyRed ProphecyProcRed ProphecyProcRedStar)

-- A silent `ProcRed` under a network evaluation context is a prophecy step:
-- `compute` at the hole, then one `ProphecyProcRed.under` per frame.
theorem prophecy_of_procRed_under (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D) :
    ∀ (ctx : Network.EvalCtx) {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {R R' : Proc},
      TypedN FSig D Θ Γ (ctx.fill R) τ ē →
      Network.ProcRed FSig D R .silent R' →
      ProphecyProcRed FSig D Θ Γ τ ē (ctx.fill R) (ctx.fill R') := by
  intro ctx
  induction ctx using List.reverseRecOn with
  | nil =>
      intro Γ τ ē R R' hT hRed
      rw [Network.EvalCtx.fill_nil] at hT ⊢
      exact .step _ _ .hole τ ē (.hole _ τ ē) (by simpa [DegenerateCtx.tyCtx] using hT)
        (.compute _ _ hRed)
  | append_singleton ctx₀ g ih =>
      intro Γ τ ē R R' hT hRed
      simp only [Network.EvalCtx.fill_snoc] at hT ⊢
      obtain ⟨τ', ē', hEC, hInner⟩ :=
        Network.lem_effectsToContexts FSig D hWFF hWFD Θ Γ [g] τ ē _ hT
      exact ProphecyProcRed.under (O := .frame g .hole) hWFF hWFD
        (.frame Γ g .hole τ' τ' τ ē' ē' ē (.hole _ τ' ē') hEC)
        (by simpa [DegenerateCtx.tyCtx] using ih hInner hRed)

theorem prophecy_of_silentSteps (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {X Y : Proc}
    (hX : TypedN FSig D Θ Γ X τ ē) (h : ProcSilentSteps FSig D X Y) :
    ProphecyProcRedStar FSig D Θ Γ τ ē X Y := by
  induction h with
  | refl P => exact .refl _
  | step hStep _ ih =>
      cases hStep with
      | step R0 R0' ctx lbl hRed =>
          exact .trans _ _ _ (prophecy_of_procRed_under hWFF hWFD ctx hX hRed)
            (ih (Network.procStep_preservation FSig D hWFF hWFD Θ Γ _ _ τ ē hX
              (.step R0 R0' ctx .silent hRed)))


-- Erase a whole *list* of effects from a row at once.  `lem_effectErase_strong`
-- also rewrites the type, but under the same `pn` hypothesis
-- `lem_typeEffectErase` puts it back, so the type is stable along the fold.
theorem lem_effectErase_many {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    {Γ : Choreo.TyCtx} (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    {Θ : Choreo.PCtx} {M : Choreo.Choreo} {τ : Choreo.Ty} {ē : List Effect}
    (effs : List Effect)
    (hPnM : ∀ e ∈ effs, Choreo.pnChoreo Γ M ⊆ e.params.toFinset ∧
      Choreo.pnChoreo Γ M ≠ e.params.toFinset)
    (hPnT : ∀ e ∈ effs, Choreo.pnTy τ ⊆ e.params.toFinset ∧
      Choreo.pnTy τ ≠ e.params.toFinset)
    (hM : Choreo.TypedC F D Θ Γ M τ ē) :
    ∃ ē' : List Effect, ē' ⊆ ē ∧ (∀ e ∈ effs, e ∉ ē') ∧
      Choreo.TypedC F D Θ Γ M τ ē' := by
  induction effs with
  | nil => exact ⟨ē, List.Subset.refl _, by simp, hM⟩
  | cons e rest ih =>
      obtain ⟨ē', hsub, hnotin, hT⟩ :=
        ih (fun x hx => hPnM x (by simp [hx])) (fun x hx => hPnT x (by simp [hx]))
      have hE := Choreo.lem_effectErase_strong (eff := e) hWFF hWFD hΓ hT (hPnM e (by simp))
      rw [Choreo.lem_typeEffectErase e τ (hPnT e (by simp))] at hE
      refine ⟨Choreo.eraseEffRow e ē', ?_, ?_, hE⟩
      · exact fun x hx => hsub (List.mem_of_mem_filter hx)
      · intro x hx hmem
        simp only [Choreo.eraseEffRow, List.mem_filter, decide_eq_true_eq] at hmem
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hmem.2 rfl
        · exact hnotin x hx' hmem.1

-- Same, but with `lem_effectErase_row`: no hypothesis on `τ` at all.
theorem lem_effectErase_row_many {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    {Γ : Choreo.TyCtx} (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    {Θ : Choreo.PCtx} {M : Choreo.Choreo} {τ : Choreo.Ty} {ē : List Effect}
    (effs : List Effect)
    (hPnM : ∀ e ∈ effs, Choreo.pnChoreo Γ M ⊆ e.params.toFinset ∧
      Choreo.pnChoreo Γ M ≠ e.params.toFinset)
    (hM : Choreo.TypedC F D Θ Γ M τ ē) :
    ∃ ē' : List Effect, ē' ⊆ ē ∧ (∀ e ∈ effs, e ∉ ē') ∧
      Choreo.TypedC F D Θ Γ M τ ē' := by
  induction effs with
  | nil => exact ⟨ē, List.Subset.refl _, by simp, hM⟩
  | cons e rest ih =>
      obtain ⟨ē', hsub, hnotin, hT⟩ := ih (fun x hx => hPnM x (by simp [hx]))
      have hE := Choreo.lem_effectErase_row (eff := e) hWFF hWFD hΓ hT (hPnM e (by simp))
      refine ⟨Choreo.eraseEffRow e ē', ?_, ?_, hE⟩
      · exact fun x hx => hsub (List.mem_of_mem_filter hx)
      · intro x hx hmem
        simp only [Choreo.eraseEffRow, List.mem_filter, decide_eq_true_eq] at hmem
        rcases List.mem_cons.mp hx with rfl | hx'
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
-- types the body at `Θ = H.eff.params.toFinset`, so `pn(m1) ⊆ H.eff.params` as
-- well — exactly `lem_effectErase_strong`'s hypotheses.  Erasing *every* effect
-- that projects to the handler's local effect (not just `H.eff`) avoids having
-- to know that `projEffect` is injective.
theorem commute_side_letA
    {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
    {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D}
    {p : PName} {Γ : Choreo.TyCtx} {Θ : Choreo.PCtx} {D_n : List ProcDef}
    (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    {t T : Choreo.Ty} {m1 mbody : Choreo.Choreo} {H : Choreo.CHandler}
    {ē : List Effect} {nh : Network.Handler} {P1 : Proc}
    (hTyped : Choreo.TypedC F D Θ Γ (.handle (.letIn t m1 mbody) H) T ē)
    (hNotHandle : ¬(H.eff.params.toFinset ⊆ pnChoreo Γ m1))
    (hEffH : projEffect H.eff p = some nh.eff)
    (h1 : ProjChoreo F D hWFF hWFD p Γ m1 P1) :
    ∃ ē' : List Effect, ē' ⊆ projEffRow ē p ∧ nh.eff ∉ ē' ∧
      Network.TypedN (projCEffSigs F) D_n (Θ \ {p}) (projCtx Γ p) P1 (projTy t p) ē' := by
      -- the participant `q` that `hNotHandle` provides
      simp only [Finset.subset_iff, not_forall] at hNotHandle
      obtain ⟨q, hqIn, hqOut⟩ := hNotHandle
      -- the handled body, typed at Θ = H.eff.params.toFinset
      obtain ⟨-, ē₀, -, -, -, -, hEffSub, -, -, -, -, -, -, -, hNdH, -, -,
        hSubCont, hContΘ, -, -, hBody, -⟩ :=
        Choreo.lem_inv_handle hWFF hWFD hΓ hTyped
      obtain ⟨-, -, hm1, -⟩ := Choreo.lem_inv_letIn hWFF hWFD hΓ hBody
      have hPn1 := Choreo.lem_pn_in_pctx hWFF hWFD hm1
      -- every effect of the row sits inside H.eff's participants
      have hRowSub : ∀ e ∈ H.eff :: ē₀, e.params.toFinset ⊆
          H.eff.params.toFinset := by
        intro e he x hx
        exact hPn1.2.2 ((Choreo.pnEffRow_mem_iff' _ x).mpr ⟨e, he, hx⟩)
      have hRowNd : ∀ e ∈ H.eff :: ē₀, e.params.Nodup := by
        intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact hNdH
        · exact hEffSub.2.2 e (hEffSub.2.1 he')
      -- the effects that collide with the handler's local effect
      set effs := (H.eff :: ē₀).filter
        (fun e => decide (projEffect e p = some nh.eff)) with hEffs
      have hEffsMem : ∀ e ∈ effs, e ∈ H.eff :: ē₀ ∧
          projEffect e p = some nh.eff := by
        intro e he
        simpa [hEffs, List.mem_filter] using he
      have hSame : ∀ e ∈ effs, e.params.toFinset = H.eff.params.toFinset := by
        intro e he
        obtain ⟨heMem, heProj⟩ := hEffsMem e he
        exact projEffect_params_toFinset_eq (hRowNd e heMem)
          (hRowNd _ List.mem_cons_self) (hRowSub e heMem) heProj hEffH
      have hqInF : q ∈ H.eff.params.toFinset := hqIn
      obtain ⟨ē₁, hsub₁, hnot₁, hT₁⟩ :=
        lem_effectErase_row_many hWFF hWFD hΓ effs
          (fun e he => ⟨(hSame e he) ▸ hPn1.1,
            fun hEq => hqOut (hEq ▸ ((hSame e he) ▸ hqInF))⟩)
          hm1
      -- `H.eff` itself is erased, so the surviving row sits in ē₀
      have hHeffEffs : H.eff ∈ effs := by
        simp [hEffs, List.mem_filter, hEffH]
      have hsubē : ē₁ ⊆ ē := by
        intro x hx
        rcases List.mem_cons.mp (hsub₁ hx) with rfl | hx'
        · exact absurd hx (hnot₁ _ hHeffEffs)
        · exact hEffSub.2.1 hx'
      refine ⟨projEffRow ē₁ p, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨e, he, hpe⟩ := mem_projEffRow_iff.mp hx
        exact mem_projEffRow_iff.mpr ⟨e, hsubē he, hpe⟩
      · intro hx
        obtain ⟨e, he, hpe⟩ := mem_projEffRow_iff.mp hx
        refine hnot₁ e ?_ he
        simp [hEffs, List.mem_filter, hpe, hsub₁ he]
      · refine Network.lem_pctx_extend _ _ _ _ _ _ _ _
          (proj_type_preservation F D hWFF hWFD hΓ D_n hDn hT₁ p _ h1) ?_
        intro x hx
        simp only [Finset.mem_sdiff] at hx ⊢
        exact ⟨hContΘ (hSubCont hx.1), hx.2⟩

-- `ProphecyProcRed` is a *typed* relation, so the indices cannot be arbitrary:
-- `ProphecyProcRed.step` needs a `TypedDegenerateCtx` and a `TypedN` for the
-- redex, and there is no way to produce those at an unrelated `τ_n | ē_n`.  The
-- indices `proj_type_preservation` gives `P` are the only ones that can work,
-- so the choreography's typing derivation is a hypothesis and they are pinned
-- to `(Θ \ {p}) ; projCtx Γ p ⊢ P : projTy T p | projEffRow ē p`.
theorem projection_normal_step
    (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    (hTyped : Choreo.TypedC F D Θ Γ M T ē)
    (hRed: ChoreoRed F D Γ M .norm M')
    (hMProj: ProjChoreo F D hWFF hWFD p Γ M P)
    (hM'Proj: ProjChoreo F D hWFF hWFD p Γ M' P')
    (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    -- `Network.WFEffSigs (projCEffSigs F)` is the Nodup-ness of the *projected*
    -- effect-signature names (`sig.name ++ "_" ++ toString i`).  It is not
    -- derivable from `hWFF`: it needs a naming-hygiene fact about those generated
    -- names, so it is taken as a hypothesis here.
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) :
    ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {p}) (projCtx Γ p)
      (projTy T p) (projEffRow ē p) P P' := by
  -- `P` is well typed at exactly the indices the goal is stated at; that is what
  -- lets any of the cases below build a `ProphecyProcRed.step`.
  have hPty := proj_type_preservation F D hWFF hWFD hΓ D_n hDn hTyped p P hMProj
  -- one prophecy step at the top level (`O = •`)
  have hstep : ∀ {Q Q' : Proc},
      Network.TypedN (projCEffSigs F) D_n (Θ \ {p}) (projCtx Γ p) Q (projTy T p)
        (projEffRow ē p) →
      ProphecyRed (projCEffSigs F) D_n (Θ \ {p}) (projCtx Γ p) (projEffRow ē p) Q Q' →
      ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {p}) (projCtx Γ p) (projTy T p)
        (projEffRow ē p) Q Q' := by
    intro Q Q' hQ hRedQ
    exact ProphecyProcRedStar.single
      (.step Q Q' .hole _ _ (.hole _ _ _)
        (by simpa [DegenerateCtx.tyCtx] using hQ)
        (by simpa [DegenerateCtx.tyCtx] using hRedQ))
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
            have hb : Network.shiftProc 0 1 P' = .val .bot := by
              refine (lem_proj_bot h2).mpr ?_
              simp only [Choreo.pnVal, Finset.mem_union, not_or] at hpApp
              tauto
            have hP2 : P' = .val .bot := by
              have hc := Network.lem_subst_shift_cancel 0 Network.Val.bot P'
              rw [hb] at hc
              simpa [Network.substProc, Network.substVal] using hc.symm
            rw [hP2]
            exact .refl _
    | app_in _ _ _ vlam Pm hpApp hLam hPm =>
        cases hLam with
        | lam_in _ _ _ bodyP hpLam hbody =>
            cases hM'Proj with
            | letIn_in _ _ _ _ P1 P2 hp h1 h2 =>
                -- both sides are `(λ x:projTy t p. body_p) m_p`
                rw [ProjChoreo.inj_eq hPm h1, ProjChoreo.inj_eq hbody h2]
                exact .refl _
            | letIn_obs _ _ _ _ _ hp h2 =>
                -- `p ∉ pn(t) ∪ pn(m)`: the annotation and the argument are both
                -- `⊥` and the body ignores the binder, so one β step gets there.
                simp only [not_or] at hp
                have hPm' : Pm = .val .bot := (lem_proj_bot hPm).mpr hp.2
                have hTb : projTy t p = .bot := projTy_bot_of_not_mem hp.1
                have hbodyEq : bodyP = Network.shiftProc 0 1 P' := ProjChoreo.inj_eq hbody h2
                subst hPm'; subst hbodyEq
                rw [hTb]
                refine hstep (by rw [hTb] at hPty; exact hPty) (.compute _ _ ?_)
                have hBeta := Network.ProcRed.pApp (F := projCEffSigs F) (D := D_n)
                  .bot (Network.shiftProc 0 1 P') .bot
                rwa [Network.lem_subst_shift_cancel] at hBeta
        | lam_bot _ _ _ bodyP hpLam hbody =>
            -- the λ projects to `⊥`, so `p` must be in `m`; `M'` projects by
            -- `letIn_in` to `(λ x:⊥. ⊥) m_p` — a `bottom` step.
            simp only [not_or] at hpLam
            cases hM'Proj with
            | letIn_in _ _ _ _ P1 P2 hp h1 h2 =>
                have hTb : projTy t p = .bot := projTy_bot_of_not_mem hpLam.1
                have hP2 : P2 = .val .bot := by
                  rw [← ProjChoreo.inj_eq hbody h2]
                  exact (lem_proj_bot hbody).mpr hpLam.2
                rw [← ProjChoreo.inj_eq hPm h1, hTb, hP2]
                exact hstep hPty (.bottom _)
            | letIn_obs _ _ _ _ _ hp h2 =>
                simp only [not_or] at hp
                refine absurd hpApp ?_
                simp only [Choreo.pnVal, Finset.mem_union, not_or]
                tauto
  | commute f a m hNotHandle =>
    -- M = ℱ[𝒜[m]]  ↦  M' = 𝒜[(shift ℱ)[m]].
    --
    -- `lem_proj_frame` turns ℱ into a single `Network.Frame` `nf` that does not
    -- depend on the hole's contents, and `lem_proj_ansCtx_in` turns 𝒜 into a
    -- `DegenerateFrame` `B` (`lamapp` for `letA`, `select`/`offer` for `selA`).
    -- So `P = nf.fill (B.fill Pm)` and `P' = B.fill (nf'.fill Pm)`, which is
    -- exactly `ProphecyRed.commute` once `nf' = shiftFrame 0 B.binderCount nf`.
    --
    -- Splitting on 𝒜 first, because `selA` binds nothing (`binderCount = 0`),
    -- so there `nf' = nf` and no shift reasoning is needed at all.
    have hProjf := lem_proj_frame hWFF hWFD hΓ (projCEffSigs F) D_n hMProj
    obtain ⟨nf, hBh, hProjf⟩ := hProjf
    by_cases hpa : p ∈ a.pn Γ
    · -- `p` is blocked at the answering context: 𝒜 survives projection as `B`,
      -- and this is the `ProphecyRed.commute` step.
      by_cases hpm : p ∈ pnChoreo (a.binders ++ Γ) m
      · obtain ⟨Θ', T', ē', -, hTypedInner, -⟩ :=
          Choreo.lem_effectsToContexts (ctx := Choreo.EvalCtx.frame f Choreo.EvalCtx.nil)
            hWFF hWFD hΓ (by simpa [Choreo.EvalCtx.fill] using hTyped)
        simp only [Choreo.EvalCtx.boundVariables, List.nil_append] at hTypedInner
        cases a with
        | selA q r l =>
            -- 𝒜 binds nothing: the frame is unshifted and B is `select`/`offer`,
            -- so `commute`'s side condition is vacuous.
            simp only [Choreo.AnsCtx.binders, List.nil_append] at hpm
            simp only [Choreo.AnsCtx.pn, Finset.mem_insert, Finset.mem_singleton] at hpa
            have hfz : Choreo.shiftFrame 0 (Choreo.AnsCtx.binderCount (.selA q r l)) f = f := by
              cases f <;>
                simp [Choreo.shiftFrame, Choreo.AnsCtx.binderCount, Choreo.shiftChoreo_zero,
                  Choreo.shiftVal_zero, Choreo.shiftCHandler_zero]
            rw [hfz] at hM'Proj
            simp only [Choreo.AnsCtx.fill] at hMProj hM'Proj hTypedInner
            obtain ⟨-, -, hTypedm⟩ := Choreo.lem_inv_sel hTypedInner
            obtain ⟨nN, hnNProj, hEqIn, -⟩ :=
              hProjf (Choreo.Choreo.select q r l m) P Θ' T' ē' hTypedInner hMProj
            have hPeq : P = nf.fill nN := hEqIn (by simp [pnChoreo]; tauto)
            rw [hPeq] at hPty
            cases hnNProj with
            | select_sender _ _ _ _ Pm hpq hPm =>
                cases hM'Proj with
                | select_sender _ _ _ _ Q _ hQ =>
                    obtain ⟨Pm2, hPm2, hEq2, -⟩ := hProjf m Q Θ' T' ē' hTypedm hQ
                    obtain rfl : Pm2 = Pm := ProjChoreo.inj_eq hPm2 hPm
                    rw [hPeq, hEq2 hpm]
                    refine hstep hPty ?_
                    have hc := ProphecyRed.commute (FSig := projCEffSigs F) (D := D_n)
                      (Θ := Θ \ {p}) (Γ := projCtx Γ p) (ē := projEffRow ē p)
                      nf (DegenerateFrame.select r l) Pm2
                      (by intro h _ _ _ hB; exact absurd hB (by simp))
                    simpa [DegenerateFrame.fill, DegenerateFrame.binderCount,
                      Network.shiftFrame_zero] using hc
                | select_receiver _ _ _ _ _ _ _ => exact absurd rfl hpq
                | select_obs _ _ _ _ _ _ hpq' _ _ => exact absurd rfl hpq'
            | select_receiver _ _ _ _ Pm hpq hPm =>
                cases hM'Proj with
                | select_receiver _ _ _ _ Q _ hQ =>
                    obtain ⟨Pm2, hPm2, hEq2, -⟩ := hProjf m Q Θ' T' ē' hTypedm hQ
                    obtain rfl : Pm2 = Pm := ProjChoreo.inj_eq hPm2 hPm
                    rw [hPeq, hEq2 hpm]
                    refine hstep hPty ?_
                    have hc := ProphecyRed.commute (FSig := projCEffSigs F) (D := D_n)
                      (Θ := Θ \ {p}) (Γ := projCtx Γ p) (ē := projEffRow ē p)
                      nf (DegenerateFrame.offer q l) Pm2
                      (by intro h _ _ _ hB; exact absurd hB (by simp))
                    simpa [DegenerateFrame.fill, DegenerateFrame.binderCount,
                      Network.shiftFrame_zero] using hc
                | select_sender _ _ _ _ _ _ _ => exact absurd rfl hpq
                | select_obs _ _ _ _ _ _ _ hpq' _ => exact absurd rfl hpq'
            | select_obs _ _ _ _ _ _ hpq hpr _ =>
                -- `p` is neither endpoint, contradicting `p ∈ 𝒜.pn`
                rcases hpa with rfl | rfl
                · exact absurd rfl hpq
                · exact absurd rfl hpr
        | letA t m1 =>
            -- 𝒜 = `let t = m1 in •`, which projects to the `lamapp` degenerate
            -- frame; the frame moves under one binder, so `lem_proj_frame_shift`
            -- is what identifies the inner network frame as `shiftFrame 0 1 nf`.
            simp only [Choreo.AnsCtx.binders, List.singleton_append] at hpm
            simp only [Choreo.AnsCtx.pn, Finset.mem_union] at hpa
            simp only [Choreo.AnsCtx.fill] at hTypedInner
            obtain ⟨nN, hnNProj, hEqIn, -⟩ :=
              hProjf (Choreo.Choreo.letIn t m1 m) P Θ' T' ē' hTypedInner hMProj
            have hpBig : p ∈ pnChoreo Γ (Choreo.Choreo.letIn t m1 m) := by
              simp only [pnChoreo, Finset.mem_union]; tauto
            have hPeq : P = nf.fill nN := hEqIn hpBig
            have hnNProj' := hnNProj
            cases hnNProj with
            | letIn_obs _ _ _ _ _ hp _ =>
                exact absurd hpa (by simpa only [Finset.mem_union] using hp)
            | letIn_in _ _ _ _ P1 Pm hp h1 h2 =>
                cases hM'Proj with
                | letIn_obs _ _ _ _ _ hp' _ =>
                    exact absurd hpa (by simpa only [Finset.mem_union] using hp')
                | letIn_in _ _ _ _ P1' Q hp' h1' h2' =>
                    obtain rfl : P1' = P1 := ProjChoreo.inj_eq h1' h1
                    obtain ⟨nf₀, hPeqIn, -, hQeqIn, -, hHandleId⟩ :=
                      lem_proj_frame_shift (Δ := [t]) (projCEffSigs F) D_n hnNProj'
                        hMProj h2 (by simpa using h2')
                    have hPeq₀ := hPeqIn hpBig
                    have hQeq := hQeqIn hpm
                    rw [hPeq₀, hQeq]
                    refine hstep (by rw [hPeq₀] at hPty; exact hPty) ?_
                    have hc := ProphecyRed.commute (FSig := projCEffSigs F) (D := D_n)
                      (Θ := Θ \ {p}) (Γ := projCtx Γ p) (ē := projEffRow ē p)
                      nf₀ (DegenerateFrame.lamapp (projTy t p) P1') Pm ?_
                    · simpa [DegenerateFrame.fill, DegenerateFrame.binderCount] using hc
                    · -- `commute`'s effect-based side condition (see
                      -- `commute_side_letA`)
                      rintro nh hEqFrame t' Q' hB
                      simp only [DegenerateFrame.lamapp.injEq] at hB
                      obtain ⟨rfl, rfl⟩ := hB
                      obtain ⟨H, rfl, hpH, hEffH⟩ := hHandleId nh hEqFrame
                      refine commute_side_letA hΓ hDn hTyped ?_ hEffH h1
                      simp only [not_exists, not_and, Choreo.Frame.handle.injEq,
                        Choreo.AnsCtx.pn] at hNotHandle
                      exact fun hc => hNotHandle H rfl
                        (hc)
      · -- `m` projects to ⊥, so `lem_proj_frame_shift` only gives silent steps:
        -- commute first, then replay those steps under the degenerate frame.
        obtain ⟨Θ', T', ē', -, hTypedInner, -⟩ :=
          Choreo.lem_effectsToContexts (ctx := Choreo.EvalCtx.frame f Choreo.EvalCtx.nil)
            hWFF hWFD hΓ (by simpa [Choreo.EvalCtx.fill] using hTyped)
        simp only [Choreo.EvalCtx.boundVariables, List.nil_append] at hTypedInner
        have hWFDn := proj_WFDef_preservation hWFD hDn
        cases a with
        | selA q r l =>
            simp only [Choreo.AnsCtx.binders, List.nil_append] at hpm
            simp only [Choreo.AnsCtx.pn, Finset.mem_insert, Finset.mem_singleton] at hpa
            have hfz0 : Choreo.shiftFrame 0 0 f = f := by
              cases f <;>
                simp [Choreo.shiftFrame, Choreo.shiftChoreo_zero,
                  Choreo.shiftVal_zero, Choreo.shiftCHandler_zero]
            simp only [Choreo.AnsCtx.fill, Choreo.AnsCtx.binderCount, hfz0] at hMProj hM'Proj hTypedInner
            obtain ⟨nN, hnNProj, hEqIn, -⟩ :=
              hProjf (Choreo.Choreo.select q r l m) P Θ' T' ē' hTypedInner hMProj
            have hpBig : p ∈ pnChoreo Γ (Choreo.Choreo.select q r l m) := by
              simp only [pnChoreo, Finset.mem_union, Finset.mem_insert,
                Finset.mem_singleton]; tauto
            have hPeq : P = nf.fill nN := hEqIn hpBig
            have hnNProj' := hnNProj
            cases hnNProj with
            | select_sender _ _ _ _ Pm hpq hPm =>
                cases hM'Proj with
                | select_sender _ _ _ _ Q _ hQ =>
                    obtain ⟨nf₀, hPeqIn, -, -, hSteps, -⟩ :=
                      lem_proj_frame_shift (Δ := []) (projCEffSigs F) D_n hnNProj'
                        hMProj (by simpa using hPm)
                        (by rw [show Choreo.shiftFrame 0 ([] : List Choreo.Ty).length f = f from
                              by simpa using hfz0]; simpa using hQ)
                    have hPeq₀ := hPeqIn hpBig
                    rw [hPeq₀] at hPty
                    have hc := ProphecyRed.commute (FSig := projCEffSigs F) (D := D_n)
                      (Θ := Θ \ {p}) (Γ := projCtx Γ p) (ē := projEffRow ē p)
                      nf₀ (DegenerateFrame.select r l) Pm
                      (by intro h _ _ _ hB; exact absurd hB (by simp))
                    simp only [DegenerateFrame.fill, DegenerateFrame.binderCount,
                      Network.shiftFrame_zero] at hc
                    have hSilent : ProcSilentSteps (projCEffSigs F) D_n (nf₀.fill Pm) Q := by
                      have := hSteps (by simpa using hpm)
                      simpa [Network.shiftFrame_zero] using this
                    have hMid := prophecyRed_preservation hWFFn hWFDn hPty hc
                    obtain ⟨hrΘ, hFiller⟩ :=
                      Network.lem_inv_choose _ _ r l _ _ _ hMid
                    rw [hPeq₀]
                    refine (hstep hPty hc).append ?_
                    have hUnder := ProphecyProcRedStar.under hWFFn hWFDn
                      (O := .degFrame (DegenerateFrame.select r l) .hole)
                      (.dfSelect _ r l .hole _ _ _ _ hrΘ (.hole _ _ _))
                      (by simpa [DegenerateCtx.tyCtx] using
                        prophecy_of_silentSteps hWFFn hWFDn hFiller hSilent)
                    simpa [DegenerateCtx.fill, DegenerateFrame.fill] using hUnder
                | select_receiver _ _ _ _ _ _ _ => exact absurd rfl hpq
                | select_obs _ _ _ _ _ _ hpq' _ _ => exact absurd rfl hpq'
            | select_receiver _ _ _ _ Pm hpq hPm =>
                cases hM'Proj with
                | select_receiver _ _ _ _ Q _ hQ =>
                    obtain ⟨nf₀, hPeqIn, -, -, hSteps, -⟩ :=
                      lem_proj_frame_shift (Δ := []) (projCEffSigs F) D_n hnNProj'
                        hMProj (by simpa using hPm)
                        (by rw [show Choreo.shiftFrame 0 ([] : List Choreo.Ty).length f = f from
                              by simpa using hfz0]; simpa using hQ)
                    have hPeq₀ := hPeqIn hpBig
                    rw [hPeq₀] at hPty
                    have hc := ProphecyRed.commute (FSig := projCEffSigs F) (D := D_n)
                      (Θ := Θ \ {p}) (Γ := projCtx Γ p) (ē := projEffRow ē p)
                      nf₀ (DegenerateFrame.offer q l) Pm
                      (by intro h _ _ _ hB; exact absurd hB (by simp))
                    simp only [DegenerateFrame.fill, DegenerateFrame.binderCount,
                      Network.shiftFrame_zero] at hc
                    have hSilent : ProcSilentSteps (projCEffSigs F) D_n (nf₀.fill Pm) Q := by
                      have := hSteps (by simpa using hpm)
                      simpa [Network.shiftFrame_zero] using this
                    have hMid := prophecyRed_preservation hWFFn hWFDn hPty hc
                    obtain ⟨hqΘ, -, hBrs⟩ :=
                      Network.lem_inv_offer _ _ _ _ q _ _ _ hMid
                    have hFiller := hBrs l (nf₀.fill Pm) (by simp)
                    rw [hPeq₀]
                    refine (hstep hPty hc).append ?_
                    have hUnder := ProphecyProcRedStar.under hWFFn hWFDn
                      (O := .degFrame (DegenerateFrame.offer q l) .hole)
                      (.dfOffer _ q l .hole _ _ _ _ hqΘ (.hole _ _ _))
                      (by simpa [DegenerateCtx.tyCtx] using
                        prophecy_of_silentSteps hWFFn hWFDn hFiller hSilent)
                    simpa [DegenerateCtx.fill, DegenerateFrame.fill] using hUnder
                | select_sender _ _ _ _ _ _ _ => exact absurd rfl hpq
                | select_obs _ _ _ _ _ _ _ hpq' _ => exact absurd rfl hpq'
            | select_obs _ _ _ _ _ _ hpq hpr _ =>
                rcases hpa with rfl | rfl
                · exact absurd rfl hpq
                · exact absurd rfl hpr
        | letA t m1 =>
            simp only [Choreo.AnsCtx.binders, List.singleton_append] at hpm
            simp only [Choreo.AnsCtx.pn, Finset.mem_union] at hpa
            simp only [Choreo.AnsCtx.fill] at hTypedInner
            obtain ⟨nN, hnNProj, hEqIn, -⟩ :=
              hProjf (Choreo.Choreo.letIn t m1 m) P Θ' T' ē' hTypedInner hMProj
            have hpBig : p ∈ pnChoreo Γ (Choreo.Choreo.letIn t m1 m) := by
              simp only [pnChoreo, Finset.mem_union]; tauto
            have hPeq : P = nf.fill nN := hEqIn hpBig
            have hnNProj' := hnNProj
            cases hnNProj with
            | letIn_obs _ _ _ _ _ hp _ =>
                exact absurd hpa (by simpa only [Finset.mem_union] using hp)
            | letIn_in _ _ _ _ P1 Pm hp h1 h2 =>
                cases hM'Proj with
                | letIn_obs _ _ _ _ _ hp' _ =>
                    exact absurd hpa (by simpa only [Finset.mem_union] using hp')
                | letIn_in _ _ _ _ P1' Q hp' h1' h2' =>
                    obtain rfl : P1' = P1 := ProjChoreo.inj_eq h1' h1
                    obtain ⟨nf₀, hPeqIn, -, -, hSteps, hHandleId⟩ :=
                      lem_proj_frame_shift (Δ := [t]) (projCEffSigs F) D_n hnNProj'
                        hMProj h2 (by simpa using h2')
                    have hPeq₀ := hPeqIn hpBig
                    have hSilent : ProcSilentSteps (projCEffSigs F) D_n
                        ((Network.shiftFrame 0 1 nf₀).fill Pm) Q := by
                      have hs := hSteps (by simpa using hpm)
                      simpa using hs
                    rw [hPeq₀] at hPty
                    have hSide : ∀ (nh : Network.Handler), nf₀ = Network.Frame.handle nh →
                        ∀ (t'' : Ty) (Q'' : Proc),
                          DegenerateFrame.lamapp (projTy t p) P1'
                            = DegenerateFrame.lamapp t'' Q'' →
                          ∃ ē₂, ē₂ ⊆ projEffRow ē p ∧ nh.eff ∉ ē₂ ∧
                            Network.TypedN (projCEffSigs F) D_n (Θ \ {p}) (projCtx Γ p)
                              Q'' t'' ē₂ := by
                      rintro nh hEqFrame t'' Q'' hB
                      simp only [DegenerateFrame.lamapp.injEq] at hB
                      obtain ⟨rfl, rfl⟩ := hB
                      obtain ⟨H, rfl, hpH, hEffH⟩ := hHandleId nh hEqFrame
                      refine commute_side_letA hΓ hDn hTyped ?_ hEffH h1
                      simp only [not_exists, not_and, Choreo.Frame.handle.injEq,
                        Choreo.AnsCtx.pn] at hNotHandle
                      exact fun hc => hNotHandle H rfl
                        (hc)
                    have hc := ProphecyRed.commute (FSig := projCEffSigs F) (D := D_n)
                      (Θ := Θ \ {p}) (Γ := projCtx Γ p) (ē := projEffRow ē p)
                      nf₀ (DegenerateFrame.lamapp (projTy t p) P1') Pm hSide
                    simp only [DegenerateFrame.fill, DegenerateFrame.binderCount] at hc
                    have hMid := prophecyRed_preservation hWFFn hWFDn hPty hc
                    -- split the commute target so the silent steps can run under
                    -- the λ
                    obtain ⟨t₀, hLam, hP1ty⟩ :=
                      Network.lem_inv_app_val _ _ hWFFn hWFDn _ _ _ _ _ _ hMid
                    obtain ⟨ēb, τb, hSubArrow, hX⟩ :=
                      Network.lem_inv_lam _ _ _ _ _ _ _ _ hLam
                    obtain ⟨t2, e2, t2', hArrEq, hDom, hCod, hEff⟩ :=
                      Network.lem_TySub_inv_arrow_left hSubArrow
                    simp only [Ty.arrow.injEq] at hArrEq
                    obtain ⟨rfl, rfl, rfl⟩ := hArrEq
                    have hX' : Network.TypedN (projCEffSigs F) D_n (Θ \ {p})
                        (projTy t p :: projCtx Γ p) _ (projTy T p) (projEffRow ē p) :=
                      .sub _ _ _ _ _ _ _ hX hCod hEff
                    have hP1ty' : Network.TypedN (projCEffSigs F) D_n (Θ \ {p})
                        (projCtx Γ p) P1' (projTy t p) (projEffRow ē p) :=
                      .sub _ _ _ _ _ _ _ hP1ty hDom
                        ⟨List.Subset.refl _,
                          (Network.lem_pn_in_pctx _ _ hWFFn hWFDn _ _ _ _ _ hPty).2⟩
                    have hPnArrow : Network.pnTy
                        (.arrow (projTy t p) (projEffRow ē p) (projTy T p)) ⊆ Θ \ {p} := by
                      have h₁ := Network.lem_pn_in_pctx _ _ hWFFn hWFDn _ _ _ _ _ hP1ty'
                      have h₂ := Network.lem_pn_in_pctx _ _ hWFFn hWFDn _ _ _ _ _ hPty
                      simp only [Network.pnTy]
                      exact Finset.union_subset (Finset.union_subset h₁.1 h₂.1) h₁.2
                    rw [hPeq₀]
                    refine (hstep hPty hc).append ?_
                    have hUnder := ProphecyProcRedStar.under hWFFn hWFDn
                      (O := .degFrame (DegenerateFrame.lamapp (projTy t p) P1') .hole)
                      (.dfLamapp _ (projTy t p) P1' .hole _ _ _ _ (.hole _ _ _) hP1ty' hPnArrow)
                      (by simpa [DegenerateCtx.tyCtx] using
                        prophecy_of_silentSteps hWFFn hWFDn hX' hSilent)
                    simpa [DegenerateCtx.fill, DegenerateFrame.fill] using hUnder
    · -- 𝒜 projects away for `p` (`lem_proj_ansCtx_out`), so the commute is
      -- invisible: `P = P'`.
      by_cases hpm : p ∈ pnChoreo (a.binders ++ Γ) m
      · obtain ⟨Θ', T', ē', -, hTypedInner, -⟩ :=
          Choreo.lem_effectsToContexts (ctx := Choreo.EvalCtx.frame f Choreo.EvalCtx.nil)
            hWFF hWFD hΓ (by simpa [Choreo.EvalCtx.fill] using hTyped)
        simp only [Choreo.EvalCtx.boundVariables, List.nil_append] at hTypedInner
        have hbLen : a.binders.length = a.binderCount := by
          cases a <;> rfl
        have hpBig : p ∈ pnChoreo Γ (a.fill m) := by
          cases a <;> simp only [Choreo.AnsCtx.binders, pnChoreo,
            Finset.mem_union, List.nil_append, List.singleton_append] at hpm ⊢ <;> tauto
        obtain ⟨nN, hnN, hEqIn, -⟩ := hProjf (a.fill m) P Θ' T' ē' hTypedInner hMProj
        have hOutM := lem_proj_ansCtx_out F D hWFF hWFD Γ p a hpa hnN
        have hOutM' := lem_proj_ansCtx_out F D hWFF hWFD Γ p a hpa hM'Proj
        rw [← hbLen] at hOutM hOutM'
        obtain ⟨nf₀, hPIn, -, hP'In, -, -⟩ :=
          lem_proj_frame_shift (Δ := a.binders) (projCEffSigs F) D_n hnN hMProj
            hOutM hOutM'
        have hP := hPIn hpBig
        have hP' := hP'In hpm
        rw [← Network.shiftProc_frame_fill, ← hP] at hP'
        -- shifting is injective, so the two projections agree
        have hEq : P' = P := by
          revert hP'
          cases a <;>
            simp only [Choreo.AnsCtx.binders, List.length_cons, List.length_nil,
              Nat.zero_add, Network.shiftProc_zero]
          · intro h
            have := congrArg (Network.substProc 0 Network.Val.bot) h
            rwa [Network.lem_subst_shift_cancel, Network.lem_subst_shift_cancel] at this
          · exact fun h => h
        rw [hEq]
        exact .refl _
      · -- Neither 𝒜 nor `m` mentions `p`, so 𝒜 projects away and the frame's
        -- own projection is the same on both sides up to the shift: `P = P'`.
        have hbLen : a.binders.length = a.binderCount := by cases a <;> rfl
        have hpAfill : p ∉ pnChoreo Γ (a.fill m) := by
          cases a <;>
            simp only [Choreo.AnsCtx.binders, Choreo.AnsCtx.pn,
              pnChoreo, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
              List.nil_append, List.singleton_append, not_or] at hpa hpm ⊢ <;> tauto
        have hOutM' := lem_proj_ansCtx_out F D hWFF hWFD Γ p a hpa hM'Proj
        rw [← hbLen] at hOutM'
        have hEqShift :=
          lem_proj_frame_shift_bot (Δ := a.binders) hpAfill hpm hMProj hOutM'
        have hEq : P' = P := by
          revert hEqShift
          cases a <;>
            simp only [Choreo.AnsCtx.binders, List.length_cons, List.length_nil,
              Nat.zero_add, Network.shiftProc_zero]
          · intro h
            have := congrArg (Network.substProc 0 Network.Val.bot) h
            rwa [Network.lem_subst_shift_cancel, Network.lem_subst_shift_cancel] at this
          · exact fun h => h
        rw [hEq]
        exact .refl _

-- Step congruence: a step at the hole of any evaluation context is matched by
-- prophecy steps on the projections, provided `p` occurs in the redex (otherwise
-- the two projections coincide, `proj_evalCtx_modularity`) and the redex's own
-- projections are related (`hBase`, at the hole's pinned indices).  Any label:
-- `StepOK` is what keeps the after-step term typed at the same indices.
--
-- Layer by layer from the outside, at indices pinned to the projected Choreo
-- typings (see `ProjCtx.lean` for why `RedStarAt` cannot be used):
-- * a frame projects to a typed network frame (`proj_frame_pair_typed`), lifted
--   by `under`; if `p` leaves the hole, `lem_proj_frame`'s silent steps follow;
-- * a kept answering context projects to a typed degenerate frame
--   (`proj_ansCtx_pair_typed`), lifted by `under`;
-- * a dropped one only shifts, under a `⊥` binder (`prophecyStar_unshiftBot`).
theorem proj_ctx_lift_star_H
    {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
    {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D}
    {p : PName} {D_n : List ProcDef}
    (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) (ctx : Choreo.EvalCtx) :
    ∀ {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} {T : Choreo.Ty} {ē : List Effect}
      {m0 m0' : Choreo} {P P' : Proc},
      (∀ t ∈ Γ, Choreo.TyEffNodup t) →
      Choreo.TypedC F D Θ Γ (ctx.fill m0) T ē →
      Choreo.HoleTyped F D (ctx.boundVariables ++ Γ) m0 m0' →
      True →  -- (was `StepOK`: only ever used for typing; see `thm_preservation_red`)
      p ∈ pnChoreo (ctx.boundVariables ++ Γ) m0 →
      (∀ {Θ' : Choreo.PCtx} {T' : Choreo.Ty} {ē' : List Effect} {Q Q' : Proc},
        (∀ t ∈ ctx.boundVariables ++ Γ, Choreo.TyEffNodup t) →
        Choreo.TypedC F D Θ' (ctx.boundVariables ++ Γ) m0 T' ē' →
        ProjChoreo F D hWFF hWFD p (ctx.boundVariables ++ Γ) m0 Q →
        ProjChoreo F D hWFF hWFD p (ctx.boundVariables ++ Γ) m0' Q' →
        ProphecyProcRedStar (projCEffSigs F) D_n (Θ' \ {p})
          (projCtx (ctx.boundVariables ++ Γ) p) (projTy T' p) (projEffRow ē' p) Q Q') →
      ProjChoreo F D hWFF hWFD p Γ (ctx.fill m0) P →
      ProjChoreo F D hWFF hWFD p Γ (ctx.fill m0') P' →
      ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {p}) (projCtx Γ p)
        (projTy T p) (projEffRow ē p) P P' := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  induction ctx with
  | nil =>
      intro Θ Γ T ē m0 m0' P P' hΓ hT _ _ _ hBase hP hP'
      simp only [Choreo.EvalCtx.fill, Choreo.EvalCtx.boundVariables, List.nil_append]
        at hT hP hP' hBase
      exact hBase hΓ hT hP hP'
  | frame f rest ih =>
      intro Θ Γ T ē m0 m0' P P' hΓ hT hRed hOK hpm hBase hP hP'
      simp only [Choreo.EvalCtx.fill, Choreo.EvalCtx.boundVariables] at hT hRed hpm hP hP' hBase
      -- the hole's contents on both sides, and their projections
      obtain ⟨Θ₁, T₁, ē₁, -, hTin, -⟩ :=
        Choreo.lem_effectsToContexts (ctx := .frame f .nil) hWFF hWFD hΓ
          (by simpa [Choreo.EvalCtx.fill] using hT)
      simp only [Choreo.EvalCtx.boundVariables, List.nil_append] at hTin
      have hTin' := Choreo.fill_holeTyped hWFF hWFD hΓ rest hTin hRed
      obtain ⟨nN, hN⟩ := proj_frame_hole hΓ f hTin hP
      obtain ⟨nN', hN'⟩ := proj_frame_hole hΓ f hTin' hP'
      have hpN : p ∈ pnChoreo Γ (rest.fill m0) := (Choreo.evalCtx_fill_pn Γ rest m0).2.2 hpm
      obtain ⟨nf, T', ē', hTN, hEC, rfl, hSil⟩ :=
        proj_frame_pair_typed hΓ hDn hWFFn hT hpN hP hP' hN hN'
      have hIn := ih hΓ hTN hRed hOK hpm hBase hN hN'
      have hU := ProphecyProcRedStar.under hWFFn hWFDn (.frame nf .hole)
        (.frame _ nf .hole _ _ _ _ _ _ (.hole _ _ _) hEC)
        (by simpa [DegenerateCtx.tyCtx] using hIn)
      simp only [DegenerateCtx.fill] at hU
      have hPT := proj_type_preservation F D hWFF hWFD hΓ D_n hDn hT p _ hP
      exact hU.append (prophecy_of_silentSteps hWFFn hWFDn
        (preservation_prophecy_star hWFFn hWFDn hU hPT) hSil)
  | ans a rest ih =>
      intro Θ Γ T ē m0 m0' P P' hΓ hT hRed hOK hpm hBase hP hP'
      have hbv : (Choreo.EvalCtx.ans a rest).boundVariables
          = rest.boundVariables ++ a.binders := by
        cases a <;> simp [Choreo.EvalCtx.boundVariables, Choreo.AnsCtx.binders]
      simp only [Choreo.EvalCtx.fill] at hT hP hP'
      rw [hbv, List.append_assoc] at hRed hpm hBase
      have hOK' := hOK
      obtain ⟨nN, hN⟩ := proj_ans_body a hP
      obtain ⟨nN', hN'⟩ := proj_ans_body a hP'
      by_cases hpa : p ∈ a.pn Γ
      · -- 𝒜 survives projection as a degenerate frame
        obtain ⟨B, hTN, hNdb, hCtx, hTyEq, rfl, rfl⟩ :=
          proj_ansCtx_pair_typed hΓ hDn hWFFn hT hpa hP hP' hN hN'
        have hΓ' : ∀ t ∈ a.binders ++ Γ, Choreo.TyEffNodup t := by
          intro t ht
          rcases List.mem_append.mp ht with h | h
          exacts [hNdb t h, hΓ t h]
        have hIn := ih hΓ' hTN hRed hOK' hpm hBase hN hN'
        rw [← hTyEq] at hIn
        simpa [DegenerateCtx.fill] using
          ProphecyProcRedStar.under hWFFn hWFDn (.degFrame B .hole) hCtx hIn
      · -- 𝒜 projects away: the hole's projections are the outer ones, shifted
        have hOut := lem_proj_ansCtx_out F D hWFF hWFD Γ p a hpa hP
        have hOut' := lem_proj_ansCtx_out F D hWFF hWFD Γ p a hpa hP'
        cases a with
        | letA t m1 =>
            simp only [Choreo.AnsCtx.fill, Choreo.AnsCtx.binders, Choreo.AnsCtx.binderCount,
              Choreo.AnsCtx.pn, Finset.mem_union, not_or, List.singleton_append]
              at hT hpa hOut hOut' hRed hpm hOK' hBase
            obtain ⟨-, hNdt, -, hTN⟩ := Choreo.lem_inv_letIn hWFF hWFD hΓ hT
            have hΓ' : ∀ t' ∈ t :: Γ, Choreo.TyEffNodup t' := by
              intro t' ht'
              rcases List.mem_cons.mp ht' with rfl | h
              exacts [hNdt, hΓ t' h]
            have hIn := ih hΓ' hTN hRed hOK' hpm hBase hOut hOut'
            simp only [projCtx, List.map_cons, projTy_bot_of_not_mem hpa.1] at hIn
            exact prophecyStar_unshiftBot hWFDn (by simpa [projCtx] using hIn)
        | selA q r l =>
            simp only [Choreo.AnsCtx.fill, Choreo.AnsCtx.binders, Choreo.AnsCtx.binderCount,
              List.nil_append, Network.shiftProc_zero] at hT hOut hOut' hRed hpm hOK' hBase
            obtain ⟨-, -, hTN⟩ := Choreo.lem_inv_sel hT
            exact ih hΓ hTN hRed hOK' hpm hBase hOut hOut'

theorem proj_ctx_lift_star
    {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
    {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D}
    {p : PName} {D_n : List ProcDef}
    (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) (ctx : Choreo.EvalCtx) :
    ∀ {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} {T : Choreo.Ty} {ē : List Effect}
      {m0 m0' : Choreo} {P P' : Proc} {lbl : Choreo.CLabel},
      (∀ t ∈ Γ, Choreo.TyEffNodup t) →
      Choreo.TypedC F D Θ Γ (ctx.fill m0) T ē →
      ChoreoRed F D (ctx.boundVariables ++ Γ) m0 lbl m0' →
      True →  -- (was `StepOK`: only ever used for typing; see `thm_preservation_red`)
      p ∈ pnChoreo (ctx.boundVariables ++ Γ) m0 →
      (∀ {Θ' : Choreo.PCtx} {T' : Choreo.Ty} {ē' : List Effect} {Q Q' : Proc},
        (∀ t ∈ ctx.boundVariables ++ Γ, Choreo.TyEffNodup t) →
        Choreo.TypedC F D Θ' (ctx.boundVariables ++ Γ) m0 T' ē' →
        ProjChoreo F D hWFF hWFD p (ctx.boundVariables ++ Γ) m0 Q →
        ProjChoreo F D hWFF hWFD p (ctx.boundVariables ++ Γ) m0' Q' →
        ProphecyProcRedStar (projCEffSigs F) D_n (Θ' \ {p})
          (projCtx (ctx.boundVariables ++ Γ) p) (projTy T' p) (projEffRow ē' p) Q Q') →
      ProjChoreo F D hWFF hWFD p Γ (ctx.fill m0) P →
      ProjChoreo F D hWFF hWFD p Γ (ctx.fill m0') P' →
      ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {p}) (projCtx Γ p)
        (projTy T p) (projEffRow ē p) P P' :=
  fun hΓ hT hRed hOK hpm hBase hP hP' =>
    proj_ctx_lift_star_H hDn hWFFn ctx hΓ hT (Choreo.HoleTyped.ofRed hWFF hWFD hRed) hOK hpm hBase hP hP'


-- `.norm` step congruence: the `.norm` instance of `proj_ctx_lift_star`, with
-- `projection_normal_step` at the hole.
theorem projection_normal_ctx
    {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
    {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D}
    {p : PName} {D_n : List ProcDef}
    (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) (ctx : Choreo.EvalCtx) :
    ∀ {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} {T : Choreo.Ty} {ē : List Effect}
      {m0 m0' : Choreo} {P P' : Proc},
      (∀ t ∈ Γ, Choreo.TyEffNodup t) →
      Choreo.TypedC F D Θ Γ (ctx.fill m0) T ē →
      ChoreoRed F D (ctx.boundVariables ++ Γ) m0 .norm m0' →
      p ∈ pnChoreo (ctx.boundVariables ++ Γ) m0 →
      ProjChoreo F D hWFF hWFD p Γ (ctx.fill m0) P →
      ProjChoreo F D hWFF hWFD p Γ (ctx.fill m0') P' →
      ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {p}) (projCtx Γ p)
        (projTy T p) (projEffRow ē p) P P' :=
  fun hΓ hT hRed hpm hP hP' =>
    proj_ctx_lift_star hDn hWFFn ctx hΓ hT hRed trivial hpm
      (fun hΓ' hT' hQ hQ' => projection_normal_step hΓ' hT' hRed hQ hQ' hDn hWFFn) hP hP'

theorem projection_normal
    (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    (hTyped : Choreo.TypedC F D Θ Γ M T ē)
    (hRed: ChoreoNormRed F D Γ M M')
    (hMProj: ProjChoreo F D hWFF hWFD p Γ M P)
    (hM'Proj: ProjChoreo F D hWFF hWFD p Γ M' P')
    (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) :
    ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {p}) (projCtx Γ p)
      (projTy T p) (projEffRow ē p) P P'
     := by
  induction hRed generalizing P P' T ē with
  | base m => rw [ProjChoreo.inj_eq hMProj hM'Proj]; exact .refl _
  | step ctx m0 m0' m0'' hStep hRest ih =>
      -- (2) The intermediate `ctx.fill m0'` is projectable: projectability is
      -- preserved by `.norm` steps (`Projection/Preservation.lean`), and it
      -- stays well typed.
      obtain ⟨Θ', T', ē', -, hTm, hbv⟩ := Choreo.lem_effectsToContexts hWFF hWFD hΓ hTyped
      have hΓ' : ∀ t ∈ ctx.boundVariables ++ Γ, Choreo.TyEffNodup t := by
        intro t ht
        rcases List.mem_append.mp ht with h | h
        exacts [hbv t h, hΓ t h]
      obtain ⟨Qm, hQm⟩ := proj_evalCtx_hole ctx hΓ hTyped hMProj
      obtain ⟨⟨Qm', hQm'⟩, hpn⟩ := proj_norm_red_preserves hΓ' hTm hStep hQm
      obtain ⟨⟨P1, hP1⟩, -⟩ := proj_evalCtx_congr ctx hΓ hTyped hMProj hQm' hpn
      have hT' := Choreo.thm_preservation hWFF hWFD hΓ _ _ _ hTyped
        (Choreo.ChoreoStep.tau_norm p ctx m0 m0' hStep)
      refine ProphecyProcRedStar.append ?_ (ih hT' hP1 hM'Proj)
      -- (1) Congruence.  If `p` occurs in the redex, lift `projection_normal_step`
      -- through `ctx`; if not, the two projections coincide.
      by_cases hpm : p ∈ pnChoreo (ctx.boundVariables ++ Γ) m0
      · exact projection_normal_ctx hDn hWFFn ctx hΓ hTyped hStep hpm hMProj hP1
      · rw [proj_evalCtx_modularity ctx hpm (fun h => hpm (hpn h)) hMProj hP1]
        exact .refl _

end Choreff

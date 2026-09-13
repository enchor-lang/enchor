import Choreff.Choreo.Semantics
import Choreff.Choreo.Typing
import Choreff.Choreo.Properties
import Choreff.Network.Semantics
import Choreff.Network.Typing
import Choreff.Network.Properties
import Choreff.Projection.Properties
import Choreff.Prophecy.Defs
import Choreff.Prophecy.Ctx

namespace Choreff

open Choreo (Choreo ChoreoRed ChoreoNormRed pnChoreo pnVal pnTy)
open Network (Proc Ty TypedN pnProc pnBranches pnHandler EffSig ProcDef WFProcDefs WFEffSigs)
open Prophecy (DegenerateCtx DegenerateFrame DegenerateHdlCtx ProphecyRed ProphecyProcRed ProphecyProcRedStar)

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
    (hDn : IsProjProcDefs F D hWFF hWFD D_n) :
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
                    obtain ⟨nf₀, hPeq₀, hQeq⟩ :=
                      lem_proj_frame_shift (Δ := [t]) hpBig hnNProj' hMProj hpm h2
                        (by simpa using h2')
                    rw [hPeq₀, hQeq]
                    refine hstep (by rw [hPeq₀] at hPty; exact hPty) ?_
                    have hc := ProphecyRed.commute (FSig := projCEffSigs F) (D := D_n)
                      (Θ := Θ \ {p}) (Γ := projCtx Γ p) (ē := projEffRow ē p)
                      nf₀ (DegenerateFrame.lamapp (projTy t p) P1') Pm ?_
                    · simpa [DegenerateFrame.fill, DegenerateFrame.binderCount] using hc
                    · -- the effect-based side condition: when `nf₀` is a handler
                      -- frame, `m1`'s projection must be typeable without its
                      -- effect.  See the note at the top of this file.
                      sorry
      · -- `m` projects to ⊥; `lem_proj_frame` then only gives
        -- `ProcSilentSteps (nf.fill ⊥) Q`, so the commute step has to be
        -- followed by those silent steps lifted under `B`.
        sorry
    · -- 𝒜 projects away (`lem_proj_ansCtx_out`); `P = P'` should hold outright.
      sorry

theorem projection_normal
    (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    (hTyped : Choreo.TypedC F D Θ Γ M T ē)
    (hRed: ChoreoNormRed F D Γ M M')
    (hMProj: ProjChoreo F D hWFF hWFD p Γ M P)
    (hM'Proj: ProjChoreo F D hWFF hWFD p Γ M' P')
    (hDn : IsProjProcDefs F D hWFF hWFD D_n) :
    ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {p}) (projCtx Γ p)
      (projTy T p) (projEffRow ē p) P P'
     := by
  -- use induction on the normal reduction
  sorry

end Choreff

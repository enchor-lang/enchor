import Choreff.Projection.Modularity
import Choreff.Projection.TypePreservation
import Choreff.Prophecy.Substitution

/-!
# Projection through evaluation contexts, at pinned indices

Infrastructure for `projection_normal`'s congruence step: a `.ε` step at the
hole of a Choreo evaluation context is lifted, one layer at a time, to prophecy
steps on the projections.

The indices are *pinned* to projections of Choreo typings, not quantified over
as in `RedStarAt`: `ProphecyRed.commute`'s side condition is relative to the
ambient row, and network inversion of a `handle` frame gives no lower bound on
the hole's row.  So every lemma here types a projected context layer at exactly
the projected Choreo hole indices.
-/

namespace Choreff

open Choreo (CExp ChoreoRed pnCExp pnVal pnTy)
open Network (Exp Ty TypedN ProcDef WFEffSigs WFProcDefs)
open Prophecy (ProphecyProcRedStar)

theorem projTy_arrow_of_mem' {r : PName} {t1 : Choreo.Ty} {ps : Finset PName}
    {ē : EffSet} {t2 : Choreo.Ty}
    (h : r ∈ Choreo.pnTy (.arrow t1 ps ē t2)) :
    projTy (.arrow t1 ps ē t2) r = .arrow (projTy t1 r) (projEffSet ē r) (projTy t2 r) := by
  have hc : r ∈ ps ∨ r ∈ Choreo.pnTy t1 ∨ r ∈ Choreo.pnTy t2 ∨ ∃ e ∈ ē, r ∈ e.params := by
    simp only [Choreo.pnTy, Finset.mem_union, List.mem_toFinset, Choreo.pnEffSet_mem_iff',
      Choreo.pnEff] at h
    tauto
  simp only [projTy, if_pos hc]

theorem Network.ProcEpsStar.ofRed {𝔽 : List Network.EffSig} {𝔻 : List ProcDef} {P Q : Exp}
    (h : Network.ProcRed 𝔽 𝔻 P .ε Q) : Network.ProcEpsStar 𝔽 𝔻 P Q :=
  .single (Network.ProcStep.step P Q [] .ε h)

-- ─── Lemma A: a projected frame is typed at the projected hole indices ───────

/-- The `handle` case.  The hole's type and row are read off the projected
handler's own annotations (`nh.retVarTy`, `nh.contVarTy`), which is what lets
network inversion produce them exactly. -/
theorem proj_handle_frame_typedEC
    {𝔽 : List Choreo.CEffSig} {𝔻 : List Choreo.CProcDef}
    (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻)
    {p : PName} {Γ : Choreo.TyCtx} {Θ : Choreo.PCtx} {𝔻n : List ProcDef}
    (hΓ : Choreo.WFTyCtx Γ)
    (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hWFFn : WFEffSigs (projCEffSigs 𝔽))
    {H : Choreo.CHandler} {N : CExp} {T : Choreo.Ty} {ē : EffSet}
    {nN : Exp} {Hn : Network.Handler}
    (hT : Choreo.TypedC 𝔽 𝔻 Θ Γ (.handle N H) T ē)
    (hProj : ProjCExp 𝔽 𝔻 p Γ (.handle N H) (.handle nN Hn)) :
    ∃ ē₀ : EffSet, Choreo.TypedC 𝔽 𝔻 Θ Γ N H.retVarTy (insert H.eff ē₀) ∧
      Network.TypedEC (projCEffSigs 𝔽) 𝔻n (Θ \ {p}) (projCtx Γ p) [.handle Hn]
        (projTy H.retVarTy p) (projTy T p) (projEffSet (insert H.eff ē₀) p)
        (projEffSet ē p) := by
  have hWFDn := proj_wfProcDefs hWFF hWFD hDn
  have hNT := proj_type_preservation 𝔽 𝔻 hWFF hWFD hΓ 𝔻n hDn hT p _ hProj
  cases hProj with
  | handle_handler _ _ _ _ _ _ _ hh => cases hh
  | handle_in _ _ _ _ _ hps hM hh =>
      cases hh with
      | mk _ eff tx tk tr effBody retBody eff' bodyEff bodyRet hEff' hEffBody' hRetBody' =>
          obtain ⟨t, ē₀, _, rs, _, -, -, -, -, -, -, -, -, -, -, -, hCont, hSubCont, hContΘ,
            -, -, hBody, -⟩ := Choreo.TypedC.inv_handle hWFF hWFD hΓ hT
          refine ⟨ē₀, Choreo.TypedC.mono_pctx 𝔽 𝔻 _ Θ Γ N _ _ hBody (hSubCont.trans hContΘ), ?_⟩
          obtain ⟨τ0, ē0, qs, sig, hTySub, hEffSub, hSig, hName, hPs, hLen, hNodup, hEffTy,
            hContTy, hSubΘ, hEffBody, hRetBody, hP⟩ :=
            Network.TypedN.inv_handle _ _ hWFFn hWFDn _ _ _ _ _ _ hNT
          simp only [Network.Handler.contVarTy, Network.Handler.retVarTy,
            Network.Handler.eff, Choreo.CHandler.eff, Choreo.CHandler.retVarTy,
            Choreo.CHandler.contVarTy] at hContTy hCont hSubCont hps hP ⊢
          -- the row inside the projected continuation type is `projEffSet ē₀ p`
          have hpTk : p ∈ Choreo.pnTy tk := hSubCont (List.mem_toFinset.mpr hps)
          rw [hCont] at hpTk
          have hContTy' := hContTy
          rw [hCont, projTy_arrow_of_mem' hpTk] at hContTy'
          simp only [Ty.arrow.injEq] at hContTy'
          obtain ⟨-, rfl, rfl⟩ := hContTy'
          rw [projEffSet_insert_of_some hEff']
          have hPnRet := Network.TypedN.pn_subset_pctx _ _ hWFFn hWFDn _ _ _ _ _ hRetBody
          have hPnP := Network.TypedN.pn_subset_pctx _ _ hWFFn hWFDn _ _ _ _ _ hP
          have hPnOut := Network.TypedN.pn_subset_pctx _ _ hWFFn hWFDn _ _ _ _ _ hNT
          have hEC := Network.TypedEC.handle_qs [] (.mk eff' (projTy tx p) (projTy tk p) bodyEff
              (projTy tr p) bodyRet) (projTy t p) (projTy t p)
            (projEffSet ē₀ p) (projEffSet ē₀ p) qs sig hSig hName hPs hLen hNodup hEffTy
            hContTy
            hSubΘ hPnP.1 hEffBody hRetBody (.empty _ _ hPnRet.1 hPnRet.2)
          exact .sub _ _ _ _ _ _ _ _ _ (Network.TySub.refl _ _ hPnP.1) hTySub
            ⟨EffSet.subset_refl _, hPnP.2⟩ hEffSub hEC

/-- **Lemma A.**  When `p` occurs in the hole's contents, the projection of
`f[N]` is `ℱn[⟦N⟧]` for a network frame `ℱn` that is typed from the projected
Choreo hole indices to the projected outer ones.  The frame is produced here
rather than taken from `proj_frame`, because it is not determined by the
filled term alone (`v v` fits both `v •` and `• v`).

The second filler `N'` is the other side of the step: its projection is reached
from `ℱn[⟦N'⟧]` by silent steps (in zero steps, unless `p` has left `N'`). -/
theorem proj_frame_pair_typed
    {𝔽 : List Choreo.CEffSig} {𝔻 : List Choreo.CProcDef}
    (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻)
    {p : PName} {Γ : Choreo.TyCtx} {Θ : Choreo.PCtx} {𝔻n : List ProcDef}
    (hΓ : Choreo.WFTyCtx Γ)
    (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hWFFn : WFEffSigs (projCEffSigs 𝔽))
    {ℱ : Choreo.Frame} {N N' : CExp} {T : Choreo.Ty} {ē : EffSet}
    {P P' nN nN' : Exp}
    (hT : Choreo.TypedC 𝔽 𝔻 Θ Γ (ℱ.fill N) T ē)
    (hpN : p ∈ pnCExp Γ N)
    (hProj : ProjCExp 𝔽 𝔻 p Γ (ℱ.fill N) P)
    (hProj' : ProjCExp 𝔽 𝔻 p Γ (ℱ.fill N') P')
    (hN : ProjCExp 𝔽 𝔻 p Γ N nN)
    (hN' : ProjCExp 𝔽 𝔻 p Γ N' nN') :
    ∃ (ℱn : Network.Frame) (T' : Choreo.Ty) (ē' : EffSet),
      Choreo.TypedC 𝔽 𝔻 Θ Γ N T' ē' ∧
      Network.TypedEC (projCEffSigs 𝔽) 𝔻n (Θ \ {p}) (projCtx Γ p) [ℱn]
        (projTy T' p) (projTy T p) (projEffSet ē' p) (projEffSet ē p) ∧
      P = ℱn.fill nN ∧ Network.ProcEpsStar (projCEffSigs 𝔽) 𝔻n (ℱn.fill nN') P' := by
  have hWFDn := proj_wfProcDefs hWFF hWFD hDn
  have hPT := proj_type_preservation 𝔽 𝔻 hWFF hWFD hΓ 𝔻n hDn hT p P hProj
  have hPnOut := Network.TypedN.pn_subset_pctx _ _ hWFFn hWFDn _ _ _ _ _ hPT
  cases ℱ with
  | appR V =>
      simp only [Choreo.Frame.fill] at hT hProj hProj'
      obtain ⟨t, ps, ē₁, hV, hē₁, hNt⟩ := Choreo.TypedC.inv_app hWFF hWFD hΓ hT
      cases hProj with
      | app_bot _ _ _ _ _ hp _ _ => exact absurd (Or.inr hpN) hp
      | app_in _ _ _ v PM _ hv hPM =>
          obtain rfl : PM = nN := ProjCExp.inj_eq hPM hN
          have hvT := Network.TypedN.val_effectFree _ _ _ _ _ _ _
            (proj_type_preservation 𝔽 𝔻 hWFF hWFD hΓ 𝔻n hDn hV p _ (.val _ _ _ hv))
          have hEC : Network.TypedEC (projCEffSigs 𝔽) 𝔻n (Θ \ {p}) (projCtx Γ p)
              [.appR v] (projTy t p) (projTy T p) (projEffSet ē p) (projEffSet ē p) := by
            by_cases hpA : p ∈ Choreo.pnTy (.arrow t ps ē₁ T)
            · rw [projTy_arrow_of_mem' hpA] at hvT
              -- widen the latent row ē₁ ⊆ ē on the network side.
              obtain ⟨hSub, -⟩ := proj_latent_widen hWFF hWFD hΓ hV hē₁ hNt p
              exact .appR [] v _ _ _ _ _
                (.sub _ _ _ _ _ _ _ hvT hSub ⟨List.Subset.refl _, by simp [Network.pnEffSet]⟩)
                (.empty _ _ hPnOut.1 hPnOut.2)
            · have ht : projTy t p = .bot := projTy_bot_of_not_mem
                (fun h => hpA (by simp [Choreo.pnTy, h]))
              have hT' : projTy T p = .bot := projTy_bot_of_not_mem
                (fun h => hpA (by simp [Choreo.pnTy, h]))
              rw [projTy_bot_of_not_mem hpA] at hvT
              rw [ht, hT']
              rw [hT'] at hPnOut
              exact .appRBot [] v _ _ _ hvT (.empty _ _ hPnOut.1 hPnOut.2)
          refine ⟨.appR v, t, ē, hNt, hEC, rfl, ?_⟩
          cases hProj' with
          | app_in _ _ _ v' PM' _ hv' hPM' =>
              obtain rfl : v = v' := ProjVal.inj_eq hv hv'
              obtain rfl : nN' = PM' := ProjCExp.inj_eq hN' hPM'
              exact .refl
          | app_bot _ _ _ v' PM' hp' hv' hPM' =>
              simp only [not_or] at hp'
              obtain rfl : v = v' := ProjVal.inj_eq hv hv'
              obtain rfl : v = .bot := (ProjVal.eq_bot_iff hv).mpr hp'.1
              obtain rfl : nN' = .val .bot := (ProjCExp.eq_bot_iff hN').mpr hp'.2
              exact Network.ProcEpsStar.ofRed .pBot
  | ite q mt me =>
      simp only [Choreo.Frame.fill] at hT hProj hProj'
      obtain ⟨hqΘ, hNt, hmt, hme⟩ := Choreo.TypedC.inv_ite hT
      cases hProj with
      | ite_owner _ _ _ _ PM PM1 PM2 hM hM1 hM2 =>
          obtain rfl : PM = nN := ProjCExp.inj_eq hM hN
          have hT1 := proj_type_preservation 𝔽 𝔻 hWFF hWFD hΓ 𝔻n hDn hmt p _ hM1
          have hT2 := proj_type_preservation 𝔽 𝔻 hWFF hWFD hΓ 𝔻n hDn hme p _ hM2
          have hB : projTy (.boolAt p) p = .bool := by simp [projTy]
          refine ⟨.ite PM1 PM2, .boolAt p, ē, hNt, ?_, rfl, ?_⟩
          · rw [hB]
            exact .ite [] PM1 PM2 _ _ _ _ hT1 hT2 (.empty _ _ hPnOut.1 hPnOut.2)
          · cases hProj' with
            | ite_owner _ _ _ _ PM' PM1' PM2' hM' hM1' hM2' =>
                obtain rfl := ProjCExp.inj_eq hM1 hM1'
                obtain rfl := ProjCExp.inj_eq hM2 hM2'
                obtain rfl := ProjCExp.inj_eq hN' hM'
                exact .refl
            | ite_obs_in _ _ _ _ _ _ _ _ _ _ hpq => exact absurd rfl hpq
            | ite_obs_out _ _ _ _ _ _ _ _ _ hpq => exact absurd rfl hpq
      | ite_obs_out _ _ _ _ _ _ _ hpM => exact absurd hpN hpM
      | ite_obs_in _ _ _ _ PM PM1 PM2 merged _ _ hpq hM hM1 hM2 hMerge =>
          obtain rfl : PM = nN := ProjCExp.inj_eq hM hN
          have hT1 := proj_type_preservation 𝔽 𝔻 hWFF hWFD hΓ 𝔻n hDn hmt p _ hM1
          have hT2 := proj_type_preservation 𝔽 𝔻 hWFF hWFD hΓ 𝔻n hDn hme p _ hM2
          have hMT := MergeExp.typed hMerge hT1 hT2
          have hW : TypedN (projCEffSigs 𝔽) 𝔻n (Θ \ {p}) (.bot :: projCtx Γ p)
              (Network.shiftExp 0 1 merged) (projTy T p) (projEffSet ē p) := by
            simpa using Network.TypedN.weaken_general _ _ _ (projCtx Γ p) [.bot] [] merged _ _
              (by simpa using hMT)
          have hLam := TypedN.abs _ _ .bot (projTy T p) (projEffSet ē p) _ hW
            (by simp only [Network.pnTy, Finset.empty_union]
                exact Finset.union_subset hPnOut.1 hPnOut.2)
          have hB : projTy (.boolAt q) p = .bot :=
            projTy_bot_of_not_mem (by simpa [Choreo.pnTy] using hpq)
          refine ⟨.appR (.lam .bot (Network.shiftExp 0 1 merged)), .boolAt q, ē, hNt,
            ?_, rfl, ?_⟩
          · rw [hB]
            exact .appR [] _ _ _ _ _ _ hLam (.empty _ _ hPnOut.1 hPnOut.2)
          · cases hProj' with
            | ite_owner _ _ _ _ _ _ _ _ _ _ => exact absurd rfl hpq
            | ite_obs_in _ _ _ _ PM' PM1' PM2' merged' _ _ _ hM' hM1' hM2' hMerge' =>
                obtain rfl := ProjCExp.inj_eq hM1 hM1'
                obtain rfl := ProjCExp.inj_eq hM2 hM2'
                obtain rfl := MergeExp.inj_eq hMerge hMerge'
                obtain rfl := ProjCExp.inj_eq hN' hM'
                exact .refl
            | ite_obs_out _ _ _ _ PM1' PM2' merged' hpM' _ _ hM1' hM2' hMerge' =>
                obtain rfl := ProjCExp.inj_eq hM1 hM1'
                obtain rfl := ProjCExp.inj_eq hM2 hM2'
                obtain rfl := MergeExp.inj_eq hMerge hMerge'
                obtain rfl : nN' = .val .bot := (ProjCExp.eq_bot_iff hN').mpr hpM'
                have hβ := Network.ProcRed.pApp (𝔽 := projCEffSigs 𝔽) (𝔻 := 𝔻n)
                  .bot (Network.shiftExp 0 1 merged) .bot
                rw [Network.subst_shift_cancel] at hβ
                exact Network.ProcEpsStar.ofRed hβ
  | letL t M₂ =>
      simp only [Choreo.Frame.fill] at hT hProj hProj'
      obtain ⟨hPnt, hNdt, hNt, hm₂⟩ := Choreo.TypedC.inv_letIn hWFF hWFD hΓ hT
      have hΓt : Choreo.WFTyCtx (t :: Γ) := hΓ.cons hNdt
      cases hProj with
      | letIn_obs _ _ _ _ _ hp _ => exact absurd (Or.inr hpN) hp
      | letIn_in _ _ _ _ P1 P2 _ h1 h2 =>
          obtain rfl : P1 = nN := ProjCExp.inj_eq h1 hN
          have hNT := proj_type_preservation 𝔽 𝔻 hWFF hWFD hΓ 𝔻n hDn hNt p _ h1
          have hPnN := Network.TypedN.pn_subset_pctx _ _ hWFFn hWFDn _ _ _ _ _ hNT
          have hP2T : TypedN (projCEffSigs 𝔽) 𝔻n (Θ \ {p}) (projTy t p :: projCtx Γ p) P2
              (projTy T p) (projEffSet ē p) := by
            simpa [projCtx] using proj_type_preservation 𝔽 𝔻 hWFF hWFD hΓt 𝔻n hDn hm₂ p _ h2
          have hLam := TypedN.abs _ _ (projTy t p) (projTy T p) (projEffSet ē p) _ hP2T
            (by simp only [Network.pnTy]
                exact Finset.union_subset (Finset.union_subset hPnN.1 hPnOut.1) hPnOut.2)
          refine ⟨.appR (.lam (projTy t p) P2), t, ē, hNt,
            .appR [] _ _ _ _ _ _ hLam (.empty _ _ hPnOut.1 hPnOut.2), rfl, ?_⟩
          cases hProj' with
          | letIn_in _ _ _ _ P1' P2' _ h1' h2' =>
              obtain rfl := ProjCExp.inj_eq h2 h2'
              obtain rfl := ProjCExp.inj_eq hN' h1'
              exact .refl
          | letIn_obs _ _ _ _ _ hp' h2' =>
              simp only [not_or] at hp'
              obtain rfl := ProjCExp.inj_eq h2 h2'
              obtain rfl : nN' = .val .bot := (ProjCExp.eq_bot_iff hN').mpr hp'.2
              have hβ := Network.ProcRed.pApp (𝔽 := projCEffSigs 𝔽) (𝔻 := 𝔻n)
                (projTy t p) (Network.shiftExp 0 1 P') .bot
              rw [Network.subst_shift_cancel] at hβ
              exact Network.ProcEpsStar.ofRed hβ
  | handle H =>
      simp only [Choreo.Frame.fill] at hT hProj hProj'
      -- the handled body is typed at `H.eff.params`, so `p ∈ pn(N)` puts `p` there
      have hpH : p ∈ H.eff.params := by
        obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hBody, -⟩ :=
          Choreo.TypedC.inv_handle hWFF hWFD hΓ hT
        exact List.mem_toFinset.mp ((Choreo.TypedC.pn_subset_pctx hWFF hWFD hBody).1 hpN)
      cases hProj with
      | handle_handler _ _ _ _ hps _ _ _ => exact absurd hpH hps
      | handle_bot _ _ _ hps _ => exact absurd hpH hps
      | handle_in _ _ _ PM Hn hps hM hh =>
          obtain rfl : PM = nN := ProjCExp.inj_eq hM hN
          obtain ⟨ē₀, hNt, hEC⟩ :=
            proj_handle_frame_typedEC hWFF hWFD hΓ hDn hWFFn hT (.handle_in _ _ _ _ _ hps hM hh)
          refine ⟨.handle Hn, H.retVarTy, insert H.eff ē₀, hNt, hEC, rfl, ?_⟩
          cases hProj' with
          | handle_in _ _ _ PM' Hn' _ hM' hh' =>
              obtain rfl := ProjHandlerInScope.inj_eq hh hh'
              obtain rfl := ProjCExp.inj_eq hN' hM'
              exact .refl
          | handle_handler _ _ _ _ hps' _ _ _ => exact absurd hpH hps'
          | handle_bot _ _ _ hps' _ => exact absurd hpH hps'

-- ─── Lemma B: a kept answering context projects to a typed degenerate frame ─

/-- **Lemma B.**  If `p ∈ 𝒜.pn`, the answering context survives projection as a
`Network.DegenerateFrame` `B` on both sides of the step, typed with the hole at the
*outer* projected indices (Choreo's inversions give the body at the outer
`T | ē` exactly). -/
theorem proj_ansCtx_pair_typed
    {𝔽 : List Choreo.CEffSig} {𝔻 : List Choreo.CProcDef}
    (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻)
    {p : PName} {Γ : Choreo.TyCtx} {Θ : Choreo.PCtx} {𝔻n : List ProcDef}
    (hΓ : Choreo.WFTyCtx Γ)
    (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hWFFn : WFEffSigs (projCEffSigs 𝔽))
    {𝒜 : Choreo.AnsCtx} {N N' : CExp} {T : Choreo.Ty} {ē : EffSet}
    {P P' nN nN' : Exp}
    (hT : Choreo.TypedC 𝔽 𝔻 Θ Γ (𝒜.fill N) T ē)
    (hpa : p ∈ 𝒜.pn Γ)
    (hProj : ProjCExp 𝔽 𝔻 p Γ (𝒜.fill N) P)
    (hProj' : ProjCExp 𝔽 𝔻 p Γ (𝒜.fill N') P')
    (hN : ProjCExp 𝔽 𝔻 p (𝒜.binders ++ Γ) N nN)
    (hN' : ProjCExp 𝔽 𝔻 p (𝒜.binders ++ Γ) N' nN') :
    ∃ B : Network.DegenerateFrame,
      Choreo.TypedC 𝔽 𝔻 Θ (𝒜.binders ++ Γ) N T ē ∧
      (Choreo.WFTyCtx 𝒜.binders) ∧
      Network.TypedContext (projCEffSigs 𝔽) 𝔻n (Θ \ {p}) (projCtx Γ p)
        (.degFrame B .hole) (projTy T p) (projEffSet ē p) (projTy T p) (projEffSet ē p) ∧
      (Network.Context.degFrame B .hole).tyCtx ++ projCtx Γ p = projCtx (𝒜.binders ++ Γ) p ∧
      P = B.fill nN ∧ P' = B.fill nN' := by
  have hWFDn := proj_wfProcDefs hWFF hWFD hDn
  have hPT := proj_type_preservation 𝔽 𝔻 hWFF hWFD hΓ 𝔻n hDn hT p P hProj
  have hPnOut := Network.TypedN.pn_subset_pctx _ _ hWFFn hWFDn _ _ _ _ _ hPT
  cases 𝒜 with
  | letA t M₁ =>
      simp only [Choreo.AnsCtx.fill, Choreo.AnsCtx.binders, Choreo.AnsCtx.pn,
        List.singleton_append] at hT hpa hProj hProj' hN hN' ⊢
      obtain ⟨-, hNdt, hm1, hNt⟩ := Choreo.TypedC.inv_letIn hWFF hWFD hΓ hT
      cases hProj with
      | letIn_obs _ _ _ _ _ hp _ => exact absurd (Finset.mem_union.mp hpa) hp
      | letIn_in _ _ _ _ P1 P2 _ h1 h2 =>
          obtain rfl : P2 = nN := ProjCExp.inj_eq h2 hN
          cases hProj' with
          | letIn_obs _ _ _ _ _ hp _ => exact absurd (Finset.mem_union.mp hpa) hp
          | letIn_in _ _ _ _ P1' P2' _ h1' h2' =>
              obtain rfl : P1 = P1' := ProjCExp.inj_eq h1 h1'
              obtain rfl : P2' = nN' := ProjCExp.inj_eq h2' hN'
              have hP1T := proj_type_preservation 𝔽 𝔻 hWFF hWFD hΓ 𝔻n hDn hm1 p P1 h1
              have hPn1 := Network.TypedN.pn_subset_pctx _ _ hWFFn hWFDn _ _ _ _ _ hP1T
              refine ⟨.lamapp (projTy t p) P1, hNt, by simpa using hNdt, ?_,
                by simp [Network.Context.tyCtx, Network.DegenerateFrame.tyCtx, projCtx], rfl, rfl⟩
              exact .dfLamapp _ _ _ .hole _ _ _ _ (.hole _ _ _) hP1T
                (by simp only [Network.pnTy]
                    exact Finset.union_subset (Finset.union_subset hPn1.1 hPnOut.1) hPn1.2)
  | selA q r l =>
      simp only [Choreo.AnsCtx.fill, Choreo.AnsCtx.binders, Choreo.AnsCtx.pn,
        List.nil_append] at hT hpa hProj hProj' hN hN' ⊢
      obtain ⟨hqΘ, hrΘ, hNt⟩ := Choreo.TypedC.inv_sel hT
      have hmemΘ : ∀ x, x ∈ Θ → p ≠ x → x ∈ Θ \ {p} := fun x hx hne => by
        simp only [Finset.mem_sdiff, Finset.mem_singleton]; exact ⟨hx, fun h => hne h.symm⟩
      cases hProj with
      | select_sender _ _ _ _ PM hpr hM =>
          obtain rfl : PM = nN := ProjCExp.inj_eq hM hN
          refine ⟨.select r l, hNt, by simp,
            .dfSelect _ r l .hole _ _ _ _ (hmemΘ r hrΘ hpr) (.hole _ _ _),
            by simp [Network.Context.tyCtx, Network.DegenerateFrame.tyCtx], rfl, ?_⟩
          cases hProj' with
          | select_sender _ _ _ _ PM' _ hM' =>
              obtain rfl := ProjCExp.inj_eq hN' hM'
              rfl
          | select_receiver _ _ _ _ _ hpq _ => exact absurd rfl hpq
          | select_obs _ _ _ _ _ _ hpq _ _ => exact absurd rfl hpq
      | select_receiver _ _ _ _ PM hpq hM =>
          obtain rfl : PM = nN := ProjCExp.inj_eq hM hN
          refine ⟨.offer q l, hNt, by simp,
            .dfOffer _ q l .hole _ _ _ _ (hmemΘ q hqΘ hpq) (.hole _ _ _),
            by simp [Network.Context.tyCtx, Network.DegenerateFrame.tyCtx], rfl, ?_⟩
          cases hProj' with
          | select_receiver _ _ _ _ PM' _ hM' =>
              obtain rfl := ProjCExp.inj_eq hN' hM'
              rfl
          | select_sender _ _ _ _ _ hpq' _ => exact absurd rfl hpq'
          | select_obs _ _ _ _ _ _ _ hpr _ => exact absurd rfl hpr
      | select_obs _ _ _ _ _ _ hpq hpr _ =>
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpa
          rcases hpa with rfl | rfl
          · exact absurd rfl hpq
          · exact absurd rfl hpr

-- ─── Lemma C: reading a pinned reduction back from under a `⊥` binder ───────

/-- A dropped `let` layer puts the hole's projection under a `⊥`-typed binder
it does not use.  Substituting `⊥` for that binder undoes the shift and keeps
the (term-variable-free) indices. -/
theorem prophecyStar_unshiftBot {𝔽 : List Network.EffSig} {𝔻 : List ProcDef}
    {Θ : Network.PCtx} (hWFD : WFProcDefs 𝔽 𝔻)
    {Γ : Network.TyCtx} {τ : Ty} {ē : EffSet} {X X' : Exp}
    (h : ProphecyProcRedStar 𝔽 𝔻 Θ (.bot :: Γ) τ ē
      (Network.shiftExp 0 1 X) (Network.shiftExp 0 1 X')) :
    ProphecyProcRedStar 𝔽 𝔻 Θ Γ τ ē X X' := by
  have key : ∀ {A B : Exp}, ProphecyProcRedStar 𝔽 𝔻 Θ (.bot :: Γ) τ ē A B →
      ProphecyProcRedStar 𝔽 𝔻 Θ Γ τ ē
        (Network.substExp 0 .bot A) (Network.substExp 0 .bot B) := by
    intro A B hAB
    induction hAB using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | @head A B hStep _ ih =>
        rcases prophecy_sub (Γ₁ := []) hWFD (TypedN.bot Θ Γ) (by simpa using hStep) with h | h
        · exact .head h ih
        · simp only [List.length_nil] at h; rw [h]; exact ih
  simpa [Network.subst_shift_cancel] using key h

-- ─── Lemma D: modularity through an evaluation context ──────────────────────

/-- A Choreo evaluation context as a modularity `Context`. -/
def evalCtxToContext : Choreo.EvalCtx → Context
  | .nil => .nil
  | .frame (.appR V) rest => .appR V (evalCtxToContext rest)
  | .frame (.ite q mt me) rest => .ite q (evalCtxToContext rest) mt me
  | .frame (.letL t M) rest => .letL t (evalCtxToContext rest) M
  | .frame (.handle H) rest => .handle (evalCtxToContext rest) H
  | .ans (.letA t M) rest => .letR t M (evalCtxToContext rest)
  | .ans (.selA q r l) rest => .sel q r l (evalCtxToContext rest)

theorem evalCtxToContext_fill (ℰ : Choreo.EvalCtx) (M : CExp) :
    (evalCtxToContext ℰ).fill M = ℰ.fill M := by
  induction ℰ with
  | nil => simp [evalCtxToContext, Context.fill, Choreo.EvalCtx.fill]
  | frame ℱ rest ih =>
      cases ℱ <;> simp [evalCtxToContext, Context.fill, Choreo.EvalCtx.fill, ih]
  | ans 𝒜 rest ih =>
      cases 𝒜 <;> simp [evalCtxToContext, Context.fill, Choreo.EvalCtx.fill, ih]

theorem evalCtxToContext_binders (ℰ : Choreo.EvalCtx) :
    (evalCtxToContext ℰ).binders = ℰ.boundVariables := by
  induction ℰ with
  | nil => simp [evalCtxToContext, Context.binders, Choreo.EvalCtx.boundVariables]
  | frame ℱ rest ih =>
      cases ℱ <;> simp [evalCtxToContext, Context.binders, Choreo.EvalCtx.boundVariables, ih]
  | ans 𝒜 rest ih =>
      cases 𝒜 <;> simp [evalCtxToContext, Context.binders, Choreo.EvalCtx.boundVariables, ih]

/-- **Lemma D.**  If `p` occurs in neither hole filler, the two filled contexts
project identically. -/
theorem proj_evalCtx_modularity
    {𝔽 : List Choreo.CEffSig} {𝔻 : List Choreo.CProcDef}
    {p : PName} {Γ : Choreo.TyCtx} (ℰ : Choreo.EvalCtx) {M M' : CExp} {P P' : Exp}
    (hM : p ∉ pnCExp (ℰ.boundVariables ++ Γ) M)
    (hM' : p ∉ pnCExp (ℰ.boundVariables ++ Γ) M')
    (hP : ProjCExp 𝔽 𝔻 p Γ (ℰ.fill M) P)
    (hP' : ProjCExp 𝔽 𝔻 p Γ (ℰ.fill M') P') :
    P = P' := by
  rw [← evalCtxToContext_fill] at hP hP'
  rw [← evalCtxToContext_binders] at hM hM'
  exact ProjCExp.modularity 𝔽 𝔻 Γ _ M M' p hM hM' hP hP'

end Choreff

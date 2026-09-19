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
import Choreff.Prophecy.Substitution

/-!
# Projection through evaluation contexts, at pinned indices

Infrastructure for `projection_normal`'s congruence step: a `.norm` step at the
hole of a Choreo evaluation context is lifted, one layer at a time, to prophecy
steps on the projections.

The indices are *pinned* to projections of Choreo typings, not quantified over
as in `RedStarAt`: `ProphecyRed.commute`'s side condition is relative to the
ambient row, and network inversion of a `handle` frame gives no lower bound on
the hole's row.  So every lemma here types a projected context layer at exactly
the projected Choreo hole indices.
-/

namespace Choreff

open Choreo (Choreo ChoreoRed pnChoreo pnVal pnTy)
open Network (Proc Ty TypedN ProcDef WFEffSigs WFProcDefs)
open Prophecy (DegenerateCtx DegenerateFrame ProphecyProcRedStar)

theorem projTy_arrow_of_mem' {r : PName} {t1 : Choreo.Ty} {ps : List PName}
    {ē : List Effect} {t2 : Choreo.Ty}
    (h : r ∈ Choreo.pnTy (.arrow t1 ps ē t2)) :
    projTy (.arrow t1 ps ē t2) r = .arrow (projTy t1 r) (projEffRow ē r) (projTy t2 r) := by
  have hc : r ∈ ps ∨ r ∈ Choreo.pnTy t1 ∨ r ∈ Choreo.pnTy t2 ∨
      ē.any (fun e => decide (r ∈ e.params)) = true := by
    simp only [Choreo.pnTy, Finset.mem_union, List.mem_toFinset] at h
    rcases h with ((h | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · right; right; right
      simp only [List.any_eq_true, decide_eq_true_eq]
      simpa [Choreo.pnEff] using (Choreo.pnEffRow_mem_iff' _ _).mp h
  simp only [projTy, if_pos hc]

theorem projEffRow_cons_some {e e' : Effect} {ē : List Effect} {p : PName}
    (h : projEffect e p = some e') :
    projEffRow (e :: ē) p = e' :: projEffRow ē p := by
  simp only [projEffRow_eq_filterMap, List.filterMap_cons, h]

theorem ProcSilentSteps.ofRed {FSig : List Network.EffSig} {D : List ProcDef} {P Q : Proc}
    (h : Network.ProcRed FSig D P .silent Q) : ProcSilentSteps FSig D P Q :=
  .step (Network.ProcStep.step P Q [] .silent h) (.refl _)

-- ─── Lemma A: a projected frame is typed at the projected hole indices ───────

/-- The `handle` case.  The hole's type and row are read off the projected
handler's own annotations (`nh.retVarTy`, `nh.contVarTy`), which is what lets
network inversion produce them exactly. -/
theorem proj_handle_frame_typedEC
    {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
    {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D}
    {p : PName} {Γ : Choreo.TyCtx} {Θ : Choreo.PCtx} {D_n : List ProcDef}
    (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : WFEffSigs (projCEffSigs F))
    {H : Choreo.CHandler} {N : Choreo} {T : Choreo.Ty} {ē : List Effect}
    {nN : Proc} {nh : Network.Handler}
    (hT : Choreo.TypedC F D Θ Γ (.handle N H) T ē)
    (hProj : ProjChoreo F D hWFF hWFD p Γ (.handle N H) (.handle nN nh)) :
    ∃ ē₀ : List Effect, Choreo.TypedC F D Θ Γ N H.retVarTy (H.eff :: ē₀) ∧
      Network.TypedEC (projCEffSigs F) D_n (Θ \ {p}) (projCtx Γ p) [.handle nh]
        (projTy H.retVarTy p) (projTy T p) (projEffRow (H.eff :: ē₀) p)
        (projEffRow ē p) := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  have hNT := proj_type_preservation F D hWFF hWFD hΓ D_n hDn hT p _ hProj
  cases hProj with
  | handle_in _ _ _ _ _ hps hM hh =>
      cases hh with
      | mk _ eff tx tk tr effBody retBody eff' bodyEff bodyRet hEff' hEffBody' hRetBody' =>
          obtain ⟨t, ē₀, _, rs, _, -, -, -, -, -, -, -, -, -, -, -, hCont, hSubCont, hContΘ,
            -, -, hBody⟩ := Choreo.lem_inv_handle hWFF hWFD hΓ hT
          refine ⟨ē₀, Choreo.lem_pctx_extend F D _ Θ Γ N _ _ hBody (hSubCont.trans hContΘ), ?_⟩
          obtain ⟨τ0, ē0, qs, sig, hTySub, hEffSub, hSig, hName, hPs, hLen, hNodup, hEffTy,
            hContTy, hSubΘ, hEffBody, hRetBody, hP⟩ :=
            Network.lem_inv_handle _ _ hWFFn hWFDn _ _ _ _ _ _ hNT
          simp only [Network.Handler.contVarTy, Network.Handler.retVarTy,
            Network.Handler.eff, Choreo.CHandler.eff, Choreo.CHandler.retVarTy,
            Choreo.CHandler.contVarTy] at hContTy hCont hSubCont hps hP ⊢
          -- the row inside the projected continuation type is `projEffRow ē₀ p`
          have hpTk : p ∈ Choreo.pnTy tk := hSubCont (List.mem_toFinset.mpr hps)
          rw [hCont] at hpTk
          have hContTy' := hContTy
          rw [hCont, projTy_arrow_of_mem' hpTk] at hContTy'
          simp only [Ty.arrow.injEq] at hContTy'
          obtain ⟨-, rfl, rfl⟩ := hContTy'
          rw [projEffRow_cons_some hEff']
          have hPnRet := Network.lem_pn_in_pctx _ _ hWFFn hWFDn _ _ _ _ _ hRetBody
          have hPnP := Network.lem_pn_in_pctx _ _ hWFFn hWFDn _ _ _ _ _ hP
          have hPnOut := Network.lem_pn_in_pctx _ _ hWFFn hWFDn _ _ _ _ _ hNT
          have hEC := Network.TypedEC.handle [] (.mk eff' (projTy tx p) (projTy tk p) bodyEff
              (projTy tr p) bodyRet) (projTy t p) (projTy t p)
            (projEffRow ē₀ p) (projEffRow ē₀ p) qs sig hSig hName hPs hLen hNodup hEffTy
            hContTy
            hSubΘ hPnP.1 hEffBody hRetBody (.empty _ _ hPnRet.1 hPnRet.2)
          exact .sub _ _ _ _ _ _ _ _ _ (Network.TySub.refl _ _ hPnP.1) hTySub
            ⟨List.Subset.refl _, hPnP.2⟩ hEffSub hEC

/-- **Lemma A.**  When `p` occurs in the hole's contents, the projection of
`f[N]` is `nf[⟦N⟧]` for a network frame `nf` that is typed from the projected
Choreo hole indices to the projected outer ones.  The frame is produced here
rather than taken from `lem_proj_frame`, because it is not determined by the
filled term alone (`v v` fits both `v •` and `• v`).

The second filler `N'` is the other side of the step: its projection is reached
from `nf[⟦N'⟧]` by silent steps (in zero steps, unless `p` has left `N'`). -/
theorem proj_frame_pair_typed
    {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
    {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D}
    {p : PName} {Γ : Choreo.TyCtx} {Θ : Choreo.PCtx} {D_n : List ProcDef}
    (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : WFEffSigs (projCEffSigs F))
    {f : Choreo.Frame} {N N' : Choreo} {T : Choreo.Ty} {ē : List Effect}
    {P P' nN nN' : Proc}
    (hT : Choreo.TypedC F D Θ Γ (f.fill N) T ē)
    (hpN : p ∈ pnChoreo Γ N)
    (hProj : ProjChoreo F D hWFF hWFD p Γ (f.fill N) P)
    (hProj' : ProjChoreo F D hWFF hWFD p Γ (f.fill N') P')
    (hN : ProjChoreo F D hWFF hWFD p Γ N nN)
    (hN' : ProjChoreo F D hWFF hWFD p Γ N' nN') :
    ∃ (nf : Network.Frame) (T' : Choreo.Ty) (ē' : List Effect),
      Choreo.TypedC F D Θ Γ N T' ē' ∧
      Network.TypedEC (projCEffSigs F) D_n (Θ \ {p}) (projCtx Γ p) [nf]
        (projTy T' p) (projTy T p) (projEffRow ē' p) (projEffRow ē p) ∧
      P = nf.fill nN ∧ ProcSilentSteps (projCEffSigs F) D_n (nf.fill nN') P' := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  have hPT := proj_type_preservation F D hWFF hWFD hΓ D_n hDn hT p P hProj
  have hPnOut := Network.lem_pn_in_pctx _ _ hWFFn hWFDn _ _ _ _ _ hPT
  cases f with
  | appR V =>
      simp only [Choreo.Frame.fill] at hT hProj hProj'
      obtain ⟨t, ps, hV, hNt⟩ := Choreo.lem_inv_app hWFF hWFD hΓ hT
      cases hProj with
      | app_bot _ _ _ _ _ hp _ _ => exact absurd (Or.inr hpN) hp
      | app_in _ _ _ v PM _ hv hPM =>
          obtain rfl : PM = nN := ProjChoreo.inj_eq hPM hN
          have hvT := Network.lem_val_EffectFree _ _ _ _ _ _ _
            (proj_type_preservation F D hWFF hWFD hΓ D_n hDn hV p _ (.val _ _ _ hv))
          have hEC : Network.TypedEC (projCEffSigs F) D_n (Θ \ {p}) (projCtx Γ p)
              [.appR v] (projTy t p) (projTy T p) (projEffRow ē p) (projEffRow ē p) := by
            by_cases hpA : p ∈ Choreo.pnTy (.arrow t ps ē T)
            · rw [projTy_arrow_of_mem' hpA] at hvT
              exact .appR [] v _ _ _ _ _ hvT (.empty _ _ hPnOut.1 hPnOut.2)
            · have ht : projTy t p = .bot := projTy_bot_of_not_mem
                (fun h => hpA (by simp [Choreo.pnTy, h]))
              have hT' : projTy T p = .bot := projTy_bot_of_not_mem
                (fun h => hpA (by simp [Choreo.pnTy, h]))
              rw [projTy_bot_of_not_mem hpA] at hvT
              rw [ht, hT']
              rw [hT'] at hPnOut
              have hSub : Network.TySub (Θ \ {p}) .bot (.arrow .bot (projEffRow ē p) .bot) :=
                Network.TySub.trans _ _ _ .bot_unfold
                  (.arrow .bot .bot .bot .bot _ _ .bot .bot ⟨List.nil_subset _, hPnOut.2⟩)
              exact .appR [] v _ _ _ _ _
                (.sub _ _ _ _ _ _ _ hvT hSub ⟨List.Subset.refl _, by simp [Network.pnEffRow]⟩)
                (.empty _ _ hPnOut.1 hPnOut.2)
          refine ⟨.appR v, t, ē, hNt, hEC, rfl, ?_⟩
          cases hProj' with
          | app_in _ _ _ v' PM' _ hv' hPM' =>
              obtain rfl : v = v' := ProjVal.inj_eq hv hv'
              obtain rfl : nN' = PM' := ProjChoreo.inj_eq hN' hPM'
              exact .refl _
          | app_bot _ _ _ v' PM' hp' hv' hPM' =>
              simp only [not_or] at hp'
              obtain rfl : v = v' := ProjVal.inj_eq hv hv'
              obtain rfl : v = .bot := (lem_proj_bot_val hv).mpr hp'.1
              obtain rfl : nN' = .val .bot := (lem_proj_bot hN').mpr hp'.2
              exact ProcSilentSteps.ofRed .pBot
  | ite q mt me =>
      simp only [Choreo.Frame.fill] at hT hProj hProj'
      obtain ⟨hqΘ, hNt, hmt, hme⟩ := Choreo.lem_inv_ite hT
      cases hProj with
      | ite_owner _ _ _ _ PM PM1 PM2 hM hM1 hM2 =>
          obtain rfl : PM = nN := ProjChoreo.inj_eq hM hN
          have hT1 := proj_type_preservation F D hWFF hWFD hΓ D_n hDn hmt p _ hM1
          have hT2 := proj_type_preservation F D hWFF hWFD hΓ D_n hDn hme p _ hM2
          have hB : projTy (.baseat "Bool" p) p = .base "Bool" := by simp [projTy]
          refine ⟨.ite PM1 PM2, .baseat "Bool" p, ē, hNt, ?_, rfl, ?_⟩
          · rw [hB]
            exact .ite [] PM1 PM2 _ _ _ _ hT1 hT2 (.empty _ _ hPnOut.1 hPnOut.2)
          · cases hProj' with
            | ite_owner _ _ _ _ PM' PM1' PM2' hM' hM1' hM2' =>
                obtain rfl := ProjChoreo.inj_eq hM1 hM1'
                obtain rfl := ProjChoreo.inj_eq hM2 hM2'
                obtain rfl := ProjChoreo.inj_eq hN' hM'
                exact .refl _
            | ite_obs_in _ _ _ _ _ _ _ _ _ _ hpq => exact absurd rfl hpq
            | ite_obs_out _ _ _ _ _ _ _ _ _ hpq => exact absurd rfl hpq
      | ite_obs_out _ _ _ _ _ _ _ hpM => exact absurd hpN hpM
      | ite_obs_in _ _ _ _ PM PM1 PM2 merged _ _ hpq hM hM1 hM2 hMerge =>
          obtain rfl : PM = nN := ProjChoreo.inj_eq hM hN
          have hT1 := proj_type_preservation F D hWFF hWFD hΓ D_n hDn hmt p _ hM1
          have hT2 := proj_type_preservation F D hWFF hWFD hΓ D_n hDn hme p _ hM2
          have hMT := lem_MergeProc_typed hMerge hT1 hT2
          have hW : TypedN (projCEffSigs F) D_n (Θ \ {p}) (.bot :: projCtx Γ p)
              (Network.shiftProc 0 1 merged) (projTy T p) (projEffRow ē p) := by
            simpa using Network.lem_weakening_general _ _ _ (projCtx Γ p) [.bot] [] merged _ _
              (by simpa using hMT)
          have hLam := TypedN.abs _ _ .bot (projTy T p) (projEffRow ē p) _ hW
            (by simp only [Network.pnTy, Finset.empty_union]
                exact Finset.union_subset hPnOut.1 hPnOut.2)
          have hB : projTy (.baseat "Bool" q) p = .bot :=
            projTy_bot_of_not_mem (by simpa [Choreo.pnTy] using hpq)
          refine ⟨.appR (.lam .bot (Network.shiftProc 0 1 merged)), .baseat "Bool" q, ē, hNt,
            ?_, rfl, ?_⟩
          · rw [hB]
            exact .appR [] _ _ _ _ _ _ hLam (.empty _ _ hPnOut.1 hPnOut.2)
          · cases hProj' with
            | ite_owner _ _ _ _ _ _ _ _ _ _ => exact absurd rfl hpq
            | ite_obs_in _ _ _ _ PM' PM1' PM2' merged' _ _ _ hM' hM1' hM2' hMerge' =>
                obtain rfl := ProjChoreo.inj_eq hM1 hM1'
                obtain rfl := ProjChoreo.inj_eq hM2 hM2'
                obtain rfl := MergeProc.inj_eq hMerge hMerge'
                obtain rfl := ProjChoreo.inj_eq hN' hM'
                exact .refl _
            | ite_obs_out _ _ _ _ PM1' PM2' merged' hpM' _ _ hM1' hM2' hMerge' =>
                obtain rfl := ProjChoreo.inj_eq hM1 hM1'
                obtain rfl := ProjChoreo.inj_eq hM2 hM2'
                obtain rfl := MergeProc.inj_eq hMerge hMerge'
                obtain rfl : nN' = .val .bot := (lem_proj_bot hN').mpr hpM'
                have hβ := Network.ProcRed.pApp (F := projCEffSigs F) (D := D_n)
                  .bot (Network.shiftProc 0 1 merged) .bot
                rw [Network.lem_subst_shift_cancel] at hβ
                exact ProcSilentSteps.ofRed hβ
  | letL t m₂ =>
      simp only [Choreo.Frame.fill] at hT hProj hProj'
      obtain ⟨hPnt, hNdt, hNt, hm₂⟩ := Choreo.lem_inv_letIn hWFF hWFD hΓ hT
      have hΓt : ∀ t' ∈ t :: Γ, Choreo.TyEffNodup t' := by
        intro t' ht'
        rcases List.mem_cons.mp ht' with rfl | h
        exacts [hNdt, hΓ t' h]
      cases hProj with
      | letIn_obs _ _ _ _ _ hp _ => exact absurd (Or.inr hpN) hp
      | letIn_in _ _ _ _ P1 P2 _ h1 h2 =>
          obtain rfl : P1 = nN := ProjChoreo.inj_eq h1 hN
          have hNT := proj_type_preservation F D hWFF hWFD hΓ D_n hDn hNt p _ h1
          have hPnN := Network.lem_pn_in_pctx _ _ hWFFn hWFDn _ _ _ _ _ hNT
          have hP2T : TypedN (projCEffSigs F) D_n (Θ \ {p}) (projTy t p :: projCtx Γ p) P2
              (projTy T p) (projEffRow ē p) := by
            simpa [projCtx] using proj_type_preservation F D hWFF hWFD hΓt D_n hDn hm₂ p _ h2
          have hLam := TypedN.abs _ _ (projTy t p) (projTy T p) (projEffRow ē p) _ hP2T
            (by simp only [Network.pnTy]
                exact Finset.union_subset (Finset.union_subset hPnN.1 hPnOut.1) hPnOut.2)
          refine ⟨.appR (.lam (projTy t p) P2), t, ē, hNt,
            .appR [] _ _ _ _ _ _ hLam (.empty _ _ hPnOut.1 hPnOut.2), rfl, ?_⟩
          cases hProj' with
          | letIn_in _ _ _ _ P1' P2' _ h1' h2' =>
              obtain rfl := ProjChoreo.inj_eq h2 h2'
              obtain rfl := ProjChoreo.inj_eq hN' h1'
              exact .refl _
          | letIn_obs _ _ _ _ _ hp' h2' =>
              simp only [not_or] at hp'
              obtain rfl := ProjChoreo.inj_eq h2 h2'
              obtain rfl : nN' = .val .bot := (lem_proj_bot hN').mpr hp'.2
              have hβ := Network.ProcRed.pApp (F := projCEffSigs F) (D := D_n)
                (projTy t p) (Network.shiftProc 0 1 P') .bot
              rw [Network.lem_subst_shift_cancel] at hβ
              exact ProcSilentSteps.ofRed hβ
  | handle H =>
      simp only [Choreo.Frame.fill] at hT hProj hProj'
      -- the handled body is typed at `H.eff.params`, so `p ∈ pn(N)` puts `p` there
      have hpH : p ∈ H.eff.params := by
        obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hBody⟩ :=
          Choreo.lem_inv_handle hWFF hWFD hΓ hT
        exact List.mem_toFinset.mp ((Choreo.lem_pn_in_pctx hWFF hWFD hBody).1 hpN)
      cases hProj with
      | handle_handler _ _ _ _ _ hps _ _ _ => exact absurd hpH hps
      | handle_bot _ _ _ hps _ => exact absurd hpH hps
      | handle_in _ _ _ PM nh hps hM hh =>
          obtain rfl : PM = nN := ProjChoreo.inj_eq hM hN
          obtain ⟨ē₀, hNt, hEC⟩ :=
            proj_handle_frame_typedEC hΓ hDn hWFFn hT (.handle_in _ _ _ _ _ hps hM hh)
          refine ⟨.handle nh, H.retVarTy, H.eff :: ē₀, hNt, hEC, rfl, ?_⟩
          cases hProj' with
          | handle_in _ _ _ PM' nh' _ hM' hh' =>
              obtain rfl := ProjHandlerInScope.inj_eq hh hh'
              obtain rfl := ProjChoreo.inj_eq hN' hM'
              exact .refl _
          | handle_handler _ _ _ _ _ hps' _ _ _ => exact absurd hpH hps'
          | handle_bot _ _ _ hps' _ => exact absurd hpH hps'

end Choreff

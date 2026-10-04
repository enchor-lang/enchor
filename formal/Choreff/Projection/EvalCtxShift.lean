import Choreff.Choreo.Typing.EvalCtx
import Choreff.Projection.EvalCtx

/-!
# Projected frames and shifting

`proj_frame_shift` / `_bot`, and projection through a whole evaluation context (`proj_evalCtx`).
-/

namespace Choreff
open Choreo (pnTy pnChoreo pnCHandler pnVal AnsCtx Frame EvalCtx TypedEC TypedC PCtx Steppable)
open Network  (ProcRed PLabel Proc)

-- The network frame a Choreo frame projects to is determined by the frame alone,
-- and projecting the *shifted* frame gives the *shifted* network frame.  Stated
-- as a single existential over both instances so the caller never has to name
-- `nf` (which `proj_frame` only produces existentially).
--
-- Each side gets `proj_frame`'s own pair of clauses: an equation when the
-- hole's contents mention `p`, silent steps when they do not (the frame is then
-- wrapped around `⊥` and collapses).
lemma proj_frame_shift (Δ : List Choreo.Ty) {f : Choreo.Frame}
    (F_n : List Network.EffSig) (D_n : List Network.ProcDef)
    {N : Choreo.Choreo} {nN nfN : Network.Proc}
    (hN : ProjChoreo F D hWFF hWFD p Γ N nN)
    (hfN : ProjChoreo F D hWFF hWFD p Γ (f.fill N) nfN)
    {N' : Choreo.Choreo} {nN' nfN' : Network.Proc}
    (hN' : ProjChoreo F D hWFF hWFD p (Δ ++ Γ) N' nN')
    (hfN' : ProjChoreo F D hWFF hWFD p (Δ ++ Γ)
              ((Choreo.shiftFrame 0 Δ.length f).fill N') nfN') :
    ∃ nf : Network.Frame,
      (p ∈ Choreo.pnChoreo Γ N → nfN = nf.fill nN) ∧
      (p ∉ Choreo.pnChoreo Γ N → ProcSilentSteps F_n D_n (nf.fill nN) nfN) ∧
      (p ∈ Choreo.pnChoreo (Δ ++ Γ) N' →
        nfN' = (Network.shiftFrame 0 Δ.length nf).fill nN') ∧
      (p ∉ Choreo.pnChoreo (Δ ++ Γ) N' →
        ProcSilentSteps F_n D_n ((Network.shiftFrame 0 Δ.length nf).fill nN') nfN') ∧
      -- only a Choreo `handle` frame whose effect `p` participates in can give a
      -- network `handle` frame; callers need this to discharge
      -- `ProphecyRed.commute`'s side condition.
      (∀ nh : Network.Handler, nf = Network.Frame.handle nh →
        ∃ H : Choreo.CHandler, f = Choreo.Frame.handle H ∧ p ∈ H.eff.params ∧
          projEffect H.eff p = some nh.eff) := by
  cases f with
  | appR V =>
      simp only [Choreo.Frame.fill, Choreo.shiftFrame] at hfN hfN'
      obtain ⟨v, hv, hUnIn, hUnBot⟩ :
          ∃ v, ProjVal F D hWFF hWFD p Γ V v ∧
            (p ∈ Choreo.pnChoreo Γ N → nfN = (Network.Frame.appR v).fill nN) ∧
            (p ∉ Choreo.pnChoreo Γ N →
              ProcSilentSteps F_n D_n ((Network.Frame.appR v).fill nN) nfN) := by
        cases hfN with
        | app_in _ _ _ v PN hp hv hPN =>
            obtain rfl : nN = PN := ProjChoreo.inj_eq hN hPN
            exact ⟨v, hv, fun _ => rfl, fun _ => ProcSilentSteps.refl _⟩
        | app_bot _ _ _ v PN hp hv hPN =>
            obtain rfl : nN = PN := ProjChoreo.inj_eq hN hPN
            simp only [not_or] at hp
            obtain rfl : v = .bot := (ProjVal.eq_bot_iff hv).mpr hp.1
            obtain rfl : nN = .val .bot := (ProjChoreo.eq_bot_iff hPN).mpr hp.2
            exact ⟨.bot, hv, fun h => absurd h hp.2, fun _ =>
              ProcSilentSteps.step (Network.ProcStep.ofRed Network.ProcRed.pBot)
                (ProcSilentSteps.refl _)⟩
      obtain ⟨hPrIn, hPrBot⟩ :
          (p ∈ Choreo.pnChoreo (Δ ++ Γ) N' →
            nfN' = (Network.shiftFrame 0 Δ.length (Network.Frame.appR v)).fill nN') ∧
          (p ∉ Choreo.pnChoreo (Δ ++ Γ) N' →
            ProcSilentSteps F_n D_n
              ((Network.shiftFrame 0 Δ.length (Network.Frame.appR v)).fill nN') nfN') := by
        cases hfN' with
        | app_in _ _ _ v2 PN2 hp2 hv2 hPN2 =>
            obtain rfl : nN' = PN2 := ProjChoreo.inj_eq hN' hPN2
            obtain rfl : v2 = Network.shiftVal 0 Δ.length v :=
              ProjVal.inj_eq hv2 (ProjVal.shift_nil Δ hv)
            exact ⟨fun _ => rfl, fun _ => ProcSilentSteps.refl _⟩
        | app_bot _ _ _ v2 PN2 hp2 hv2 hPN2 =>
            obtain rfl : nN' = PN2 := ProjChoreo.inj_eq hN' hPN2
            simp only [not_or] at hp2
            rw [show pnVal (Δ ++ Γ) (Choreo.shiftVal 0 Δ.length V) = pnVal Γ V from
              by simpa using Choreo.pnVal_shift Δ Γ V []] at hp2
            obtain rfl : v = .bot := (ProjVal.eq_bot_iff hv).mpr hp2.1
            obtain rfl : nN' = .val .bot := (ProjChoreo.eq_bot_iff hPN2).mpr hp2.2
            refine ⟨fun h => absurd h hp2.2, fun _ => ?_⟩
            simp only [Network.shiftFrame, Network.shiftVal, Network.Frame.fill]
            exact ProcSilentSteps.step (Network.ProcStep.ofRed Network.ProcRed.pBot)
              (ProcSilentSteps.refl _)
      exact ⟨.appR v, hUnIn, hUnBot, hPrIn, hPrBot, by simp⟩
  | ite q mt me =>
      simp only [Choreo.Frame.fill, Choreo.shiftFrame] at hfN hfN'
      by_cases hq : p = q
      · subst hq
        cases hfN with
        | ite_obs_in _ _ _ _ _ _ _ _ _ _ hpq _ _ _ _ => exact absurd rfl hpq
        | ite_obs_out _ _ _ _ _ _ _ _ _ hpq _ _ _ => exact absurd rfl hpq
        | ite_owner _ _ _ _ PM PM1 PM2 hM hM1 hM2 =>
            obtain rfl : nN = PM := ProjChoreo.inj_eq hN hM
            cases hfN' with
            | ite_obs_in _ _ _ _ _ _ _ _ _ _ hpq _ _ _ _ => exact absurd rfl hpq
            | ite_obs_out _ _ _ _ _ _ _ _ _ hpq _ _ _ => exact absurd rfl hpq
            | ite_owner _ _ _ _ PM2' PM12 PM22 hM2' hM12 hM22 =>
                obtain rfl : PM2' = nN' := ProjChoreo.inj_eq hM2' hN'
                obtain rfl := ProjChoreo.inj_eq hM12 (ProjChoreo.shift_nil Δ hM1)
                obtain rfl := ProjChoreo.inj_eq hM22 (ProjChoreo.shift_nil Δ hM2)
                exact ⟨.ite PM1 PM2, fun _ => rfl, fun _ => ProcSilentSteps.refl _,
                  fun _ => rfl, fun _ => ProcSilentSteps.refl _, by simp⟩
      · obtain ⟨PM1, PM2, merged, hM1, hM2, hMerge, hUnIn, hUnBot⟩ :
            ∃ PM1 PM2 merged, ProjChoreo F D hWFF hWFD p Γ mt PM1 ∧
              ProjChoreo F D hWFF hWFD p Γ me PM2 ∧ MergeProc PM1 PM2 merged ∧
              (p ∈ Choreo.pnChoreo Γ N → nfN =
                (Network.Frame.appR (.lam .bot (Network.shiftProc 0 1 merged))).fill nN) ∧
              (p ∉ Choreo.pnChoreo Γ N → ProcSilentSteps F_n D_n
                ((Network.Frame.appR (.lam .bot (Network.shiftProc 0 1 merged))).fill nN)
                  nfN) := by
          cases hfN with
          | ite_owner _ _ _ _ _ _ _ _ _ _ => exact absurd rfl hq
          | ite_obs_in _ _ _ _ PM PM1 PM2 merged hpM _ _ hM hM1 hM2 hMerge =>
              obtain rfl : nN = PM := ProjChoreo.inj_eq hN hM
              exact ⟨PM1, PM2, merged, hM1, hM2, hMerge, fun _ => rfl,
                fun _ => ProcSilentSteps.refl _⟩
          | ite_obs_out _ _ _ _ PM1 PM2 _ hpM _ _ hM1 hM2 hMerge =>
              obtain rfl : nN = .val .bot := (ProjChoreo.eq_bot_iff hN).mpr hpM
              refine ⟨PM1, PM2, nfN, hM1, hM2, hMerge, fun h => absurd h hpM, fun _ => ?_⟩
              simp only [Network.Frame.fill]
              refine ProcSilentSteps.step (Network.ProcStep.ofRed ?_) (ProcSilentSteps.refl _)
              have hBeta := Network.ProcRed.pApp (F := F_n) (D := D_n) .bot
                (Network.shiftProc 0 1 nfN) .bot
              rwa [Network.subst_shift_cancel] at hBeta
        obtain ⟨hPrIn, hPrBot⟩ :
            (p ∈ Choreo.pnChoreo (Δ ++ Γ) N' → nfN' =
              (Network.shiftFrame 0 Δ.length
                (Network.Frame.appR (.lam .bot (Network.shiftProc 0 1 merged)))).fill nN') ∧
            (p ∉ Choreo.pnChoreo (Δ ++ Γ) N' → ProcSilentSteps F_n D_n
              ((Network.shiftFrame 0 Δ.length
                (Network.Frame.appR (.lam .bot (Network.shiftProc 0 1 merged)))).fill nN')
                nfN') := by
          cases hfN' with
          | ite_owner _ _ _ _ _ _ _ _ _ _ => exact absurd rfl hq
          | ite_obs_in _ _ _ _ PMb PM1b PM2b mergedb _ _ _ hMb hM1b hM2b hMergeb =>
              obtain rfl : nN' = PMb := ProjChoreo.inj_eq hN' hMb
              obtain rfl := ProjChoreo.inj_eq hM1b (ProjChoreo.shift_nil Δ hM1)
              obtain rfl := ProjChoreo.inj_eq hM2b (ProjChoreo.shift_nil Δ hM2)
              obtain rfl : mergedb = Network.shiftProc 0 Δ.length merged :=
                MergeProc.inj_eq hMergeb (MergeProc.shift 0 Δ.length hMerge)
              refine ⟨fun _ => ?_, fun _ => ?_⟩ <;>
                simp only [Network.shiftFrame, Network.shiftVal, Network.Frame.fill,
                  Network.shiftProc_comm_zero]
              exact ProcSilentSteps.refl _
          | ite_obs_out _ _ _ _ PM1b PM2b _ hpMb _ _ hM1b hM2b hMergeb =>
              obtain rfl := ProjChoreo.inj_eq hM1b (ProjChoreo.shift_nil Δ hM1)
              obtain rfl := ProjChoreo.inj_eq hM2b (ProjChoreo.shift_nil Δ hM2)
              obtain rfl : nfN' = Network.shiftProc 0 Δ.length merged :=
                MergeProc.inj_eq hMergeb (MergeProc.shift 0 Δ.length hMerge)
              obtain rfl : nN' = .val .bot := (ProjChoreo.eq_bot_iff hN').mpr hpMb
              refine ⟨fun h => absurd h hpMb, fun _ => ?_⟩
              simp only [Network.shiftFrame, Network.shiftVal, Network.Frame.fill,
                Network.shiftProc_comm_zero]
              refine ProcSilentSteps.step (Network.ProcStep.ofRed ?_) (ProcSilentSteps.refl _)
              have hBeta := Network.ProcRed.pApp (F := F_n) (D := D_n) .bot
                (Network.shiftProc 0 1 (Network.shiftProc 0 Δ.length merged)) .bot
              rwa [Network.subst_shift_cancel] at hBeta
        exact ⟨_, hUnIn, hUnBot, hPrIn, hPrBot, by simp⟩
  | letL ty m2 =>
      simp only [Choreo.Frame.fill, Choreo.shiftFrame] at hfN hfN'
      obtain ⟨Q2, hQ2, hUnIn, hUnBot⟩ :
          ∃ Q2, ProjChoreo F D hWFF hWFD p (ty :: Γ) m2 Q2 ∧
            (p ∈ Choreo.pnChoreo Γ N → nfN =
              (Network.Frame.appR (.lam (projTy ty p) Q2)).fill nN) ∧
            (p ∉ Choreo.pnChoreo Γ N → ProcSilentSteps F_n D_n
              ((Network.Frame.appR (.lam (projTy ty p) Q2)).fill nN) nfN) := by
        cases hfN with
        | letIn_in _ _ _ _ P1 P2 hp h1 h2 =>
            obtain rfl : nN = P1 := ProjChoreo.inj_eq hN h1
            exact ⟨P2, h2, fun _ => rfl, fun _ => ProcSilentSteps.refl _⟩
        | letIn_obs _ _ _ _ _ hp h2 =>
            simp only [not_or] at hp
            obtain rfl : nN = .val .bot := (ProjChoreo.eq_bot_iff hN).mpr hp.2
            have hTb : projTy ty p = .bot := projTy_bot_of_not_mem hp.1
            refine ⟨Network.shiftProc 0 1 nfN, h2, fun h => absurd h hp.2, fun _ => ?_⟩
            simp only [Network.Frame.fill, hTb]
            refine ProcSilentSteps.step (Network.ProcStep.ofRed ?_) (ProcSilentSteps.refl _)
            have hBeta := Network.ProcRed.pApp (F := F_n) (D := D_n) .bot
              (Network.shiftProc 0 1 nfN) .bot
            rwa [Network.subst_shift_cancel] at hBeta
      obtain ⟨hPrIn, hPrBot⟩ :
          (p ∈ Choreo.pnChoreo (Δ ++ Γ) N' → nfN' =
            (Network.shiftFrame 0 Δ.length
              (Network.Frame.appR (.lam (projTy ty p) Q2))).fill nN') ∧
          (p ∉ Choreo.pnChoreo (Δ ++ Γ) N' → ProcSilentSteps F_n D_n
            ((Network.shiftFrame 0 Δ.length
              (Network.Frame.appR (.lam (projTy ty p) Q2))).fill nN') nfN') := by
        cases hfN' with
        | letIn_in _ _ _ _ P1b P2b hpb h1b h2b =>
            obtain rfl : nN' = P1b := ProjChoreo.inj_eq hN' h1b
            obtain rfl : P2b = Network.shiftProc 1 Δ.length Q2 :=
              ProjChoreo.inj_eq h2b (by simpa using ProjChoreo.shift Δ [ty] hQ2)
            exact ⟨fun _ => rfl, fun _ => ProcSilentSteps.refl _⟩
        | letIn_obs _ _ _ _ _ hpb h2b =>
            simp only [not_or] at hpb
            obtain rfl : nN' = .val .bot := (ProjChoreo.eq_bot_iff hN').mpr hpb.2
            have hTb : projTy ty p = .bot := projTy_bot_of_not_mem hpb.1
            have hP2eq : Network.shiftProc 0 1 nfN' = Network.shiftProc 1 Δ.length Q2 :=
              ProjChoreo.inj_eq h2b (by simpa using ProjChoreo.shift Δ [ty] hQ2)
            refine ⟨fun h => absurd h hpb.2, fun _ => ?_⟩
            simp only [Network.shiftFrame, Network.shiftVal, Network.Frame.fill, hTb]
            refine ProcSilentSteps.step (Network.ProcStep.ofRed ?_) (ProcSilentSteps.refl _)
            have hBeta := Network.ProcRed.pApp (F := F_n) (D := D_n) .bot
              (Network.shiftProc 0 1 nfN') .bot
            rw [Network.subst_shift_cancel] at hBeta
            rwa [hP2eq] at hBeta
      exact ⟨_, hUnIn, hUnBot, hPrIn, hPrBot, by simp⟩
  | handle h =>
      simp only [Choreo.Frame.fill, Choreo.shiftFrame] at hfN hfN'
      have hEffShift := Choreo.shiftCHandler_eff 0 Δ.length h
      have hPnShift : Choreo.pnCHandler (Δ ++ Γ) (Choreo.shiftCHandler 0 Δ.length h)
          = Choreo.pnCHandler Γ h := by simpa using Choreo.pnCHandler_shift Δ Γ h []
      by_cases hps : p ∈ h.eff.params
      · cases hfN with
        | handle_handler _ _ _ _ hpsA _ _ _ => exact absurd hps hpsA
        | handle_bot _ _ _ hpsA _ => exact absurd hps hpsA
        | handle_in _ _ _ PM nh hpsIn hM hh =>
            obtain rfl : nN = PM := ProjChoreo.inj_eq hN hM
            cases hfN' with
            | handle_handler _ _ _ _ hpsB _ _ _ =>
                rw [hEffShift] at hpsB; exact absurd hps hpsB
            | handle_bot _ _ _ hpsB _ =>
                rw [hEffShift] at hpsB; exact absurd hps hpsB
            | handle_in _ _ _ PMb nhb hpsC hMb hhb =>
                obtain rfl : nN' = PMb := ProjChoreo.inj_eq hN' hMb
                obtain rfl : nhb = Network.shiftHandler 0 Δ.length nh :=
                  ProjHandlerInScope.inj_eq hhb (ProjHandlerInScope.shift_nil Δ hh)
                refine ⟨.handle nh, fun _ => rfl, fun _ => ProcSilentSteps.refl _,
                  fun _ => rfl, fun _ => ProcSilentSteps.refl _, ?_⟩
                rintro nhc ⟨rfl⟩
                cases hh with
                | mk _ e0 _ _ _ _ _ e0b _ _ hE0 _ _ => exact ⟨_, rfl, hpsIn, hE0⟩
      · by_cases hpc : p ∈ Choreo.pnCHandler Γ h
        · cases hfN with
          | handle_in _ _ _ _ _ hpsIn _ _ => exact absurd hpsIn hps
          | handle_bot _ _ _ _ hpn => exact absurd (Finset.mem_union_right _ hpc) hpn
          | handle_handler _ _ _ _ _ hpm _ hh =>
              cases hfN' with
              | handle_in _ _ _ _ _ hpsB _ _ => rw [hEffShift] at hpsB; exact absurd hpsB hps
              | handle_bot _ _ _ _ hpnB =>
                  rw [hPnShift] at hpnB
                  exact absurd (Finset.mem_union_right _ hpc) hpnB
              | handle_handler _ _ _ _ _ hpmb _ hhb =>
                  obtain rfl : nfN' = Network.shiftProc 0 Δ.length nfN :=
                    ProjHandlerOutOfScope.inj_eq hhb (ProjHandlerOutOfScope.shift_nil Δ hh)
                  obtain rfl : nN = .val .bot := (ProjChoreo.eq_bot_iff hN).mpr hpm
                  obtain rfl : nN' = .val .bot := (ProjChoreo.eq_bot_iff hN').mpr hpmb
                  -- the observer: `(λ_:⊥. μk. …) ⊥` β-reduces to its projection
                  refine ⟨.appR (.lam .bot (Network.shiftProc 0 1 nfN)), fun h => absurd h hpm,
                    fun _ => ?_, fun h => absurd h hpmb, fun _ => ?_, by simp⟩
                  · simp only [Network.Frame.fill]
                    have hRed := Network.ProcRed.pApp (F := F_n) (D := D_n) .bot
                      (Network.shiftProc 0 1 nfN) .bot
                    rw [Network.subst_shift_cancel] at hRed
                    exact ProcSilentSteps.step (Network.ProcStep.ofRed hRed) (ProcSilentSteps.refl _)
                  · simp only [Network.shiftFrame, Network.shiftVal, Network.Frame.fill]
                    have hc : Network.shiftProc 1 Δ.length (Network.shiftProc 0 1 nfN) =
                        Network.shiftProc 0 1 (Network.shiftProc 0 Δ.length nfN) := by
                      have h := Network.shift_comm_proc 0 Δ.length 1 0 nfN
                      simpa using h.symm
                    rw [hc]
                    have hRed := Network.ProcRed.pApp (F := F_n) (D := D_n) .bot
                      (Network.shiftProc 0 1 (Network.shiftProc 0 Δ.length nfN)) .bot
                    rw [Network.subst_shift_cancel] at hRed
                    exact ProcSilentSteps.step (Network.ProcStep.ofRed hRed) (ProcSilentSteps.refl _)
        · -- `p` is outside the handler entirely: both sides are `⊥`
          have hbot : nfN = .val .bot ∧ nN = .val .bot ∧ p ∉ Choreo.pnChoreo Γ N := by
            cases hfN with
            | handle_in _ _ _ _ _ hpsIn _ _ => exact absurd hpsIn hps
            | handle_handler _ _ _ _ _ hpm hpn _ =>
                simp only [Finset.mem_union] at hpn
                exact absurd (hpn.resolve_left hpm) hpc
            | handle_bot _ _ _ _ hpn =>
                simp only [Finset.mem_union, not_or] at hpn
                exact ⟨rfl, (ProjChoreo.eq_bot_iff hN).mpr hpn.1, hpn.1⟩
          have hbot' : nfN' = .val .bot ∧ nN' = .val .bot ∧ p ∉ Choreo.pnChoreo (Δ ++ Γ) N' := by
            cases hfN' with
            | handle_in _ _ _ _ _ hpsB _ _ => rw [hEffShift] at hpsB; exact absurd hpsB hps
            | handle_handler _ _ _ _ _ hpm hpn _ =>
                simp only [Finset.mem_union] at hpn
                rw [hPnShift] at hpn
                exact absurd (hpn.resolve_left hpm) hpc
            | handle_bot _ _ _ _ hpn =>
                simp only [Finset.mem_union, not_or] at hpn
                exact ⟨rfl, (ProjChoreo.eq_bot_iff hN').mpr hpn.1, hpn.1⟩
          obtain ⟨rfl, rfl, hn⟩ := hbot
          obtain ⟨rfl, rfl, hn'⟩ := hbot'
          refine ⟨.appR .bot, fun h => absurd h hn, fun _ => ?_, fun h => absurd h hn', fun _ => ?_,
            by simp⟩
          · exact ProcSilentSteps.step (Network.ProcStep.ofRed .pBot) (ProcSilentSteps.refl _)
          · simp only [Network.shiftFrame, Network.shiftVal]
            exact ProcSilentSteps.step (Network.ProcStep.ofRed .pBot) (ProcSilentSteps.refl _)

-- When `p` mentions neither hole's contents, the projection of a framed term and
-- of its shifted counterpart are related by the shift.  The frame's *own*
-- `p`-membership is shift-invariant, so both sides take the same projection
-- variant and the results line up.
lemma proj_frame_shift_bot (Δ : List Choreo.Ty) {f : Choreo.Frame}
    {N : Choreo.Choreo} {nfN : Network.Proc}
    {N' : Choreo.Choreo} {nfN' : Network.Proc}
    (hpN : p ∉ Choreo.pnChoreo Γ N)
    (hpN' : p ∉ Choreo.pnChoreo (Δ ++ Γ) N')
    (hfN : ProjChoreo F D hWFF hWFD p Γ (f.fill N) nfN)
    (hfN' : ProjChoreo F D hWFF hWFD p (Δ ++ Γ)
              ((Choreo.shiftFrame 0 Δ.length f).fill N') nfN') :
    nfN' = Network.shiftProc 0 Δ.length nfN := by
  cases f with
  | appR V =>
      simp only [Choreo.Frame.fill, Choreo.shiftFrame] at hfN hfN'
      have hVeq : pnVal (Δ ++ Γ) (Choreo.shiftVal 0 Δ.length V) = pnVal Γ V := by
        simpa using Choreo.pnVal_shift Δ Γ V []
      cases hfN with
      | app_in _ _ _ v PN hp hv hPN =>
          obtain rfl : PN = .val .bot := (ProjChoreo.eq_bot_iff hPN).mpr hpN
          cases hfN' with
          | app_bot _ _ _ v2 PN2 hp2 hv2 hPN2 =>
              rw [hVeq] at hp2
              simp only [not_or] at hp2
              exact absurd (hp.resolve_right hpN) hp2.1
          | app_in _ _ _ v2 PN2 hp2 hv2 hPN2 =>
              obtain rfl : PN2 = .val .bot := (ProjChoreo.eq_bot_iff hPN2).mpr hpN'
              obtain rfl : v2 = Network.shiftVal 0 Δ.length v :=
                ProjVal.inj_eq hv2 (ProjVal.shift_nil Δ hv)
              simp [Network.shiftProc, Network.shiftVal]
      | app_bot _ _ _ v PN hp hv hPN =>
          simp only [not_or] at hp
          cases hfN' with
          | app_in _ _ _ v2 PN2 hp2 hv2 hPN2 =>
              rw [hVeq] at hp2
              exact absurd (hp2.resolve_right hpN') hp.1
          | app_bot _ _ _ v2 PN2 hp2 hv2 hPN2 => simp [Network.shiftProc, Network.shiftVal]
  | ite q mt me =>
      simp only [Choreo.Frame.fill, Choreo.shiftFrame] at hfN hfN'
      cases hfN with
      | ite_obs_in _ _ _ _ _ _ _ _ hpM _ _ _ _ _ _ => exact absurd hpM hpN
      | ite_owner _ _ _ _ PM PM1 PM2 hM hM1 hM2 =>
          obtain rfl : PM = .val .bot := (ProjChoreo.eq_bot_iff hM).mpr hpN
          cases hfN' with
          | ite_obs_in _ _ _ _ _ _ _ _ _ _ hpq _ _ _ _ => exact absurd rfl hpq
          | ite_obs_out _ _ _ _ _ _ _ _ _ hpq _ _ _ => exact absurd rfl hpq
          | ite_owner _ _ _ _ PMb PM1b PM2b hMb hM1b hM2b =>
              obtain rfl : PMb = .val .bot := (ProjChoreo.eq_bot_iff hMb).mpr hpN'
              obtain rfl := ProjChoreo.inj_eq hM1b (ProjChoreo.shift_nil Δ hM1)
              obtain rfl := ProjChoreo.inj_eq hM2b (ProjChoreo.shift_nil Δ hM2)
              simp [Network.shiftProc, Network.shiftVal]
      | ite_obs_out _ _ _ _ PM1 PM2 _ hpM _ hpq hM1 hM2 hMerge =>
          cases hfN' with
          | ite_owner _ _ _ _ _ _ _ _ _ _ => exact absurd rfl hpq
          | ite_obs_in _ _ _ _ _ _ _ _ hpMb _ _ _ _ _ _ => exact absurd hpMb hpN'
          | ite_obs_out _ _ _ _ PM1b PM2b _ _ _ _ hM1b hM2b hMergeb =>
              obtain rfl := ProjChoreo.inj_eq hM1b (ProjChoreo.shift_nil Δ hM1)
              obtain rfl := ProjChoreo.inj_eq hM2b (ProjChoreo.shift_nil Δ hM2)
              exact MergeProc.inj_eq hMergeb (MergeProc.shift 0 Δ.length hMerge)
  | letL ty m2 =>
      simp only [Choreo.Frame.fill, Choreo.shiftFrame] at hfN hfN'
      cases hfN with
      | letIn_in _ _ _ _ P1 P2 hp h1 h2 =>
          obtain rfl : P1 = .val .bot := (ProjChoreo.eq_bot_iff h1).mpr hpN
          cases hfN' with
          | letIn_obs _ _ _ _ _ hpb h2b =>
              simp only [not_or] at hpb
              exact absurd (hp.resolve_right hpN) hpb.1
          | letIn_in _ _ _ _ P1b P2b hpb h1b h2b =>
              obtain rfl : P1b = .val .bot := (ProjChoreo.eq_bot_iff h1b).mpr hpN'
              obtain rfl : P2b = Network.shiftProc 1 Δ.length P2 :=
                ProjChoreo.inj_eq h2b (by simpa using ProjChoreo.shift Δ [ty] h2)
              simp [Network.shiftProc, Network.shiftVal]
      | letIn_obs _ _ _ _ _ hp h2 =>
          simp only [not_or] at hp
          cases hfN' with
          | letIn_in _ _ _ _ P1b P2b hpb h1b h2b =>
              exact absurd (hpb.resolve_right hpN') hp.1
          | letIn_obs _ _ _ _ _ hpb h2b =>
              have hEq : Network.shiftProc 0 1 nfN'
                  = Network.shiftProc 0 1 (Network.shiftProc 0 Δ.length nfN) := by
                rw [← Network.shiftProc_comm_zero]
                exact ProjChoreo.inj_eq h2b (by simpa using ProjChoreo.shift Δ [ty] h2)
              have := congrArg (Network.substProc 0 Network.Val.bot) hEq
              rwa [Network.subst_shift_cancel, Network.subst_shift_cancel] at this
  | handle h =>
      simp only [Choreo.Frame.fill, Choreo.shiftFrame] at hfN hfN'
      have hEffShift := Choreo.shiftCHandler_eff 0 Δ.length h
      have hPnShift : Choreo.pnCHandler (Δ ++ Γ) (Choreo.shiftCHandler 0 Δ.length h)
          = Choreo.pnCHandler Γ h := by simpa using Choreo.pnCHandler_shift Δ Γ h []
      cases hfN with
      | handle_in _ _ _ PM nh hps hM hh =>
          obtain rfl : PM = .val .bot := (ProjChoreo.eq_bot_iff hM).mpr hpN
          cases hfN' with
          | handle_handler _ _ _ _ hpsb _ _ _ =>
              rw [hEffShift] at hpsb; exact absurd hps hpsb
          | handle_bot _ _ _ hpsb _ => rw [hEffShift] at hpsb; exact absurd hps hpsb
          | handle_in _ _ _ PMb nhb hpsb hMb hhb =>
              obtain rfl : PMb = .val .bot := (ProjChoreo.eq_bot_iff hMb).mpr hpN'
              obtain rfl : nhb = Network.shiftHandler 0 Δ.length nh :=
                ProjHandlerInScope.inj_eq hhb (ProjHandlerInScope.shift_nil Δ hh)
              simp [Network.shiftProc, Network.shiftVal]
      | handle_handler _ _ _ fixProc hps _ hpn hh =>
          simp only [Finset.mem_union] at hpn
          have hpc : p ∈ Choreo.pnCHandler Γ h := hpn.resolve_left hpN
          cases hfN' with
          | handle_in _ _ _ _ _ hpsb _ _ => rw [hEffShift] at hpsb; exact absurd hpsb hps
          | handle_bot _ _ _ _ hpnb =>
              rw [hPnShift] at hpnb
              exact absurd (Finset.mem_union_right _ hpc) hpnb
          | handle_handler _ _ _ fixProcb _ _ hpnb hhb =>
              exact ProjHandlerOutOfScope.inj_eq hhb (ProjHandlerOutOfScope.shift_nil Δ hh)
      | handle_bot _ _ _ hps hpn =>
          simp only [Finset.mem_union, not_or] at hpn
          cases hfN' with
          | handle_in _ _ _ _ _ hpsb _ _ => rw [hEffShift] at hpsb; exact absurd hpsb hps
          | handle_handler _ _ _ _ _ _ hpnb _ =>
              rw [hPnShift] at hpnb
              simp only [Finset.mem_union] at hpnb
              exact absurd (hpnb.resolve_left hpN') hpn.2
          | handle_bot _ _ _ _ _ => simp [Network.shiftProc, Network.shiftVal]

-- Choreo.EvalCtx.boundVariables, unfolded generically for an `.ans` layer
-- (the raw def pattern-matches on whether `a` is `.letA`/`.selA`).
private lemma EvalCtx.boundVariables_ans (a : Choreo.AnsCtx) (rest : Choreo.EvalCtx) :
    (Choreo.EvalCtx.ans a rest).boundVariables = rest.boundVariables ++ a.binders := by
  cases a <;> simp [Choreo.EvalCtx.boundVariables, Choreo.AnsCtx.binders]

-- Choreo.EvalCtx.depth, unfolded generically for an `.ans` layer (mirrors
-- boundVariables_ans; `a.binderCount` is exactly the depth this layer adds).
private lemma EvalCtx.depth_ans (a : Choreo.AnsCtx) (rest : Choreo.EvalCtx) :
    (Choreo.EvalCtx.ans a rest).depth = rest.depth + a.binderCount := by
  cases a <;> simp [Choreo.EvalCtx.depth, Choreo.AnsCtx.binderCount]

-- ─── §5.2 Lemma 7: Projection of evaluation contexts ────────────────────────

lemma proj_evalCtx
    (F_n : List Network.EffSig) (D_n : List Network.ProcDef)
    (hWFD_n : Network.WFProcDefs F_n D_n)
    (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    (hTypedM : Choreo.TypedC F D_c Θ₀ Γ (ctx.fill M) T₀ ē₀)
    (hSteppable : Choreo.SteppableA r Γ ctx)
    (hProj: ProjChoreo F D_c hWFF hWFD r Γ (ctx.fill M) PM) :
    ∃ (netCtx : Network.EvalCtx),
      netCtx.boundHandlers = projEffRow ctx.boundHandlers r ∧
      ∀ (N : Choreo.Choreo) (PctxN : Network.Proc) Θ T ē,
        (hTypedN : Choreo.TypedC F D_c Θ Γ (ctx.fill N) T ē) →
        (hctxNProj : ProjChoreo F D_c hWFF hWFD r Γ (ctx.fill N) PctxN) →
        (∃ nfN, ProjChoreo F D_c hWFF hWFD r (ctx.boundVariables ++ Γ) N nfN ∧
          (r ∈ pnChoreo (ctx.boundVariables ++ Γ) N → (Network.shiftProc 0 ctx.depth PctxN) = netCtx.fill nfN) ∧
          (r ∉ pnChoreo (ctx.boundVariables ++ Γ) N → ProcSilentSteps F_n D_n (netCtx.fill nfN) (Network.shiftProc 0 ctx.depth PctxN))) := by
  induction ctx generalizing Γ PM Θ₀ T₀ ē₀ with
  | nil =>
    exists []
    simp [Network.EvalCtx.fill, EvalCtx.fill, Network.EvalCtx.boundHandlers, EvalCtx.boundHandlers,
          projEffRow, EvalCtx.boundVariables]
    simp [EvalCtx.fill] at hProj
    intros N PN Θ T ē hTypedN hNProj
    refine ⟨PN, hNProj, ?_, ?_⟩
    · intro hIn; simp [EvalCtx.depth, Network.shiftProc_zero]
    · intro hNotIn; simp [EvalCtx.depth, Network.shiftProc_zero]; exact ProcSilentSteps.refl _
  | frame f ctx' ih =>
    simp only [EvalCtx.fill, EvalCtx.boundVariables] at hProj hTypedM ⊢
    obtain ⟨nf, hbh, hf⟩ := proj_frame hWFF hWFD hΓ F_n D_n hProj
    obtain ⟨Θ', T', ē', _, hTypedM', hWFctxBv⟩ :=
      Choreo.TypedC.decompose_fill (ctx := Choreo.EvalCtx.frame f Choreo.EvalCtx.nil) hWFF hWFD hΓ
        -- (Choreo.EvalCtx.frame f Choreo.EvalCtx.nil) (ctx'.fill M) T₀ ē₀
        (by simpa [Choreo.EvalCtx.fill] using hTypedM)
    simp only [Choreo.EvalCtx.boundVariables, List.nil_append] at hTypedM'
    cases hSteppable with
    | frame _ _ _ hSteppable' =>
      obtain ⟨nN, hNProj, hEqIn, hStepsOut⟩ := hf (ctx'.fill M) PM Θ' T' ē' hTypedM' hProj
      obtain ⟨netCtx', hbh', hInner⟩ := ih hΓ hTypedM' hSteppable' hNProj
      refine ⟨netCtx' ++ [Network.shiftFrame 0 ctx'.depth nf], ?_, ?_⟩
      · rw [Network.EvalCtx.boundHandlers_append, hbh', Network.Frame.boundHandler_shiftFrame, hbh]
        cases f <;>
          simp [EvalCtx.boundHandlers, Choreo.Frame.boundHandler, projEffRow_eq_filterMap,
                List.filterMap_append]
      · intro N PctxN Θ T ē hTypedN hctxNProj
        obtain ⟨Θ'', T'', ē'', _, hTypedN', _⟩ :=
          Choreo.TypedC.decompose_fill (ctx := Choreo.EvalCtx.frame f Choreo.EvalCtx.nil) hWFF hWFD hΓ
            -- (Choreo.EvalCtx.frame f Choreo.EvalCtx.nil) (ctx'.fill N) T ē
            (by simpa [Choreo.EvalCtx.fill] using hTypedN)
        simp only [Choreo.EvalCtx.boundVariables, List.nil_append] at hTypedN'
        obtain ⟨nN', hNProj', hEqIn', hStepsOut'⟩ :=
          hf (ctx'.fill N) PctxN Θ'' T'' ē'' hTypedN' hctxNProj
        obtain ⟨nfN, hnfNProj, hEqIn'', hStepsOut''⟩ :=
          hInner N nN' Θ'' T'' ē'' hTypedN' hNProj'
        refine ⟨nfN, hnfNProj, ?_, ?_⟩
        · intro hInN
          have hpnBig : r ∈ pnChoreo Γ (ctx'.fill N) := (Choreo.evalCtx_fill_pn Γ ctx' N).2.2 hInN
          have hfoldEq :
              (netCtx' ++ [Network.shiftFrame 0 ctx'.depth nf]).fill nfN
                = (Network.shiftFrame 0 ctx'.depth nf).fill (netCtx'.fill nfN) := by
            simp [Network.EvalCtx.fill, List.foldl_append]
          rw [hfoldEq, ← hEqIn'' hInN, ← Network.shiftProc_frame_fill, hEqIn' hpnBig]
          simp [EvalCtx.depth]
        · intro hNotInN
          have hcombined := ProcSilentSteps.frame_cong (Network.shiftFrame 0 ctx'.depth nf) (hStepsOut'' hNotInN)
          rw [← Network.shiftProc_frame_fill] at hcombined
          have hfoldEq :
              (netCtx' ++ [Network.shiftFrame 0 ctx'.depth nf]).fill nfN
                = (Network.shiftFrame 0 ctx'.depth nf).fill (netCtx'.fill nfN) := by
            simp [Network.EvalCtx.fill, List.foldl_append]
          rw [hfoldEq]
          simp only [EvalCtx.depth]
          by_cases hBig : r ∈ pnChoreo Γ (ctx'.fill N)
          · rw [hEqIn' hBig]; exact hcombined
          · exact ProcSilentSteps.trans hcombined (ProcSilentSteps.shift 0 ctx'.depth hWFD_n (hStepsOut' hBig))
  | ans a ctx' ih =>
    simp only [EvalCtx.fill, EvalCtx.boundVariables_ans] at hProj hTypedM ⊢
    obtain ⟨Θ', T', ē', _, hTypedM', hWFCtxbv⟩ :=
      Choreo.TypedC.decompose_fill (ctx := Choreo.EvalCtx.ans a Choreo.EvalCtx.nil) hWFF hWFD hΓ
        -- (Choreo.EvalCtx.ans a Choreo.EvalCtx.nil) (ctx'.fill M) T₀ ē₀
        (by simpa [Choreo.EvalCtx.fill] using hTypedM)
    simp only [EvalCtx.boundVariables_ans, EvalCtx.boundVariables, List.nil_append] at hTypedM'
    cases hSteppable
    rename_i hpn hSteppable'
    · have hNProj := proj_ansCtx_out F D_c hWFF hWFD Γ r a hpn hProj
      have hWFTys : ∀ t ∈ a.binders ++ Γ, Choreo.TyEffNodup t := by
        intro t ht
        simp only [List.mem_append] at ht
        cases ht with
        | inl hIn => cases a with
          | letA _ _ =>
            simp [AnsCtx.binders] at hIn; subst hIn
            simp [AnsCtx.fill] at hTypedM
            obtain ⟨_, hWFt, _⟩ := Choreo.TypedC.inv_letIn hWFF hWFD hΓ hTypedM
            exact hWFt
          | selA => simp [AnsCtx.binders] at hIn
        | inr hIn => exact hΓ t hIn
      obtain ⟨netCtx', hbh', hInner⟩ := ih hWFTys hTypedM' hSteppable' hNProj
      refine ⟨netCtx', ?_, ?_⟩
      · simpa [EvalCtx.boundHandlers] using hbh'
      · intro N PctxN Θ T ē hTypedN hctxNProj
        obtain ⟨Θ'', T'', ē'', _, hTypedN', _⟩ :=
          Choreo.TypedC.decompose_fill (ctx := Choreo.EvalCtx.ans a Choreo.EvalCtx.nil) hWFF hWFD hΓ
            -- (Choreo.EvalCtx.ans a Choreo.EvalCtx.nil) (ctx'.fill N) T ē
            (by simpa [Choreo.EvalCtx.fill] using hTypedN)
        simp only [EvalCtx.boundVariables_ans, EvalCtx.boundVariables, List.nil_append] at hTypedN'
        have hNProj' := proj_ansCtx_out F D_c hWFF hWFD Γ r a hpn hctxNProj
        obtain ⟨nfN, hnfNProj, hEqIn, hStepsOut⟩ :=
          hInner N (Network.shiftProc 0 a.binderCount PctxN) Θ'' T'' ē'' hTypedN' hNProj'
        refine ⟨nfN, ?_, ?_, ?_⟩
        · rw [List.append_assoc]; exact hnfNProj
        · intro hInN
          rw [List.append_assoc] at hInN
          have hShifted := hEqIn hInN
          rw [Network.shiftProc_add] at hShifted
          rw [EvalCtx.depth_ans]
          exact hShifted
        · intro hNotInN
          rw [List.append_assoc] at hNotInN
          have hShifted := hStepsOut hNotInN
          rw [Network.shiftProc_add] at hShifted
          rw [EvalCtx.depth_ans]
          exact hShifted

-- ─── Helper: projTy of an arrow when p is in pnTy ───────────────────────────

end Choreff

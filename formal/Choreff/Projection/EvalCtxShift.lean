import Choreff.Choreo.Typing.EvalCtx
import Choreff.Projection.EvalCtx
import Choreff.Network.EvalCtx

/-!
# Projected frames and shifting

`proj_frame_shift` / `_bot`, and projection through a whole evaluation context (`proj_evalCtx`).
-/

namespace Choreff
open Choreo (pnTy pnCExp pnCHandler pnVal AnsCtx Frame EvalCtx TypedEC TypedC PCtx Steppable)
open Network  (ProcRed Action Exp)

-- The network frame a Choreo frame projects to is determined by the frame alone,
-- and projecting the *shifted* frame gives the *shifted* network frame.  Stated
-- as a single existential over both instances so the caller never has to name
-- `ℱn` (which `proj_frame` only produces existentially).
--
-- Each side gets `proj_frame`'s own pair of clauses: an equation when the
-- hole's contents mention `p`, silent steps when they do not (the frame is then
-- wrapped around `⊥` and collapses).
lemma proj_frame_shift (Δ : List Choreo.Ty) {ℱ : Choreo.Frame}
    (𝔽n : List Network.EffSig) (𝔻n : List Network.ProcDef)
    {N : Choreo.CExp} {nN nfN : Network.Exp}
    (hN : ProjCExp 𝔽 𝔻 p Γ N nN)
    (hfN : ProjCExp 𝔽 𝔻 p Γ (ℱ.fill N) nfN)
    {N' : Choreo.CExp} {nN' nfN' : Network.Exp}
    (hN' : ProjCExp 𝔽 𝔻 p (Δ ++ Γ) N' nN')
    (hfN' : ProjCExp 𝔽 𝔻 p (Δ ++ Γ)
              ((Choreo.shiftFrame 0 Δ.length ℱ).fill N') nfN') :
    ∃ ℱn : Network.Frame,
      (p ∈ Choreo.pnCExp Γ N → nfN = ℱn.fill nN) ∧
      (p ∉ Choreo.pnCExp Γ N → Network.ProcEpsStar 𝔽n 𝔻n (ℱn.fill nN) nfN) ∧
      (p ∈ Choreo.pnCExp (Δ ++ Γ) N' →
        nfN' = (Network.shiftFrame 0 Δ.length ℱn).fill nN') ∧
      (p ∉ Choreo.pnCExp (Δ ++ Γ) N' →
        Network.ProcEpsStar 𝔽n 𝔻n ((Network.shiftFrame 0 Δ.length ℱn).fill nN') nfN') ∧
      -- only a Choreo `handle` frame whose effect `p` participates in can give a
      -- network `handle` frame; callers need this to discharge
      -- `ProphecyRed.commute`'s side condition.
      (∀ Hn : Network.Handler, ℱn = Network.Frame.handle Hn →
        ∃ H : Choreo.CHandler, ℱ = Choreo.Frame.handle H ∧ p ∈ H.eff.params ∧
          projEffect H.eff p = some Hn.eff) := by
  cases ℱ with
  | appR V =>
      simp only [Choreo.Frame.fill, Choreo.shiftFrame] at hfN hfN'
      obtain ⟨v, hv, hUnIn, hUnBot⟩ :
          ∃ v, ProjVal 𝔽 𝔻 p Γ V v ∧
            (p ∈ Choreo.pnCExp Γ N → nfN = (Network.Frame.appR v).fill nN) ∧
            (p ∉ Choreo.pnCExp Γ N →
              Network.ProcEpsStar 𝔽n 𝔻n ((Network.Frame.appR v).fill nN) nfN) := by
        cases hfN with
        | app_in _ _ _ v PN hp hv hPN =>
            obtain rfl : nN = PN := ProjCExp.inj_eq hN hPN
            exact ⟨v, hv, fun _ => rfl, fun _ => Relation.ReflTransGen.refl⟩
        | app_bot _ _ _ v PN hp hv hPN =>
            obtain rfl : nN = PN := ProjCExp.inj_eq hN hPN
            simp only [not_or] at hp
            obtain rfl : v = .bot := (ProjVal.eq_bot_iff hv).mpr hp.1
            obtain rfl : nN = .val .bot := (ProjCExp.eq_bot_iff hPN).mpr hp.2
            exact ⟨.bot, hv, fun h => absurd h hp.2, fun _ =>
              Relation.ReflTransGen.head (Network.ProcStep.ofRed Network.ProcRed.pBot)
                (Relation.ReflTransGen.refl)⟩
      obtain ⟨hPrIn, hPrBot⟩ :
          (p ∈ Choreo.pnCExp (Δ ++ Γ) N' →
            nfN' = (Network.shiftFrame 0 Δ.length (Network.Frame.appR v)).fill nN') ∧
          (p ∉ Choreo.pnCExp (Δ ++ Γ) N' →
            Network.ProcEpsStar 𝔽n 𝔻n
              ((Network.shiftFrame 0 Δ.length (Network.Frame.appR v)).fill nN') nfN') := by
        cases hfN' with
        | app_in _ _ _ v2 PN2 hp2 hv2 hPN2 =>
            obtain rfl : nN' = PN2 := ProjCExp.inj_eq hN' hPN2
            obtain rfl : v2 = Network.shiftVal 0 Δ.length v :=
              ProjVal.inj_eq hv2 (ProjVal.shift_nil Δ hv)
            exact ⟨fun _ => rfl, fun _ => Relation.ReflTransGen.refl⟩
        | app_bot _ _ _ v2 PN2 hp2 hv2 hPN2 =>
            obtain rfl : nN' = PN2 := ProjCExp.inj_eq hN' hPN2
            simp only [not_or] at hp2
            rw [show pnVal (Δ ++ Γ) (Choreo.shiftVal 0 Δ.length V) = pnVal Γ V from
              by simpa using Choreo.pnVal_shift Δ Γ V []] at hp2
            obtain rfl : v = .bot := (ProjVal.eq_bot_iff hv).mpr hp2.1
            obtain rfl : nN' = .val .bot := (ProjCExp.eq_bot_iff hPN2).mpr hp2.2
            refine ⟨fun h => absurd h hp2.2, fun _ => ?_⟩
            simp only [Network.shiftFrame, Network.shiftVal, Network.Frame.fill]
            exact Relation.ReflTransGen.head (Network.ProcStep.ofRed Network.ProcRed.pBot)
              (Relation.ReflTransGen.refl)
      exact ⟨.appR v, hUnIn, hUnBot, hPrIn, hPrBot, by simp⟩
  | ite q mt me =>
      simp only [Choreo.Frame.fill, Choreo.shiftFrame] at hfN hfN'
      by_cases hq : p = q
      · subst hq
        cases hfN with
        | ite_obs_in _ _ _ _ _ _ _ _ _ _ hpq _ _ _ _ => exact absurd rfl hpq
        | ite_obs_out _ _ _ _ _ _ _ _ _ hpq _ _ _ => exact absurd rfl hpq
        | ite_owner _ _ _ _ PM PM1 PM2 hM hM1 hM2 =>
            obtain rfl : nN = PM := ProjCExp.inj_eq hN hM
            cases hfN' with
            | ite_obs_in _ _ _ _ _ _ _ _ _ _ hpq _ _ _ _ => exact absurd rfl hpq
            | ite_obs_out _ _ _ _ _ _ _ _ _ hpq _ _ _ => exact absurd rfl hpq
            | ite_owner _ _ _ _ PM2' PM12 PM22 hM2' hM12 hM22 =>
                obtain rfl : PM2' = nN' := ProjCExp.inj_eq hM2' hN'
                obtain rfl := ProjCExp.inj_eq hM12 (ProjCExp.shift_nil Δ hM1)
                obtain rfl := ProjCExp.inj_eq hM22 (ProjCExp.shift_nil Δ hM2)
                exact ⟨.ite PM1 PM2, fun _ => rfl, fun _ => Relation.ReflTransGen.refl,
                  fun _ => rfl, fun _ => Relation.ReflTransGen.refl, by simp⟩
      · obtain ⟨PM1, PM2, merged, hM1, hM2, hMerge, hUnIn, hUnBot⟩ :
            ∃ PM1 PM2 merged, ProjCExp 𝔽 𝔻 p Γ mt PM1 ∧
              ProjCExp 𝔽 𝔻 p Γ me PM2 ∧ MergeExp PM1 PM2 merged ∧
              (p ∈ Choreo.pnCExp Γ N → nfN =
                (Network.Frame.appR (.lam .bot (Network.shiftExp 0 1 merged))).fill nN) ∧
              (p ∉ Choreo.pnCExp Γ N → Network.ProcEpsStar 𝔽n 𝔻n
                ((Network.Frame.appR (.lam .bot (Network.shiftExp 0 1 merged))).fill nN)
                  nfN) := by
          cases hfN with
          | ite_owner _ _ _ _ _ _ _ _ _ _ => exact absurd rfl hq
          | ite_obs_in _ _ _ _ PM PM1 PM2 merged hpM _ _ hM hM1 hM2 hMerge =>
              obtain rfl : nN = PM := ProjCExp.inj_eq hN hM
              exact ⟨PM1, PM2, merged, hM1, hM2, hMerge, fun _ => rfl,
                fun _ => Relation.ReflTransGen.refl⟩
          | ite_obs_out _ _ _ _ PM1 PM2 _ hpM _ _ hM1 hM2 hMerge =>
              obtain rfl : nN = .val .bot := (ProjCExp.eq_bot_iff hN).mpr hpM
              refine ⟨PM1, PM2, nfN, hM1, hM2, hMerge, fun h => absurd h hpM, fun _ => ?_⟩
              simp only [Network.Frame.fill]
              refine Relation.ReflTransGen.head (Network.ProcStep.ofRed ?_) (Relation.ReflTransGen.refl)
              have hBeta := Network.ProcRed.pApp (𝔽 := 𝔽n) (𝔻 := 𝔻n) .bot
                (Network.shiftExp 0 1 nfN) .bot
              rwa [Network.subst_shift_cancel] at hBeta
        obtain ⟨hPrIn, hPrBot⟩ :
            (p ∈ Choreo.pnCExp (Δ ++ Γ) N' → nfN' =
              (Network.shiftFrame 0 Δ.length
                (Network.Frame.appR (.lam .bot (Network.shiftExp 0 1 merged)))).fill nN') ∧
            (p ∉ Choreo.pnCExp (Δ ++ Γ) N' → Network.ProcEpsStar 𝔽n 𝔻n
              ((Network.shiftFrame 0 Δ.length
                (Network.Frame.appR (.lam .bot (Network.shiftExp 0 1 merged)))).fill nN')
                nfN') := by
          cases hfN' with
          | ite_owner _ _ _ _ _ _ _ _ _ _ => exact absurd rfl hq
          | ite_obs_in _ _ _ _ PMb PM1b PM2b mergedb _ _ _ hMb hM1b hM2b hMergeb =>
              obtain rfl : nN' = PMb := ProjCExp.inj_eq hN' hMb
              obtain rfl := ProjCExp.inj_eq hM1b (ProjCExp.shift_nil Δ hM1)
              obtain rfl := ProjCExp.inj_eq hM2b (ProjCExp.shift_nil Δ hM2)
              obtain rfl : mergedb = Network.shiftExp 0 Δ.length merged :=
                MergeExp.inj_eq hMergeb (MergeExp.shift 0 Δ.length hMerge)
              refine ⟨fun _ => ?_, fun _ => ?_⟩ <;>
                simp only [Network.shiftFrame, Network.shiftVal, Network.Frame.fill,
                  Network.shiftExp_comm_zero]
              exact Relation.ReflTransGen.refl
          | ite_obs_out _ _ _ _ PM1b PM2b _ hpMb _ _ hM1b hM2b hMergeb =>
              obtain rfl := ProjCExp.inj_eq hM1b (ProjCExp.shift_nil Δ hM1)
              obtain rfl := ProjCExp.inj_eq hM2b (ProjCExp.shift_nil Δ hM2)
              obtain rfl : nfN' = Network.shiftExp 0 Δ.length merged :=
                MergeExp.inj_eq hMergeb (MergeExp.shift 0 Δ.length hMerge)
              obtain rfl : nN' = .val .bot := (ProjCExp.eq_bot_iff hN').mpr hpMb
              refine ⟨fun h => absurd h hpMb, fun _ => ?_⟩
              simp only [Network.shiftFrame, Network.shiftVal, Network.Frame.fill,
                Network.shiftExp_comm_zero]
              refine Relation.ReflTransGen.head (Network.ProcStep.ofRed ?_) (Relation.ReflTransGen.refl)
              have hBeta := Network.ProcRed.pApp (𝔽 := 𝔽n) (𝔻 := 𝔻n) .bot
                (Network.shiftExp 0 1 (Network.shiftExp 0 Δ.length merged)) .bot
              rwa [Network.subst_shift_cancel] at hBeta
        exact ⟨_, hUnIn, hUnBot, hPrIn, hPrBot, by simp⟩
  | letL ty M₂ =>
      simp only [Choreo.Frame.fill, Choreo.shiftFrame] at hfN hfN'
      obtain ⟨Q2, hQ2, hUnIn, hUnBot⟩ :
          ∃ Q2, ProjCExp 𝔽 𝔻 p (ty :: Γ) M₂ Q2 ∧
            (p ∈ Choreo.pnCExp Γ N → nfN =
              (Network.Frame.appR (.lam (projTy ty p) Q2)).fill nN) ∧
            (p ∉ Choreo.pnCExp Γ N → Network.ProcEpsStar 𝔽n 𝔻n
              ((Network.Frame.appR (.lam (projTy ty p) Q2)).fill nN) nfN) := by
        cases hfN with
        | letIn_in _ _ _ _ P1 P2 hp h1 h2 =>
            obtain rfl : nN = P1 := ProjCExp.inj_eq hN h1
            exact ⟨P2, h2, fun _ => rfl, fun _ => Relation.ReflTransGen.refl⟩
        | letIn_obs _ _ _ _ _ hp h2 =>
            simp only [not_or] at hp
            obtain rfl : nN = .val .bot := (ProjCExp.eq_bot_iff hN).mpr hp.2
            have hTb : projTy ty p = .bot := projTy_bot_of_not_mem hp.1
            refine ⟨Network.shiftExp 0 1 nfN, h2, fun h => absurd h hp.2, fun _ => ?_⟩
            simp only [Network.Frame.fill, hTb]
            refine Relation.ReflTransGen.head (Network.ProcStep.ofRed ?_) (Relation.ReflTransGen.refl)
            have hBeta := Network.ProcRed.pApp (𝔽 := 𝔽n) (𝔻 := 𝔻n) .bot
              (Network.shiftExp 0 1 nfN) .bot
            rwa [Network.subst_shift_cancel] at hBeta
      obtain ⟨hPrIn, hPrBot⟩ :
          (p ∈ Choreo.pnCExp (Δ ++ Γ) N' → nfN' =
            (Network.shiftFrame 0 Δ.length
              (Network.Frame.appR (.lam (projTy ty p) Q2))).fill nN') ∧
          (p ∉ Choreo.pnCExp (Δ ++ Γ) N' → Network.ProcEpsStar 𝔽n 𝔻n
            ((Network.shiftFrame 0 Δ.length
              (Network.Frame.appR (.lam (projTy ty p) Q2))).fill nN') nfN') := by
        cases hfN' with
        | letIn_in _ _ _ _ P1b P2b hpb h1b h2b =>
            obtain rfl : nN' = P1b := ProjCExp.inj_eq hN' h1b
            obtain rfl : P2b = Network.shiftExp 1 Δ.length Q2 :=
              ProjCExp.inj_eq h2b (by simpa using ProjCExp.shift Δ [ty] hQ2)
            exact ⟨fun _ => rfl, fun _ => Relation.ReflTransGen.refl⟩
        | letIn_obs _ _ _ _ _ hpb h2b =>
            simp only [not_or] at hpb
            obtain rfl : nN' = .val .bot := (ProjCExp.eq_bot_iff hN').mpr hpb.2
            have hTb : projTy ty p = .bot := projTy_bot_of_not_mem hpb.1
            have hP2eq : Network.shiftExp 0 1 nfN' = Network.shiftExp 1 Δ.length Q2 :=
              ProjCExp.inj_eq h2b (by simpa using ProjCExp.shift Δ [ty] hQ2)
            refine ⟨fun h => absurd h hpb.2, fun _ => ?_⟩
            simp only [Network.shiftFrame, Network.shiftVal, Network.Frame.fill, hTb]
            refine Relation.ReflTransGen.head (Network.ProcStep.ofRed ?_) (Relation.ReflTransGen.refl)
            have hBeta := Network.ProcRed.pApp (𝔽 := 𝔽n) (𝔻 := 𝔻n) .bot
              (Network.shiftExp 0 1 nfN') .bot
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
        | handle_in _ _ _ PM Hn hpsIn hM hh =>
            obtain rfl : nN = PM := ProjCExp.inj_eq hN hM
            cases hfN' with
            | handle_handler _ _ _ _ hpsB _ _ _ =>
                rw [hEffShift] at hpsB; exact absurd hps hpsB
            | handle_bot _ _ _ hpsB _ =>
                rw [hEffShift] at hpsB; exact absurd hps hpsB
            | handle_in _ _ _ PMb nhb hpsC hMb hhb =>
                obtain rfl : nN' = PMb := ProjCExp.inj_eq hN' hMb
                obtain rfl : nhb = Network.shiftHandler 0 Δ.length Hn :=
                  ProjHandlerInScope.inj_eq hhb (ProjHandlerInScope.shift_nil Δ hh)
                refine ⟨.handle Hn, fun _ => rfl, fun _ => Relation.ReflTransGen.refl,
                  fun _ => rfl, fun _ => Relation.ReflTransGen.refl, ?_⟩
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
                  obtain rfl : nfN' = Network.shiftExp 0 Δ.length nfN :=
                    ProjHandlerOutOfScope.inj_eq hhb (ProjHandlerOutOfScope.shift_nil Δ hh)
                  obtain rfl : nN = .val .bot := (ProjCExp.eq_bot_iff hN).mpr hpm
                  obtain rfl : nN' = .val .bot := (ProjCExp.eq_bot_iff hN').mpr hpmb
                  -- the observer: `(λ_:⊥. fix k. …) ⊥` β-reduces to its projection
                  refine ⟨.appR (.lam .bot (Network.shiftExp 0 1 nfN)), fun h => absurd h hpm,
                    fun _ => ?_, fun h => absurd h hpmb, fun _ => ?_, by simp⟩
                  · simp only [Network.Frame.fill]
                    have hRed := Network.ProcRed.pApp (𝔽 := 𝔽n) (𝔻 := 𝔻n) .bot
                      (Network.shiftExp 0 1 nfN) .bot
                    rw [Network.subst_shift_cancel] at hRed
                    exact Relation.ReflTransGen.head (Network.ProcStep.ofRed hRed) (Relation.ReflTransGen.refl)
                  · simp only [Network.shiftFrame, Network.shiftVal, Network.Frame.fill]
                    have hc : Network.shiftExp 1 Δ.length (Network.shiftExp 0 1 nfN) =
                        Network.shiftExp 0 1 (Network.shiftExp 0 Δ.length nfN) := by
                      have h := Network.shift_comm_exp 0 Δ.length 1 0 nfN
                      simpa using h.symm
                    rw [hc]
                    have hRed := Network.ProcRed.pApp (𝔽 := 𝔽n) (𝔻 := 𝔻n) .bot
                      (Network.shiftExp 0 1 (Network.shiftExp 0 Δ.length nfN)) .bot
                    rw [Network.subst_shift_cancel] at hRed
                    exact Relation.ReflTransGen.head (Network.ProcStep.ofRed hRed) (Relation.ReflTransGen.refl)
        · -- `p` is outside the handler entirely: both sides are `⊥`
          have hbot : nfN = .val .bot ∧ nN = .val .bot ∧ p ∉ Choreo.pnCExp Γ N := by
            cases hfN with
            | handle_in _ _ _ _ _ hpsIn _ _ => exact absurd hpsIn hps
            | handle_handler _ _ _ _ _ hpm hpn _ =>
                exact absurd hpn hpc
            | handle_bot _ _ _ _ hpn =>
                simp only [Finset.mem_union, not_or] at hpn
                exact ⟨rfl, (ProjCExp.eq_bot_iff hN).mpr hpn.1, hpn.1⟩
          have hbot' : nfN' = .val .bot ∧ nN' = .val .bot ∧ p ∉ Choreo.pnCExp (Δ ++ Γ) N' := by
            cases hfN' with
            | handle_in _ _ _ _ _ hpsB _ _ => rw [hEffShift] at hpsB; exact absurd hpsB hps
            | handle_handler _ _ _ _ _ hpm hpn _ =>
                rw [hPnShift] at hpn
                exact absurd hpn hpc
            | handle_bot _ _ _ _ hpn =>
                simp only [Finset.mem_union, not_or] at hpn
                exact ⟨rfl, (ProjCExp.eq_bot_iff hN').mpr hpn.1, hpn.1⟩
          obtain ⟨rfl, rfl, hn⟩ := hbot
          obtain ⟨rfl, rfl, hn'⟩ := hbot'
          refine ⟨.appR .bot, fun h => absurd h hn, fun _ => ?_, fun h => absurd h hn', fun _ => ?_,
            by simp⟩
          · exact Relation.ReflTransGen.head (Network.ProcStep.ofRed .pBot) (Relation.ReflTransGen.refl)
          · simp only [Network.shiftFrame, Network.shiftVal]
            exact Relation.ReflTransGen.head (Network.ProcStep.ofRed .pBot) (Relation.ReflTransGen.refl)

-- When `p` mentions neither hole's contents, the projection of a framed term and
-- of its shifted counterpart are related by the shift.  The frame's *own*
-- `p`-membership is shift-invariant, so both sides take the same projection
-- variant and the results line up.
lemma proj_frame_shift_bot (Δ : List Choreo.Ty) {ℱ : Choreo.Frame}
    {N : Choreo.CExp} {nfN : Network.Exp}
    {N' : Choreo.CExp} {nfN' : Network.Exp}
    (hpN : p ∉ Choreo.pnCExp Γ N)
    (hpN' : p ∉ Choreo.pnCExp (Δ ++ Γ) N')
    (hfN : ProjCExp 𝔽 𝔻 p Γ (ℱ.fill N) nfN)
    (hfN' : ProjCExp 𝔽 𝔻 p (Δ ++ Γ)
              ((Choreo.shiftFrame 0 Δ.length ℱ).fill N') nfN') :
    nfN' = Network.shiftExp 0 Δ.length nfN := by
  cases ℱ with
  | appR V =>
      simp only [Choreo.Frame.fill, Choreo.shiftFrame] at hfN hfN'
      have hVeq : pnVal (Δ ++ Γ) (Choreo.shiftVal 0 Δ.length V) = pnVal Γ V := by
        simpa using Choreo.pnVal_shift Δ Γ V []
      cases hfN with
      | app_in _ _ _ v PN hp hv hPN =>
          obtain rfl : PN = .val .bot := (ProjCExp.eq_bot_iff hPN).mpr hpN
          cases hfN' with
          | app_bot _ _ _ v2 PN2 hp2 hv2 hPN2 =>
              rw [hVeq] at hp2
              simp only [not_or] at hp2
              exact absurd (hp.resolve_right hpN) hp2.1
          | app_in _ _ _ v2 PN2 hp2 hv2 hPN2 =>
              obtain rfl : PN2 = .val .bot := (ProjCExp.eq_bot_iff hPN2).mpr hpN'
              obtain rfl : v2 = Network.shiftVal 0 Δ.length v :=
                ProjVal.inj_eq hv2 (ProjVal.shift_nil Δ hv)
              simp [Network.shiftExp, Network.shiftVal]
      | app_bot _ _ _ v PN hp hv hPN =>
          simp only [not_or] at hp
          cases hfN' with
          | app_in _ _ _ v2 PN2 hp2 hv2 hPN2 =>
              rw [hVeq] at hp2
              exact absurd (hp2.resolve_right hpN') hp.1
          | app_bot _ _ _ v2 PN2 hp2 hv2 hPN2 => simp [Network.shiftExp, Network.shiftVal]
  | ite q mt me =>
      simp only [Choreo.Frame.fill, Choreo.shiftFrame] at hfN hfN'
      cases hfN with
      | ite_obs_in _ _ _ _ _ _ _ _ hpM _ _ _ _ _ _ => exact absurd hpM hpN
      | ite_owner _ _ _ _ PM PM1 PM2 hM hM1 hM2 =>
          obtain rfl : PM = .val .bot := (ProjCExp.eq_bot_iff hM).mpr hpN
          cases hfN' with
          | ite_obs_in _ _ _ _ _ _ _ _ _ _ hpq _ _ _ _ => exact absurd rfl hpq
          | ite_obs_out _ _ _ _ _ _ _ _ _ hpq _ _ _ => exact absurd rfl hpq
          | ite_owner _ _ _ _ PMb PM1b PM2b hMb hM1b hM2b =>
              obtain rfl : PMb = .val .bot := (ProjCExp.eq_bot_iff hMb).mpr hpN'
              obtain rfl := ProjCExp.inj_eq hM1b (ProjCExp.shift_nil Δ hM1)
              obtain rfl := ProjCExp.inj_eq hM2b (ProjCExp.shift_nil Δ hM2)
              simp [Network.shiftExp, Network.shiftVal]
      | ite_obs_out _ _ _ _ PM1 PM2 _ hpM _ hpq hM1 hM2 hMerge =>
          cases hfN' with
          | ite_owner _ _ _ _ _ _ _ _ _ _ => exact absurd rfl hpq
          | ite_obs_in _ _ _ _ _ _ _ _ hpMb _ _ _ _ _ _ => exact absurd hpMb hpN'
          | ite_obs_out _ _ _ _ PM1b PM2b _ _ _ _ hM1b hM2b hMergeb =>
              obtain rfl := ProjCExp.inj_eq hM1b (ProjCExp.shift_nil Δ hM1)
              obtain rfl := ProjCExp.inj_eq hM2b (ProjCExp.shift_nil Δ hM2)
              exact MergeExp.inj_eq hMergeb (MergeExp.shift 0 Δ.length hMerge)
  | letL ty M₂ =>
      simp only [Choreo.Frame.fill, Choreo.shiftFrame] at hfN hfN'
      cases hfN with
      | letIn_in _ _ _ _ P1 P2 hp h1 h2 =>
          obtain rfl : P1 = .val .bot := (ProjCExp.eq_bot_iff h1).mpr hpN
          cases hfN' with
          | letIn_obs _ _ _ _ _ hpb h2b =>
              simp only [not_or] at hpb
              exact absurd (hp.resolve_right hpN) hpb.1
          | letIn_in _ _ _ _ P1b P2b hpb h1b h2b =>
              obtain rfl : P1b = .val .bot := (ProjCExp.eq_bot_iff h1b).mpr hpN'
              obtain rfl : P2b = Network.shiftExp 1 Δ.length P2 :=
                ProjCExp.inj_eq h2b (by simpa using ProjCExp.shift Δ [ty] h2)
              simp [Network.shiftExp, Network.shiftVal]
      | letIn_obs _ _ _ _ _ hp h2 =>
          simp only [not_or] at hp
          cases hfN' with
          | letIn_in _ _ _ _ P1b P2b hpb h1b h2b =>
              exact absurd (hpb.resolve_right hpN') hp.1
          | letIn_obs _ _ _ _ _ hpb h2b =>
              have hEq : Network.shiftExp 0 1 nfN'
                  = Network.shiftExp 0 1 (Network.shiftExp 0 Δ.length nfN) := by
                rw [← Network.shiftExp_comm_zero]
                exact ProjCExp.inj_eq h2b (by simpa using ProjCExp.shift Δ [ty] h2)
              have := congrArg (Network.substExp 0 Network.Val.bot) hEq
              rwa [Network.subst_shift_cancel, Network.subst_shift_cancel] at this
  | handle H =>
      simp only [Choreo.Frame.fill, Choreo.shiftFrame] at hfN hfN'
      have hEffShift := Choreo.shiftCHandler_eff 0 Δ.length H
      have hPnShift : Choreo.pnCHandler (Δ ++ Γ) (Choreo.shiftCHandler 0 Δ.length H)
          = Choreo.pnCHandler Γ H := by simpa using Choreo.pnCHandler_shift Δ Γ H []
      cases hfN with
      | handle_in _ _ _ PM Hn hps hM hh =>
          obtain rfl : PM = .val .bot := (ProjCExp.eq_bot_iff hM).mpr hpN
          cases hfN' with
          | handle_handler _ _ _ _ hpsb _ _ _ =>
              rw [hEffShift] at hpsb; exact absurd hps hpsb
          | handle_bot _ _ _ hpsb _ => rw [hEffShift] at hpsb; exact absurd hps hpsb
          | handle_in _ _ _ PMb nhb hpsb hMb hhb =>
              obtain rfl : PMb = .val .bot := (ProjCExp.eq_bot_iff hMb).mpr hpN'
              obtain rfl : nhb = Network.shiftHandler 0 Δ.length Hn :=
                ProjHandlerInScope.inj_eq hhb (ProjHandlerInScope.shift_nil Δ hh)
              simp [Network.shiftExp, Network.shiftVal]
      | handle_handler _ _ _ fixProc hps _ hpn hh =>
          have hpc : p ∈ Choreo.pnCHandler Γ H := hpn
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
              exact absurd hpnb hpn.2
          | handle_bot _ _ _ _ _ => simp [Network.shiftExp, Network.shiftVal]

-- Choreo.EvalCtx.boundVariables, unfolded generically for an `.ans` layer
-- (the raw def pattern-matches on whether `a` is `.letA`/`.selA`).
private lemma EvalCtx.boundVariables_ans (𝒜 : Choreo.AnsCtx) (rest : Choreo.EvalCtx) :
    (Choreo.EvalCtx.ans 𝒜 rest).boundVariables = rest.boundVariables ++ 𝒜.binders := by
  cases 𝒜 <;> simp [Choreo.EvalCtx.boundVariables, Choreo.AnsCtx.binders]

-- Choreo.EvalCtx.depth, unfolded generically for an `.ans` layer (mirrors
-- boundVariables_ans; `a.binderCount` is exactly the depth this layer adds).
private lemma EvalCtx.depth_ans (𝒜 : Choreo.AnsCtx) (rest : Choreo.EvalCtx) :
    (Choreo.EvalCtx.ans 𝒜 rest).depth = rest.depth + 𝒜.binderCount := by
  cases 𝒜 <;> simp [Choreo.EvalCtx.depth, Choreo.AnsCtx.binderCount]

-- ─── Projection of evaluation contexts ──────────────────────────────────────

lemma proj_evalCtx (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻)
    (𝔽n : List Network.EffSig) (𝔻n : List Network.ProcDef)
    (hWFD_n : Network.WFProcDefs 𝔽n 𝔻n)
    (hΓ : Choreo.WFTyCtx Γ)
    (hTypedM : Choreo.TypedC 𝔽 𝔻 Θ₀ Γ (ℰ.fill M) T₀ ē₀)
    (hSteppable : Choreo.Steppable r Γ ℰ)
    (hProj: ProjCExp 𝔽 𝔻 r Γ (ℰ.fill M) PM) :
    ∃ (ℰn : Network.EvalCtx),
      ℰn.boundHandlers = projEffSet ℰ.boundHandlers r ∧
      ∀ (N : Choreo.CExp) (PctxN : Network.Exp) Θ T ē,
        (hTypedN : Choreo.TypedC 𝔽 𝔻 Θ Γ (ℰ.fill N) T ē) →
        (hctxNProj : ProjCExp 𝔽 𝔻 r Γ (ℰ.fill N) PctxN) →
        (∃ nfN, ProjCExp 𝔽 𝔻 r (ℰ.boundVariables ++ Γ) N nfN ∧
          (r ∈ pnCExp (ℰ.boundVariables ++ Γ) N → (Network.shiftExp 0 ℰ.depth PctxN) = ℰn.fill nfN) ∧
          (r ∉ pnCExp (ℰ.boundVariables ++ Γ) N → Network.ProcEpsStar 𝔽n 𝔻n (ℰn.fill nfN) (Network.shiftExp 0 ℰ.depth PctxN))) := by
  induction ℰ generalizing Γ PM Θ₀ T₀ ē₀ with
  | nil =>
    exists []
    simp [Network.EvalCtx.fill, EvalCtx.fill, Network.EvalCtx.boundHandlers, EvalCtx.boundHandlers,
          projEffSet, EvalCtx.boundVariables]
    simp [EvalCtx.fill] at hProj
    intros N PN Θ T ē hTypedN hNProj
    refine ⟨PN, hNProj, ?_, ?_⟩
    · intro hIn; simp [EvalCtx.depth, Network.shiftExp_zero]
    · intro hNotIn; simp [EvalCtx.depth, Network.shiftExp_zero]; exact Relation.ReflTransGen.refl
  | frame ℱ ℰ' ih =>
    simp only [EvalCtx.fill, EvalCtx.boundVariables] at hProj hTypedM ⊢
    obtain ⟨ℱn, hbh, hf⟩ := proj_frame hWFF hWFD hΓ 𝔽n 𝔻n hProj
    obtain ⟨Θ', T', ē', _, hTypedM', hWFctxBv⟩ :=
      Choreo.TypedC.decompose_fill (ℰ := Choreo.EvalCtx.frame ℱ Choreo.EvalCtx.nil) hWFF hWFD hΓ
        -- (Choreo.EvalCtx.frame f Choreo.EvalCtx.nil) (ℰ'.fill M) T₀ ē₀
        (by simpa [Choreo.EvalCtx.fill] using hTypedM)
    simp only [Choreo.EvalCtx.boundVariables, List.nil_append] at hTypedM'
    cases hSteppable with
    | frame _ _ _ hSteppable' =>
      obtain ⟨nN, hNProj, hEqIn, hStepsOut⟩ := hf (ℰ'.fill M) PM Θ' T' ē' hTypedM' hProj
      obtain ⟨ℰn', hbh', hInner⟩ := ih hΓ hTypedM' hSteppable' hNProj
      refine ⟨ℰn' ++ [Network.shiftFrame 0 ℰ'.depth ℱn], ?_, ?_⟩
      · rw [Network.EvalCtx.boundHandlers_append, hbh', Network.Frame.boundHandler_shiftFrame, hbh]
        cases ℱ <;> ext <;>
          simp [EvalCtx.boundHandlers, Choreo.Frame.boundHandler, mem_projEffSet_iff, or_and_right,
                exists_or, or_comm]
      · intro N PctxN Θ T ē hTypedN hctxNProj
        obtain ⟨Θ'', T'', ē'', _, hTypedN', _⟩ :=
          Choreo.TypedC.decompose_fill (ℰ := Choreo.EvalCtx.frame ℱ Choreo.EvalCtx.nil) hWFF hWFD hΓ
            (by simpa [Choreo.EvalCtx.fill] using hTypedN)
        simp only [Choreo.EvalCtx.boundVariables, List.nil_append] at hTypedN'
        obtain ⟨nN', hNProj', hEqIn', hStepsOut'⟩ :=
          hf (ℰ'.fill N) PctxN Θ'' T'' ē'' hTypedN' hctxNProj
        obtain ⟨nfN, hnfNProj, hEqIn'', hStepsOut''⟩ :=
          hInner N nN' Θ'' T'' ē'' hTypedN' hNProj'
        refine ⟨nfN, hnfNProj, ?_, ?_⟩
        · intro hInN
          have hpnBig : r ∈ pnCExp Γ (ℰ'.fill N) := (Choreo.evalCtx_fill_pn Γ ℰ' N).2.2 hInN
          have hfoldEq :
              (ℰn' ++ [Network.shiftFrame 0 ℰ'.depth ℱn]).fill nfN
                = (Network.shiftFrame 0 ℰ'.depth ℱn).fill (ℰn'.fill nfN) := by
            simp [Network.EvalCtx.fill, List.foldl_append]
          rw [hfoldEq, ← hEqIn'' hInN, ← Network.shiftExp_frame_fill, hEqIn' hpnBig]
          simp [EvalCtx.depth]
        · intro hNotInN
          have hcombined := Network.ProcEpsStar.under_frame (Network.shiftFrame 0 ℰ'.depth ℱn) (hStepsOut'' hNotInN)
          rw [← Network.shiftExp_frame_fill] at hcombined
          have hfoldEq :
              (ℰn' ++ [Network.shiftFrame 0 ℰ'.depth ℱn]).fill nfN
                = (Network.shiftFrame 0 ℰ'.depth ℱn).fill (ℰn'.fill nfN) := by
            simp [Network.EvalCtx.fill, List.foldl_append]
          rw [hfoldEq]
          simp only [EvalCtx.depth]
          by_cases hBig : r ∈ pnCExp Γ (ℰ'.fill N)
          · rw [hEqIn' hBig]; exact hcombined
          · exact Relation.ReflTransGen.trans hcombined (Network.ProcEpsStar.shift hWFD_n 0 ℰ'.depth (hStepsOut' hBig))
  | ans 𝒜 ℰ' ih =>
    simp only [EvalCtx.fill, EvalCtx.boundVariables_ans] at hProj hTypedM ⊢
    obtain ⟨Θ', T', ē', _, hTypedM', hWFCtxbv⟩ :=
      Choreo.TypedC.decompose_fill (ℰ := Choreo.EvalCtx.ans 𝒜 Choreo.EvalCtx.nil) hWFF hWFD hΓ
        (by simpa [Choreo.EvalCtx.fill] using hTypedM)
    simp only [EvalCtx.boundVariables_ans, EvalCtx.boundVariables, List.nil_append] at hTypedM'
    cases hSteppable
    rename_i hpn hSteppable'
    · have hNProj := proj_ansCtx_out 𝔽 𝔻 Γ r 𝒜 hpn hProj
      have hWFTys : Choreo.WFTyCtx (𝒜.binders ++ Γ) := by
        intro t ht
        simp only [List.mem_append] at ht
        cases ht with
        | inl hIn => cases 𝒜 with
          | letA _ _ =>
            simp [AnsCtx.binders] at hIn; subst hIn
            simp [AnsCtx.fill] at hTypedM
            obtain ⟨_, hWFt, _⟩ := Choreo.TypedC.inv_letIn hWFF hWFD hΓ hTypedM
            exact hWFt
          | selA => simp [AnsCtx.binders] at hIn
        | inr hIn => exact hΓ t hIn
      obtain ⟨ℰn', hbh', hInner⟩ := ih hWFTys hTypedM' hSteppable' hNProj
      refine ⟨ℰn', ?_, ?_⟩
      · simpa [EvalCtx.boundHandlers] using hbh'
      · intro N PctxN Θ T ē hTypedN hctxNProj
        obtain ⟨Θ'', T'', ē'', _, hTypedN', _⟩ :=
          Choreo.TypedC.decompose_fill (ℰ := Choreo.EvalCtx.ans 𝒜 Choreo.EvalCtx.nil) hWFF hWFD hΓ
            (by simpa [Choreo.EvalCtx.fill] using hTypedN)
        simp only [EvalCtx.boundVariables_ans, EvalCtx.boundVariables, List.nil_append] at hTypedN'
        have hNProj' := proj_ansCtx_out 𝔽 𝔻 Γ r 𝒜 hpn hctxNProj
        obtain ⟨nfN, hnfNProj, hEqIn, hStepsOut⟩ :=
          hInner N (Network.shiftExp 0 𝒜.binderCount PctxN) Θ'' T'' ē'' hTypedN' hNProj'
        refine ⟨nfN, ?_, ?_, ?_⟩
        · rw [List.append_assoc]; exact hnfNProj
        · intro hInN
          rw [List.append_assoc] at hInN
          have hShifted := hEqIn hInN
          rw [Network.shiftExp_add] at hShifted
          rw [EvalCtx.depth_ans]
          exact hShifted
        · intro hNotInN
          rw [List.append_assoc] at hNotInN
          have hShifted := hStepsOut hNotInN
          rw [Network.shiftExp_add] at hShifted
          rw [EvalCtx.depth_ans]
          exact hShifted

end Choreff

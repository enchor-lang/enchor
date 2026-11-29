import Choreff.Choreo.NormalForm
import Choreff.Choreo.Preservation
import Choreff.Projection.EvalCtxShift
import Choreff.Projection.TypePreservation

/-!
# A redex projects to a redex

`proj_redex_to_redex`: a redex projects to a process that can step.
-/

namespace Choreff
open Choreo (pnTy pnCExp pnCHandler pnVal AnsCtx Frame EvalCtx TypedEC TypedC PCtx CEffSig CProcDef TyCtx Ty Val CExp CHandler ChoreoRed ChoreoNormStar ChoreoCommuteStar IsChoreoCommuteStep ChoreoStep Steppable SteppableAll CAction shiftFrame shiftAnsCtx shiftEvalCtx shiftCHandler shiftCExp shiftVal)
open Network  (Exp Handler ProcRed ProcStep Action substExp substVal substBrs substPNamesExp substHandler NetStep NetTauStar)

-- ─── Redex maps to redex ──────────────────────────────────────

/-- Simulation step for projection: if `Δ` is a redex at participant `r`
(`RedexAt`, not itself a `.ε`-reducible commute/app redex) and `Pδ` is
its projection, then `Pδ` can itself take a `Network.ProcRed` step. -/
lemma proj_redex_to_redex
    (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) (hΓ : Choreo.WFTyCtx Γ)
    (𝔻n : List Network.ProcDef) (hD : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hTypedΔ : Choreo.TypedC 𝔽 𝔻 Θ Γ Δ τ ē)
    (hRed : RedexAt 𝔽 𝔻 Γ r Δ)
    (hNotNorm : ¬∃ M, Choreo.ChoreoRed 𝔽 𝔻 Γ Δ .ε M)
    -- (hNotApp : ∀ v M, Δ ≠ .app (.val v) M)
    (Pδ : Network.Exp) (hPδ : ProjCExp 𝔽 𝔻 r Γ Δ Pδ) :
    ∃ (a : Network.Action) (δ' : Network.Exp),
      Network.ProcRed (projCEffSigs 𝔽) 𝔻n Pδ a δ' := by
    cases Δ with
    | val v =>
      cases hRed with
      | norm _ Δ' hRed =>
        absurd hNotNorm
        exact ⟨Δ', hRed⟩
      | step _ Δ' a hRed hp =>
        generalize hv : CExp.val v = Δ at hRed
        cases hRed with
        | _ => contradiction
    | raise eff v =>
      -- no ChoreoRed rule has a bare `raise` on the left
      cases hRed with
      | norm _ Δ' hRed =>
        absurd hNotNorm
        exact ⟨Δ', hRed⟩
      | step _ Δ' a hRed hp =>
        generalize hr : CExp.raise eff v = Δ at hRed
        cases hRed with
        | _ => contradiction
    | app m1 M₂ =>
      cases hRed with
      | norm _ Δ' hRed =>
        absurd hNotNorm
        exact ⟨Δ', hRed⟩
      | step _ Δ' a hRed hp =>
        generalize hApp : CExp.app m1 M₂ = Δ at hRed
        cases hRed with
        | com p q c =>
          simp [pnLbl] at hp
          obtain ⟨rfl, rfl⟩ := hApp
          cases hPδ with
          | app_in _ _ _ P1 P2 hr hv h2 =>
            cases hv with
            | com_bot _ _ _ hrp hrq =>
              absurd hp
              rw [not_or]
              exact ⟨hrp, hrq⟩
            | com_send =>
              cases hp with
              | inl _ =>
                cases h2 with
                | val _ _ vP2 hv2 =>
                  cases hv2 with
                  | const_in => exact ⟨_, _, Network.ProcRed.send q c⟩
                  | const_bot => contradiction
              | inr _ => contradiction
            | com_recv =>
              cases hp with
              | inl _ => contradiction
              | inr _ =>
                cases h2 with
                | val _ _ vP2 hv2 =>
                  cases hv2 with
                  | const_in => contradiction
                  | const_bot => exact ⟨_, _, Network.ProcRed.recv p c⟩
          | app_bot _ _ _ P1 P2 hr h1 h2 =>
            simp [pnCExp, pnVal] at hr
            absurd hp
            rw [not_or]
            exact hr.1
        | _ => contradiction
      | app_com_recv q _m2 hpm2 =>
        -- Δ = com_{q,r} M2 with r ∉ pn(M2).  r is the receiver, so its projection is
        -- `recv q` applied to ⊥ (by ProjCExp.eq_bot_iff): exactly a (p-recv) redex.
        cases hPδ with
        | app_bot _ _ _ P1 P2 hnp h1 h2 =>
          -- r ∈ pn(com_{q,r}), so the app cannot project to ⊥
          simp [pnVal] at hnp
        | app_in _ _ _ P1 P2 hp' hv h2 =>
          cases hv with
          | com_send _ _ hpq => exact absurd rfl hpq
          | com_bot _ _ _ hq hr => exact absurd rfl hr
          | com_recv _ hpq =>
            obtain ⟨rfl⟩ := (ProjCExp.eq_bot_iff h2).mpr hpm2
            exact ⟨_, _, Network.ProcRed.recv q true⟩
    | call f ps =>
      cases hRed with
      | norm _ Δ' hRed =>
        absurd hNotNorm
        exact ⟨Δ', hRed⟩
      | step _ Δ' a hRed hp =>
        generalize hCall : CExp.call f ps = Δ at hRed
        cases hRed with
        | def_ f ps qs τ' ē' body hD_c hLen hNodup =>
          obtain ⟨rfl⟩ := hCall
          simp [pnLbl] at hp
          cases hPδ with
          | call_in _ _ _ i hIdx =>
            obtain ⟨hilt, _, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hIdx
            have hiqs : i < qs.length := hLen ▸ hilt
            have hqsIdx : qs[i]? = some qs[i] := List.getElem?_eq_getElem hiqs
            obtain ⟨Pbody, hProjBody⟩ := hD.2.1 _ hD_c i qs[i] hqsIdx
            set nd : Network.ProcDef :=
              ⟨mangle f i, qs.eraseIdx i, projTy τ' qs[i], projEffSet ē' qs[i], Pbody⟩
              with hndDef
            have hProjDef : ProjCProcDef 𝔽 𝔻
                ⟨f, qs, τ', ē', body⟩ nd :=
              ProjCProcDef.mk _ i qs[i] Pbody hqsIdx hProjBody
            have hndMem : nd ∈ 𝔻n := (hD.1 _).mpr ⟨_, hD_c, hProjDef⟩
            refine ⟨_, _, Network.ProcRed.pDef _ _ _ _ _ _ hndMem ?_⟩
            simp [List.length_eraseIdx, hLen, hiqs]
          | call_bot _ _ _ hIdx =>
            absurd hIdx
            rw [List.findIdx?_eq_none_iff] at hIdx
            simpa using hIdx r hp
        | _ => contradiction
    | select p q l m =>
      cases hRed with
      | norm _ Δ' hRed =>
        absurd hNotNorm
        exact ⟨Δ', hRed⟩
      | step _ Δ' a hRed hp =>
        generalize hSel : CExp.select p q l m = Δ at hRed
        cases hRed with
        | select =>
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hSel
          simp [pnLbl] at hp
          cases hPδ with
          | select_sender _ _ _ _ PM hrq hM => exact ⟨_, _, Network.ProcRed.choice q l PM⟩
          | select_receiver _ _ _ _ PM hrp hM => exact ⟨_, _, Network.ProcRed.offer p l _ PM (by simp)⟩
          | select_obs _ _ _ _ _ _ hrp hrq => absurd hp; rw [not_or]; exact ⟨hrp, hrq⟩
        | _ => contradiction
    | letIn t M₁ M₂ =>
        generalize hLet : CExp.letIn t M₁ M₂ = Δ at hRed
        cases hRed with
        | step _ Δ' a hRed hr =>
          cases hRed with
          | letVal t v m =>
            obtain ⟨rfl, rfl, rfl⟩ := hLet
            cases hPδ with
            | letIn_in _ _ _ _ P1 P2 hp h1 h2 =>
              cases h1 with
              | val _ _ vP hv =>
                exact ⟨_, _, Network.ProcRed.pApp _ _ _⟩
            | letIn_obs _ _ _ _ _ hp h2 =>
              simp [pnCExp] at hp
              simp [pnLbl] at hr
              tauto
          | _ => contradiction
        | norm _ _ hRed =>
          subst hLet
          absurd hNotNorm
          exact ⟨_, hRed⟩
        | _ => contradiction
    | ite p m M₁ M₂ =>
      cases hPδ with
      | ite_owner _ _ _ _ PM PM1 PM2 hM hM1 hM2 =>
        cases hRed with
        | norm _ Δ' hRed =>
          absurd hNotNorm
          exact ⟨Δ', hRed⟩
        | ite _ _ _ _ hp =>
          simp at hp
          obtain ⟨_, hm, _⟩ := Choreo.TypedC.inv_ite hTypedΔ
          absurd Choreo.boolAt_pname_in_pnCExp 𝔽 𝔻 hWFF hWFD _ _ _ _ _ hm
          exact hp.2
        | step _ Δ' a hRed hp =>
          generalize hIte : CExp.ite r m M₁ M₂ = Δ at hRed
          cases hRed with
          | ifTrue =>
            simp [pnLbl] at hp
            subst hp
            obtain ⟨rfl, rfl, rfl⟩ := hIte
            cases hM with
            | val _ _ vP hv =>
              cases hv with
              | const_bot => contradiction
              | const_in =>
                exact ⟨_, _, Network.ProcRed.pIfTrue _ _⟩
          | ifFalse =>
            simp [pnLbl] at hp
            subst hp
            obtain ⟨rfl, rfl, rfl⟩ := hIte
            cases hM with
            | val _ _ vP hv =>
              cases hv with
              | const_bot => contradiction
              | const_in =>
                exact ⟨_, _, Network.ProcRed.pIfFalse _ _⟩
          | _ => contradiction
      | ite_obs_in _ _ _ _ PM PM1 PM2 merged hrM q hrq hM hM1 hM2 hMerge =>
        cases hRed with
        | norm _ Δ' hRed =>
          absurd hNotNorm
          exact ⟨Δ', hRed⟩
        | ite _ _ _ _ hp =>
          simp at hp
          absurd hrM
          exact hp.2
        | step _ Δ' a hRed hp =>
          generalize hIte : CExp.ite p m M₁ M₂ = Δ at hRed
          cases hRed with
          | ifTrue | ifFalse =>
            simp [pnLbl] at hp
            subst hp
            obtain ⟨_, _, rfl⟩ := hIte
            contradiction
          | _ => contradiction
      | ite_obs_out _ _ _ _ PM1 PM2 merge hrM q hrq hM1 hM2 hMerge =>
        cases hRed with
        | norm _ Δ' hRed =>
          absurd hNotNorm
          exact ⟨Δ', hRed⟩
        | step _ Δ' a hRed hp =>
          generalize hIte : CExp.ite p m M₁ M₂ = Δ at hRed
          cases hRed with
          | ifTrue | ifFalse =>
            simp [pnLbl] at hp
            subst hp
            obtain ⟨rfl, rfl, rfl⟩ := hIte
            simp [pnCExp, pnVal] at hrM
          | _ => contradiction
        | ite _ _ _ _ hp =>
          have hNotBot : PM1 ≠ .val .bot ∨ PM2 ≠ .val .bot := by
            simp at hp
            by_cases hpn: r ∈ pnCExp Γ M₁
            · exact Or.inl ((ProjCExp.eq_bot_iff hM1).not.mpr (by simp [hpn]))
            · simp [hpn] at hp
              exact Or.inr ((ProjCExp.eq_bot_iff hM2).not.mpr (by simp [hp]))
          cases hMerge with
          | merge_bot => cases hNotBot with | _ => contradiction
          | merge_offer bs1 bs2 p hbs1 hbs2 hDisjoint =>
            exact ⟨_, _, Network.ProcRed.offer p (bs1.head hbs1).1 (bs1 ++ bs2) (bs1.head hbs1).2 (by simp)⟩
    | handle m H =>
      cases hPδ with
      | handle_in _ _ _ PM Hn hps hM hh =>
        cases hRed with
        | norm _ Δ' hRed =>
          absurd hNotNorm
          exact ⟨Δ', hRed⟩
        | handle _ _ hp =>
          simp at hp
          obtain ⟨rfl⟩ := (ProjCExp.eq_bot_iff hM).mpr hp.2
          exact ⟨_, _, Network.ProcRed.pReturn _ _⟩
        | step _ Δ' a hRed hp =>
          generalize hHandle : CExp.handle m H = Δ at hRed
          cases hRed with
          | handle sig ℰ _ v hSteppable hSig hName hNotBound =>
            obtain ⟨rfl, rfl⟩ := hHandle
            obtain ⟨t, _, qs, _, sig, hSub1, _, _, _,  _, hSigMem, hSigName, hSigParams, hEffLen,
                _, _, _, _, _, _, hRet, hBody, _⟩ :=
              Choreo.TypedC.inv_handle hWFF hWFD hΓ hTypedΔ
            obtain ⟨Θ', ⟨t', ē', hCtx, hRaise, hWFCtxbv⟩⟩ :=
              Choreo.TypedC.decompose_fill hWFF hWFD hΓ hBody
            have hbv0 := Choreo.steppable_ctx_empty_binders 𝔽 𝔻 hWFF hWFD _ _ _ _ _ _ _ _ hCtx hSteppable
            have hCtxProj := proj_evalCtx hWFF hWFD (projCEffSigs 𝔽) 𝔻n (proj_wfProcDefs hWFF hWFD hD) hΓ hBody ((hSteppable r hps)) hM
            rcases hCtxProj with ⟨PCtx, hBh, hProj⟩
            rcases hProj _ _ _ _ _ hBody hM with ⟨PRaise, hRaiseProj, hPM⟩
            have hCtxDepth : ℰ.depth = 0 := by
              simp [Choreo.EvalCtx.depth_eq_boundVariables_length]
              exact Choreo.steppable_ctx_empty_binders 𝔽 𝔻 hWFF hWFD _ _ _ _ _ _ _ _ hCtx hSteppable
            rw [hCtxDepth] at hPM
            simp [Network.shiftExp_zero] at hPM
            have hPM : PM = PCtx.fill PRaise := by
              simp [pnCExp, Choreo.pnEff] at hPM
              simp [pnLbl] at hp
              exact hPM.1 (Or.inl hp)
            have hNotBound' : Hn.eff ∉ PCtx.boundHandlers := by
              rw [hBh]
              intro hmem
              obtain ⟨e', he'mem, he'proj⟩ := mem_projEffSet_iff.mp hmem
              have hEffProj : projEffect H.eff r = some Hn.eff := by
                cases hh with
                | mk _ eff _ _ _ _ _ eff' _ _ hEff' _ _ => exact hEff'
              have heq : e' = H.eff := projEffect_injective he'proj hEffProj
              rw [heq] at he'mem
              exact hNotBound he'mem
            cases hRaiseProj with
            | raise_in _ _ neff V vP hneff hv =>
              have hnhEff : Hn.eff = neff := by
                cases hh with
                | mk _ eff _ _ _ _ _ eff' _ _ hEff' _ _ =>
                  exact Option.some.inj (hEff'.symm.trans hneff)
              obtain ⟨i, hfi, rfl⟩ := projEffect_eq_some_iff.mp hneff
              have hilt : i < H.eff.params.length :=
                (List.findIdx?_eq_some_iff_getElem.mp hfi).1
              have hSigLen : sig.params.length = H.eff.params.length := by
                rw [hSigParams]; exact hEffLen.symm
              have hiSig : i < sig.params.length := hSigLen ▸ hilt
              have hnsigMem : projCEffSigAt sig i ∈ projCEffSigs 𝔽 :=
                projCEffSigAt_mem_projCEffSigs hSigMem i hiSig
              have hnsigName : (projCEffSigAt sig i).name = Hn.eff.name := by
                simp [projCEffSigAt, hSigName, hnhEff]
              rw [← hnhEff] at hPM
              have hstep := Network.ProcRed.pHandle (𝔽 := projCEffSigs 𝔽) (𝔻 := 𝔻n)
                PCtx Hn vP (projCEffSigAt sig i) hNotBound' hnsigMem hnsigName
              rw [← hPM] at hstep
              exact ⟨_, _, hstep⟩
            | raise_bot _ _ _ hEff _ =>
              rw [projEffect_eq_none_iff, List.findIdx?_eq_none_iff] at hEff
              simpa using hEff r hps
          | return_ _ v =>
            obtain ⟨rfl, rfl⟩ := hHandle
            cases hM with
            | val _ _ vP hv =>
              exact ⟨_, _, Network.ProcRed.pReturn _ _⟩
          | retEarly _ _ hCond =>
            -- (return-early): `r` has no part in the body, so its projection is
            -- `handle ⊥ with ⟦H⟧`, which returns
            obtain ⟨rfl, rfl⟩ := hHandle
            simp only [pnLbl, Finset.mem_sdiff] at hp
            obtain ⟨rfl⟩ := (ProjCExp.eq_bot_iff hM).mpr hp.2
            exact ⟨_, _, Network.ProcRed.pReturn _ _⟩
          | _ => contradiction
      | handle_bot _ _ _ hps hpn =>
        cases hRed with
        | norm _ Δ' hRed =>
          absurd hNotNorm
          exact ⟨Δ', hRed⟩
        | handle _ _ hp =>
          simp at hp hpn
          simp [hp] at hpn
        | step _ Δ' a hRed hp =>
          generalize hHandle : CExp.handle m H = Δ at hRed
          cases hRed with
          | handle sig ℰ _ v hSteppable hSig hName hNotBound =>
            obtain ⟨rfl, rfl⟩ := hHandle
            simp [pnLbl] at hp
            contradiction
          | return_ _ v =>
            obtain ⟨rfl, rfl⟩ := hHandle
            simp [pnLbl] at hp
            contradiction
          | retEarly _ _ hCond =>
            obtain ⟨rfl, rfl⟩ := hHandle
            simp only [pnLbl, Finset.mem_sdiff, List.mem_toFinset] at hp
            exact absurd hp.1 hps
          | _ => contradiction
      | handle_handler _ _ _ fp hps hpm hpn hh =>
        cases hRed with
        | norm _ Δ' hRed =>
          absurd hNotNorm
          exact ⟨Δ', hRed⟩
        | step _ Δ' a hRed hp =>
           generalize hHandle : CExp.handle m H = Δ at hRed
           cases hRed with
           | handle sig ℰ _ v hSteppable hSig hName hNotBound =>
             obtain ⟨rfl, rfl⟩ := hHandle
             simp [pnLbl] at hp
             contradiction
           | return_ _ v =>
             obtain ⟨rfl, rfl⟩ := hHandle
             simp [pnLbl] at hp
             contradiction
           | retEarly _ _ hCond =>
             obtain ⟨rfl, rfl⟩ := hHandle
             simp only [pnLbl, Finset.mem_sdiff, List.mem_toFinset] at hp
             exact absurd hp.1 hps
           | _ => contradiction
        | handle _ _ hp =>
          -- an outside observer: its merged clause projections are an offer, and the
          -- recursive offer moves with it
          cases hh with
          | mk _ eff tx tk tr effBody retBody PeffBody PretBody q brs hEff hRet hMerge =>
            generalize hB : Network.shiftExp 0 1 PretBody = B at hMerge
            cases hMerge with
            | merge_offer bs1 bs2 q hne1 _ _ =>
              obtain ⟨⟨l, b⟩, hmem⟩ := List.exists_mem_of_ne_nil bs1 hne1
              exact ⟨_, _, Network.ProcRed.fixOffer _ q l _ (Network.substExp 1 .bot b)
                (Network.mem_substBrs_of_mem (List.mem_append_left _ hmem))⟩

end Choreff

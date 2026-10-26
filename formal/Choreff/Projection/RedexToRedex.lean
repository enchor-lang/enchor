import Choreff.Choreo.NormalForm
import Choreff.Choreo.PnTight
import Choreff.Choreo.Preservation
import Choreff.Projection.EvalCtxShift
import Choreff.Projection.TypePreservation

/-!
# A redex projects to a redex

`proj_redex_to_redex` (§5.2 Lemma 9).
-/

namespace Choreff
open Choreo (pnTy pnChoreo pnCHandler pnVal AnsCtx Frame EvalCtx TypedEC TypedC PCtx CEffSig CProcDef TyCtx Ty Val Choreo CHandler ChoreoRed ChoreoNormRed ChoreoCommuteRed IsChoreoCommuteStep ChoreoStep Steppable SteppableAll CLabel shiftFrame shiftAnsCtx shiftEvalCtx shiftCHandler shiftChoreo shiftVal)
open Network  (Proc Handler ProcRed ProcStep PLabel substProc substVal substBrs substPNamesProc substHandler NetStep NetStepSilentStar)

-- ─── Choreography side: an outside observer takes part in a clause ──────────

section ChoreoSide

open Choreo (SpineTight HSlack)

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}

/-- The handler's argument and return binders mention only its parameters. -/
theorem handle_binder_names (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} (hΓ : Choreo.WFTyCtx Γ) {m : Choreo}
    {h : Choreo.CHandler} {T : Choreo.Ty} {ē : List Effect}
    (hT : TypedC F D Θ Γ (.handle m h) T ē) :
    pnTy h.effVarTy ⊆ h.eff.params.toFinset ∧ pnTy h.retVarTy ⊆ h.eff.params.toFinset ∧
      pnChoreo Γ m ⊆ h.eff.params.toFinset := by
  obtain ⟨t, ē₀, qs, rs, sig, -, -, -, -, -, hSigMem, -, hSigPs,
    hLen, -, hTx, -, -, -, -, -, hBody, -⟩ := Choreo.TypedC.inv_handle hWFF hWFD hΓ hT
  obtain ⟨-, hArgSub, -, -⟩ := hWFF.2 sig hSigMem
  have hmPn := Choreo.TypedC.pn_subset_pctx hWFF hWFD hBody
  refine ⟨?_, hmPn.2.1, hmPn.1⟩
  rw [hTx]
  exact Choreo.procsub_in_ty qs h.eff.params sig.argType hLen (hSigPs ▸ hArgSub)

/-- **An outside observer of a tight handler takes part in one of its clauses**, measured
with the continuation `k` at its own annotation.  Otherwise it would be slack (`HSlack`),
tightness would keep it out of `tk`, and then out of the handler altogether. -/
theorem admin_involved (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} (hΓ : Choreo.WFTyCtx Γ) {m : Choreo}
    {h : Choreo.CHandler} {T : Choreo.Ty} {ē : List Effect} {r : PName}
    (hT : TypedC F D Θ Γ (.handle m h) T ē) (hTight : SpineTight r Γ (.handle m h))
    (hpar : r ∉ h.eff.params) (hin : r ∈ pnCHandler Γ h) :
    r ∈ pnChoreo (h.contVarTy :: h.effVarTy :: Γ) h.effBody ∨
      r ∈ pnChoreo (h.retVarTy :: Γ) h.retBody := by
  obtain ⟨hx, hr, -⟩ := handle_binder_names hWFF hWFD hΓ hT
  have hrx : r ∉ pnTy h.effVarTy := fun h' => hpar (List.mem_toFinset.mp (hx h'))
  have hrr : r ∉ pnTy h.retVarTy := fun h' => hpar (List.mem_toFinset.mp (hr h'))
  by_contra hc
  rw [not_or] at hc
  have hsl : HSlack Γ r h := by
    refine ⟨hpar, fun h' => hc.1 ?_, hc.2⟩
    rcases Finset.mem_union.mp (Choreo.pnChoreo_ctx_repl h.contVarTy h.effVarTy
      (h.effVarTy :: Γ) [] h.effBody h') with h'' | h''
    · exact h''
    · exact absurd h'' hrx
  have hk := hTight.2 hsl
  cases h with
  | mk e tx tk be tr br =>
  simp only [Choreo.CHandler.eff, Choreo.CHandler.effVarTy, Choreo.CHandler.contVarTy,
    Choreo.CHandler.effBody, Choreo.CHandler.retVarTy, Choreo.CHandler.retBody] at *
  simp only [pnCHandler, Choreo.pnEff, Finset.mem_union] at hin
  rcases hin with ((((h1 | h1) | h1) | h1) | h1) | h1
  · exact hpar (List.mem_toFinset.mp h1)
  · exact hrx h1
  · exact hk h1
  · exact hc.1 h1
  · exact hrr h1
  · exact hc.2 h1

end ChoreoSide

-- ─── §5.2 Lemma 9: Redex maps to redex ──────────────────────────────────────

-- TODO: Replace D_n with the projection of D_c
/-- Simulation step for projection: if `Δ` is a redex at participant `r`
(`RedexAt`, not itself a `.norm`-reducible commute/app redex) and `Pδ` is
its projection, then `Pδ` can itself take a `Network.ProcRed` step. The core
lemma feeding the (not-yet-proved) EPP completeness theorem. -/
lemma proj_redex_to_redex
    -- (F   : List Choreo.CEffSig) (D_c : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D_c) (hΓ : Choreo.WFTyCtx Γ)
    (D_n : List Network.ProcDef) (hD : IsProjProcDefs F D_c D_n)
    -- (Γ : List Choreo.Ty) (Δ : Choreo.Choreo) (r : PName)
    (hTypedΔ : Choreo.TypedC F D_c Θ Γ Δ τ ē)
    (hRed : RedexAt F D_c Γ r Δ)
    (hNotNorm : ¬∃ M, Choreo.ChoreoRed F D_c Γ Δ .norm M)
    (hTight : Choreo.SpineTight r Γ Δ)
    -- (hNotApp : ∀ v M, Δ ≠ .app (.val v) M)
    (Pδ : Network.Proc) (hPδ : ProjChoreo F D_c r Γ Δ Pδ) :
    ∃ (lbl : Network.PLabel) (δ' : Network.Proc),
      Network.ProcRed (projCEffSigs F) D_n Pδ lbl δ' := by
    cases Δ with
    | val v =>
      cases hRed with
      | norm _ Δ' hRed =>
        absurd hNotNorm
        exact ⟨Δ', hRed⟩
      | step _ Δ' lbl hRed hp =>
        generalize hv : Choreo.val v = Δ at hRed
        cases hRed with
        | _ => contradiction
    | raise eff v =>
      -- no ChoreoRed rule has a bare `raise` on the left
      cases hRed with
      | norm _ Δ' hRed =>
        absurd hNotNorm
        exact ⟨Δ', hRed⟩
      | step _ Δ' lbl hRed hp =>
        generalize hr : Choreo.raise eff v = Δ at hRed
        cases hRed with
        | _ => contradiction
    | app m1 m2 =>
      cases hRed with
      | norm _ Δ' hRed =>
        absurd hNotNorm
        exact ⟨Δ', hRed⟩
      | step _ Δ' lbl hRed hp =>
        generalize hApp : Choreo.app m1 m2 = Δ at hRed
        cases hRed with
        | com p q c =>
          simp [pnLbl] at hp
          obtain ⟨rfl, rfl⟩ := hApp
          cases hPδ with
          | app_in _ _ _ P1 P2 hr hv h2 =>
            -- cases h1 with
            -- | val _ _ vP hv =>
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
            simp [pnChoreo, pnVal] at hr
            absurd hp
            rw [not_or]
            exact hr.1
        | _ => contradiction
      | app_com_recv q _m2 hpm2 =>
        -- Δ = com_{q,r} M2 with r ∉ pn(M2).  r is the receiver, so its projection is
        -- `recv q` applied to ⊥ (by ProjChoreo.eq_bot_iff): exactly a (p-recv) redex.
        cases hPδ with
        | app_bot _ _ _ P1 P2 hnp h1 h2 =>
          -- r ∈ pn(com_{q,r}), so the app cannot project to ⊥
          simp [pnVal] at hnp
        | app_in _ _ _ P1 P2 hp' hv h2 =>
          -- cases h1 with
          -- | val _ _ vP hv =>
            cases hv with
            | com_send _ _ hpq => exact absurd rfl hpq
            | com_bot _ _ _ hq hr => exact absurd rfl hr
            | com_recv _ hpq =>
              obtain ⟨rfl⟩ := (ProjChoreo.eq_bot_iff h2).mpr hpm2
              exact ⟨_, _, Network.ProcRed.recv q .unit⟩
    | call f ps =>
      -- obtain ⟨qs, body, τ, ē, hDef, hLen, hNodup, _⟩ := Choreo.TypedC.inv_call hTypedΔ
      -- rcases (hD.2 _) hDef with ⟨nd, ⟨hnd, hndProj⟩⟩
      cases hRed with
      | norm _ Δ' hRed =>
        absurd hNotNorm
        exact ⟨Δ', hRed⟩
      | step _ Δ' lbl hRed hp =>
        generalize hCall : Choreo.call f ps = Δ at hRed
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
            have hProjDef : ProjCProcDef F D_c
                ⟨f, qs, τ', ē', body⟩ nd :=
              ProjCProcDef.mk _ i qs[i] Pbody hqsIdx hProjBody
            have hndMem : nd ∈ D_n := (hD.1 _).mpr ⟨_, hD_c, hProjDef⟩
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
      | step _ Δ' lbl hRed hp =>
        generalize hSel : Choreo.select p q l m = Δ at hRed
        cases hRed with
        | select =>
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hSel
          simp [pnLbl] at hp
          cases hPδ with
          | select_sender _ _ _ _ PM hrq hM => exact ⟨_, _, Network.ProcRed.choice q l PM⟩
          | select_receiver _ _ _ _ PM hrp hM => exact ⟨_, _, Network.ProcRed.offer p l _ PM (by simp)⟩
          | select_obs _ _ _ _ _ _ hrp hrq => absurd hp; rw [not_or]; exact ⟨hrp, hrq⟩
        | _ => contradiction
    | letIn t m1 m2 =>
        generalize hLet : Choreo.letIn t m1 m2 = Δ at hRed
        cases hRed with
        | step _ Δ' lbl hRed hr =>
          cases hRed with
          | letVal t v m =>
            obtain ⟨rfl, rfl, rfl⟩ := hLet
            cases hPδ with
            | letIn_in _ _ _ _ P1 P2 hp h1 h2 =>
              cases h1 with
              | val _ _ vP hv =>
                exact ⟨_, _, Network.ProcRed.pApp _ _ _⟩
            | letIn_obs _ _ _ _ _ hp h2 =>
              simp [pnChoreo] at hp
              simp [pnLbl] at hr
              tauto
          | _ => contradiction
        | norm _ _ hRed =>
          subst hLet
          absurd hNotNorm
          exact ⟨_, hRed⟩
        | _ => contradiction
    | ite p m m1 m2 =>
      cases hPδ with
      | ite_owner _ _ _ _ PM PM1 PM2 hM hM1 hM2 =>
        cases hRed with
        | norm _ Δ' hRed =>
          absurd hNotNorm
          exact ⟨Δ', hRed⟩
        | ite _ _ _ _ hp =>
          simp at hp
          obtain ⟨_, hm, _⟩ := Choreo.TypedC.inv_ite hTypedΔ
          absurd Choreo.baseat_pname_in_pnChoreo F D_c hWFF hWFD _ _ _ _ _ _ hm
          exact hp.2
        | step _ Δ' lbl hRed hp =>
          generalize hIte : Choreo.ite r m m1 m2 = Δ at hRed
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
        | step _ Δ' lbl hRed hp =>
          generalize hIte : Choreo.ite p m m1 m2 = Δ at hRed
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
        | step _ Δ' lbl hRed hp =>
          generalize hIte : Choreo.ite p m m1 m2 = Δ at hRed
          cases hRed with
          | ifTrue | ifFalse =>
            simp [pnLbl] at hp
            subst hp
            obtain ⟨rfl, rfl, rfl⟩ := hIte
            simp [pnChoreo, pnVal] at hrM
          | _ => contradiction
        | ite _ _ _ _ hp =>
          have hNotBot : PM1 ≠ .val .bot ∨ PM2 ≠ .val .bot := by
            simp at hp
            by_cases hpn: r ∈ pnChoreo Γ m1
            · exact Or.inl ((ProjChoreo.eq_bot_iff hM1).not.mpr (by simp [hpn]))
            · simp [hpn] at hp
              exact Or.inr ((ProjChoreo.eq_bot_iff hM2).not.mpr (by simp [hp]))
          cases hMerge with
          | merge_bot => cases hNotBot with | _ => contradiction
          | merge_offer bs1 bs2 p hbs1 hbs2 hDisjoint =>
            exact ⟨_, _, Network.ProcRed.offer p (bs1.head hbs1).1 (bs1 ++ bs2) (bs1.head hbs1).2 (by simp)⟩
    | handle m h =>
      cases hPδ with
      | handle_in _ _ _ PM nh hps hM hh =>
        cases hRed with
        | norm _ Δ' hRed =>
          absurd hNotNorm
          exact ⟨Δ', hRed⟩
        | handle _ _ hp =>
          simp at hp
          obtain ⟨rfl⟩ := (ProjChoreo.eq_bot_iff hM).mpr hp.2
          exact ⟨_, _, Network.ProcRed.pReturn _ _⟩
        | step _ Δ' lbl hRed hp =>
          generalize hHandle : Choreo.handle m h = Δ at hRed
          cases hRed with
          | handle sig ctx _ v hSteppable hSig hName hNotBound =>
            obtain ⟨rfl, rfl⟩ := hHandle
            obtain ⟨t, _, qs, _, sig, hSub1, _, _, _,  _, hSigMem, hSigName, hSigParams, hEffLen,
                _, _, _, _, _, _, hRet, hBody, _⟩ :=
              Choreo.TypedC.inv_handle hWFF hWFD hΓ hTypedΔ
            obtain ⟨Θ', ⟨t', ē', hCtx, hRaise, hWFCtxbv⟩⟩ :=
              Choreo.TypedC.decompose_fill hWFF hWFD hΓ hBody
            have hbv0 := Choreo.steppable_ctx_empty_binders F D_c hWFF hWFD _ _ _ _ _ _ _ _ hCtx hSteppable
            have hCtxProj := proj_evalCtx hWFF hWFD (projCEffSigs F) D_n (proj_wfProcDefs hWFF hWFD hD) hΓ hBody (Choreo.Steppable.toA_of_bv_nil hbv0 (hSteppable r hps)) hM
            rcases hCtxProj with ⟨PCtx, hBh, hProj⟩
            rcases hProj _ _ _ _ _ hBody hM with ⟨PRaise, hRaiseProj, hPM⟩
            have hCtxDepth : ctx.depth = 0 := by
              simp [Choreo.EvalCtx.depth_eq_boundVariables_length]
              exact Choreo.steppable_ctx_empty_binders F D_c hWFF hWFD _ _ _ _ _ _ _ _ hCtx hSteppable
            rw [hCtxDepth] at hPM
            simp [Network.shiftProc_zero] at hPM
            have hPM : PM = PCtx.fill PRaise := by
              simp [pnChoreo, Choreo.pnEff] at hPM
              simp [pnLbl] at hp
              exact hPM.1 (Or.inl hp)
            have hNotBound' : nh.eff ∉ PCtx.boundHandlers := by
              rw [hBh]
              intro hmem
              obtain ⟨e', he'mem, he'proj⟩ := mem_projEffSet_iff.mp hmem
              have hEffProj : projEffect h.eff r = some nh.eff := by
                cases hh with
                | mk _ eff _ _ _ _ _ eff' _ _ hEff' _ _ => exact hEff'
              have heq : e' = h.eff := projEffect_injective he'proj hEffProj
              rw [heq] at he'mem
              exact hNotBound he'mem
            cases hRaiseProj with
            | raise_in _ _ neff V vP hneff hv =>
              have hnhEff : nh.eff = neff := by
                cases hh with
                | mk _ eff _ _ _ _ _ eff' _ _ hEff' _ _ =>
                  exact Option.some.inj (hEff'.symm.trans hneff)
              obtain ⟨i, hfi, rfl⟩ := projEffect_eq_some_iff.mp hneff
              have hilt : i < h.eff.params.length :=
                (List.findIdx?_eq_some_iff_getElem.mp hfi).1
              have hSigLen : sig.params.length = h.eff.params.length := by
                rw [hSigParams]; exact hEffLen.symm
              have hiSig : i < sig.params.length := hSigLen ▸ hilt
              have hnsigMem : projCEffSigAt sig i ∈ projCEffSigs F :=
                projCEffSigAt_mem_projCEffSigs hSigMem i hiSig
              have hnsigName : (projCEffSigAt sig i).name = nh.eff.name := by
                simp [projCEffSigAt, hSigName, hnhEff]
              rw [← hnhEff] at hPM
              have hstep := Network.ProcRed.pHandle (F := projCEffSigs F) (D := D_n)
                PCtx nh vP (projCEffSigAt sig i) hNotBound' hnsigMem hnsigName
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
            -- `handle ⊥ with ⟦h⟧`, which returns
            obtain ⟨rfl, rfl⟩ := hHandle
            simp only [pnLbl, Finset.mem_sdiff] at hp
            obtain ⟨rfl⟩ := (ProjChoreo.eq_bot_iff hM).mpr hp.2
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
        | step _ Δ' lbl hRed hp =>
          generalize hHandle : Choreo.handle m h = Δ at hRed
          cases hRed with
          | handle sig ctx _ v hSteppable hSig hName hNotBound =>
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
        | step _ Δ' lbl hRed hp =>
           generalize hHandle : Choreo.handle m h = Δ at hRed
           cases hRed with
           | handle sig ctx _ v hSteppable hSig hName hNotBound =>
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
          -- an outside observer of a tight handler takes part in a clause, so its merged
          -- clause projections are offers and the recursive offer can move
          simp only [Finset.mem_sdiff] at hp
          have hcl := admin_involved hWFF hWFD hΓ hTypedΔ hTight hps hp.1
          cases hh with
          | mk _ eff tx tk tr effBody retBody PeffBody PretBody merged hEff hRet hMerge hNe =>
            simp only [CHandler.contVarTy, CHandler.effVarTy, CHandler.effBody, CHandler.retVarTy,
              CHandler.retBody] at hcl
            generalize hB : Network.shiftProc 0 1 PretBody = B at hMerge
            cases hMerge with
            | merge_bot =>
              exfalso
              rcases hcl with hc | hc
              · exact (ProjChoreo.eq_bot_iff hEff).mp rfl hc
              · refine (ProjChoreo.eq_bot_iff hRet).mp ?_ hc
                cases PretBody with
                | val v => cases v <;> simp [Network.shiftProc, Network.shiftVal] at hB ⊢
                | _ => simp [Network.shiftProc] at hB
            | merge_offer bs1 bs2 q hne1 _ _ =>
              obtain ⟨⟨l, b⟩, hmem⟩ := List.exists_mem_of_ne_nil bs1 hne1
              simp only [Network.substProc]
              exact ⟨_, _, Network.ProcRed.muOffer _ q l _ (Network.substProc 1 .bot b)
                (Network.mem_substBrs_of_mem (List.mem_append_left _ hmem))⟩

-- ─── Auxiliary lemmas for NormalForm.unique_decomp ──────────────────────

end Choreff

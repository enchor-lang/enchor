import Choreff.Bisim.GlobalAheadSound
import Choreff.Bisim.GlobalRet
import Choreff.DF.Measure

/-!
# The soundness half with handlers (branch `handler-tight`)

`GlobalAheadSound.lean` proves soundness for `GRelA` for handler-free official terms.  With
handlers, one new kind of network step appears: an out-of-scope observer `r` of a handler
whose handled body it has no part in (`AdminAt`) projects to `(fix …) ⊥`, which unrolls at
once — a silent step with no choreography step to match (*administrative*).  GRelA absorbs
it as the network running ahead.  What this file shows is that it never gets in the way of
a visible step:

* after the unrolling the observer can only β-reduce and then *offer*, from a partner that
  takes part in the handler (`admin_run`).  So a sender, receiver or selector never has an
  administrative step in its run, and a receiving offer that does is refuted by
  `decomp_shared` against the selector's redex;
* spine tightness of handler annotations (`SpineTight`, `HSlack`) is what makes the
  observer take part in a clause for real (`admin_involved`), so that the unrolled term is
  an offer and not `⊥`.
-/

namespace Choreff

open Choreo (ChoreoRed pnChoreo pnVal pnTy EvalCtx AnsCtx TypedC Steppable SpineTight
  pnCHandler HSlack)
open Choreo (Choreo)
open Network (Proc Ty TypedN ProcDef)
open Prophecy (ProphecyProcRedStar SilentStar)

-- ─── Choreography side: an outside observer takes part in a clause ──────────

section ChoreoSide

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}

/-- The handler's argument and return binders mention only its parameters. -/
theorem handle_binder_names (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t) {m : Choreo}
    {h : Choreo.CHandler} {T : Choreo.Ty} {ē : List Effect}
    (hT : TypedC F D Θ Γ (.handle m h) T ē) :
    pnTy h.effVarTy ⊆ h.eff.params.toFinset ∧ pnTy h.retVarTy ⊆ h.eff.params.toFinset ∧
      pnChoreo Γ m ⊆ h.eff.params.toFinset := by
  obtain ⟨t, ē₀, qs, rs, sig, -, -, -, -, -, hSigMem, -, hSigPs,
    hLen, -, hTx, -, -, -, -, -, hBody⟩ := Choreo.lem_inv_handle hWFF hWFD hΓ hT
  obtain ⟨-, hArgSub, -, -⟩ := hWFF.2 sig hSigMem
  have hmPn := Choreo.lem_pn_in_pctx hWFF hWFD hBody
  refine ⟨?_, hmPn.2.1, hmPn.1⟩
  rw [hTx]
  exact Choreo.lem_procsub_in_ty qs h.eff.params sig.argType hLen (hSigPs ▸ hArgSub)

/-- **An outside observer of a tight handler takes part in one of its clauses**, measured
with the continuation `k` at its own annotation.  Otherwise it would be slack (`HSlack`),
tightness would keep it out of `tk`, and then out of the handler altogether. -/
theorem admin_involved (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t) {m : Choreo}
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

-- ─── Network side: after the unrolling, only an offer ──────────────────────

theorem shiftProc_eq_bot {c d : Nat} {P : Proc} (h : Network.shiftProc c d P = .val .bot) :
    P = .val .bot := by
  cases P with
  | val v => cases v <;> simp [Network.shiftProc, Network.shiftVal] at h ⊢
  | _ => simp [Network.shiftProc] at h

theorem shiftProc_eq_offer {c d : Nat} {P : Proc} {q : PName} {bs : List (BrLabel × Proc)}
    (h : Network.shiftProc c d P = .offer q bs) : ∃ bs', P = .offer q bs' := by
  cases P with
  | offer q' bs' => simp only [Network.shiftProc, Proc.offer.injEq] at h; exact ⟨bs', by rw [h.1]⟩
  | val v => simp [Network.shiftProc] at h
  | _ => simp [Network.shiftProc] at h

theorem substBrs_length (i : Nat) (v : Network.Val) :
    ∀ (bs : List (BrLabel × Proc)), (Network.substBrs i v bs).length = bs.length
  | [] => rfl
  | (_, _) :: rest => by simp [Network.substBrs, substBrs_length i v rest]

section AdminRun

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D}
  {FSig : List Network.EffSig} {Dn : List ProcDef}

/-- Three states with deterministic steps: silent, silent, then an offer.  Any visible step
after a silent run from the first is an offer from the same partner. -/
theorem three_state_run (hWFFn : Network.WFEffSigs FSig) (hWFDn : Network.WFProcDefs FSig Dn)
    {S0 S1 S2 Z : Proc} {p' : PName} {l0 : BrLabel}
    (h0 : Network.ProcStep FSig Dn S0 .silent S1) (h1 : Network.ProcStep FSig Dn S1 .silent S2)
    (h2 : Network.ProcStep FSig Dn S2 (.offerL p' l0) Z)
    (nd0 : Prophecy.OfferNodup S0) (nd1 : Prophecy.OfferNodup S1)
    (nd2 : Prophecy.OfferNodup S2) :
    ∀ (n : Nat) (X Y : Proc) (μ : Network.PLabel),
      RunN FSig Dn n S0 X → Network.ProcStep FSig Dn X μ Y → μ ≠ .silent →
        ∃ l, μ = .offerL p' l := by
  intro n X Y μ hrun hX hμ
  have silentOnly : ∀ {A B C : Proc} {ν : Network.PLabel},
      Network.ProcStep FSig Dn A .silent B → Prophecy.OfferNodup A →
      Network.ProcStep FSig Dn A ν C → ν = .silent := by
    intro A B C ν hk hnd hν
    have := (DF.ProcStep.det hWFFn hWFDn hk hν hnd).1
    cases ν <;> simp_all [DF.SameAct]
  cases hrun with
  | refl => exact absurd (silentOnly h0 nd0 hX) hμ
  | head hs0 hrun1 =>
  obtain rfl := (DF.ProcStep.det hWFFn hWFDn h0 hs0 nd0).2 rfl
  cases hrun1 with
  | refl => exact absurd (silentOnly h1 nd1 hX) hμ
  | head hs1 hrun2 =>
  obtain rfl := (DF.ProcStep.det hWFFn hWFDn h1 hs1 nd1).2 rfl
  cases hrun2 with
  | refl =>
      have := (DF.ProcStep.det hWFFn hWFDn h2 hX nd2).1
      cases μ <;> simp_all [DF.SameAct]
  | head hs2 _ =>
      have := (DF.ProcStep.det hWFFn hWFDn h2 hs2 nd2).1
      simp [DF.SameAct] at this

/-- **After an administrative unrolling, only an offer.**  An outside observer `r` of a
handler, taking part in a clause but not in the handled body, projects to `(fix …) ⊥`.  Any
silent run from a network context around it ends before a visible step, and that step is
an offer from a partner who takes part in the handler: the `fix` unrolls, the `λk` is
applied, and what is left is the merge of the clause projections — two offers. -/
theorem admin_run (hWFFn : Network.WFEffSigs FSig) (hWFDn : Network.WFProcDefs FSig Dn)
    (hDnd : ∀ d ∈ Dn, DF.NdP d.body)
    {r : PName} {Γ : Choreo.TyCtx} {m : Choreo} {H : Choreo.CHandler} {Qδ : Proc}
    (hQδ : ProjChoreo F D hWFF hWFD r Γ (.handle m H) Qδ)
    (hpar : r ∉ H.eff.params) (hm : r ∉ pnChoreo Γ m)
    (hcl : r ∈ pnChoreo (H.contVarTy :: H.effVarTy :: Γ) H.effBody ∨
      r ∈ pnChoreo (H.retVarTy :: Γ) H.retBody)
    {netCtx : Network.EvalCtx} (hNd : DF.NdP (netCtx.fill Qδ)) :
    ∃ p', p' ∈ pnChoreo Γ (.handle m H) ∧ ∀ (n : Nat) (X Y : Proc) (μ : Network.PLabel),
      RunN FSig Dn n (netCtx.fill Qδ) X → Network.ProcStep FSig Dn X μ Y → μ ≠ .silent →
        ∃ l, μ = .offerL p' l := by
  cases hQδ with
  | handle_in _ _ _ _ _ hps _ _ => exact absurd hps hpar
  | handle_bot _ _ _ _ hpn =>
      exfalso; apply hpn
      simp only [Finset.mem_union]
      right
      cases H
      simp only [Choreo.CHandler.contVarTy, Choreo.CHandler.effVarTy, Choreo.CHandler.effBody,
        Choreo.CHandler.retVarTy, Choreo.CHandler.retBody] at hcl
      simp only [pnCHandler, Finset.mem_union]
      tauto
  | handle_handler _ _ _ PM fixProc _ _ hM hh =>
  rw [(lem_proj_bot hM).mpr hm] at hNd ⊢
  cases hh with
  | mk _ eff tx tk tr eb rb bodyEff bodyRet merged hEb hRb hMerge =>
  simp only [Choreo.CHandler.contVarTy, Choreo.CHandler.effVarTy, Choreo.CHandler.effBody,
    Choreo.CHandler.retVarTy, Choreo.CHandler.retBody] at hcl
  generalize hA : Network.shiftProc 2 1 bodyEff = A at hMerge
  generalize hB : Network.shiftProc 0 1 (Network.shiftProc 1 1 bodyRet) = B at hMerge
  cases hMerge with
  | merge_bot =>
      exfalso
      have h1 := shiftProc_eq_bot hA
      have h2 := shiftProc_eq_bot (shiftProc_eq_bot hB)
      rcases hcl with hc | hc
      · exact (lem_proj_bot hEb).mp h1 hc
      · exact (lem_proj_bot hRb).mp h2 hc
  | merge_offer bs1 bs2 p' hne1 _ _ =>
  -- the partner takes part in the effect clause
  obtain ⟨bs0, rfl⟩ := shiftProc_eq_offer hA
  have hp' : p' ∈ pnChoreo Γ (.handle m (.mk eff tx tk eb tr rb)) := by
    have hc := Choreff.Choreo.pnCore_sub eb (tk :: tx :: Γ) (proj_offer_partner hEb rfl)
    simp only [pnChoreo, pnCHandler, Finset.mem_union]
    tauto
  refine ⟨p', hp', ?_⟩
  -- the three states of the unrolling, and their only steps
  set fixv : Network.Val := .fix (projTy tk r) (projTy tr r)
    ((Proc.val (.lam (projTy tk r) (.offer p' (bs1 ++ bs2)))).app
      (Proc.val (.lam (projTy tx r) ((Proc.val (.var 2)).app (Proc.val .bot))))) with hfixv
  have s0 : Network.ProcStep FSig Dn (netCtx.fill (.app (.val fixv) (.val .bot))) .silent
      (netCtx.fill (Network.substProc 0 .bot (Network.substProc 1 fixv
        ((Proc.val (.lam (projTy tk r) (.offer p' (bs1 ++ bs2)))).app
          (Proc.val (.lam (projTy tx r) ((Proc.val (.var 2)).app (Proc.val .bot)))))))) :=
    .step _ _ netCtx _ (.pFix _ _ _ _)
  simp only [Network.substProc, Network.substVal] at s0
  obtain ⟨K, bsA, hneA, s0'⟩ : ∃ (K : Network.Val) (bsA : List (BrLabel × Proc)), bsA ≠ [] ∧
      Network.ProcStep FSig Dn (netCtx.fill (.app (.val fixv) (.val .bot))) .silent
        (netCtx.fill (.app (.val (.lam (projTy tk r) (.offer p' bsA))) (.val K))) := by
    refine ⟨_, _, ?_, s0⟩
    intro h
    have hl := congrArg List.length h
    simp only [substBrs_length, List.length_append, List.length_nil] at hl
    exact hne1 (List.length_eq_zero_iff.mp (by omega))
  have s1 : Network.ProcStep FSig Dn
      (netCtx.fill (.app (.val (.lam (projTy tk r) (.offer p' bsA))) (.val K))) .silent
      (netCtx.fill (.offer p' (Network.substBrs 0 K bsA))) :=
    .step _ _ netCtx _ (.pApp _ _ _)
  obtain ⟨⟨l0, b0⟩, hmem⟩ : ∃ lb, lb ∈ Network.substBrs 0 K bsA := by
    refine List.exists_mem_of_ne_nil _ ?_
    intro h
    have hl := congrArg List.length h
    simp only [substBrs_length, List.length_nil] at hl
    exact hneA (List.length_eq_zero_iff.mp hl)
  have s2 : Network.ProcStep FSig Dn (netCtx.fill (.offer p' (Network.substBrs 0 K bsA)))
      (.offerL p' l0) (netCtx.fill b0) := .step _ _ netCtx _ (.offer _ _ _ _ hmem)
  have nd1 := DF.NdP_procStep hDnd s0' hNd
  have nd2 := DF.NdP_procStep hDnd s1 nd1
  exact three_state_run hWFFn hWFDn s0' s1 s2 (DF.NdP.offerNodup hNd) (DF.NdP.offerNodup nd1)
    (DF.NdP.offerNodup nd2)

end AdminRun

-- ─── The redex a process's step is at, with handlers ────────────────────────

section GRedex

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D} {D_n : List ProcDef}

/-- **`g_redex_label` with handlers.**  As before, except that a silent step may be
administrative (`AdminAt`), and the projection is exposed as a network context around the
projection of the redex. -/
theorem g_redex_label_h (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) {Θ : Choreo.PCtx} {T : Choreo.Ty}
    {M : Choreo} {r : PName} {P X : Proc} {l : Network.PLabel}
    (hT : TypedC F D Θ [] M T []) (hTight : SpineTight r [] M)
    (hNF : normalForm F D [] M) (hQ : ProjChoreo F D hWFF hWFD r [] M P)
    (hStep : Network.ProcStep (projCEffSigs F) D_n P l X) :
    ∃ ctxM ΔM, M = ctxM.fill ΔM ∧ Steppable r [] ctxM ∧
      (∃ (netCtx : Network.EvalCtx) (Qδ : Proc), P = netCtx.fill Qδ ∧
        ProjChoreo F D hWFF hWFD r (ctxM.boundVariables ++ []) ΔM Qδ) ∧
      (∀ q c, l = .sendL q c → ΔM = .app (.com r q) (.val (.const c r))) ∧
      (∀ q c, l = .recvL q c → ∃ m2, ΔM = .app (.com q r) m2 ∧
        ((∃ c', m2 = .val (.const c' q)) ∨ r ∉ pnChoreo (ctxM.boundVariables ++ []) m2)) ∧
      (∀ q l₀, l = .selectL q l₀ → ∃ m, ΔM = .select r q l₀ m) ∧
      (∀ q' l₀, l = .offerL q' l₀ → (∃ m, ΔM = .select q' r l₀ m) ∨
        (∃ p'' m0 m1 m2, ΔM = .ite p'' m0 m1 m2 ∧
          r ∉ pnChoreo (ctxM.boundVariables ++ []) m0 ∧ q' ∈ Choreff.Choreo.pnCore ΔM)) ∧
      (l = .silent → (∃ ps ΔM', ChoreoRed F D (ctxM.boundVariables ++ []) ΔM (.parts ps) ΔM' ∧
        r ∈ ps) ∨ AdminAt (ctxM.boundVariables ++ []) r ΔM) := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  have hr : r ∈ pnChoreo [] M := by
    by_contra hc
    exact (Prophecy.ProcStep.source_not_isVal hStep) (by
      rw [(lem_proj_bot hQ).mpr hc]; simp [Prophecy.IsVal])
  rcases lem_chorNextStep F D hWFF hWFD Θ M T r hT hr hTight with
    ⟨ctx, Δ, hStp, hRedex, rfl⟩ | ⟨as, v, hOK, hStack⟩
  swap
  · subst hStack
    exact absurd (proj_ansStack_isVal r as hOK hQ) (Prophecy.ProcStep.source_not_isVal hStep)
  have hNotNorm : ¬∃ m, ChoreoRed F D (ctx.boundVariables ++ []) Δ .norm m := by
    simpa [List.append_nil] using hNF ctx Δ rfl
  have hΓ : ∀ t ∈ ([] : Choreo.TyCtx), Choreo.TyEffNodup t := by simp
  obtain ⟨Θ', T', ē', -, hTΔ, hbv⟩ := Choreo.lem_effectsToContexts hWFF hWFD hΓ hT
  have hΓ' : ∀ t ∈ ctx.boundVariables ++ [], Choreo.TyEffNodup t := by
    intro t ht; simp only [List.append_nil] at ht; exact hbv t ht
  obtain ⟨Qδ, hQδ⟩ := proj_evalCtx_hole ctx hΓ hT hQ
  have hrΔ : r ∈ pnChoreo (ctx.boundVariables ++ []) Δ := by
    simpa [List.append_nil] using
      hRedex.mem_pn (by simpa [List.append_nil] using hNotNorm)
  obtain ⟨netCtx, -, hCtx⟩ := lem_proj_evalCtx (projCEffSigs F) D_n hWFDn hΓ hT
    (hStp.toA (SpineTight.fill r ctx [] Δ hTight).1) hQ
  obtain ⟨nf, hnf, hIn, -⟩ := hCtx Δ P Θ T [] hT hQ
  have hfill : P = netCtx.fill nf := by
    have := hIn hrΔ
    rwa [Network.ClosedProc.of_typed_nil
      (by simpa [projCtx] using proj_type_preservation F D hWFF hWFD hΓ D_n hDn hT r P hQ)
      0 ctx.depth] at this
  rw [ProjChoreo.inj_eq hnf hQδ] at hfill
  obtain ⟨l', δ', hδ⟩ := lem_proj_redex_to_redex hWFF hWFD hΓ' D_n hDn hTΔ
    (by simpa [List.append_nil] using hRedex) hNotNorm Qδ hQδ
  have hStep' : Network.ProcStep (projCEffSigs F) D_n P l' (netCtx.fill δ') := by
    rw [hfill]; exact .step Qδ δ' netCtx l' hδ
  have hSame := (DF.ProcStep.det hWFFn hWFDn hStep hStep' (DF.ProjChoreo.nd hQ).offerNodup).1
  refine ⟨ctx, Δ, rfl, hStp, ⟨netCtx, Qδ, hfill, hQδ⟩, ?_⟩
  by_cases hsil : l = .silent
  · subst hsil
    have : l' = .silent := by cases l' <;> simp [DF.SameAct] at hSame ⊢
    subst this
    exact redex_label (by simpa [List.append_nil] using hRedex) hNotNorm hQδ hδ
  · cases hStep with
    | step R R' ctx'' _ hRedR =>
        have hl'ne : l' ≠ .silent := by
          cases l <;> cases l' <;> simp_all [DF.SameAct]
        obtain ⟨hL1, hNV1⟩ := Prophecy.ProcRed.labelled_leaf hsil hRedR
        obtain ⟨hL2, hNV2⟩ := Prophecy.ProcRed.labelled_leaf hl'ne hδ
        have hR : R = Qδ := Prophecy.EvalCtx.leaf_unique hL1 hL2 hNV1 hNV2 ctx'' hfill
        subst hR
        exact redex_label (by simpa [List.append_nil] using hRedex) hNotNorm hQδ hRedR

end GRedex

end Choreff

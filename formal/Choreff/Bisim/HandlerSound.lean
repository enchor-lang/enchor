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

/-- An application of two values in evaluation position is not an offer there. -/
theorem app_vals_not_offer {netCtx ctx : Network.EvalCtx} {a b : Network.Val} {q : PName}
    {brs : List (BrLabel × Proc)}
    (h : ctx.fill (.offer q brs) = netCtx.fill (.app (.val a) (.val b))) : False := by
  have hleaf : ∀ (f : Network.Frame) (Z : Proc), Proc.app (.val a) (.val b) = f.fill Z →
      Prophecy.IsVal Z := by
    intro f Z hf
    cases f <;> simp only [Network.Frame.fill, Proc.app.injEq, reduceCtorEq] at hf
    · rw [← hf.1]; simp [Prophecy.IsVal]
    · rw [← hf.2]; simp [Prophecy.IsVal]
  have := Prophecy.EvalCtx.leaf_unique Prophecy.offer_leaf.1 hleaf Prophecy.offer_leaf.2
    (by simp [Prophecy.IsVal]) ctx h
  cases this

/-- Three states with deterministic steps: silent, silent, then an offer.  Any visible step
after a silent run from the first is an offer from the same partner. -/
theorem three_state_run (hWFFn : Network.WFEffSigs FSig) (hWFDn : Network.WFProcDefs FSig Dn)
    {S0 S1 S2 Z : Proc} {p' : PName} {l0 : BrLabel}
    (h0 : Network.ProcStep FSig Dn S0 .silent S1) (h1 : Network.ProcStep FSig Dn S1 .silent S2)
    (h2 : Network.ProcStep FSig Dn S2 (.offerL p' l0) Z)
    (nd0 : Prophecy.OfferNodup S0) (nd1 : Prophecy.OfferNodup S1)
    (nd2 : Prophecy.OfferNodup S2)
    (o0 : ∀ (c : Network.EvalCtx) q brs, S0 ≠ c.fill (.offer q brs))
    (o1 : ∀ (c : Network.EvalCtx) q brs, S1 ≠ c.fill (.offer q brs))
    (o2 : ∀ (c : Network.EvalCtx) q brs, S2 = c.fill (.offer q brs) → q = p') :
    (∀ (n : Nat) (X Y : Proc) (μ : Network.PLabel),
      RunN FSig Dn n S0 X → Network.ProcStep FSig Dn X μ Y → μ ≠ .silent →
        ∃ l, μ = .offerL p' l) ∧
    (∀ (n : Nat) (X : Proc), RunN FSig Dn n S0 X →
      ∀ (c : Network.EvalCtx) q brs, X = c.fill (.offer q brs) → q = p') := by
  refine ⟨?_, ?_⟩
  swap
  · intro n X hrun c q brs hX
    cases hrun with
    | refl => exact absurd hX (o0 c q brs)
    | head hs0 hrun1 =>
    obtain rfl := (DF.ProcStep.det hWFFn hWFDn h0 hs0 nd0).2 rfl
    cases hrun1 with
    | refl => exact absurd hX (o1 c q brs)
    | head hs1 hrun2 =>
    obtain rfl := (DF.ProcStep.det hWFFn hWFDn h1 hs1 nd1).2 rfl
    cases hrun2 with
    | refl => exact o2 c q brs hX
    | head hs2 _ =>
        have := (DF.ProcStep.det hWFFn hWFDn h2 hs2 nd2).1
        simp [DF.SameAct] at this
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
    ∃ p', p' ∈ pnChoreo Γ (.handle m H) ∧ (∀ (n : Nat) (X Y : Proc) (μ : Network.PLabel),
      RunN FSig Dn n (netCtx.fill Qδ) X → Network.ProcStep FSig Dn X μ Y → μ ≠ .silent →
        ∃ l, μ = .offerL p' l) ∧
      (∀ (n : Nat) (X : Proc), RunN FSig Dn n (netCtx.fill Qδ) X →
        ∀ (c : Network.EvalCtx) q brs, X = c.fill (.offer q brs) → q = p') := by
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
    (DF.NdP.offerNodup nd2) (fun c q brs h => app_vals_not_offer h.symm)
    (fun c q brs h => app_vals_not_offer h.symm)
    (fun c q brs h => (Prophecy.EvalCtx.offer_decomp_unique h).1.symm)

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
      r ∈ pnChoreo (ctxM.boundVariables ++ []) ΔM ∧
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
  refine ⟨ctx, Δ, rfl, hStp, hrΔ, ⟨netCtx, Qδ, hfill, hQδ⟩, ?_⟩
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

/-- **The tight successor of a `.parts` step, with the network step at a chosen
participant.**  `tight_successor`'s τ case, for catch-up: the process whose run is being
consumed is the one that steps. -/
theorem tight_successor_at (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {ctx : EvalCtx} {m m' : Choreo}
    {qs : Finset PName} {p : PName}
    (hM : GOfficial F D Θ T ē (ctx.fill m))
    (hRed : ChoreoRed F D (ctx.boundVariables ++ []) m (.parts qs) m') (hp : p ∈ qs)
    (hStp : Steppable p [] ctx) :
    ∃ Mt, TightSucc (ctx.fill m) (ctx.fill m') Mt ∧ TypedC F D Θ [] Mt T ē ∧
      (∀ r Q, ProjChoreo F D hWFF hWFD r [] (ctx.fill m) Q →
        ∃ Q', ProjChoreo F D hWFF hWFD r [] Mt Q') ∧
      ∀ N₁ N₂, Projection F D hWFF hWFD Θ (ctx.fill m) N₁ → Projection F D hWFF hWFD Θ Mt N₂ →
        ∃ P Y, N₁.lookup p = some P ∧ Network.ProcStep (projCEffSigs F) D_n P .silent Y ∧
          Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
            (fun r => (projTy T r, projEffRow ē r)) (N₁.insert p Y) N₂ := by
  have hps : pnChoreo [] (ctx.fill m) ⊆ Θ := (Choreo.lem_pn_in_pctx hWFF hWFD hM.1).1
  have hStep : Choreo.ChoreoStep F D [] (ctx.fill m) .tau (ctx.fill m') :=
    .tau p qs ctx m m' hRed hp hStp
  have hT' := Choreo.thm_preservation hWFF hWFD (by simp) _ _ _ hM.1 hStep
  have hStpA := hStp.toA (SpineTight.fill p ctx [] m (hM.2 p)).1
  by_cases hRT : RetTightHole (ctx.boundVariables ++ []) m (.parts qs) m'
  · exact ⟨ctx.fill m', Or.inl rfl, hT',
      fun r Q hQ => proj_step_preserves (by simp) hDn.2.1 hM.1 hStep hQ,
      fun N₁ N₂ h1 h2 => projection_completeness_parts_at hDn hWFFn hM.1 hRed hRT hp hStpA
        h1 h2 hps⟩
  · simp only [RetTightHole, not_forall] at hRT
    obtain ⟨hd, m0, rfl, rfl, hCond, hlbl, -⟩ := hRT
    injection hlbl with hq
    subst hq
    have hΓ : ∀ t ∈ ([] : Choreo.TyCtx), Choreo.TyEffNodup t := by simp
    have hHT := Choreo.retEarly_tight_holeTyped hWFF hWFD (G := ctx.boundVariables ++ []) hCond
    have hTt := Choreo.fill_holeTyped hWFF hWFD hΓ ctx hM.1 hHT
    refine ⟨_, Or.inr ⟨ctx, hd, m0, rfl, rfl, rfl⟩, hTt, ?_,
      fun N₁ N₂ h1 h2 => projection_completeness_retEarly hDn hWFFn hM.1 hCond hp hStpA h1 h2 hps⟩
    intro r Q hQ
    obtain ⟨Qh, hQh⟩ := proj_evalCtx_hole ctx hΓ hM.1 hQ
    obtain ⟨Θ', T', ē', -, hTm, hbvNd⟩ := Choreo.lem_effectsToContexts hWFF hWFD hΓ hM.1
    have hΓ' : ∀ t ∈ ctx.boundVariables ++ [], Choreo.TyEffNodup t := by
      intro t ht
      rcases List.mem_append.mp ht with h | h
      exacts [hbvNd t h, by simp at h]
    have hRedE := Choreo.ChoreoRed.retEarly (F := F) (D := D) hd m0 hCond
    obtain ⟨Ql, hQl⟩ := (proj_red_preserves hΓ' hDn.2.1 hTm hRedE hQh).1
    have hTl := Choreo.lem_preservationSmall F D hWFF hWFD hΓ' _ _ _ hTm hRedE
    obtain ⟨Qt, hQt⟩ := proj_letIn_eraseAll_exists hΓ' hTl
      (Choreo.absentOf (ctx.boundVariables ++ []) hd m0)
      (fun q hq => by simpa [Choreo.absentOf] using (List.mem_filter.mp hq).2) hQl
    exact (proj_evalCtx_congr ctx hΓ hM.1 hQ hQt (pn_retEarly_tight_sub _)).1

end GRedex

-- ─── Catch-up with handlers ─────────────────────────────────────────────────

section Catch

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D} {D_n : List ProcDef}

/-- Projected procedure bodies have distinct offer labels. -/
theorem projDefs_nd (hDn : IsProjProcDefs F D hWFF hWFD D_n) : ∀ d ∈ D_n, DF.NdP d.body := by
  intro d hd
  obtain ⟨cd, -, hcd⟩ := (hDn.1 d).mp hd
  cases hcd with
  | mk _ _ _ _ hBody => exact DF.ProjChoreo.nd hBody

variable (F D hWFF hWFD D_n) in
/-- The bisimulation relation with handlers: an official term, the network allowed ahead. -/
structure GBisimH (Θ : Choreo.PCtx) (T : Choreo.Ty) (M : Choreo) (N : Network.Network) : Prop where
  official : GOfficial F D Θ T [] M
  rel : GRelA F D hWFF hWFD D_n Θ T [] M N

variable (F D) in
/-- One official τ step with handlers: a τ step to its tight successor, or a `.norm`
reduction, each followed by spine re-tightening. -/
def OStepH (Θ : Choreo.PCtx) (M M'' : Choreo) : Prop :=
  (∃ M' Mt, Choreo.ChoreoStep F D [] M .tau M' ∧ TightSucc M M' Mt ∧
    M'' = Choreo.spineRetightAll Θ.toList Mt) ∨
  (∃ M₀, Choreo.ChoreoNormRed F D [] M M₀ ∧ M'' = Choreo.spineRetightAll Θ.toList M₀)

variable (F D) in
def OTauStarH (Θ : Choreo.PCtx) : Choreo → Choreo → Prop := Relation.ReflTransGen (OStepH F D Θ)

variable (F D hWFF hWFD D_n) in
/-- Catch-up stops at `r`: its redex is an outside observer of a handler it has no part in
the body of, and every visible step after a silent run of its projection is an offer from
a partner taking part in that handler. -/
def AdminStop (M : Choreo) (r : PName) : Prop :=
  ∃ (ctxM : EvalCtx) (m : Choreo) (H : Choreo.CHandler) (p' : PName) (Q : Proc),
    M = ctxM.fill (.handle m H) ∧ Steppable r [] ctxM ∧
    r ∉ pnChoreo (ctxM.boundVariables ++ []) m ∧
    p' ∈ pnChoreo (ctxM.boundVariables ++ []) (.handle m H) ∧
    ProjChoreo F D hWFF hWFD r [] M Q ∧
    (∀ (n : Nat) (X Y : Proc) (μ : Network.PLabel),
      RunN (projCEffSigs F) D_n n Q X → Network.ProcStep (projCEffSigs F) D_n X μ Y →
        μ ≠ .silent → ∃ l, μ = .offerL p' l) ∧
    (∀ (n : Nat) (X : Proc), RunN (projCEffSigs F) D_n n Q X →
      ∀ (c : Network.EvalCtx) q brs, X = c.fill (.offer q brs) → q = p')

theorem GRel.retight (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) {Θ : Choreo.PCtx} {T : Choreo.Ty}
    {ē : List Effect} {M : Choreo} {N : Network.Network} (hT : TypedC F D Θ [] M T ē)
    (h : GRel F D hWFF hWFD D_n Θ T ē M N) :
    GRel F D hWFF hWFD D_n Θ T ē (Choreo.spineRetightAll Θ.toList M) N := by
  refine ⟨h.1, fun r P hP => ?_⟩
  obtain ⟨Q, hQ, c⟩ := h.2 r P hP
  obtain ⟨Q', hQ', c'⟩ := retightAll_chain hDn hWFFn hT Θ.toList hQ
  exact ⟨Q', hQ', c.append c'⟩

/-- **One catch-up step, with handlers.**  The first step of `r`'s run is matched by a
choreography τ step to the tight successor, or it is administrative and catch-up stops. -/
theorem ga_catch_step_h (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N : Network.Network} {r : PName} {n : Nat}
    (hB : GBisimH F D hWFF hWFD D_n Θ T M N) (hNF : normalForm F D [] M)
    (hr : RunAt F D hWFF hWFD D_n Θ T M N r (n + 1)) :
    AdminStop F D hWFF hWFD D_n M r ∨
    ∃ M'', OStepH F D Θ M M'' ∧ GBisimH F D hWFF hWFD D_n Θ T M'' N ∧
      (∃ m ≤ n, RunAt F D hWFF hWFD D_n Θ T M'' N r m) ∧
      ∀ s k, s ≠ r → RunAt F D hWFF hWFD D_n Θ T M N s k →
        ∃ k' ≤ k, RunAt F D hWFF hWFD D_n Θ T M'' N s k' := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  obtain ⟨Q, P, X, hQ, hP, hrun, hc⟩ := hr
  obtain ⟨N₁, hV⟩ := hB.rel.projection
  have hTyOf : ∀ s Q, ProjChoreo F D hWFF hWFD s [] M Q →
      TypedN (projCEffSigs F) D_n (Θ \ {s}) [] Q (projTy T s) (projEffRow [] s) := fun s Q hQ => by
    simpa [projCtx] using proj_type_preservation F D hWFF hWFD (by simp) D_n hDn hB.official.1 s Q hQ
  have lkOf : ∀ s Q P, ProjChoreo F D hWFF hWFD s [] M Q → N.lookup s = some P →
      N₁.lookup s = some Q := by
    intro s Q P hQ hP
    have hs : s ∈ Θ := by
      by_contra h; rw [(hB.rel.1 s).mpr h] at hP; cases hP
    obtain ⟨Q₁, hQ₁⟩ := hV.exists_lookup hs
    rw [hQ₁, ProjChoreo.inj_eq (hV.lookup_some hQ₁).2 hQ]
  have hQ₀ := lkOf r Q P hQ hP
  have hQty := hTyOf r Q hQ
  cases hrun with
  | head hs hrun1 =>
  obtain ⟨ctxM, ΔM, hMeq, hStp, hrΔ, ⟨netCtx, Qδ, hPeq, hQδ⟩, -, -, -, -, c5⟩ :=
    g_redex_label_h hDn hWFFn hB.official.1 (hB.official.2 r) hNF hQ hs
  rcases c5 rfl with ⟨ps, ΔM', hRedM, hrps⟩ | ⟨m, H, hΔ, hpar, hm⟩
  swap
  · -- administrative: stop here
    left
    subst hΔ
    have hΓ : ∀ t ∈ ([] : Choreo.TyCtx), Choreo.TyEffNodup t := by simp
    obtain ⟨Θ', T', ē', -, hTin, hbv⟩ := Choreo.lem_effectsToContexts (ctx := ctxM) hWFF hWFD hΓ
      (hMeq ▸ hB.official.1)
    have hΓ' : ∀ t ∈ ctxM.boundVariables ++ [], Choreo.TyEffNodup t := by
      intro t ht; simp only [List.append_nil] at ht; exact hbv t ht
    have hTightΔ := (SpineTight.fill r ctxM [] _ (hMeq ▸ hB.official.2 r)).2
    have hin : r ∈ pnCHandler (ctxM.boundVariables ++ []) H := by
      simp only [pnChoreo, Finset.mem_union] at hrΔ
      exact hrΔ.resolve_left hm
    have hcl := admin_involved hWFF hWFD hΓ' hTin hTightΔ hpar hin
    have hNd : DF.NdP (netCtx.fill Qδ) := hPeq ▸ DF.ProjChoreo.nd hQ
    obtain ⟨p', hp', hrunA, hoffA⟩ := admin_run hWFFn hWFDn (projDefs_nd hDn) hQδ hpar hm hcl hNd
    exact ⟨ctxM, m, H, p', Q, hMeq, hStp, hm, hp', hQ, by rw [hPeq]; exact hrunA,
      by rw [hPeq]; exact hoffA⟩
  right
  subst hMeq
  obtain ⟨Mt, hTS, hTt, hProj, hComp⟩ := tight_successor_at hDn hWFFn hB.official hRedM hrps hStp
  obtain ⟨N₂, hN₂⟩ := Projection.exists (M := Mt) Θ (fun s hs => by
    obtain ⟨Q₁, hQ₁⟩ := hV.exists_lookup hs
    exact hProj s _ (hV.lookup_some hQ₁).2)
  obtain ⟨P₀, Y, hl, hsY, hstar⟩ := hComp N₁ N₂ hV hN₂
  rw [hQ₀] at hl; cases hl
  obtain rfl := (DF.ProcStep.det hWFFn hWFDn hs hsY (DF.ProjChoreo.nd hQ).offerNodup).2 rfl
  have hRel : GRel F D hWFF hWFD D_n Θ T [] (Choreo.spineRetightAll Θ.toList Mt) (N₁.insert r Y) :=
    GRel.retight hDn hWFFn hTt (GRel.pre hstar (GRel.ofProjection hN₂))
  have hO := GOfficial.of_typed hWFF hWFD hTt
  have hQ1ty := Prophecy.SilentStar.preservation hWFFn hWFDn (Relation.ReflTransGen.single hs) hQty
  obtain ⟨Qr, hQr, hcr⟩ := hRel.2 r _ (Finmap.lookup_insert _)
  obtain ⟨m, Xr, hm, hrunr, hxr⟩ := push_ahead_n hWFFn hWFDn hrun1 hQ1ty hcr
  have other : ∀ s k, s ≠ r → RunAt F D hWFF hWFD D_n Θ T (ctxM.fill ΔM) N s k →
      ∃ k' ≤ k, RunAt F D hWFF hWFD D_n Θ T (Choreo.spineRetightAll Θ.toList Mt) N s k' := by
    intro s k hsr ⟨Qs, Ps, Xs, hQs, hPs, hruns, hcs⟩
    obtain ⟨Q'', hQ'', c''⟩ := hRel.2 s Qs
      (by rw [Finmap.lookup_insert_of_ne _ hsr]; exact lkOf s Qs Ps hQs hPs)
    obtain ⟨k', X', hk, hr', hx⟩ := push_ahead_n hWFFn hWFDn hruns (hTyOf s Qs hQs) c''
    exact ⟨k', hk, Q'', Ps, X', hQ'', hPs, hr', hcs.append hx⟩
  refine ⟨_, Or.inl ⟨ctxM.fill ΔM', Mt, .tau r ps ctxM ΔM ΔM' hRedM hrps hStp, hTS, rfl⟩,
    ⟨hO, hB.rel.1, fun s Ps hPs => ?_⟩,
    ⟨m, hm, Qr, P, Xr, hQr, hP, hrunr, hc.append hxr⟩, other⟩
  by_cases hsr : s = r
  · subst hsr
    rw [hP] at hPs; cases hPs
    exact ⟨Qr, hQr, Xr, hrunr.toStar, hc.append hxr⟩
  · obtain ⟨k, hk⟩ := hB.rel.runAt hPs
    obtain ⟨k', -, Q', P', X', hQ', hP', hr', hc'⟩ := other s k hsr hk
    rw [hPs] at hP'; cases hP'
    exact ⟨Q', hQ', X', hr'.toStar, hc'⟩

-- ─── Normalization with handlers: alternate with re-tightening ──────────────

theorem lambdaCount_spineRetight (q : PName) :
    ∀ (Γ : Choreo.TyCtx) (M : Choreo), lambdaCount (Choreo.spineRetight q Γ M) = lambdaCount M
  | _, .val _ => rfl
  | Γ, .app v m => by
      simp only [Choreo.spineRetight, lambdaCount, lambdaCount_spineRetight q Γ m]
  | Γ, .letIn t m1 m2 => by
      simp only [Choreo.spineRetight]
      split <;> simp only [lambdaCount, lambdaCount_spineRetight]
  | Γ, .ite p m m1 m2 => by
      simp only [Choreo.spineRetight, lambdaCount, lambdaCount_spineRetight q Γ m]
  | Γ, .select p r l m => by
      simp only [Choreo.spineRetight, lambdaCount, lambdaCount_spineRetight q Γ m]
  | Γ, .handle m h => by
      simp only [Choreo.spineRetight]
      split
      · cases h
        simp only [lambdaCount, lambdaCount_spineRetight q Γ m, Choreo.eraseH,
          Choreo.CHandler.withCont, Choreo.CHandler.contVarTy, lambdaCountHandler]
      · simp only [lambdaCount, lambdaCount_spineRetight q Γ m]
  | _, .raise _ _ => rfl
  | _, .call _ _ => rfl

theorem commutePotentialAux_spineRetight (q : PName) :
    ∀ (n : Nat) (Γ : Choreo.TyCtx) (M : Choreo),
      commutePotentialAux n (Choreo.spineRetight q Γ M) = commutePotentialAux n M
  | _, _, .val _ => rfl
  | n, Γ, .app v m => by
      simp only [Choreo.spineRetight, commutePotentialAux, commutePotentialAux_spineRetight q _ Γ m]
  | n, Γ, .letIn t m1 m2 => by
      simp only [Choreo.spineRetight]
      split <;> simp only [commutePotentialAux, commutePotentialAux_spineRetight]
  | n, Γ, .ite p m m1 m2 => by
      simp only [Choreo.spineRetight, commutePotentialAux, commutePotentialAux_spineRetight q _ Γ m]
  | n, Γ, .select p r l m => by
      simp only [Choreo.spineRetight, commutePotentialAux, commutePotentialAux_spineRetight q _ Γ m]
  | n, Γ, .handle m h => by
      simp only [Choreo.spineRetight]
      split <;> simp only [commutePotentialAux, commutePotentialAux_spineRetight q _ Γ m]
  | _, _, .raise _ _ => rfl
  | _, _, .call _ _ => rfl

theorem measure_spineRetightAll : ∀ (ps : List PName) (M : Choreo),
    lambdaCount (Choreo.spineRetightAll ps M) = lambdaCount M ∧
      commutePotential (Choreo.spineRetightAll ps M) = commutePotential M
  | [], _ => ⟨rfl, rfl⟩
  | p :: ps, M => by
      obtain ⟨h1, h2⟩ := measure_spineRetightAll ps M
      show lambdaCount (Choreo.spineRetight p [] _) = _ ∧
        commutePotentialAux 0 (Choreo.spineRetight p [] _) = _
      rw [lambdaCount_spineRetight, commutePotentialAux_spineRetight]
      exact ⟨h1, h2⟩

/-- **Normalization with handlers.**  Re-tightening a handler's `tk` can create a
`commute` redex, so `.norm` steps and re-tightening alternate; both measures ignore
annotations, and each `.norm` step decreases them lexicographically. -/
theorem ga_normalize_h (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {N : Network.Network} :
    ∀ {M : Choreo}, GBisimH F D hWFF hWFD D_n Θ T M N →
      ∃ M', OTauStarH F D Θ M M' ∧ normalForm F D [] M' ∧ GBisimH F D hWFF hWFD D_n Θ T M' N ∧
        ∀ r n, RunAt F D hWFF hWFD D_n Θ T M N r n →
          ∃ m ≤ n, RunAt F D hWFF hWFD D_n Θ T M' N r m := by
  suffices aux : ∀ a c (M : Choreo), lambdaCount M = a → commutePotential M = c →
      GBisimH F D hWFF hWFD D_n Θ T M N →
      ∃ M', OTauStarH F D Θ M M' ∧ normalForm F D [] M' ∧ GBisimH F D hWFF hWFD D_n Θ T M' N ∧
        ∀ r n, RunAt F D hWFF hWFD D_n Θ T M N r n →
          ∃ m ≤ n, RunAt F D hWFF hWFD D_n Θ T M' N r m from
    by intro M hB; exact aux _ _ M rfl rfl hB
  intro a
  induction a using Nat.strong_induction_on with
  | _ a iha =>
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ihc =>
  intro M ha hc hB
  by_cases hNF : normalForm F D [] M
  · exact ⟨M, .refl, hNF, hB, fun r n h => ⟨n, le_refl _, h⟩⟩
  simp only [normalForm, not_forall, not_not] at hNF
  obtain ⟨ctx, Δ, rfl, Δ', hRed⟩ := hNF
  have hNR : Choreo.ChoreoNormRed F D [] (ctx.fill Δ) (ctx.fill Δ') :=
    .step [] ctx Δ Δ' _ hRed (.base _ _)
  have hT₁ := normRed_typed hWFF hWFD hNR hB.official.1
  have hMv := (Moves.normRed hDn hWFFn hNR hB.official.1).trans (Moves.retightAll hDn hWFFn hT₁)
  have hB₂ : GBisimH F D hWFF hWFD D_n Θ T (Choreo.spineRetightAll Θ.toList (ctx.fill Δ')) N :=
    ⟨GOfficial.of_typed hWFF hWFD hT₁, GRelA.move hDn hWFFn hB.official.1 hMv hB.rel⟩
  have hmeas := measure_spineRetightAll Θ.toList (ctx.fill Δ')
  have hkeep : ∀ r n, RunAt F D hWFF hWFD D_n Θ T (ctx.fill Δ) N r n →
      ∃ m ≤ n, RunAt F D hWFF hWFD D_n Θ T (Choreo.spineRetightAll Θ.toList (ctx.fill Δ')) N r m :=
    fun r n h => RunAt.move hDn hWFFn hB.official.1 hMv h
  have finish : ∀ {M' : Choreo},
      OTauStarH F D Θ (Choreo.spineRetightAll Θ.toList (ctx.fill Δ')) M' → normalForm F D [] M' →
      GBisimH F D hWFF hWFD D_n Θ T M' N →
      (∀ r n, RunAt F D hWFF hWFD D_n Θ T (Choreo.spineRetightAll Θ.toList (ctx.fill Δ')) N r n →
        ∃ m ≤ n, RunAt F D hWFF hWFD D_n Θ T M' N r m) →
      ∃ M', OTauStarH F D Θ (ctx.fill Δ) M' ∧ normalForm F D [] M' ∧
        GBisimH F D hWFF hWFD D_n Θ T M' N ∧
        ∀ r n, RunAt F D hWFF hWFD D_n Θ T (ctx.fill Δ) N r n →
          ∃ m ≤ n, RunAt F D hWFF hWFD D_n Θ T M' N r m := by
    intro M' hτ hnf hb hk
    refine ⟨M', .head (Or.inr ⟨_, hNR, rfl⟩) hτ, hnf, hb, fun r n h => ?_⟩
    obtain ⟨m₁, hm₁, h₁⟩ := hkeep r n h
    obtain ⟨m₂, hm₂, h₂⟩ := hk r m₁ h₁
    exact ⟨m₂, by omega, h₂⟩
  rcases norm_step_measure (Γ := []) hRed with hlt | ⟨heq, hlt⟩
  · obtain ⟨M', hτ, hnf, hb, hk⟩ := iha _ (by rw [← ha, hmeas.1]; exact hlt) _ _ rfl rfl hB₂
    exact finish hτ hnf hb hk
  · obtain ⟨M', hτ, hnf, hb, hk⟩ := ihc _ (by rw [← hc, hmeas.2]; exact hlt) _
      (by rw [hmeas.1, heq, ha]) rfl hB₂
    exact finish hτ hnf hb hk

/-- **Catch-up with handlers.**  The choreography takes official τ steps until the run at
`r` is empty, or until `r`'s next step is administrative (`AdminStop`); runs at other
processes do not get longer. -/
theorem ga_catch_up_h (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {N : Network.Network} (r : PName) (n : Nat) :
    ∀ {M : Choreo}, GBisimH F D hWFF hWFD D_n Θ T M N → normalForm F D [] M →
      RunAt F D hWFF hWFD D_n Θ T M N r n →
      ∃ M', OTauStarH F D Θ M M' ∧ GBisimH F D hWFF hWFD D_n Θ T M' N ∧
        normalForm F D [] M' ∧
        (∃ k, RunAt F D hWFF hWFD D_n Θ T M' N r k ∧
          (k = 0 ∨ AdminStop F D hWFF hWFD D_n M' r)) ∧
        ∀ s k, s ≠ r → RunAt F D hWFF hWFD D_n Θ T M N s k →
          ∃ k' ≤ k, RunAt F D hWFF hWFD D_n Θ T M' N s k' := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M hB hNF hr
  cases n with
  | zero => exact ⟨M, .refl, hB, hNF, ⟨0, hr, Or.inl rfl⟩, fun s k _ h => ⟨k, le_refl _, h⟩⟩
  | succ n =>
      rcases ga_catch_step_h hDn hWFFn hB hNF hr with hAd | ⟨M', hStepM, hB', ⟨m, hm, hr'⟩, hother⟩
      · exact ⟨M, .refl, hB, hNF, ⟨n + 1, hr, Or.inr hAd⟩, fun s k _ h => ⟨k, le_refl _, h⟩⟩
      obtain ⟨M₀, hτ₀, hNF₀, hB₀, hkeep₀⟩ := ga_normalize_h hDn hWFFn hB'
      obtain ⟨m', hm', hr₀⟩ := hkeep₀ r m hr'
      obtain ⟨M'', hτ, hB'', hNF'', hz, hkeep⟩ := ih m' (by omega) hB₀ hNF₀ hr₀
      refine ⟨M'', .head hStepM (hτ₀.trans hτ), hB'', hNF'', hz, fun s k hs h => ?_⟩
      obtain ⟨k₁, hk₁, h₁⟩ := hother s k hs h
      obtain ⟨k₂, hk₂, h₂⟩ := hkeep₀ s k₁ h₁
      obtain ⟨k₃, hk₃, h₃⟩ := hkeep s k₂ hs h₂
      exact ⟨k₃, by omega, h₃⟩

end Catch

section VisibleH

open Choreo (NoHandle)

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D} {D_n : List ProcDef}

/-- **Soundness for `com`**: a `com p q` step of the official term's projection is
matched by a `com p q` step of the official term. -/
theorem g_soundness_com_h (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N₁ Ñ : Network.Network} {p q : PName}
    (hM : GOfficial F D Θ T [] M) (hNF : normalForm F D [] M)
    (hV : Projection F D hWFF hWFD Θ M N₁)
    (hStep : Network.NetStep (projCEffSigs F) D_n N₁ (.com p q) Ñ) :
    ∃ M', Choreo.ChoreoStep F D [] M (.com p q) M' ∧
      GRel F D hWFF hWFD D_n Θ T [] (Choreo.spineRetightAll Θ.toList M') Ñ := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  cases hStep with
  | com p q ctx1 ctx2 P1 P1' P2 P2' _ c h1 h2 hRed1 hRed2 =>
      have hQp := (hV.lookup_some h1).2
      have hQq := (hV.lookup_some h2).2
      have hPS1 : Network.ProcStep (projCEffSigs F) D_n (ctx1.fill P1) (.sendL q c)
          (ctx1.fill P1') := .step _ _ _ _ hRed1
      have hPS2 : Network.ProcStep (projCEffSigs F) D_n (ctx2.fill P2) (.recvL p c)
          (ctx2.fill P2') := .step _ _ _ _ hRed2
      obtain ⟨ctxP, ΔP, hMeqP, hStpP, -, -, cs1, -, -, -, -⟩ :=
        g_redex_label_h hDn hWFFn hM.1 (hM.2 p) hNF hQp hPS1
      obtain ⟨ctxQ, ΔQ, hMeqQ, hStpQ, -, -, -, cs2, -, -, -⟩ :=
        g_redex_label_h hDn hWFFn hM.1 (hM.2 q) hNF hQq hPS2
      have hΔP := cs1 q c rfl
      obtain ⟨m2, hΔQ, hdisj⟩ := cs2 p c rfl
      subst hΔP
      subst hΔQ
      have hEqM : ctxP.fill (.app (.com p q) (.val (.const c p)))
          = ctxQ.fill (.app (.com p q) m2) := by rw [← hMeqP, ← hMeqQ]
      have hmain : ctxP = ctxQ ∧ m2 = .val (.const c p) := by
        rcases decomp_shared ctxP ctxQ hEqM hStpP hStpQ
            (by simp [pnChoreo, pnVal]) (by simp [pnChoreo, pnVal]) with
          ⟨rfl, hΔ⟩ | ⟨cc, hcc, hfill, hcomp⟩ | ⟨cc, hcc, hfill, hcomp⟩
        · simp only [Choreo.app.injEq] at hΔ
          exact ⟨rfl, hΔ.2.symm⟩
        · exfalso
          cases cc with
          | nil => exact hcc rfl
          | frame f rest =>
              cases f <;> simp only [EvalCtx.fill, Choreo.Frame.fill, Choreo.app.injEq,
                reduceCtorEq] at hfill
              obtain ⟨-, hval⟩ := hfill
              obtain ⟨-, hΔ⟩ := EvalCtx.fill_val hval.symm
              cases hΔ
          | ans a rest =>
              cases a <;> simp only [EvalCtx.fill, Choreo.AnsCtx.fill, reduceCtorEq] at hfill
        · exfalso
          cases cc with
          | nil => exact hcc rfl
          | frame f rest =>
              cases f <;> simp only [EvalCtx.fill, Choreo.Frame.fill, Choreo.app.injEq,
                reduceCtorEq] at hfill
              obtain ⟨-, hm2⟩ := hfill
              subst hm2
              rcases hdisj with ⟨c', hval⟩ | hnot
              · obtain ⟨-, hΔ⟩ := EvalCtx.fill_val hval
                cases hΔ
              · refine hnot ?_
                have hsub := (Choreo.evalCtx_fill_pn (ctxQ.boundVariables ++ []) rest
                  (.app (.com p q) (.val (.const c p)))).2.2
                exact hsub (by simp [pnChoreo, pnVal])
          | ans a rest =>
              cases a <;> simp only [EvalCtx.fill, Choreo.AnsCtx.fill, reduceCtorEq] at hfill
      obtain ⟨rfl, rfl⟩ := hmain
      subst hMeqP
      have hRedM : ChoreoRed F D (ctxP.boundVariables ++ []) (.app (.com p q) (.val (.const c p)))
          (.com p q) (.val (.const c q)) := .com p q c
      refine ⟨ctxP.fill (.val (.const c q)), .com p q ctxP _ _ hRedM hStpP hStpQ, fun s => by
          rw [Network.NetStep.lookup_none_iff
            (Network.NetStep.com p q ctx1 ctx2 P1 P1' P2 P2' N₁ c h1 h2 hRed1 hRed2) s,
            hV.lookup_none_iff], fun s Y hY => ?_⟩
      by_cases hsq : s = q
      · subst hsq
        rw [Finmap.lookup_insert] at hY
        cases hY
        obtain ⟨Y', Q'', hY', hQ'', hc⟩ := g_active (μ := .recvL p c) hDn hWFFn hM.1 hRedM
          (hStpQ.toA (SpineTight.fill s ctxP [] _ (hM.2 s)).1) (by simp [pnChoreo, pnVal])
          (fun _ _ hQa hQb => ⟨_, .step _ _ [] _ ((proj_com_redex hQa hQb).2.1 rfl), .refl _⟩) hQq
        have hdet := (DF.ProcStep.det hWFFn hWFDn hPS2 hY' (DF.ProjChoreo.nd hQq).offerNodup).2 rfl
        exact ⟨Q'', hQ'', hdet ▸ hc⟩
      · rw [Finmap.lookup_insert_of_ne _ hsq] at hY
        by_cases hsp : s = p
        · subst hsp
          rw [Finmap.lookup_insert] at hY
          cases hY
          obtain ⟨Y', Q'', hY', hQ'', hc⟩ := g_active (μ := .sendL q c) hDn hWFFn hM.1 hRedM
            (hStpP.toA (SpineTight.fill s ctxP [] _ (hM.2 s)).1) (by simp [pnChoreo, pnVal])
            (fun _ _ hQa hQb => ⟨_, .step _ _ [] _ ((proj_com_redex hQa hQb).1 rfl).2, .refl _⟩) hQp
          have hdet := (DF.ProcStep.det hWFFn hWFDn hPS1 hY'
            (DF.ProjChoreo.nd hQp).offerNodup).2 rfl
          exact ⟨Q'', hQ'', hdet ▸ hc⟩
        · rw [Finmap.lookup_insert_of_ne _ hsp] at hY
          exact g_passive hDn hWFFn hM.1 hRedM
            (fun _ {_ _ _ _ _} _ _ hQa hQb => by
              rw [(proj_com_redex (D_n := D_n) hQa hQb).2.2 hsp hsq]; exact .refl _)
            (hV.lookup_some hY).2


/-- **Soundness for `sel`**: a `sel p q l` step of the official term's projection is
matched by a `sel p q l` step of the official term. -/
theorem g_soundness_sel_h (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N₁ Ñ : Network.Network} {p q : PName}
    {l : BrLabel}
    (hM : GOfficial F D Θ T [] M) (hNF : normalForm F D [] M)
    (hV : Projection F D hWFF hWFD Θ M N₁)
    (hStep : Network.NetStep (projCEffSigs F) D_n N₁ (.sel p q l) Ñ) :
    ∃ M', Choreo.ChoreoStep F D [] M (.sel p q l) M' ∧
      GRel F D hWFF hWFD D_n Θ T [] (Choreo.spineRetightAll Θ.toList M') Ñ := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  cases hStep with
  | select p q ctx1 ctx2 P1 P1' P2 P2' _ l h1 h2 hRed1 hRed2 =>
      have hQp := (hV.lookup_some h1).2
      have hQq := (hV.lookup_some h2).2
      have hPS1 : Network.ProcStep (projCEffSigs F) D_n (ctx1.fill P1) (.selectL q l)
          (ctx1.fill P1') := .step _ _ _ _ hRed1
      have hPS2 : Network.ProcStep (projCEffSigs F) D_n (ctx2.fill P2) (.offerL p l)
          (ctx2.fill P2') := .step _ _ _ _ hRed2
      obtain ⟨ctxP, ΔP, hMeqP, hStpP, -, -, -, -, cs1, -, -⟩ :=
        g_redex_label_h hDn hWFFn hM.1 (hM.2 p) hNF hQp hPS1
      obtain ⟨ctxQ, ΔQ, hMeqQ, hStpQ, -, -, -, -, -, cs2, -⟩ :=
        g_redex_label_h hDn hWFFn hM.1 (hM.2 q) hNF hQq hPS2
      obtain ⟨m, hΔP⟩ := cs1 q l rfl
      subst hΔP
      have hEqM : ctxP.fill (.select p q l m) = ctxQ.fill ΔQ := by rw [← hMeqP, ← hMeqQ]
      obtain ⟨rfl, rfl⟩ := sel_positions_agree hEqM hStpP hStpQ (cs2 p l rfl)
      subst hMeqP
      have hRedM : ChoreoRed F D (ctxP.boundVariables ++ []) (.select p q l m) (.sel p q l) m :=
        .select p q l m
      refine ⟨ctxP.fill m, .sel p q l ctxP _ _ hRedM hStpP hStpQ, fun s => by
          rw [Network.NetStep.lookup_none_iff
            (Network.NetStep.select p q ctx1 ctx2 P1 P1' P2 P2' N₁ l h1 h2 hRed1 hRed2) s,
            hV.lookup_none_iff], fun s Y hY => ?_⟩
      by_cases hsq : s = q
      · subst hsq
        rw [Finmap.lookup_insert] at hY
        cases hY
        obtain ⟨Y', Q'', hY', hQ'', hc⟩ := g_active (μ := .offerL p l) hDn hWFFn hM.1 hRedM
          (hStpQ.toA (SpineTight.fill s ctxP [] _ (hM.2 s)).1) (by simp [pnChoreo])
          (fun _ _ hQa hQb => ⟨_, .step _ _ [] _ ((proj_sel_redex hQa hQb).2.1 rfl), .refl _⟩) hQq
        have hdet := (DF.ProcStep.det hWFFn hWFDn hPS2 hY' (DF.ProjChoreo.nd hQq).offerNodup).2 rfl
        exact ⟨Q'', hQ'', hdet ▸ hc⟩
      · rw [Finmap.lookup_insert_of_ne _ hsq] at hY
        by_cases hsp : s = p
        · subst hsp
          rw [Finmap.lookup_insert] at hY
          cases hY
          obtain ⟨Y', Q'', hY', hQ'', hc⟩ := g_active (μ := .selectL q l) hDn hWFFn hM.1 hRedM
            (hStpP.toA (SpineTight.fill s ctxP [] _ (hM.2 s)).1) (by simp [pnChoreo])
            (fun _ _ hQa hQb => ⟨_, .step _ _ [] _ ((proj_sel_redex hQa hQb).1 rfl).2, .refl _⟩) hQp
          have hdet := (DF.ProcStep.det hWFFn hWFDn hPS1 hY'
            (DF.ProjChoreo.nd hQp).offerNodup).2 rfl
          exact ⟨Q'', hQ'', hdet ▸ hc⟩
        · rw [Finmap.lookup_insert_of_ne _ hsp] at hY
          exact g_passive hDn hWFFn hM.1 hRedM
            (fun _ {_ _ _ _ _} _ _ hQa hQb => by
              rw [(proj_sel_redex (D_n := D_n) hQa hQb).2.2 hsp hsq]; exact .refl _)
            (hV.lookup_some hY).2


/-- The projection of the official term is `SelectCoherent` (`net_soundness`'s
premise): the selecting and the offering process agree on the redex. -/
theorem g_selectCoherent_h (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N₁ : Network.Network}
    (hM : GOfficial F D Θ T [] M) (hNF : normalForm F D [] M)
    (hV : Projection F D hWFF hWFD Θ M N₁) :
    Prophecy.SelectCoherent (projCEffSigs F) D_n N₁ := by
  intro p q l X Y ctx brs hX hSel hQ
  have hQq := (hV.lookup_some hQ).2
  have hQp := (hV.lookup_some hX).2
  have hne : brs ≠ [] := (Bisim.ProjChoreo.ne hQq).offer_ne rfl
  obtain ⟨⟨l', body⟩, hmem⟩ := List.exists_mem_of_ne_nil brs hne
  have hStepQ : Network.ProcStep (projCEffSigs F) D_n (ctx.fill (.offer p brs)) (.offerL p l')
      (ctx.fill body) := .step _ _ ctx _ (.offer p l' brs body hmem)
  obtain ⟨ctxP, ΔP, hMeqP, hStpP, -, -, -, -, cs1, -, -⟩ :=
    g_redex_label_h hDn hWFFn hM.1 (hM.2 p) hNF hQp hSel
  obtain ⟨m, rfl⟩ := cs1 q l rfl
  obtain ⟨ctxQ, ΔQ, hMeqQ, hStpQ, -, -, -, -, -, cs2, -⟩ :=
    g_redex_label_h hDn hWFFn hM.1 (hM.2 q) hNF hQq hStepQ
  have hEqM : ctxP.fill (.select p q l m) = ctxQ.fill ΔQ := by rw [← hMeqP, ← hMeqQ]
  obtain ⟨-, hΔQ⟩ := sel_positions_agree hEqM hStpP hStpQ (cs2 p l' rfl)
  rcases cs2 p l' rfl with ⟨m2, hsel⟩ | ⟨p'', m0, m1, m2, hite, -, -⟩
  · rw [hΔQ] at hsel
    simp only [Choreo.select.injEq] at hsel
    obtain ⟨-, -, rfl, -⟩ := hsel
    exact List.mem_map_of_mem hmem
  · rw [hΔQ] at hite; simp at hite


/-- **A selection cannot meet an administrative offer.**  If `p` is at `select p q l •` and
`q` is at an outside observer's handler that `p` takes part in, while `q` has no part in the
handled body, the two positions are not related by `decomp_shared`: equal (a select is not
a handle), `q` inside the select (blocked), or the select inside the handled body (then `q`
would be in it). -/
theorem sel_vs_admin {ctxP ctxQ : EvalCtx} {m' mH : Choreo} {H : Choreo.CHandler}
    {p q : PName} {l : BrLabel}
    (hEq : ctxP.fill (.select p q l m') = ctxQ.fill (.handle mH H))
    (hStpP : Steppable p [] ctxP) (hStpQ : Steppable q [] ctxQ)
    (hqm : q ∉ pnChoreo (ctxQ.boundVariables ++ []) mH)
    (hpH : p ∈ pnChoreo (ctxQ.boundVariables ++ []) (.handle mH H)) : False := by
  rcases decomp_shared ctxP ctxQ hEq hStpP hStpQ (by simp [pnChoreo]) hpH with
    ⟨rfl, hΔ⟩ | ⟨cc, hcc, hfill, hcomp⟩ | ⟨cc, hcc, hfill, hcomp⟩
  · cases hΔ
  · cases cc with
    | nil => exact hcc rfl
    | frame f rest =>
        cases f <;> simp only [EvalCtx.fill, Choreo.Frame.fill, reduceCtorEq] at hfill
    | ans a rest =>
        cases a <;>
          simp only [EvalCtx.fill, Choreo.AnsCtx.fill, reduceCtorEq,
            Choreo.select.injEq] at hfill
        obtain ⟨rfl, rfl, rfl, -⟩ := hfill
        subst hcomp
        cases Choreo.Steppable.comp_right ctxP hStpQ with
        | ans _ _ _ hb _ => exact hb (by simp [Choreo.AnsCtx.blk])
  · cases cc with
    | nil => exact hcc rfl
    | frame f rest =>
        cases f <;>
          simp only [EvalCtx.fill, Choreo.Frame.fill, reduceCtorEq, Choreo.handle.injEq] at hfill
        obtain ⟨hm, rfl⟩ := hfill
        refine hqm ?_
        have hsub := (Choreo.evalCtx_fill_pn (ctxQ.boundVariables ++ []) rest
          (.select p q l m')).2.2
        rw [hm]
        exact hsub (by simp [pnChoreo])
    | ans a rest =>
        cases a <;> simp only [EvalCtx.fill, Choreo.AnsCtx.fill, reduceCtorEq] at hfill

end VisibleH

section SoundH

open Choreo (NoHandle)

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D} {D_n : List ProcDef}

/-- A visible network step of a process stopped at an administrative step is an offer from
the handler's side. -/
theorem AdminStop.visible (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N : Network.Network} {r : PName} {k : Nat}
    {P P' : Proc} {μ : Network.PLabel}
    (hAd : AdminStop F D hWFF hWFD D_n M r) (hr : RunAt F D hWFF hWFD D_n Θ T M N r k)
    (hP : N.lookup r = some P) (hS : Network.ProcStep (projCEffSigs F) D_n P μ P')
    (hμ : μ ≠ .silent)
    (hTy : TypedN (projCEffSigs F) D_n (Θ \ {r}) [] P' (projTy T r) (projEffRow [] r))
    (hNd : ∀ q l, μ = .offerL q l → Prophecy.OfferNodup P) :
    ∃ (ctxM : EvalCtx) (m : Choreo) (H : Choreo.CHandler) (p' : PName),
      M = ctxM.fill (.handle m H) ∧ Steppable r [] ctxM ∧
      r ∉ pnChoreo (ctxM.boundVariables ++ []) m ∧
      p' ∈ pnChoreo (ctxM.boundVariables ++ []) (.handle m H) ∧ ∃ l, μ = .offerL p' l := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  obtain ⟨ctxM, m, H, p', Q, hMeq, hStp, hm, hp', hQ, hrunA, hoffA⟩ := hAd
  obtain ⟨Q₀, P₀, X, hQ₀, hP₀, hrun, hc⟩ := hr
  obtain rfl := ProjChoreo.inj_eq hQ₀ hQ
  rw [hP] at hP₀; cases hP₀
  refine ⟨ctxM, m, H, p', hMeq, hStp, hm, hp', ?_⟩
  rcases Prophecy.proc_soundness hWFFn hWFDn hc hS hTy hNd with ⟨h, -⟩ | ⟨X', hX', -⟩ | hF
  · exact absurd h hμ
  · exact hrunA _ X X' μ hrun hX' hμ
  · obtain ⟨q, l, c, brs, rfl, hXeq, -⟩ := hF
    obtain rfl := hoffA _ X hrun c q brs hXeq
    exact ⟨l, rfl⟩

/-- **Soundness with handlers, network allowed ahead.**  A silent network step is
absorbed (administrative ones included).  A visible one is matched by official τ steps (the choreography catching up
with the acting processes) and then the matching visible step.  The side conditions are
`net_soundness`'s (typed result, distinct offer labels). -/
theorem ga_sound_h (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N N' : Network.Network}
    {μ : Network.NLabel}
    (hB : GBisimH F D hWFF hWFD D_n Θ T M N) (hNF : normalForm F D [] M)
    (hStep : Network.NetStep (projCEffSigs F) D_n N μ N')
    (hTy : ∀ r P, N'.lookup r = some P →
      TypedN (projCEffSigs F) D_n (Θ \ {r}) [] P (projTy T r) (projEffRow [] r))
    (hNodup : ∀ r P, N.lookup r = some P → Prophecy.OfferNodup P) :
    (μ = .silent ∧ GBisimH F D hWFF hWFD D_n Θ T M N') ∨
    ∃ (M₁ : Choreo) (μc : Choreo.EvalLabel) (M₂ : Choreo), OTauStarH F D Θ M M₁ ∧
      Choreo.ChoreoStep F D [] M₁ μc M₂ ∧ μc.toNLabel = μ ∧
      GBisimH F D hWFF hWFD D_n Θ T (Choreo.spineRetightAll Θ.toList M₂) N' := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  have hdom := Network.NetStep.lookup_none_iff hStep
  cases hStep with
  | tau r ctx P P' _ hLk hRed =>
      refine Or.inl ⟨rfl, hB.official, fun s => by rw [hdom s]; exact hB.rel.1 s,
        fun s Y hY => ?_⟩
      by_cases hs : s = r
      · subst hs
        rw [Finmap.lookup_insert] at hY; cases hY
        obtain ⟨Q, hQ, X, hrun, hc⟩ := hB.rel.2 s _ hLk
        rcases Prophecy.proc_soundness hWFFn hWFDn hc (.step P P' ctx .silent hRed)
            (hTy s _ (Finmap.lookup_insert _)) (fun _ _ h => by cases h) with
          ⟨-, hc'⟩ | ⟨X', hX', hc'⟩ | hF
        · exact ⟨Q, hQ, X, hrun, hc'⟩
        · exact ⟨Q, hQ, X', hrun.tail hX', hc'⟩
        · obtain ⟨_, _, _, _, h, -⟩ := hF; cases h
      · rw [Finmap.lookup_insert_of_ne _ hs] at hY
        exact hB.rel.2 s Y hY
  | com p q ctx1 ctx2 P1 P1' P2 P2' _ c h1 h2 hRed1 hRed2 =>
      have hS1 : Network.ProcStep (projCEffSigs F) D_n (ctx1.fill P1) (.sendL q c)
          (ctx1.fill P1') := .step _ _ _ _ hRed1
      have hS2 : Network.ProcStep (projCEffSigs F) D_n (ctx2.fill P2) (.recvL p c)
          (ctx2.fill P2') := .step _ _ _ _ hRed2
      have hpq : p ≠ q := by
        intro e; subst e
        rw [h1] at h2
        have heq := Option.some.inj h2
        rw [heq] at hS1
        simpa [DF.SameAct] using
          (DF.ProcStep.det hWFFn hWFDn hS1 hS2 (hNodup p _ (h1.trans (congrArg some heq)))).1
      have hLp' : ((N.insert p (ctx1.fill P1')).insert q (ctx2.fill P2')).lookup p =
          some (ctx1.fill P1') := by rw [Finmap.lookup_insert_of_ne _ hpq, Finmap.lookup_insert]
      -- catch up the sender, then the receiver; neither can stop at an administrative step
      obtain ⟨n₁, hr1⟩ := hB.rel.runAt h1
      obtain ⟨M₁, hτ1, hB1, hNF1, ⟨k1, hk1r, hk1⟩, -⟩ := ga_catch_up_h hDn hWFFn p n₁ hB hNF hr1
      obtain rfl : k1 = 0 := by
        rcases hk1 with h | hAd
        · exact h
        · obtain ⟨_, _, _, _, -, -, -, -, l, hμ⟩ := AdminStop.visible hDn hWFFn hAd hk1r h1 hS1
            (by simp) (hTy p _ hLp') (fun _ _ h => by cases h)
          cases hμ
      obtain ⟨n₂, hr2⟩ := hB1.rel.runAt h2
      obtain ⟨Mc, hτ2, hBc, hNFc, ⟨k2, hk2r, hk2⟩, hkeep⟩ := ga_catch_up_h hDn hWFFn q n₂ hB1 hNF1 hr2
      obtain rfl : k2 = 0 := by
        rcases hk2 with h | hAd
        · exact h
        · obtain ⟨_, _, _, _, -, -, -, -, l, hμ⟩ := AdminStop.visible hDn hWFFn hAd hk2r h2 hS2
            (by simp) (hTy q _ (Finmap.lookup_insert _)) (fun _ _ h => by cases h)
          cases hμ
      obtain ⟨k, hk, hz1⟩ := hkeep p 0 hpq hk1r
      obtain rfl : k = 0 := by omega
      have hz2 := hk2r
      have hτ := hτ1.trans hτ2
      obtain ⟨Qp, hQp, hcp⟩ := hz1.zero h1
      obtain ⟨Qq, hQq, hcq⟩ := hz2.zero h2
      rcases Prophecy.proc_soundness hWFFn hWFDn hcp hS1 (hTy p _ hLp')
          (fun _ _ h => by cases h) with ⟨h, -⟩ | ⟨Yp, hYp, hcYp⟩ | hF
      · cases h
      swap
      · obtain ⟨_, _, _, _, h, -⟩ := hF; cases h
      rcases Prophecy.proc_soundness hWFFn hWFDn hcq hS2 (hTy q _ (Finmap.lookup_insert _))
          (fun _ _ h => by cases h) with ⟨h, -⟩ | ⟨Yq, hYq, hcYq⟩ | hF
      · cases h
      swap
      · obtain ⟨_, _, _, _, h, -⟩ := hF; cases h
      obtain ⟨N₁, hV⟩ := hBc.rel.projection
      have lk : ∀ {s Q P}, ProjChoreo F D hWFF hWFD s [] Mc Q → N.lookup s = some P →
          N₁.lookup s = some Q := by
        intro s Q P hQ hP
        have hs : s ∈ Θ := by
          by_contra h; rw [(hBc.rel.1 s).mpr h] at hP; cases hP
        obtain ⟨Q₁, hQ₁⟩ := hV.exists_lookup hs
        rw [hQ₁, ProjChoreo.inj_eq (hV.lookup_some hQ₁).2 hQ]
      have hLp := lk hQp h1
      have hLq := lk hQq h2
      cases hYp with
      | step R1 R1' c1 _ hR1 =>
      cases hYq with
      | step R2 R2' c2 _ hR2 =>
      have hNS := Network.NetStep.com p q c1 c2 R1 R1' R2 R2' N₁ c hLp hLq hR1 hR2
      obtain ⟨M₂, hStepM, hRel⟩ := g_soundness_com_h hDn hWFFn hBc.official hNFc hV hNS
      refine Or.inr ⟨Mc, .com p q, M₂, hτ, hStepM, rfl, hBc.official.step hWFF hWFD hStepM,
        ?_⟩
      exact ga_finish_two hDn hWFFn hpq hBc.official.1 hBc.rel hV
        (fun s => by rw [hdom s]; exact hBc.rel.1 s) hcYp hcYq hRel
  | select p q ctx1 ctx2 P1 P1' P2 P2' _ l h1 h2 hRed1 hRed2 =>
      have hS1 : Network.ProcStep (projCEffSigs F) D_n (ctx1.fill P1) (.selectL q l)
          (ctx1.fill P1') := .step _ _ _ _ hRed1
      have hS2 : Network.ProcStep (projCEffSigs F) D_n (ctx2.fill P2) (.offerL p l)
          (ctx2.fill P2') := .step _ _ _ _ hRed2
      have hpq : p ≠ q := by
        intro e; subst e
        rw [h1] at h2
        have heq := Option.some.inj h2
        rw [heq] at hS1
        simpa [DF.SameAct] using
          (DF.ProcStep.det hWFFn hWFDn hS1 hS2 (hNodup p _ (h1.trans (congrArg some heq)))).1
      have hLp0 : ((N.insert p (ctx1.fill P1')).insert q (ctx2.fill P2')).lookup p =
          some (ctx1.fill P1') := by rw [Finmap.lookup_insert_of_ne _ hpq, Finmap.lookup_insert]
      -- catch up the selector: it cannot stop at an administrative step
      obtain ⟨n₁, hr1⟩ := hB.rel.runAt h1
      obtain ⟨M₁, hτ1, hB1, hNF1, ⟨k1, hk1r, hk1⟩, -⟩ := ga_catch_up_h hDn hWFFn p n₁ hB hNF hr1
      obtain rfl : k1 = 0 := by
        rcases hk1 with h | hAd
        · exact h
        · obtain ⟨_, _, _, _, -, -, -, -, l, hμ⟩ := AdminStop.visible hDn hWFFn hAd hk1r h1 hS1
            (by simp) (hTy p _ hLp0) (fun _ _ h => by cases h)
          cases hμ
      -- catch up the offering process
      obtain ⟨n₂, hr2⟩ := hB1.rel.runAt h2
      obtain ⟨Mc, hτ2, hBc, hNFc, ⟨k2, hk2r, hk2⟩, hkeep⟩ := ga_catch_up_h hDn hWFFn q n₂ hB1 hNF1 hr2
      obtain ⟨k, hk, hz1⟩ := hkeep p 0 hpq hk1r
      obtain rfl : k = 0 := by omega
      have hτ := hτ1.trans hτ2
      obtain ⟨Qp, hQp, hcp⟩ := hz1.zero h1
      obtain rfl : k2 = 0 := by
        rcases hk2 with h | hAd
        · exact h
        · -- an administrative offer: it would come from the handler, but the selector's
          -- redex is elsewhere (`sel_vs_admin`)
          exfalso
          obtain ⟨ctxQ, mH, H, p', hMeqQ, hStpQ, hqm, hp', l', hμ⟩ := AdminStop.visible hDn hWFFn
            hAd hk2r h2 hS2 (by simp) (hTy q _ (Finmap.lookup_insert _)) (fun _ _ _ => hNodup q _ h2)
          injection hμ with e1 e2
          subst e1
          rcases Prophecy.proc_soundness hWFFn hWFDn hcp hS1 (hTy p _ hLp0)
              (fun _ _ h => by cases h) with ⟨h, -⟩ | ⟨Yp, hYp, -⟩ | hF
          · cases h
          · obtain ⟨ctxP, ΔP, hMeqP, hStpP, -, -, -, -, cs1, -, -⟩ :=
              g_redex_label_h hDn hWFFn hBc.official.1 (hBc.official.2 p) hNFc hQp hYp
            obtain ⟨m', rfl⟩ := cs1 q l rfl
            exact sel_vs_admin (hMeqP.symm.trans hMeqQ) hStpP hStpQ hqm hp'
          · obtain ⟨_, _, _, _, h, -⟩ := hF; cases h
      have hz2 := hk2r
      obtain ⟨Qq, hQq, hcq⟩ := hz2.zero h2
      obtain ⟨N₁, hV⟩ := hBc.rel.projection
      have lk : ∀ {s Q P}, ProjChoreo F D hWFF hWFD s [] Mc Q → N.lookup s = some P →
          N₁.lookup s = some Q := by
        intro s Q P hQ hP
        have hs : s ∈ Θ := by
          by_contra h; rw [(hBc.rel.1 s).mpr h] at hP; cases hP
        obtain ⟨Q₁, hQ₁⟩ := hV.exists_lookup hs
        rw [hQ₁, ProjChoreo.inj_eq (hV.lookup_some hQ₁).2 hQ]
      have hLp := lk hQp h1
      have hLq := lk hQq h2
      have hLp' : ((N.insert p (ctx1.fill P1')).insert q (ctx2.fill P2')).lookup p =
          some (ctx1.fill P1') := by rw [Finmap.lookup_insert_of_ne _ hpq, Finmap.lookup_insert]
      rcases Prophecy.proc_soundness hWFFn hWFDn hcp hS1 (hTy p _ hLp')
          (fun _ _ h => by cases h) with ⟨h, -⟩ | ⟨Yp, hYp, hcYp⟩ | hF
      · cases h
      swap
      · obtain ⟨_, _, _, _, h, -⟩ := hF; cases h
      rcases Prophecy.proc_soundness hWFFn hWFDn hcq hS2 (hTy q _ (Finmap.lookup_insert _))
          (fun _ _ _ => hNodup q _ h2) with ⟨h, -⟩ | ⟨Yq, hYq, hcYq⟩ | hF
      · cases h
      swap
      · -- the projection is `SelectCoherent`: the offer has the selected label
        obtain ⟨q', l', ctxo, brs, hlab, hQo, hnot⟩ := hF
        injection hlab with e1 e2
        subst e1; subst e2
        exact absurd (g_selectCoherent_h hDn hWFFn hBc.official hNFc hV p q l Qp Yp ctxo brs
          hLp hYp (by rw [← hQo]; exact hLq)) hnot
      cases hYp with
      | step R1 R1' c1 _ hR1 =>
      cases hYq with
      | step R2 R2' c2 _ hR2 =>
      have hNS := Network.NetStep.select p q c1 c2 R1 R1' R2 R2' N₁ l hLp hLq hR1 hR2
      obtain ⟨M₂, hStepM, hRel⟩ := g_soundness_sel_h hDn hWFFn hBc.official hNFc hV hNS
      refine Or.inr ⟨Mc, .sel p q l, M₂, hτ, hStepM, rfl, hBc.official.step hWFF hWFD hStepM,
        ?_⟩
      exact ga_finish_two hDn hWFFn hpq hBc.official.1 hBc.rel hV
        (fun s => by rw [hdom s]; exact hBc.rel.1 s) hcYp hcYq hRel


/-- **Completeness half with handlers.**  A step of the official choreography is matched
by the network (or by nothing, for τ), and the relation holds for the re-tightened tight
successor. -/
theorem gabisim_complete_h (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M M' : Choreo} {N : Network.Network}
    {μ : Choreo.EvalLabel}
    (hB : GBisimH F D hWFF hWFD D_n Θ T M N) (hStep : Choreo.ChoreoStep F D [] M μ M') :
    ∃ Mt, TightSucc M M' Mt ∧
      ((μ = .tau ∧ GBisimH F D hWFF hWFD D_n Θ T (Choreo.spineRetightAll Θ.toList Mt) N) ∨
      ∃ N₂ N'', Network.NetStepSilent_Star (projCEffSigs F) D_n N N₂ ∧
        Network.NetStep (projCEffSigs F) D_n N₂ μ.toNLabel N'' ∧
        GBisimH F D hWFF hWFD D_n Θ T (Choreo.spineRetightAll Θ.toList Mt) N'') := by
  obtain ⟨Mt, hS, hOff, hrest⟩ := global_simulation_ahead hDn hWFFn hB.official hB.rel hStep
  refine ⟨Mt, hS, ?_⟩
  rcases hrest with ⟨N₂, N'', h1, h2, h3⟩ | ⟨hμ, h3⟩
  · exact Or.inr ⟨N₂, N'', h1, h2, ⟨hOff, h3⟩⟩
  · exact Or.inl ⟨hμ, ⟨hOff, h3⟩⟩

/-- **Start**: the projection of a typed choreography is related to its official form. -/
theorem gabisim_init_h (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N : Network.Network}
    (hT : TypedC F D Θ [] M T []) (hN : Projection F D hWFF hWFD Θ M N) :
    GBisimH F D hWFF hWFD D_n Θ T (Choreo.spineRetightAll Θ.toList M) N := by
  obtain ⟨hO, hR⟩ := GRelA.init (D_n := D_n) hDn hWFFn hT hN
  exact ⟨hO, hR⟩

end SoundH

end Choreff

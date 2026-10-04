import Choreff.Projection.Completeness.Lift
import Choreff.Projection.SubstEq

/-!
# Redex level, part 1

The `let`, `ite`, procedure-call, return and `handle` redexes.
-/

namespace Choreff
open Choreo (Choreo ChoreoRed pnChoreo pnVal pnTy)
open Network (Proc Ty TypedN ProcDef WFEffSigs WFProcDefs)
open Prophecy (DegenerateCtx DegenerateFrame ProphecyProcRed ProphecyProcRedStar)

section Redex
variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}

/-- (let)  `let x:T = V in M ↦ M[x := V]`. -/
theorem proj_letVal_redex (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    {ty T : Choreo.Ty} {v : Choreo.Val} {m : Choreo} {ē : List Effect} {r : PName}
    {Q Q' : Proc} {Θn : Network.PCtx}
    (hT : Choreo.TypedC F D Θ Γ (.letIn ty (.val v) m) T ē)
    (hQ : ProjChoreo F D hWFF hWFD r Γ (.letIn ty (.val v) m) Q)
    (hQ' : ProjChoreo F D hWFF hWFD r Γ (Choreo.substChoreo 0 v m) Q') :
    (r ∈ pnTy ty ∪ pnVal Γ v → ∃ X, Network.ProcRed (projCEffSigs F) D_n Q .silent X ∧
        RedStarAt (projCEffSigs F) D_n Θn X Q') ∧
    (r ∉ pnTy ty ∪ pnVal Γ v → RedStarAt (projCEffSigs F) D_n Θn Q Q') := by
  have hWFDn := proj_wfProcDefs hWFD hDn
  obtain ⟨-, -, hTv, -⟩ := Choreo.TypedC.inv_letIn hWFF hWFD hΓ hT
  have hTV := Choreo.TypedC.val_effectFree F D _ _ _ _ _ hTv
  cases hQ with
  | letIn_in _ _ _ _ P1 P2 hp h1 h2 =>
      cases h1 with
      | val _ _ w hw =>
          have hsub := (proj_choreo_subst_redAt (FSig := projCEffSigs F) (Dn := D_n) (Θ := Θn) Θ Γ ty v r hTV w hw
            [] m P2 (by simpa using h2) Q' (by simpa using hQ'))
          refine ⟨fun _ => ⟨_, .pApp _ P2 w, by simpa using hsub⟩, fun hn => absurd ?_ hn⟩
          simpa [pnChoreo] using hp
  | letIn_obs _ _ _ _ _ hp h2 =>
      simp only [pnChoreo, not_or] at hp
      have hw := ProjVal.bot_of_not_mem hTV hWFF hWFD hΓ hp.2
      have hsub := (proj_choreo_subst_redAt (FSig := projCEffSigs F) (Dn := D_n) (Θ := Θn) Θ Γ ty v r hTV
        .bot hw [] m (Network.shiftProc 0 1 Q) (by simpa using h2) Q' (by simpa using hQ'))
      simp only [List.length_nil, Network.subst_shift_cancel] at hsub
      refine ⟨fun hin => absurd hin ?_, fun _ => hsub⟩
      simp only [Finset.mem_union, not_or]; exact hp

/-- (if)  `if c@p then M₁ else M₂ ↦ M_c`.  The owner branches for real; an
observer's projection is the merge, which `prune` cuts back to the taken side. -/
theorem proj_ite_redex {Γ : Choreo.TyCtx} {p r : PName} {b : Bool} {mt me : Choreo}
    {Q Q' : Proc} {Θn : Network.PCtx}
    (hQ : ProjChoreo F D hWFF hWFD r Γ (.ite p (.val (.const (.bool b) p)) mt me) Q)
    (hQ' : ProjChoreo F D hWFF hWFD r Γ (if b then mt else me) Q') :
    (r ∈ ({p} : Finset PName) → ∃ X, Network.ProcRed (projCEffSigs F) D_n Q .silent X ∧
        RedStarAt (projCEffSigs F) D_n Θn X Q') ∧
    (r ∉ ({p} : Finset PName) → RedStarAt (projCEffSigs F) D_n Θn Q Q') := by
  cases hQ with
  | ite_owner _ _ _ _ PM PM1 PM2 hM hM1 hM2 =>
      cases hM with
      | val _ _ _ hv =>
          cases hv with
          | const_in =>
              refine ⟨fun _ => ?_, fun h => absurd (Finset.mem_singleton_self _) h⟩
              cases b with
              | true =>
                  rw [ProjChoreo.inj_eq hQ' hM1]
                  exact ⟨_, .pIfTrue _ _, RedStarAt.rfl' _⟩
              | false =>
                  rw [ProjChoreo.inj_eq hQ' hM2]
                  exact ⟨_, .pIfFalse _ _, RedStarAt.rfl' _⟩
          | const_bot _ _ _ h => exact absurd rfl h
  | ite_obs_in _ _ _ _ _ _ _ _ hpM _ hpq =>
      simp [pnChoreo, pnVal] at hpM; exact absurd hpM hpq
  | ite_obs_out _ _ _ _ PM1 PM2 _ _ _ hpq hM1 hM2 hMerge =>
      refine ⟨fun h => absurd (Finset.mem_singleton.mp h) hpq, fun _ => ?_⟩
      have hQ'' : ProjChoreo F D hWFF hWFD r Γ (if b then mt else me)
          (if b then PM1 else PM2) := by cases b <;> simpa
      rw [ProjChoreo.inj_eq hQ' hQ'']
      cases hMerge with
      | merge_bot => cases b <;> exact RedStarAt.rfl' _
      | merge_offer bs1 bs2 q h1 h2 _ =>
          cases b with
          | true =>
              exact RedStarAt.ofRed (fun _ _ _ _ =>
                .prune q _ bs1 (List.sublist_append_left _ _) h1)
          | false =>
              exact RedStarAt.ofRed (fun _ _ _ _ =>
                .prune q _ bs2 (List.sublist_append_right _ _) h2)


/-- (def)  `f(p̄) ↦ M[q̄ := p̄]`.  At a participant `p̄[i]` the projected call
unfolds to the projected definition at `q̄[i]`, renamed (`proj_substPNames`);
the body is closed, so its projection does not depend on `Γ`.  A process outside
`p̄` does not occur in the redex at all. -/
theorem proj_def_redex (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    {Γ : Choreo.TyCtx} {f : ProcName} {ps qs : List PName} {t : Choreo.Ty} {ē' : List Effect}
    {body : Choreo} {r : PName} {Q Q' : Proc} {Θn : Network.PCtx}
    (hD : ⟨f, qs, t, ē', body⟩ ∈ D) (hLen : ps.length = qs.length) (hNodup : ps.Nodup)
    (hr : r ∈ pnChoreo Γ (.call f ps))
    (hQ : ProjChoreo F D hWFF hWFD r Γ (.call f ps) Q)
    (hQ' : ProjChoreo F D hWFF hWFD r Γ (Choreo.substPNamesChoreo qs ps body) Q') :
    (r ∈ ps.toFinset → ∃ X, Network.ProcRed (projCEffSigs F) D_n Q .silent X ∧
        RedStarAt (projCEffSigs F) D_n Θn X Q') ∧
    (r ∉ ps.toFinset → RedStarAt (projCEffSigs F) D_n Θn Q Q') := by
  refine ⟨fun _ => ?_, fun h => absurd (by simpa [pnChoreo] using hr) h⟩
  cases hQ with
  | call_bot _ _ _ hnone =>
      exfalso
      have hrps : r ∈ ps := by simpa [pnChoreo] using hr
      have hsome : (ps.findIdx? (· == r)).isSome = true := by
        rw [List.findIdx?_isSome, List.any_eq_true]; exact ⟨r, hrps, by simp⟩
      rw [hnone] at hsome; simp at hsome
  | call_in _ _ _ i hi =>
      obtain ⟨hilt, hir, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
      have hj : ps[i]? = some r := by
        rw [List.getElem?_eq_getElem hilt]; simpa using hir
      have hjlt : i < qs.length := hLen ▸ hilt
      obtain ⟨x, hx⟩ : ∃ x, qs[i]? = some x := ⟨qs[i], List.getElem?_eq_getElem hjlt⟩
      obtain ⟨-, hNDqs, hTb, -⟩ := hWFD.2 _ hD
      obtain ⟨Pb, hPb⟩ := hDn.2.1 _ hD i x hx
      -- the projected definition is in `D_n`
      have hMem : (⟨f ++ "_" ++ toString i, qs.eraseIdx i, projTy t x, projEffRow ē' x, Pb⟩
          : ProcDef) ∈ D_n :=
        (hDn.1 _).mpr ⟨_, hD, ProjCProcDef.mk ⟨f, qs, t, ē', body⟩ i x Pb hx hPb⟩
      have hStep := Network.ProcRed.pDef (F := projCEffSigs F) (D := D_n) _ (ps.eraseIdx i)
        (qs.eraseIdx i) _ _ Pb hMem (by simp [List.length_eraseIdx, hjlt, hLen])
      refine ⟨_, hStep, ?_⟩
      -- …and unfolds to the projection of the renamed body
      have hTb' := Choreo.TypedC.substPNames F D hWFF hWFD _ [] body t ē' qs ps hLen hNodup
        hNDqs (subset_refl _) hTb
      simp only [List.map_nil] at hTb'
      have hclosed : Choreo.shiftChoreo 0 Γ.length (Choreo.substPNamesChoreo qs ps body)
          = Choreo.substPNamesChoreo qs ps body := by
        simpa using Choreo.TypedC.shift_eq Γ.length hTb'
      have hR := proj_substPNames hNDqs hNodup hLen hx hj hTb (subset_refl _)
        (by simp) (by simp) Pb hPb
      simp only [List.map_nil] at hR
      have hW := ProjChoreo.shift (Γ := []) Γ [] (by simpa using hR)
      simp only [List.nil_append, List.append_nil, List.length_nil, hclosed] at hW
      rw [ProjChoreo.inj_eq hQ' hW]
      -- the projected body is closed too, so the shift is invisible
      have hNclosed := Network.ClosedProc.of_typed_nil
        (proj_type_preservation F D hWFF hWFD (by simp) D_n hDn hTb' r _ hR)
      rw [hNclosed 0 Γ.length]
      exact RedStarAt.rfl' _


/-- The observer side of a handler (branch `handler-muoffer`).  An out-of-scope
handler projects to a recursive offer `μk. (⟦eff⟧ ⊔ ⟦ret⟧)`; `muUnfold` and `prune`
reach either clause — the return clause at `x := ⊥`, or the effect clause at `x := ⊥`,
`k := λ_:⊥. μk. …`, which is exactly the observer's projection of the choreography's
continuation.  If neither clause mentions the observer, `μk. ⊥ ↦ ⊥` (`muBot`). -/
theorem outScope_handler_chain (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) {Γ : Choreo.TyCtx} {r : PName}
    {h : Choreo.CHandler} {muP : Proc} {Θn : Network.PCtx}
    (hh : ProjHandlerOutOfScope F D hWFF hWFD r Γ h muP) :
    ∃ bodyEff bodyRet : Proc,
      ProjChoreo F D hWFF hWFD r (h.contVarTy :: h.effVarTy :: Γ) h.effBody bodyEff ∧
      ProjChoreo F D hWFF hWFD r (h.retVarTy :: Γ) h.retBody bodyRet ∧
      RedStarAt (projCEffSigs F) D_n Θn muP (Network.substProc 0 .bot bodyRet) ∧
      RedStarAt (projCEffSigs F) D_n Θn muP
        (Network.substProc 0 (.lam .bot (Network.shiftProc 0 1 muP))
          (Network.substProc 1 .bot bodyEff)) := by
  cases hh with
  | mk _ eff tx tk tr eb rb bodyEff bodyRet merged hEff hRet hMerge =>
    refine ⟨bodyEff, bodyRet, hEff, hRet, ?_⟩
    have hWFDn := proj_wfProcDefs hWFD hDn
    -- the unrolling substitutes `x := ⊥` and `k := λ_:⊥. μ…`
    let S : Proc → Proc := fun X => Network.substProc 0
      (.lam .bot (Network.shiftProc 0 1 (.mu (projTy tk r) merged))) (Network.substProc 1 .bot X)
    have hSeff : ∀ X, S X = Network.substProc 0
        (.lam .bot (Network.shiftProc 0 1 (.mu (projTy tk r) merged)))
        (Network.substProc 1 .bot X) := fun _ => rfl
    have hSret : ∀ X, S (Network.shiftProc 0 1 X) = Network.substProc 0 .bot X := by
      intro X
      simp only [S]
      rw [show (1 : Nat) = 0 + 1 from rfl, Network.subst_shift_comm 0 0 (le_refl _),
        Network.subst_shift_cancel]
    have hSoffer : ∀ q bs, S (.offer q bs) = .offer q (bs.map fun b => (b.1, S b.2)) := by
      intro q bs
      simp only [S, Network.substProc, Network.substBrs_eq_map, List.map_map]
      rfl
    generalize hB : Network.shiftProc 0 1 bodyRet = B at hMerge
    cases hMerge with
    | merge_bot =>
        have hR : bodyRet = .val .bot := Network.shiftProc_eq_bot_iff.mp hB
        subst hR
        have hBot : RedStarAt (projCEffSigs F) D_n Θn (.mu (projTy tk r) (.val .bot)) (.val .bot) :=
          RedStarAt.ofRed fun _ _ _ _ => .compute _ _ (.muBot _)
        refine ⟨?_, ?_⟩ <;> simpa [Network.substProc, Network.substVal] using hBot
    | merge_offer bs1 bs2 q h1 h2 _ =>
        have hUnroll : RedStarAt (projCEffSigs F) D_n Θn (.mu (projTy tk r) (.offer q (bs1 ++ bs2)))
            (S (.offer q (bs1 ++ bs2))) :=
          RedStarAt.ofRed fun _ _ _ _ => .muUnfold _ _ _
        have hPrune : ∀ bs, bs ≠ [] → bs.Sublist (bs1 ++ bs2) →
            RedStarAt (projCEffSigs F) D_n Θn (.mu (projTy tk r) (.offer q (bs1 ++ bs2)))
              (S (.offer q bs)) := by
          intro bs hne hsub
          refine RedStarAt.trans hWFFn hWFDn hUnroll (RedStarAt.ofRed fun _ _ _ _ => ?_)
          rw [hSoffer, hSoffer]
          exact .prune q _ _ (hsub.map _) (by simpa using hne)
        refine ⟨?_, ?_⟩
        · have := hPrune bs2 h2 (List.sublist_append_right _ _)
          rwa [← hB, hSret] at this
        · exact hPrune bs1 h1 (List.sublist_append_left _ _)


/-- (return)  `handle V with H ↦ H.ret[x := V]`.  In scope the projected handler
returns for real (`pReturn`); out of scope the `fix` projection unrolls and is
pruned to its return clause. -/
theorem proj_return_redex (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    {h : Choreo.CHandler} {v : Choreo.Val} {T : Choreo.Ty} {ē : List Effect} {r : PName}
    {Q Q' : Proc} {Θn : Network.PCtx}
    (hT : Choreo.TypedC F D Θ Γ (.handle (.val v) h) T ē)
    (hr : r ∈ pnChoreo Γ (.handle (.val v) h))
    (hQ : ProjChoreo F D hWFF hWFD r Γ (.handle (.val v) h) Q)
    (hQ' : ProjChoreo F D hWFF hWFD r Γ (Choreo.substChoreo 0 v h.retBody) Q') :
    (r ∈ h.eff.params.toFinset → ∃ X, Network.ProcRed (projCEffSigs F) D_n Q .silent X ∧
        RedStarAt (projCEffSigs F) D_n Θn X Q') ∧
    (r ∉ h.eff.params.toFinset → RedStarAt (projCEffSigs F) D_n Θn Q Q') := by
  have hWFDn := proj_wfProcDefs hWFD hDn
  obtain ⟨t0, ē₀, qs, rs, sig, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hTm, -⟩ :=
    Choreo.TypedC.inv_handle hWFF hWFD hΓ hT
  have hTV := Choreo.TypedC.val_effectFree F D _ _ _ _ _ hTm
  -- the target, from the return clause's projection at `x := ⟦V⟧`
  have hTarget : ∀ {w : Network.Val} {R : Proc}, ProjVal F D hWFF hWFD r Γ v w →
      ProjChoreo F D hWFF hWFD r (h.retVarTy :: Γ) h.retBody R →
      RedStarAt (projCEffSigs F) D_n Θn (Network.substProc 0 w R) Q' := by
    intro w R hw hR
    simpa using (proj_choreo_subst_redAt (FSig := projCEffSigs F) (Dn := D_n) (Θ := Θn) _ Γ h.retVarTy v r
      hTV w hw [] h.retBody R (by simpa using hR) Q' (by simpa using hQ'))
  cases hQ with
  | handle_in _ _ _ PM nh hps hM hh =>
      refine ⟨fun _ => ?_, fun hn => absurd (List.mem_toFinset.mpr hps) hn⟩
      cases hM with
      | val _ _ w hw =>
          cases hh with
          | mk _ eff tx tk tr eb rb eff' bodyEff bodyRet _ _ hRet =>
              exact ⟨_, .pReturn _ w, hTarget hw hRet⟩
  | handle_handler _ _ _ muP hps hpm _ hh =>
      -- the returned value has no part at the observer: it projects to `⊥`
      refine ⟨fun hin => absurd (List.mem_toFinset.mp hin) hps, fun _ => ?_⟩
      have hw := ProjVal.bot_of_not_mem hTV hWFF hWFD hΓ (fun hx => hpm (by simpa [pnChoreo] using hx))
      obtain ⟨-, bodyRet, -, hRet, hChain, -⟩ := outScope_handler_chain (Θn := Θn) hDn hWFFn hh
      exact RedStarAt.trans hWFFn hWFDn hChain (hTarget hw hRet)
  | handle_bot _ _ _ _ hpn => exact absurd hr hpn


/-- A handler mentions the participants of the effect it handles. -/
theorem Choreo.pnEff_sub_pnCHandler (Γ : Choreo.TyCtx) (h : Choreo.CHandler) :
    Choreo.pnEff h.eff ⊆ Choreo.pnCHandler Γ h := by
  cases h; intro x hx
  simp only [Choreo.pnCHandler, Choreo.CHandler.eff, Finset.mem_union] at hx ⊢
  tauto

/-- Inversion of an in-scope handler projection, keeping the handler abstract. -/
theorem ProjHandlerInScope.inv {Γ : Choreo.TyCtx} {r : PName} {h : Choreo.CHandler}
    {nh : Network.Handler} (hh : ProjHandlerInScope F D hWFF hWFD r Γ h nh) :
    ∃ eff' bodyEff bodyRet, projEffect h.eff r = some eff' ∧
      nh = .mk eff' (projTy h.effVarTy r) (projTy h.contVarTy r) bodyEff
        (projTy h.retVarTy r) bodyRet ∧
      ProjChoreo F D hWFF hWFD r (h.contVarTy :: h.effVarTy :: Γ) h.effBody bodyEff ∧
      ProjChoreo F D hWFF hWFD r (h.retVarTy :: Γ) h.retBody bodyRet := by
  cases hh with
  | mk _ eff tx tk tr eb rb eff' bodyEff bodyRet hE hEb hRb =>
      exact ⟨eff', bodyEff, bodyRet, hE, rfl, hEb, hRb⟩

/-- The in-scope continuation.  The network's (p-handle) builds
`K = λ τ. handle (shift ℰ)[#0] with (shift h)` from the projected context `ℰ` of
`ctx`; the choreography's continuation projects to `λ ⟦T'⟧. handle ⟦(shift ctx)[x]⟧ …`.
If `r` occurs in the resumed type `T'`, the variable projects to itself and the two
coincide.  Otherwise it projects to `⊥`: `botVar` rewrites `#0` to `⊥`, and the frames
of `ℰ` around it collapse by silent steps (`proj_evalCtx`). -/
theorem proj_handle_cont_in {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx}
    (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t) (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {ctx : Choreo.EvalCtx} {h : Choreo.CHandler} {v : Choreo.Val} {retTy : Choreo.Ty}
    {ē₀ : List Effect} {r : PName} {nh : Network.Handler} {netCtx : Network.EvalCtx}
    {e' : Effect} {w : Network.Val} {annot : Ty} {Θn : Network.PCtx}
    (hbv : ctx.boundVariables = [])
    (hm : Choreo.TypedC F D h.eff.params.toFinset Γ (ctx.fill (.raise h.eff v)) h.retVarTy
      (h.eff :: ē₀))
    (hk : Choreo.TypedC F D Θ Γ (.val (.lam retTy
      (.handle ((Choreo.shiftEvalCtx 0 1 ctx).fill (.val (.var 0)))
        (Choreo.shiftCHandler 0 1 h)))) h.contVarTy [])
    (hPnRet : pnTy retTy ⊆ h.eff.params.toFinset) (hNdRet : Choreo.TyEffNodup retTy)
    (hStp : Choreo.Steppable r Γ ctx) (hps : r ∈ h.eff.params)
    (hPR : ProjChoreo F D hWFF hWFD r Γ (ctx.fill (.raise h.eff v))
      (netCtx.fill (.raise e' (.val w))))
    (hh : ProjHandlerInScope F D hWFF hWFD r Γ h nh)
    (hAnnot : projTy retTy r = annot) :
    ∃ kval, ProjVal F D hWFF hWFD r Γ (.lam retTy
        (.handle ((Choreo.shiftEvalCtx 0 1 ctx).fill (.val (.var 0)))
          (Choreo.shiftCHandler 0 1 h))) kval ∧
      RedStarAt (projCEffSigs F) D_n Θn
        (.val (.lam annot (.handle ((Network.shiftEvalCtx 0 1 netCtx).fill (.val (.var 0)))
          (Network.shiftHandler 0 1 nh)))) (.val kval) := by
  have hWFDn := proj_wfProcDefs hWFD hDn
  -- the continuation's handled term, weakened, and its projection
  have hΓ' : ∀ x ∈ retTy :: Γ, Choreo.TyEffNodup x := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exacts [hNdRet, hΓ x hx]
  have hTs := Choreo.TypedC.weaken F D _ Γ [retTy] _ _ _ hm
  have hPRs := ProjChoreo.shift (Γ := Γ) [retTy] [] (by simpa using hPR)
  simp only [List.nil_append, List.length_nil, List.length_singleton,
    List.singleton_append] at hTs hPRs
  have hfill := Choreo.shiftChoreo_evalCtx_fill ctx 0 1 (.raise h.eff v)
  rw [hbv, List.length_nil, Nat.add_zero] at hfill
  rw [hfill] at hTs hPRs
  have hbvs : (Choreo.shiftEvalCtx 0 1 ctx).boundVariables = [] := by
    rw [Choreo.shiftEvalCtx_boundVariables, hbv]
  have hdep : (Choreo.shiftEvalCtx 0 1 ctx).depth = 0 := by
    rw [Choreo.EvalCtx.depth_eq_boundVariables_length, hbvs]; rfl
  have hStps : Choreo.Steppable r (retTy :: Γ) (Choreo.shiftEvalCtx 0 1 ctx) := by
    simpa using Choreo.Steppable.shift [retTy] Γ ctx [] (by simpa using hStp)
  -- the projected context of the shifted context is the shifted projected context
  obtain ⟨netCtx', -, hAll⟩ :=
    proj_evalCtx (projCEffSigs F) D_n hWFDn hΓ' hTs (Choreo.Steppable.toA_of_bv_nil hbvs hStps) hPRs
  have hrEff : r ∈ Choreo.pnEff h.eff := by simpa [Choreo.pnEff] using hps
  have hNet' : netCtx' = Network.shiftEvalCtx 0 1 netCtx := by
    obtain ⟨nf, hnf, hIn, -⟩ := hAll _ _ _ _ _ hTs hPRs
    rw [hbvs, List.nil_append] at hnf hIn
    rw [hdep, Network.shiftProc_zero, Network.shiftProc_evalCtx_fill] at hIn
    have hEq := hIn (by simp [Choreo.shiftChoreo, pnChoreo, hrEff])
    cases hnf with
    | raise_in _ _ e'' _ w'' _ _ =>
        simp only [Network.shiftProc] at hEq
        exact (Network.EvalCtx.fill_raise_inj _ _ hEq).1.symm
    | raise_bot _ _ _ hnone _ =>
        exfalso
        rw [projEffect_eq_none_iff] at hnone
        have hsome : (h.eff.params.findIdx? (· == r)).isSome = true := by
          rw [List.findIdx?_isSome, List.any_eq_true]; exact ⟨r, hps, by simp⟩
        rw [hnone] at hsome; simp at hsome
  subst hNet'
  -- the continuation's handled term `(shift ctx)[x]`: typed, and projected
  obtain ⟨_, _, _, _, -, -, -, -, hBody⟩ := Choreo.TypedC.inv_lam hk
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hXcT, -⟩ :=
    Choreo.TypedC.inv_handle hWFF hWFD hΓ' hBody
  have hVar : ∃ Qv, ProjChoreo F D hWFF hWFD r (retTy :: Γ) (.val (.var 0)) Qv := by
    by_cases hp : r ∈ pnTy retTy
    · exact ⟨_, .val _ _ _ (.var_in _ 0 rfl hp)⟩
    · exact ⟨_, .val _ _ _ (.var_bot _ 0 rfl hp)⟩
  obtain ⟨Qv, hQv⟩ := hVar
  have hpnVar : pnChoreo (retTy :: Γ) (.val (.var 0))
      ⊆ pnChoreo (retTy :: Γ) (Choreo.shiftChoreo 0 1 (.raise h.eff v)) := by
    simp only [pnChoreo, pnVal, List.getElem?_cons_zero, Choreo.shiftChoreo]
    exact hPnRet.trans (by simp [Choreo.pnEff])
  obtain ⟨⟨Pc, hPc⟩, -⟩ := proj_evalCtx_congr (Choreo.shiftEvalCtx 0 1 ctx) hΓ' hTs hPRs
    (by rw [hbvs, List.nil_append]; exact hQv) (by rw [hbvs, List.nil_append]; exact hpnVar)
  obtain ⟨nfV, hnfV, hInV, hOutV⟩ := hAll _ _ _ _ _ hXcT hPc
  rw [hbvs, List.nil_append] at hnfV hInV hOutV
  rw [hdep, Network.shiftProc_zero] at hInV hOutV
  -- …and the continuation's projection
  have hhs := ProjHandlerInScope.shift (Γ := Γ) [retTy] [] (by simpa using hh)
  simp only [List.nil_append, List.length_nil, List.length_singleton] at hhs
  have hB : ProjChoreo F D hWFF hWFD r (retTy :: Γ)
      (.handle ((Choreo.shiftEvalCtx 0 1 ctx).fill (.val (.var 0))) (Choreo.shiftCHandler 0 1 h))
      (.handle Pc (Network.shiftHandler 0 1 nh)) :=
    .handle_in _ _ _ _ _ (by rw [Choreo.shiftCHandler_eff]; exact hps) hPc hhs
  have hpB : r ∈ pnTy retTy ∨ r ∈ pnChoreo (retTy :: Γ)
      (.handle ((Choreo.shiftEvalCtx 0 1 ctx).fill (.val (.var 0)))
        (Choreo.shiftCHandler 0 1 h)) := by
    right
    have hsh := Choreo.pnCHandler_shift [retTy] Γ h []
    simp only [List.nil_append, List.length_nil, List.length_singleton,
      List.singleton_append] at hsh
    simp only [pnChoreo, Finset.mem_union, hsh]
    exact Or.inr (Choreo.pnEff_sub_pnCHandler Γ h hrEff)
  refine ⟨_, .lam_in _ _ _ _ hpB hB, ?_⟩
  rw [← hAnnot]
  by_cases hrT : r ∈ pnTy retTy
  · -- the variable survives: the two continuations coincide
    have hnf0 : nfV = .val (.var 0) :=
      ProjChoreo.inj_eq hnfV (.val _ _ _ (.var_in _ 0 rfl hrT))
    subst hnf0
    rw [← hInV (by simpa [pnChoreo, pnVal] using hrT)]
    exact RedStarAt.rfl' _
  · -- the variable is `⊥` at `r`: `botVar`, then the frames around it collapse
    have hnf0 : nfV = .val .bot :=
      ProjChoreo.inj_eq hnfV (.val _ _ _ (.var_bot _ 0 rfl hrT))
    subst hnf0
    have hSil := hOutV (by simpa [pnChoreo, pnVal] using hrT)
    rw [projTy_bot_of_not_mem hrT]
    refine RedStarAt.lam_of hWFFn hWFDn .bot (fun Γn τ ē hX => ?_)
    have hE : ∀ X : Proc, Proc.handle ((Network.shiftEvalCtx 0 1 netCtx).fill X)
        (Network.shiftHandler 0 1 nh)
        = Network.EvalCtx.fill (Network.shiftEvalCtx 0 1 netCtx ++
            [.handle (Network.shiftHandler 0 1 nh)]) X := by
      intro X; rw [Network.EvalCtx.fill_snoc]; rfl
    rw [hE] at hX ⊢
    have h1 := prophecy_of_rootRed_under hWFFn hWFDn _ hX
      (fun ē' => .botVar (Γ := Network.Ty.bot :: Γn) (ē := ē') 0 rfl)
    have h1ty := preservation_prophecy _ _ hWFFn hWFDn h1
    rw [← hE] at h1ty
    have h2 := prophecy_of_silentSteps hWFFn hWFDn h1ty
      (ProcSilentSteps.frame_cong (.handle (Network.shiftHandler 0 1 nh)) hSil)
    simp only [Network.Frame.fill] at h2
    rw [hE] at h2
    exact .trans _ _ _ h1 h2


/-- (handle)  `handle ℰ[raise_{F(p̄)} V] with H ↦ H.eff[x := V, k := cont]`.

* In scope (`r ∈ p̄`): the projected handler catches the projected raise for real
  (`pHandle`).  The network's continuation `K` then `⇝*`-reaches the projection of
  `cont` (`proj_handle_cont_in`, where `botVar` is needed), and the two substitutions
  are equal (`proj_subst_eq`).
* Out of scope: the handled body only mentions `p̄`, so its projection is `⊥`; the
  `fix` projection unrolls and is pruned to the effect clause at `x := ⊥` with the
  dummy continuation, which is exactly `⟦cont⟧_r`.

Pinned indices: substituting the continuation into a chain needs its binder's type,
which `RedStarAt` cannot recover. -/
theorem proj_handle_redex (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    {sig : Choreo.CEffSig} {ctx : Choreo.EvalCtx} {h : Choreo.CHandler} {v : Choreo.Val}
    {T : Choreo.Ty} {ē : List Effect} {r : PName} {Q Q' : Proc}
    (hT : Choreo.TypedC F D Θ Γ (.handle (ctx.fill (.raise h.eff v)) h) T ē)
    (hStep : Choreo.SteppableAll h.eff.params Γ ctx) (hSig : sig ∈ F)
    (hName : sig.name = h.eff.name) (hNB : h.eff ∉ ctx.boundHandlers)
    (hr : r ∈ pnChoreo Γ (.handle (ctx.fill (.raise h.eff v)) h))
    (hQ : ProjChoreo F D hWFF hWFD r Γ (.handle (ctx.fill (.raise h.eff v)) h) Q)
    (hQ' : ProjChoreo F D hWFF hWFD r Γ
      (Choreo.substChoreo 0
        (.lam (Choreo.substPNamesTy sig.params h.eff.params sig.retType)
          (.handle ((Choreo.shiftEvalCtx 0 1 ctx).fill (.val (.var ctx.boundVariables.length)))
            (Choreo.shiftCHandler 0 1 h)))
        (Choreo.substChoreo 1 v h.effBody)) Q') :
    (r ∈ h.eff.params.toFinset → ∃ X, Network.ProcRed (projCEffSigs F) D_n Q .silent X ∧
        ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r)
          (projTy T r) (projEffRow ē r) X Q') ∧
    (r ∉ h.eff.params.toFinset →
        ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r)
          (projTy T r) (projEffRow ē r) Q Q') := by
  have hWFDn := proj_wfProcDefs hWFD hDn
  have hQty := proj_type_preservation F D hWFF hWFD hΓ D_n hDn hT r Q hQ
  obtain ⟨t0, ē₀, qs, rs, sig0, hSubT, hSubE, hNdx, hNdr, hNdk, hSig0, hName0, hSigPs, hLen,
    hNodup, hT1, hTk, hIn, hTkPn, hEff, hRet, hm, -, hTT⟩ := Choreo.TypedC.inv_handle hWFF hWFD hΓ hT
  obtain ⟨rfl, hk, hv⟩ := Choreo.TypedC.handle_continuation (Θ := Θ) hWFF hWFD hΓ hSig0
    hName0 hSigPs hLen hNodup hT1 hTk hIn hTkPn hEff hRet hm hTT hSig hName hStep
  subst hSigPs
  obtain ⟨Θ', τ', ē', hCtx, -, -⟩ := Choreo.TypedC.decompose_fill hWFF hWFD hΓ hm
  have hbv : ctx.boundVariables = [] :=
    Choreo.steppable_ctx_empty_binders F D hWFF hWFD h.eff.params Θ' Γ ctx _ _ _ _ hCtx hStep
  have hdep : ctx.depth = 0 := by rw [Choreo.EvalCtx.depth_eq_boundVariables_length, hbv]; rfl
  simp only [hbv, List.length_nil] at hk hQ'
  set retTy := Choreo.substPNamesTy sig.params h.eff.params sig.retType with hretTy
  set cont : Choreo.Val := .lam retTy
    (.handle ((Choreo.shiftEvalCtx 0 1 ctx).fill (.val (.var 0))) (Choreo.shiftCHandler 0 1 h))
    with hcont
  have hNdRet : Choreo.TyEffNodup retTy := by rw [hTk] at hNdk; exact hNdk.2.1
  have hNdt0 : Choreo.TyEffNodup t0 := by rw [hTk] at hNdk; exact hNdk.2.2
  have hWFsig := hWFF.2 sig hSig
  have hPnRet : pnTy retTy ⊆ h.eff.params.toFinset := by
    rw [hretTy, Choreo.pnTy_substPNames]
    intro x hx
    simp only [Finset.mem_image] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    exact List.mem_toFinset.mpr (Choreo.procsub_in_p _ _ q
      (List.mem_toFinset.mp (hWFsig.2.2.1 hq)) hLen)
  have hPnArg : pnTy h.effVarTy ⊆ h.eff.params.toFinset := by
    rw [hT1, Choreo.pnTy_substPNames]
    intro x hx
    simp only [Finset.mem_image] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    exact List.mem_toFinset.mpr (Choreo.procsub_in_p _ _ q
      (List.mem_toFinset.mp (hWFsig.2.1 hq)) hLen)
  have hPnBody : pnChoreo Γ (ctx.fill (.raise h.eff v)) ⊆ h.eff.params.toFinset :=
    (Choreo.TypedC.pn_subset_pctx hWFF hWFD hm).1
  have hΓ3 : ∀ x ∈ h.contVarTy :: h.effVarTy :: Γ, Choreo.TyEffNodup x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hNdk
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hNdx
    · exact hΓ x hx
  -- the common tail: `⟦M⟧[x := w]` then `[k := ⟦cont⟧]`, each `⇝*` the real projection
  have tail : ∀ {w kval : Network.Val} {E : Proc}, ProjVal F D hWFF hWFD r Γ v w →
      ProjVal F D hWFF hWFD r Γ cont kval →
      ProjChoreo F D hWFF hWFD r (h.contVarTy :: h.effVarTy :: Γ) h.effBody E →
      ∃ Q1, RedStarAt (projCEffSigs F) D_n (Θ \ {r}) (Network.substProc 1 w E) Q1 ∧
        RedStarAt (projCEffSigs F) D_n (Θ \ {r}) (Network.substProc 0 kval Q1) Q' := by
    intro w kval E hw hkv hE
    obtain ⟨Q1, hQ1, -⟩ := proj_choreo_subst_total F D hWFF hWFD Θ Γ h.effVarTy v r hv w hw
      [h.contVarTy] h.effBody E (by simpa using hE)
    simp only [List.singleton_append, List.length_singleton] at hQ1
    refine ⟨Q1, ?_, ?_⟩
    · simpa using (proj_choreo_subst_redAt (FSig := projCEffSigs F) (Dn := D_n) (Θ := Θ \ {r}) Θ Γ
        h.effVarTy v r hv w hw [h.contVarTy] h.effBody E (by simpa using hE) Q1
        (by simpa using hQ1))
    · simpa using (proj_choreo_subst_redAt (FSig := projCEffSigs F) (Dn := D_n) (Θ := Θ \ {r}) Θ Γ
        h.contVarTy cont r hk kval hkv [] (Choreo.substChoreo 1 v h.effBody) Q1
        (by simpa using hQ1) Q' (by simpa using hQ'))
  have hkT := fun kval (hkv : ProjVal F D hWFF hWFD r Γ cont kval) =>
    proj_type_preservation F D hWFF hWFD hΓ D_n hDn hk r _ (.val _ _ _ hkv)
  cases hQ with
  | handle_bot _ _ _ _ hpn => exact absurd hr hpn
  | handle_handler _ _ _ muP hps hpm hpn hh =>
      refine ⟨fun hin => absurd (List.mem_toFinset.mp hin) hps, fun _ => ?_⟩
      -- the handled body has no part at the observer
      have hrB : r ∉ pnChoreo Γ (ctx.fill (.raise h.eff v)) :=
        fun hx => hps (List.mem_toFinset.mp (hPnBody hx))
      have hrV : r ∉ pnVal Γ v := fun hx => hrB ((Choreo.evalCtx_fill_pn Γ ctx _).2.2
        (by rw [hbv, List.nil_append]; simp [pnChoreo, hx]))
      have hw := ProjVal.bot_of_not_mem hv hWFF hWFD hΓ hrV
      obtain ⟨bodyEff, -, hE, -, -, hChain⟩ :=
        outScope_handler_chain (Θn := Θ \ {r}) hDn hWFFn hh
      -- the unrolling's continuation is `⟦cont⟧_r`
      have hrH : r ∈ Choreo.pnCHandler Γ h := by
        simp only [Finset.mem_union] at hpn; tauto
      have hΓ' : ∀ x ∈ retTy :: Γ, Choreo.TyEffNodup x := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exacts [hNdRet, hΓ x hx]
      obtain ⟨_, _, _, _, -, -, -, -, hBody⟩ := Choreo.TypedC.inv_lam hk
      obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hXcT, -⟩ :=
        Choreo.TypedC.inv_handle hWFF hWFD hΓ' hBody
      have hXc : ProjChoreo F D hWFF hWFD r (retTy :: Γ)
          ((Choreo.shiftEvalCtx 0 1 ctx).fill (.val (.var 0))) (.val .bot) := by
        refine ProjChoreo.bot_of_not_mem hXcT hWFF hWFD hΓ' (fun hx => hps ?_)
        have := (Choreo.TypedC.pn_subset_pctx hWFF hWFD hXcT).1 hx
        rw [Choreo.shiftCHandler_eff] at this
        exact List.mem_toFinset.mp this
      have hhs := ProjHandlerOutOfScope.shift (Γ := Γ) [retTy] [] (by simpa using hh)
      simp only [List.nil_append, List.length_nil, List.length_singleton] at hhs
      have hsh := Choreo.pnCHandler_shift [retTy] Γ h []
      simp only [List.nil_append, List.length_nil, List.length_singleton,
        List.singleton_append] at hsh
      have hB : ProjChoreo F D hWFF hWFD r (retTy :: Γ)
          (.handle ((Choreo.shiftEvalCtx 0 1 ctx).fill (.val (.var 0)))
            (Choreo.shiftCHandler 0 1 h))
          (Network.shiftProc 0 1 Q) :=
        .handle_handler _ _ _ _ (by rw [Choreo.shiftCHandler_eff]; exact hps)
          ((ProjChoreo.eq_bot_iff hXc).mp rfl)
          (by simp only [Finset.mem_union, hsh]; exact Or.inr hrH) hhs
      have hkv : ProjVal F D hWFF hWFD r Γ cont (.lam .bot (Network.shiftProc 0 1 Q)) := by
        have hb2 : projTy retTy r = .bot :=
          projTy_bot_of_not_mem (fun hx => hps (List.mem_toFinset.mp (hPnRet hx)))
        have := ProjVal.lam_in _ retTy _ _ (Or.inr (by
          simp only [pnChoreo, Finset.mem_union, hsh]; exact Or.inr hrH)) hB
        rwa [hb2] at this
      obtain ⟨Q1, hZ, hK⟩ := tail hw hkv hE
      -- type the effect clause at `x := ⊥` and the continuation
      have hEty := proj_type_preservation F D hWFF hWFD hΓ3 D_n hDn hEff r bodyEff hE
      have hEty' := Network.TypedN.mono_pctx _ _ _ (Θ \ {r}) _ _ _ _ hEty
        (Finset.sdiff_subset_sdiff hTkPn (Finset.Subset.refl _))
      simp only [projCtx, List.map_cons,
        projTy_bot_of_not_mem (fun hx => hps (List.mem_toFinset.mp (hPnArg hx)))] at hEty'
      have hZty := Network.TypedN.subst_general _ _ _ [projTy h.contVarTy r]
        (projCtx Γ r) bodyEff .bot _ .bot _ [] (by simpa [projCtx] using hEty')
        (TypedN.bot _ _)
      simp only [List.singleton_append, List.length_singleton] at hZty
      have hKty := hkT _ hkv
      have c2 := prophecy_sub_star (Γ₁ := []) hWFDn hKty
        (by simpa [projCtx] using hZ _ _ _ (by simpa [projCtx] using hZty))
      simp only [List.nil_append, List.length_nil] at c2
      have hQ1ty := preservation_prophecy_star hWFFn hWFDn
        (hZ _ _ _ (by simpa [projCtx] using hZty)) (by simpa [projCtx] using hZty)
      have c3 := hK _ _ _ (Network.TypedN.subst _ _ _ _ _ _ _ _ _ hQ1ty hKty)
      have hNdT := (Choreo.well_typed_tyEffNodup_effRowNodup hWFF hWFD hT hΓ).1
      have c23 := ProphecyProcRedStar.sub hWFFn hWFDn (projTy_tySub Θ r hSubT hNdt0 hNdT)
        (projEffRow_sub Θ r hSubE hSubE.2.2) (c2.append c3)
      exact (hChain _ _ _ hQty).append c23
  | handle_in _ _ _ PR nh hps hPR hh =>
      refine ⟨fun _ => ?_, fun hn => absurd (List.mem_toFinset.mpr hps) hn⟩
      -- `r` is steppable in `ctx`, so the handled body projects to `ℰ[raise …]`
      have hStp := Choreo.Steppable.toA_of_bv_nil hbv (hStep r hps)
      obtain ⟨netCtx, hbh, hAll⟩ := proj_evalCtx (projCEffSigs F) D_n hWFDn hΓ hm hStp hPR
      obtain ⟨nf, hnf, hInn, -⟩ := hAll _ _ _ _ _ hm hPR
      rw [hbv, List.nil_append] at hnf hInn
      rw [hdep, Network.shiftProc_zero] at hInn
      have hrEff : r ∈ Choreo.pnEff h.eff := by simpa [Choreo.pnEff] using hps
      have hPReq := hInn (by simp [pnChoreo, hrEff])
      subst hPReq
      obtain ⟨eff', bodyEff, bodyRet, hEff', rfl, hE, -⟩ := ProjHandlerInScope.inv hh
      cases hnf with
      | raise_bot _ _ _ hnone _ => rw [hEff'] at hnone; cases hnone
      | raise_in _ _ e' _ w hproj hw =>
      obtain rfl : e' = eff' := Option.some.inj (hproj.symm.trans hEff')
      -- the network signature the projected raise is caught at
      obtain ⟨i, hi, he'⟩ := projEffect_eq_some_iff.mp hEff'
      obtain ⟨hilt, hir, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
      have hlt : i < sig.params.length := hLen ▸ hilt
      have hSigN := projCEffSigAt_mem_projCEffSigs hSig i hlt
      have hNameN : (projCEffSigAt sig i).name = e'.name := by
        rw [he']; simp [projCEffSigAt, hName]
      have hbh' : e' ∉ netCtx.boundHandlers := by
        rw [hbh]; intro hmem
        obtain ⟨e'', he'', hproj''⟩ := mem_projEffRow_iff.mp hmem
        exact hNB (projEffect_injective hproj'' hEff' ▸ he'')
      set nh : Network.Handler := .mk e' (projTy h.effVarTy r) (projTy h.contVarTy r) bodyEff
        (projTy h.retVarTy r) bodyRet with hnh
      have hRed := Network.ProcRed.pHandle (F := projCEffSigs F) (D := D_n) netCtx nh w
        (projCEffSigAt sig i) hbh' hSigN hNameN
      obtain ⟨τ0, ē0, hSub0, hESub0, hZty, hKty⟩ := Network.TypedN.pHandle_continuation (projCEffSigs F)
        D_n hWFFn hWFDn (Θ \ {r}) (projCtx Γ r) netCtx nh w (projCEffSigAt sig i)
        (projTy T r) (projEffRow ē r) hQty hbh' hSigN hNameN
      -- the network continuation's annotation is the projected resumed type
      have hAnnot : projTy retTy r = Network.substPNamesTy (projCEffSigAt sig i).params
          nh.eff.params (projCEffSigAt sig i).retType := by
        simp only [projCEffSigAt, hnh, Network.Handler.eff]
        rw [he']
        have hq0 : sig.params[i]? = some (sig.params.getD i "") := by
          simp [List.getD_eq_getElem?_getD, hlt]
        have hr' : h.eff.params[i]? = some r := by
          rw [List.getElem?_eq_getElem hilt]; simpa using hir
        exact projTy_substPNames hWFsig.1 hNodup hLen hq0 hr' hWFsig.2.2.1 hWFsig.2.2.2.2
      obtain ⟨kval, hkv, hKred⟩ := proj_handle_cont_in (Θn := Θ \ {r}) hΓ hDn hWFFn hbv hm hk
        hPnRet hNdRet hStp.toSteppable hps hPR hh hAnnot
      obtain ⟨Q1, hZ, hK⟩ := tail hw hkv hE
      -- the three stages at the handler's own indices, then widened
      have hZ' := hZ _ _ _ (by simpa [projCtx] using hZty)
      have c1 := prophecy_sub_star (Γ₁ := []) hWFDn hKty (by simpa [projCtx] using hZ')
      simp only [List.nil_append, List.length_nil] at c1
      have hQ1ty := preservation_prophecy_star hWFFn hWFDn hZ' (by simpa [projCtx] using hZty)
      have c2 := sub_prophecy_star (Γ₁ := []) hWFFn hWFDn hKty (hKred _ _ _ hKty)
        (by simpa [projCtx] using hQ1ty)
      simp only [List.nil_append, List.length_nil] at c2
      have c3 := hK _ _ _ (Network.TypedN.subst _ _ _ _ _ _ _ _ _
        (by simpa [projCtx] using hQ1ty) (hkT _ hkv))
      exact ⟨_, hRed, ProphecyProcRedStar.sub hWFFn hWFDn hSub0 hESub0
        ((c1.append c2).append c3)⟩


/-- The two ways a `let` projects. -/
theorem proj_letIn_shape {Γ : Choreo.TyCtx} {r : PName} {T : Choreo.Ty} {M1 M2 : Choreo}
    {P : Proc} (h : ProjChoreo F D hWFF hWFD r Γ (.letIn T M1 M2) P) :
    (∃ P1 P2, P = .app (.val (.lam (projTy T r) P2)) P1 ∧
        ProjChoreo F D hWFF hWFD r Γ M1 P1 ∧
        ProjChoreo F D hWFF hWFD r (T :: Γ) M2 P2 ∧
        (r ∈ pnTy T ∨ r ∈ pnChoreo Γ M1)) ∨
      (¬(r ∈ pnTy T ∨ r ∈ pnChoreo Γ M1) ∧
        ProjChoreo F D hWFF hWFD r (T :: Γ) M2 (Network.shiftProc 0 1 P)) := by
  cases h with
  | letIn_in _ _ _ _ P1 P2 hp h1 h2 => exact Or.inl ⟨P1, P2, rfl, h1, h2, hp⟩
  | letIn_obs _ _ _ _ P2 hp h2 => exact Or.inr ⟨hp, h2⟩

end Redex
end Choreff

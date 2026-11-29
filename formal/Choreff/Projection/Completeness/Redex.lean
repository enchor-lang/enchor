import Choreff.Projection.Completeness.Lift
import Choreff.Projection.SubstEq

/-!
# Redex level, part 1

The `let`, `ite`, procedure-call, return and `handle` redexes.
-/

namespace Choreff
open Choreo (CExp ChoreoRed pnCExp pnVal pnTy)
open Network (Exp Ty TypedN ProcDef WFEffSigs WFProcDefs)
open Prophecy (ProphecyProcRed ProphecyProcRedStar)

section Redex
variable {𝔽 : List Choreo.CEffSig} {𝔻 : List Choreo.CProcDef}

/-- (let)  `let x:T = V in M ↦ M[x := V]`. -/
theorem proj_letVal_redex (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} (hΓ : Choreo.WFTyCtx Γ)
    {ty T : Choreo.Ty} {V : Choreo.Val} {M : CExp} {ē : EffSet} {r : PName}
    {Q Q' : Exp} {Θn : Network.PCtx}
    (hT : Choreo.TypedC 𝔽 𝔻 Θ Γ (.letIn ty (.val V) M) T ē)
    (hQ : ProjCExp 𝔽 𝔻 r Γ (.letIn ty (.val V) M) Q)
    (hQ' : ProjCExp 𝔽 𝔻 r Γ (Choreo.substCExp 0 V M) Q') :
    (r ∈ pnTy ty ∪ pnVal Γ V → ∃ X, Network.ProcRed (projCEffSigs 𝔽) 𝔻n Q .ε X ∧
        RedStarAt (projCEffSigs 𝔽) 𝔻n Θn X Q') ∧
    (r ∉ pnTy ty ∪ pnVal Γ V → RedStarAt (projCEffSigs 𝔽) 𝔻n Θn Q Q') := by
  have hWFDn := proj_wfProcDefs hWFF hWFD hDn
  obtain ⟨-, -, hTv, -⟩ := Choreo.TypedC.inv_letIn hWFF hWFD hΓ hT
  have hTV := Choreo.TypedC.val_effectFree 𝔽 𝔻 _ _ _ _ _ hTv
  cases hQ with
  | letIn_in _ _ _ _ P1 P2 hp h1 h2 =>
      cases h1 with
      | val _ _ w hw =>
          have hsub := (proj_cexp_subst_redAt hWFF hWFD (𝔽n := projCEffSigs 𝔽) (𝔻n := 𝔻n) (Θ := Θn) Θ Γ ty V r hTV w hw
            [] M P2 (by simpa using h2) Q' (by simpa using hQ'))
          refine ⟨fun _ => ⟨_, .pApp _ P2 w, by simpa using hsub⟩, fun hn => absurd ?_ hn⟩
          simpa [pnCExp] using hp
  | letIn_obs _ _ _ _ _ hp h2 =>
      simp only [pnCExp, not_or] at hp
      have hw := ProjVal.bot_of_not_mem hTV hWFF hWFD hΓ hp.2
      have hsub := (proj_cexp_subst_redAt hWFF hWFD (𝔽n := projCEffSigs 𝔽) (𝔻n := 𝔻n) (Θ := Θn) Θ Γ ty V r hTV
        .bot hw [] M (Network.shiftExp 0 1 Q) (by simpa using h2) Q' (by simpa using hQ'))
      simp only [List.length_nil, Network.subst_shift_cancel] at hsub
      refine ⟨fun hin => absurd hin ?_, fun _ => hsub⟩
      simp only [Finset.mem_union, not_or]; exact hp

/-- (if)  `if c@p then M₁ else M₂ ↦ M_c`.  The owner branches for real; an
observer's projection is the merge, which `prune` cuts back to the taken side. -/
theorem proj_ite_redex {Γ : Choreo.TyCtx} {p r : PName} {b : Bool} {mt me : CExp}
    {Q Q' : Exp} {Θn : Network.PCtx}
    (hQ : ProjCExp 𝔽 𝔻 r Γ (.ite p (.val (.const b p)) mt me) Q)
    (hQ' : ProjCExp 𝔽 𝔻 r Γ (if b then mt else me) Q') :
    (r ∈ ({p} : Finset PName) → ∃ X, Network.ProcRed (projCEffSigs 𝔽) 𝔻n Q .ε X ∧
        RedStarAt (projCEffSigs 𝔽) 𝔻n Θn X Q') ∧
    (r ∉ ({p} : Finset PName) → RedStarAt (projCEffSigs 𝔽) 𝔻n Θn Q Q') := by
  cases hQ with
  | ite_owner _ _ _ _ PM PM1 PM2 hM hM1 hM2 =>
      cases hM with
      | val _ _ _ hv =>
          cases hv with
          | const_in =>
              refine ⟨fun _ => ?_, fun h => absurd (Finset.mem_singleton_self _) h⟩
              cases b with
              | true =>
                  rw [ProjCExp.inj_eq hQ' hM1]
                  exact ⟨_, .pIfTrue _ _, RedStarAt.rfl' _⟩
              | false =>
                  rw [ProjCExp.inj_eq hQ' hM2]
                  exact ⟨_, .pIfFalse _ _, RedStarAt.rfl' _⟩
          | const_bot _ _ _ h => exact absurd rfl h
  | ite_obs_in _ _ _ _ _ _ _ _ hpM _ hpq =>
      simp [pnCExp, pnVal] at hpM; exact absurd hpM hpq
  | ite_obs_out _ _ _ _ PM1 PM2 _ _ _ hpq hM1 hM2 hMerge =>
      refine ⟨fun h => absurd (Finset.mem_singleton.mp h) hpq, fun _ => ?_⟩
      have hQ'' : ProjCExp 𝔽 𝔻 r Γ (if b then mt else me)
          (if b then PM1 else PM2) := by cases b <;> simpa
      rw [ProjCExp.inj_eq hQ' hQ'']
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
theorem proj_def_redex (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    {Γ : Choreo.TyCtx} {f : ProcName} {ps qs : List PName} {t : Choreo.Ty} {ē' : EffSet}
    {body : CExp} {r : PName} {Q Q' : Exp} {Θn : Network.PCtx}
    (hD : ⟨f, qs, t, ē', body⟩ ∈ 𝔻) (hLen : ps.length = qs.length) (hNodup : ps.Nodup)
    (hr : r ∈ pnCExp Γ (.call f ps))
    (hQ : ProjCExp 𝔽 𝔻 r Γ (.call f ps) Q)
    (hQ' : ProjCExp 𝔽 𝔻 r Γ (Choreo.substPNamesCExp qs ps body) Q') :
    (r ∈ ps.toFinset → ∃ X, Network.ProcRed (projCEffSigs 𝔽) 𝔻n Q .ε X ∧
        RedStarAt (projCEffSigs 𝔽) 𝔻n Θn X Q') ∧
    (r ∉ ps.toFinset → RedStarAt (projCEffSigs 𝔽) 𝔻n Θn Q Q') := by
  refine ⟨fun _ => ?_, fun h => absurd (by simpa [pnCExp] using hr) h⟩
  cases hQ with
  | call_bot _ _ _ hnone =>
      exfalso
      have hrps : r ∈ ps := by simpa [pnCExp] using hr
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
      -- the projected definition is in `𝔻n`
      have hMem : (⟨mangle f i, qs.eraseIdx i, projTy t x, projEffSet ē' x, Pb⟩
          : ProcDef) ∈ 𝔻n :=
        (hDn.1 _).mpr ⟨_, hD, ProjCProcDef.mk ⟨f, qs, t, ē', body⟩ i x Pb hx hPb⟩
      have hStep := Network.ProcRed.pDef (𝔽 := projCEffSigs 𝔽) (𝔻 := 𝔻n) _ (ps.eraseIdx i)
        (qs.eraseIdx i) _ _ Pb hMem (by simp [List.length_eraseIdx, hjlt, hLen])
      refine ⟨_, hStep, ?_⟩
      -- …and unfolds to the projection of the renamed body
      have hTb' := Choreo.TypedC.substPNames 𝔽 𝔻 hWFF hWFD _ [] body t ē' qs ps hLen hNodup
        hNDqs (subset_refl _) hTb
      simp only [List.map_nil] at hTb'
      have hclosed : Choreo.shiftCExp 0 Γ.length (Choreo.substPNamesCExp qs ps body)
          = Choreo.substPNamesCExp qs ps body := by
        simpa using Choreo.TypedC.shift_eq Γ.length hTb'
      have hR := proj_substPNames hWFF hWFD hNDqs hNodup hLen hx hj hTb (subset_refl _)
        (by simp) (by simp) Pb hPb
      simp only [List.map_nil] at hR
      have hW := ProjCExp.shift (Γ := []) Γ [] (by simpa using hR)
      simp only [List.nil_append, List.append_nil, List.length_nil, hclosed] at hW
      rw [ProjCExp.inj_eq hQ' hW]
      -- the projected body is closed too, so the shift is invisible
      have hNclosed := Network.ClosedExp.of_typed_nil
        (proj_type_preservation 𝔽 𝔻 hWFF hWFD (by simp) 𝔻n hDn hTb' r _ hR)
      rw [hNclosed 0 Γ.length]
      exact RedStarAt.rfl' _


/-- The observer side of a handler.  An out-of-scope
handler projects to a recursive offer `fix k. (⟦eff⟧ ⊔ ⟦ret⟧)`; `fixUnfold` and `prune`
reach either clause — the return clause at `x := ⊥`, or the effect clause at `x := ⊥`,
`k := λ_:⊥. fix k. …`, which is exactly the observer's projection of the choreography's
continuation. -/
theorem outScope_handler_chain (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hWFFn : Network.WFEffSigs (projCEffSigs 𝔽)) {Γ : Choreo.TyCtx} {r : PName}
    {H : Choreo.CHandler} {muP : Exp} {Θn : Network.PCtx}
    (hh : ProjHandlerOutOfScope 𝔽 𝔻 r Γ H muP) :
    ∃ bodyEff bodyRet : Exp,
      ProjCExp 𝔽 𝔻 r (H.contVarTy :: H.effVarTy :: Γ) H.effBody bodyEff ∧
      ProjCExp 𝔽 𝔻 r (H.retVarTy :: Γ) H.retBody bodyRet ∧
      RedStarAt (projCEffSigs 𝔽) 𝔻n Θn muP (Network.substExp 0 .bot bodyRet) ∧
      RedStarAt (projCEffSigs 𝔽) 𝔻n Θn muP
        (Network.substExp 0 (.lam .bot (Network.shiftExp 0 1 muP))
          (Network.substExp 1 .bot bodyEff)) := by
  cases hh with
  | mk _ eff tx tk tr eb rb bodyEff bodyRet q brs hEff hRet hMerge =>
    refine ⟨bodyEff, bodyRet, hEff, hRet, ?_⟩
    have hWFDn := proj_wfProcDefs hWFF hWFD hDn
    -- the projection substitutes `x := ⊥`, the unrolling `k := λ_:⊥. fix …`
    let S : Exp → Exp := fun X => Network.substExp 0
      (.lam .bot (Network.shiftExp 0 1 (.fix (projTy tk r) q (Network.substBrs 1 .bot brs)))) (Network.substExp 1 .bot X)
    have hSeff : ∀ X, S X = Network.substExp 0
        (.lam .bot (Network.shiftExp 0 1 (.fix (projTy tk r) q (Network.substBrs 1 .bot brs))))
        (Network.substExp 1 .bot X) := fun _ => rfl
    have hSret : ∀ X, S (Network.shiftExp 0 1 X) = Network.substExp 0 .bot X := by
      intro X
      simp only [S]
      rw [show (1 : Nat) = 0 + 1 from rfl, Network.subst_shift_comm 0 0 (le_refl _),
        Network.subst_shift_cancel]
    have hSoffer : ∀ q bs, S (.offer q bs) = .offer q (bs.map fun b => (b.1, S b.2)) := by
      intro q bs
      simp only [S, Network.substExp, Network.substBrs_eq_map, List.map_map]
      rfl
    generalize hB : Network.shiftExp 0 1 bodyRet = B at hMerge
    cases hMerge with
    | merge_offer bs1 bs2 q h1 h2 _ =>
        have hUnroll : RedStarAt (projCEffSigs 𝔽) 𝔻n Θn (.fix (projTy tk r) q (Network.substBrs 1 .bot (bs1 ++ bs2)))
            (S (.offer q (bs1 ++ bs2))) :=
          RedStarAt.ofRed fun _ _ _ _ => by
            simp only [S, Network.substExp]; exact .fixUnfold _ _ _
        have hPrune : ∀ bs, bs ≠ [] → bs.Sublist (bs1 ++ bs2) →
            RedStarAt (projCEffSigs 𝔽) 𝔻n Θn (.fix (projTy tk r) q (Network.substBrs 1 .bot (bs1 ++ bs2)))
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
theorem proj_return_redex (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hWFFn : Network.WFEffSigs (projCEffSigs 𝔽))
    {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} (hΓ : Choreo.WFTyCtx Γ)
    {H : Choreo.CHandler} {V : Choreo.Val} {T : Choreo.Ty} {ē : EffSet} {r : PName}
    {Q Q' : Exp} {Θn : Network.PCtx}
    (hT : Choreo.TypedC 𝔽 𝔻 Θ Γ (.handle (.val V) H) T ē)
    (hr : r ∈ pnCExp Γ (.handle (.val V) H))
    (hQ : ProjCExp 𝔽 𝔻 r Γ (.handle (.val V) H) Q)
    (hQ' : ProjCExp 𝔽 𝔻 r Γ (Choreo.substCExp 0 V H.retBody) Q') :
    (r ∈ H.eff.params.toFinset → ∃ X, Network.ProcRed (projCEffSigs 𝔽) 𝔻n Q .ε X ∧
        RedStarAt (projCEffSigs 𝔽) 𝔻n Θn X Q') ∧
    (r ∉ H.eff.params.toFinset → RedStarAt (projCEffSigs 𝔽) 𝔻n Θn Q Q') := by
  have hWFDn := proj_wfProcDefs hWFF hWFD hDn
  obtain ⟨t0, ē₀, qs, rs, sig, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hTm, -⟩ :=
    Choreo.TypedC.inv_handle hWFF hWFD hΓ hT
  have hTV := Choreo.TypedC.val_effectFree 𝔽 𝔻 _ _ _ _ _ hTm
  -- the target, from the return clause's projection at `x := ⟦V⟧`
  have hTarget : ∀ {w : Network.Val} {R : Exp}, ProjVal 𝔽 𝔻 r Γ V w →
      ProjCExp 𝔽 𝔻 r (H.retVarTy :: Γ) H.retBody R →
      RedStarAt (projCEffSigs 𝔽) 𝔻n Θn (Network.substExp 0 w R) Q' := by
    intro w R hw hR
    simpa using (proj_cexp_subst_redAt hWFF hWFD (𝔽n := projCEffSigs 𝔽) (𝔻n := 𝔻n) (Θ := Θn) _ Γ H.retVarTy V r
      hTV w hw [] H.retBody R (by simpa using hR) Q' (by simpa using hQ'))
  cases hQ with
  | handle_in _ _ _ PM Hn hps hM hh =>
      refine ⟨fun _ => ?_, fun hn => absurd (List.mem_toFinset.mpr hps) hn⟩
      cases hM with
      | val _ _ w hw =>
          cases hh with
          | mk _ eff tx tk tr eb rb eff' bodyEff bodyRet _ _ hRet =>
              exact ⟨_, .pReturn _ w, hTarget hw hRet⟩
  | handle_handler _ _ _ muP hps hpm _ hh =>
      -- the returned value has no part at the observer: it projects to `⊥`
      refine ⟨fun hin => absurd (List.mem_toFinset.mp hin) hps, fun _ => ?_⟩
      have hw := ProjVal.bot_of_not_mem hTV hWFF hWFD hΓ (fun hx => hpm (by simpa [pnCExp] using hx))
      obtain ⟨-, bodyRet, -, hRet, hChain, -⟩ := outScope_handler_chain hWFF hWFD (Θn := Θn) hDn hWFFn hh
      exact RedStarAt.trans hWFFn hWFDn hChain (hTarget hw hRet)
  | handle_bot _ _ _ _ hpn => exact absurd hr hpn


/-- A handler mentions the participants of the effect it handles. -/
theorem Choreo.pnEff_sub_pnCHandler (Γ : Choreo.TyCtx) (H : Choreo.CHandler) :
    Choreo.pnEff H.eff ⊆ Choreo.pnCHandler Γ H := by
  cases H; intro x hx
  simp only [Choreo.pnCHandler, Choreo.CHandler.eff, Finset.mem_union] at hx ⊢
  tauto

/-- Inversion of an in-scope handler projection, keeping the handler abstract. -/
theorem ProjHandlerInScope.inv {Γ : Choreo.TyCtx} {r : PName} {H : Choreo.CHandler}
    {Hn : Network.Handler} (hh : ProjHandlerInScope 𝔽 𝔻 r Γ H Hn) :
    ∃ eff' bodyEff bodyRet, projEffect H.eff r = some eff' ∧
      Hn = .mk eff' (projTy H.effVarTy r) (projTy H.contVarTy r) bodyEff
        (projTy H.retVarTy r) bodyRet ∧
      ProjCExp 𝔽 𝔻 r (H.contVarTy :: H.effVarTy :: Γ) H.effBody bodyEff ∧
      ProjCExp 𝔽 𝔻 r (H.retVarTy :: Γ) H.retBody bodyRet := by
  cases hh with
  | mk _ eff tx tk tr eb rb eff' bodyEff bodyRet hE hEb hRb =>
      exact ⟨eff', bodyEff, bodyRet, hE, rfl, hEb, hRb⟩

/-- The in-scope continuation.  The network's (p-handle) builds
`K = λ τ. handle (shift ℰ)[#0] with (shift H)` from the projected context `ℰ` of
`ℰ`; the choreography's continuation projects to `λ ⟦T'⟧. handle ⟦(shift ℰ)[x]⟧ …`.
If `r` occurs in the resumed type `T'`, the variable projects to itself and the two
coincide.  Otherwise it projects to `⊥`: `botVar` rewrites `#0` to `⊥`, and the frames
of `ℰ` around it collapse by silent steps (`proj_evalCtx`). -/
theorem proj_handle_cont_in (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx}
    (hΓ : Choreo.WFTyCtx Γ) (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hWFFn : Network.WFEffSigs (projCEffSigs 𝔽))
    {ℰ : Choreo.EvalCtx} {H : Choreo.CHandler} {V : Choreo.Val} {retTy : Choreo.Ty}
    {ē₀ : EffSet} {r : PName} {Hn : Network.Handler} {ℰn : Network.EvalCtx}
    {e' : Effect} {w : Network.Val} {annot : Ty} {Θn : Network.PCtx}
    (hbv : ℰ.boundVariables = [])
    (hm : Choreo.TypedC 𝔽 𝔻 H.eff.params.toFinset Γ (ℰ.fill (.raise H.eff V)) H.retVarTy
      (insert H.eff ē₀))
    (hk : Choreo.TypedC 𝔽 𝔻 Θ Γ (.val (.lam retTy
      (.handle ((Choreo.shiftEvalCtx 0 1 ℰ).fill (.val (.var 0)))
        (Choreo.shiftCHandler 0 1 H)))) H.contVarTy ∅)
    (hPnRet : pnTy retTy ⊆ H.eff.params.toFinset) (hNdRet : Choreo.TyEffNodup retTy)
    (hStp : Choreo.Steppable r Γ ℰ) (hps : r ∈ H.eff.params)
    (hPR : ProjCExp 𝔽 𝔻 r Γ (ℰ.fill (.raise H.eff V))
      (ℰn.fill (.raise e' (.val w))))
    (hh : ProjHandlerInScope 𝔽 𝔻 r Γ H Hn)
    (hAnnot : projTy retTy r = annot) :
    ∃ kval, ProjVal 𝔽 𝔻 r Γ (.lam retTy
        (.handle ((Choreo.shiftEvalCtx 0 1 ℰ).fill (.val (.var 0)))
          (Choreo.shiftCHandler 0 1 H))) kval ∧
      RedStarAt (projCEffSigs 𝔽) 𝔻n Θn
        (.val (.lam annot (.handle ((Network.shiftEvalCtx 0 1 ℰn).fill (.val (.var 0)))
          (Network.shiftHandler 0 1 Hn)))) (.val kval) := by
  have hWFDn := proj_wfProcDefs hWFF hWFD hDn
  -- the continuation's handled term, weakened, and its projection
  have hΓ' : Choreo.WFTyCtx (retTy :: Γ) := hΓ.cons hNdRet
  have hTs := Choreo.TypedC.weaken 𝔽 𝔻 _ Γ [retTy] _ _ _ hm
  have hPRs := ProjCExp.shift (Γ := Γ) [retTy] [] (by simpa using hPR)
  simp only [List.nil_append, List.length_nil, List.length_singleton,
    List.singleton_append] at hTs hPRs
  have hfill := Choreo.shiftCExp_evalCtx_fill ℰ 0 1 (.raise H.eff V)
  rw [hbv, List.length_nil, Nat.add_zero] at hfill
  rw [hfill] at hTs hPRs
  have hbvs : (Choreo.shiftEvalCtx 0 1 ℰ).boundVariables = [] := by
    rw [Choreo.shiftEvalCtx_boundVariables, hbv]
  have hdep : (Choreo.shiftEvalCtx 0 1 ℰ).depth = 0 := by
    rw [Choreo.EvalCtx.depth_eq_boundVariables_length, hbvs]; rfl
  have hStps : Choreo.Steppable r (retTy :: Γ) (Choreo.shiftEvalCtx 0 1 ℰ) := by
    simpa using Choreo.Steppable.shift [retTy] Γ ℰ [] (by simpa using hStp)
  -- the projected context of the shifted context is the shifted projected context
  obtain ⟨ℰn', -, hAll⟩ :=
    proj_evalCtx hWFF hWFD (projCEffSigs 𝔽) 𝔻n hWFDn hΓ' hTs (hStps) hPRs
  have hrEff : r ∈ Choreo.pnEff H.eff := by simpa [Choreo.pnEff] using hps
  have hNet' : ℰn' = Network.shiftEvalCtx 0 1 ℰn := by
    obtain ⟨nf, hnf, hIn, -⟩ := hAll _ _ _ _ _ hTs hPRs
    rw [hbvs, List.nil_append] at hnf hIn
    rw [hdep, Network.shiftExp_zero, Network.shiftExp_evalCtx_fill] at hIn
    have hEq := hIn (by simp [Choreo.shiftCExp, pnCExp, hrEff])
    cases hnf with
    | raise_in _ _ e'' _ w'' _ _ =>
        simp only [Network.shiftExp] at hEq
        exact (Network.EvalCtx.fill_raise_inj _ _ hEq).1.symm
    | raise_bot _ _ _ hnone _ =>
        exfalso
        rw [projEffect_eq_none_iff] at hnone
        have hsome : (H.eff.params.findIdx? (· == r)).isSome = true := by
          rw [List.findIdx?_isSome, List.any_eq_true]; exact ⟨r, hps, by simp⟩
        rw [hnone] at hsome; simp at hsome
  subst hNet'
  -- the continuation's handled term `(shift ℰ)[x]`: typed, and projected
  obtain ⟨_, _, _, _, -, -, -, -, hBody⟩ := Choreo.TypedC.inv_lam hk
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hXcT, -⟩ :=
    Choreo.TypedC.inv_handle hWFF hWFD hΓ' hBody
  have hVar : ∃ Qv, ProjCExp 𝔽 𝔻 r (retTy :: Γ) (.val (.var 0)) Qv := by
    by_cases hp : r ∈ pnTy retTy
    · exact ⟨_, .val _ _ _ (.var_in _ 0 rfl hp)⟩
    · exact ⟨_, .val _ _ _ (.var_bot _ 0 rfl hp)⟩
  obtain ⟨Qv, hQv⟩ := hVar
  have hpnVar : pnCExp (retTy :: Γ) (.val (.var 0))
      ⊆ pnCExp (retTy :: Γ) (Choreo.shiftCExp 0 1 (.raise H.eff V)) := by
    simp only [pnCExp, pnVal, List.getElem?_cons_zero, Choreo.shiftCExp]
    exact hPnRet.trans (by simp [Choreo.pnEff])
  obtain ⟨⟨Pc, hPc⟩, -⟩ := proj_evalCtx_congr hWFF hWFD (Choreo.shiftEvalCtx 0 1 ℰ) hΓ' hTs hPRs
    (by rw [hbvs, List.nil_append]; exact hQv) (by rw [hbvs, List.nil_append]; exact hpnVar)
  obtain ⟨nfV, hnfV, hInV, hOutV⟩ := hAll _ _ _ _ _ hXcT hPc
  rw [hbvs, List.nil_append] at hnfV hInV hOutV
  rw [hdep, Network.shiftExp_zero] at hInV hOutV
  -- …and the continuation's projection
  have hhs := ProjHandlerInScope.shift (Γ := Γ) [retTy] [] (by simpa using hh)
  simp only [List.nil_append, List.length_nil, List.length_singleton] at hhs
  have hB : ProjCExp 𝔽 𝔻 r (retTy :: Γ)
      (.handle ((Choreo.shiftEvalCtx 0 1 ℰ).fill (.val (.var 0))) (Choreo.shiftCHandler 0 1 H))
      (.handle Pc (Network.shiftHandler 0 1 Hn)) :=
    .handle_in _ _ _ _ _ (by rw [Choreo.shiftCHandler_eff]; exact hps) hPc hhs
  have hpB : r ∈ pnTy retTy ∨ r ∈ pnCExp (retTy :: Γ)
      (.handle ((Choreo.shiftEvalCtx 0 1 ℰ).fill (.val (.var 0)))
        (Choreo.shiftCHandler 0 1 H)) := by
    right
    have hsh := Choreo.pnCHandler_shift [retTy] Γ H []
    simp only [List.nil_append, List.length_nil, List.length_singleton,
      List.singleton_append] at hsh
    simp only [pnCExp, Finset.mem_union, hsh]
    exact Or.inr (Choreo.pnEff_sub_pnCHandler Γ H hrEff)
  refine ⟨_, .lam_in _ _ _ _ hpB hB, ?_⟩
  rw [← hAnnot]
  by_cases hrT : r ∈ pnTy retTy
  · -- the variable survives: the two continuations coincide
    have hnf0 : nfV = .val (.var 0) :=
      ProjCExp.inj_eq hnfV (.val _ _ _ (.var_in _ 0 rfl hrT))
    subst hnf0
    rw [← hInV (by simpa [pnCExp, pnVal] using hrT)]
    exact RedStarAt.rfl' _
  · -- the variable is `⊥` at `r`: `botVar`, then the frames around it collapse
    have hnf0 : nfV = .val .bot :=
      ProjCExp.inj_eq hnfV (.val _ _ _ (.var_bot _ 0 rfl hrT))
    subst hnf0
    have hSil := hOutV (by simpa [pnCExp, pnVal] using hrT)
    rw [projTy_bot_of_not_mem hrT]
    refine RedStarAt.lam_of hWFFn hWFDn .bot (fun Γn τ ē hX => ?_)
    have hE : ∀ X : Exp, Exp.handle ((Network.shiftEvalCtx 0 1 ℰn).fill X)
        (Network.shiftHandler 0 1 Hn)
        = Network.EvalCtx.fill (Network.shiftEvalCtx 0 1 ℰn ++
            [.handle (Network.shiftHandler 0 1 Hn)]) X := by
      intro X; rw [Network.EvalCtx.fill_snoc]; rfl
    rw [hE] at hX ⊢
    have h1 := prophecy_of_rootRed_under hWFFn hWFDn _ hX
      (fun ē' => .botVar (Γ := Network.Ty.bot :: Γn) (ē := ē') 0 rfl)
    have h1ty := preservation_prophecy _ _ hWFFn hWFDn h1
    rw [← hE] at h1ty
    have h2 := prophecy_of_procEpsStar hWFFn hWFDn h1ty
      (Network.ProcEpsStar.under_frame (.handle (Network.shiftHandler 0 1 Hn)) hSil)
    simp only [Network.Frame.fill] at h2
    rw [hE] at h2
    exact .head h1 h2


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
theorem proj_handle_redex (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hWFFn : Network.WFEffSigs (projCEffSigs 𝔽))
    {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} (hΓ : Choreo.WFTyCtx Γ)
    {sig : Choreo.CEffSig} {ℰ : Choreo.EvalCtx} {H : Choreo.CHandler} {V : Choreo.Val}
    {T : Choreo.Ty} {ē : EffSet} {r : PName} {Q Q' : Exp}
    (hT : Choreo.TypedC 𝔽 𝔻 Θ Γ (.handle (ℰ.fill (.raise H.eff V)) H) T ē)
    (hStep : Choreo.SteppableAll H.eff.params Γ ℰ) (hSig : sig ∈ 𝔽)
    (hName : sig.name = H.eff.name) (hNB : H.eff ∉ ℰ.boundHandlers)
    (hr : r ∈ pnCExp Γ (.handle (ℰ.fill (.raise H.eff V)) H))
    (hQ : ProjCExp 𝔽 𝔻 r Γ (.handle (ℰ.fill (.raise H.eff V)) H) Q)
    (hQ' : ProjCExp 𝔽 𝔻 r Γ
      (Choreo.substCExp 0
        (.lam (Choreo.substPNamesTy sig.params H.eff.params sig.retType)
          (.handle ((Choreo.shiftEvalCtx 0 1 ℰ).fill (.val (.var ℰ.boundVariables.length)))
            (Choreo.shiftCHandler 0 1 H)))
        (Choreo.substCExp 1 V H.effBody)) Q') :
    (r ∈ H.eff.params.toFinset → ∃ X, Network.ProcRed (projCEffSigs 𝔽) 𝔻n Q .ε X ∧
        ProphecyProcRedStar (projCEffSigs 𝔽) 𝔻n (Θ \ {r}) (projCtx Γ r)
          (projTy T r) (projEffSet ē r) X Q') ∧
    (r ∉ H.eff.params.toFinset →
        ProphecyProcRedStar (projCEffSigs 𝔽) 𝔻n (Θ \ {r}) (projCtx Γ r)
          (projTy T r) (projEffSet ē r) Q Q') := by
  have hWFDn := proj_wfProcDefs hWFF hWFD hDn
  have hQty := proj_type_preservation 𝔽 𝔻 hWFF hWFD hΓ 𝔻n hDn hT r Q hQ
  obtain ⟨t0, ē₀, qs, rs, sig0, hSubT, hSubE, hNdx, hNdr, hNdk, hSig0, hName0, hSigPs, hLen,
    hNodup, hT1, hTk, hIn, hTkPn, hEff, hRet, hm, -, hTT⟩ := Choreo.TypedC.inv_handle hWFF hWFD hΓ hT
  obtain ⟨rfl, hk, hv⟩ := Choreo.TypedC.handle_continuation (Θ := Θ) hWFF hWFD hΓ hSig0
    hName0 hSigPs hLen hNodup hT1 hTk hIn hTkPn hEff hRet hm hTT hSig hName hStep
  subst hSigPs
  obtain ⟨Θ', τ', ē', hCtx, -, -⟩ := Choreo.TypedC.decompose_fill hWFF hWFD hΓ hm
  have hbv : ℰ.boundVariables = [] :=
    Choreo.steppable_ctx_empty_binders 𝔽 𝔻 hWFF hWFD H.eff.params Θ' Γ ℰ _ _ _ _ hCtx hStep
  have hdep : ℰ.depth = 0 := by rw [Choreo.EvalCtx.depth_eq_boundVariables_length, hbv]; rfl
  simp only [hbv, List.length_nil] at hk hQ'
  set retTy := Choreo.substPNamesTy sig.params H.eff.params sig.retType with hretTy
  set cont : Choreo.Val := .lam retTy
    (.handle ((Choreo.shiftEvalCtx 0 1 ℰ).fill (.val (.var 0))) (Choreo.shiftCHandler 0 1 H))
    with hcont
  have hNdRet : Choreo.TyEffNodup retTy := by rw [hTk] at hNdk; exact hNdk.2.1
  have hNdt0 : Choreo.TyEffNodup t0 := by rw [hTk] at hNdk; exact hNdk.2.2
  have hWFsig := hWFF.2 sig hSig
  have hPnRet : pnTy retTy ⊆ H.eff.params.toFinset := by
    rw [hretTy, Choreo.pnTy_substPNames]
    intro x hx
    simp only [Finset.mem_image] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    exact List.mem_toFinset.mpr (Choreo.procsub_in_p _ _ q
      (List.mem_toFinset.mp (hWFsig.2.2.1 hq)) hLen)
  have hPnArg : pnTy H.effVarTy ⊆ H.eff.params.toFinset := by
    rw [hT1, Choreo.pnTy_substPNames]
    intro x hx
    simp only [Finset.mem_image] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    exact List.mem_toFinset.mpr (Choreo.procsub_in_p _ _ q
      (List.mem_toFinset.mp (hWFsig.2.1 hq)) hLen)
  have hPnBody : pnCExp Γ (ℰ.fill (.raise H.eff V)) ⊆ H.eff.params.toFinset :=
    (Choreo.TypedC.pn_subset_pctx hWFF hWFD hm).1
  have hΓ3 : Choreo.WFTyCtx (H.contVarTy :: H.effVarTy :: Γ) := (hΓ.cons hNdx).cons hNdk
  -- the common tail: `⟦M⟧[x := w]` then `[k := ⟦cont⟧]`, each `⇝*` the real projection
  have tail : ∀ {w kval : Network.Val} {E : Exp}, ProjVal 𝔽 𝔻 r Γ V w →
      ProjVal 𝔽 𝔻 r Γ cont kval →
      ProjCExp 𝔽 𝔻 r (H.contVarTy :: H.effVarTy :: Γ) H.effBody E →
      ∃ Q1, RedStarAt (projCEffSigs 𝔽) 𝔻n (Θ \ {r}) (Network.substExp 1 w E) Q1 ∧
        RedStarAt (projCEffSigs 𝔽) 𝔻n (Θ \ {r}) (Network.substExp 0 kval Q1) Q' := by
    intro w kval E hw hkv hE
    obtain ⟨Q1, hQ1, -⟩ := proj_cexp_subst_total 𝔽 𝔻 hWFF hWFD Θ Γ H.effVarTy V r hv w hw
      [H.contVarTy] H.effBody E (by simpa using hE)
    simp only [List.singleton_append, List.length_singleton] at hQ1
    refine ⟨Q1, ?_, ?_⟩
    · simpa using (proj_cexp_subst_redAt hWFF hWFD (𝔽n := projCEffSigs 𝔽) (𝔻n := 𝔻n) (Θ := Θ \ {r}) Θ Γ
        H.effVarTy V r hv w hw [H.contVarTy] H.effBody E (by simpa using hE) Q1
        (by simpa using hQ1))
    · simpa using (proj_cexp_subst_redAt hWFF hWFD (𝔽n := projCEffSigs 𝔽) (𝔻n := 𝔻n) (Θ := Θ \ {r}) Θ Γ
        H.contVarTy cont r hk kval hkv [] (Choreo.substCExp 1 V H.effBody) Q1
        (by simpa using hQ1) Q' (by simpa using hQ'))
  have hkT := fun kval (hkv : ProjVal 𝔽 𝔻 r Γ cont kval) =>
    proj_type_preservation 𝔽 𝔻 hWFF hWFD hΓ 𝔻n hDn hk r _ (.val _ _ _ hkv)
  cases hQ with
  | handle_bot _ _ _ _ hpn => exact absurd hr hpn
  | handle_handler _ _ _ muP hps hpm hpn hh =>
      refine ⟨fun hin => absurd (List.mem_toFinset.mp hin) hps, fun _ => ?_⟩
      -- the handled body has no part at the observer
      have hrB : r ∉ pnCExp Γ (ℰ.fill (.raise H.eff V)) :=
        fun hx => hps (List.mem_toFinset.mp (hPnBody hx))
      have hrV : r ∉ pnVal Γ V := fun hx => hrB ((Choreo.evalCtx_fill_pn Γ ℰ _).2.2
        (by rw [hbv, List.nil_append]; simp [pnCExp, hx]))
      have hw := ProjVal.bot_of_not_mem hv hWFF hWFD hΓ hrV
      obtain ⟨bodyEff, -, hE, -, -, hChain⟩ :=
        outScope_handler_chain hWFF hWFD (Θn := Θ \ {r}) hDn hWFFn hh
      -- the unrolling's continuation is `⟦cont⟧_r`
      have hrH : r ∈ Choreo.pnCHandler Γ H := hpn
      have hΓ' : Choreo.WFTyCtx (retTy :: Γ) := hΓ.cons hNdRet
      obtain ⟨_, _, _, _, -, -, -, -, hBody⟩ := Choreo.TypedC.inv_lam hk
      obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hXcT, -⟩ :=
        Choreo.TypedC.inv_handle hWFF hWFD hΓ' hBody
      have hXc : ProjCExp 𝔽 𝔻 r (retTy :: Γ)
          ((Choreo.shiftEvalCtx 0 1 ℰ).fill (.val (.var 0))) (.val .bot) := by
        refine ProjCExp.bot_of_not_mem hXcT hWFF hWFD hΓ' (fun hx => hps ?_)
        have := (Choreo.TypedC.pn_subset_pctx hWFF hWFD hXcT).1 hx
        rw [Choreo.shiftCHandler_eff] at this
        exact List.mem_toFinset.mp this
      have hhs := ProjHandlerOutOfScope.shift (Γ := Γ) [retTy] [] (by simpa using hh)
      simp only [List.nil_append, List.length_nil, List.length_singleton] at hhs
      have hsh := Choreo.pnCHandler_shift [retTy] Γ H []
      simp only [List.nil_append, List.length_nil, List.length_singleton,
        List.singleton_append] at hsh
      have hB : ProjCExp 𝔽 𝔻 r (retTy :: Γ)
          (.handle ((Choreo.shiftEvalCtx 0 1 ℰ).fill (.val (.var 0)))
            (Choreo.shiftCHandler 0 1 H))
          (Network.shiftExp 0 1 Q) :=
        .handle_handler _ _ _ _ (by rw [Choreo.shiftCHandler_eff]; exact hps)
          ((ProjCExp.eq_bot_iff hXc).mp rfl)
          (by rw [hsh]; exact hrH) hhs
      have hkv : ProjVal 𝔽 𝔻 r Γ cont (.lam .bot (Network.shiftExp 0 1 Q)) := by
        have hb2 : projTy retTy r = .bot :=
          projTy_bot_of_not_mem (fun hx => hps (List.mem_toFinset.mp (hPnRet hx)))
        have := ProjVal.lam_in _ retTy _ _ (Or.inr (by
          simp only [pnCExp, Finset.mem_union, hsh]; exact Or.inr hrH)) hB
        rwa [hb2] at this
      obtain ⟨Q1, hZ, hK⟩ := tail hw hkv hE
      -- type the effect clause at `x := ⊥` and the continuation
      have hEty := proj_type_preservation 𝔽 𝔻 hWFF hWFD hΓ3 𝔻n hDn hEff r bodyEff hE
      have hEty' := Network.TypedN.mono_pctx _ _ _ (Θ \ {r}) _ _ _ _ hEty
        (Finset.sdiff_subset_sdiff hTkPn (Finset.Subset.refl _))
      simp only [projCtx, List.map_cons,
        projTy_bot_of_not_mem (fun hx => hps (List.mem_toFinset.mp (hPnArg hx)))] at hEty'
      have hZty := Network.TypedN.subst_general _ _ _ [projTy H.contVarTy r]
        (projCtx Γ r) bodyEff .bot _ .bot _ ∅ (by simpa [projCtx] using hEty')
        (TypedN.bot _ _)
      simp only [List.singleton_append, List.length_singleton] at hZty
      have hKty := hkT _ hkv
      have c2 := prophecy_sub_star (Γ₁ := []) hWFDn hKty
        (by simpa [projCtx] using hZ _ _ _ (by simpa [projCtx] using hZty))
      simp only [List.nil_append, List.length_nil] at c2
      have hQ1ty := preservation_prophecy_star hWFFn hWFDn
        (hZ _ _ _ (by simpa [projCtx] using hZty)) (by simpa [projCtx] using hZty)
      have c3 := hK _ _ _ (Network.TypedN.subst _ _ _ _ _ _ _ _ _ hQ1ty hKty)
      have hNdT := (Choreo.well_typed_tyEffNodup_effSetNodup hWFF hWFD hT hΓ).1
      have c23 := ProphecyProcRedStar.sub hWFFn hWFDn (projTy_tySub Θ r hSubT hNdt0 hNdT)
        (projEffSet_sub Θ r hSubE hSubE.2.2) (c2.trans c3)
      exact (hChain _ _ _ hQty).trans c23
  | handle_in _ _ _ PR Hn hps hPR hh =>
      refine ⟨fun _ => ?_, fun hn => absurd (List.mem_toFinset.mpr hps) hn⟩
      -- `r` is steppable in `ℰ`, so the handled body projects to `ℰ[raise …]`
      have hStp := (hStep r hps)
      obtain ⟨ℰn, hbh, hAll⟩ := proj_evalCtx hWFF hWFD (projCEffSigs 𝔽) 𝔻n hWFDn hΓ hm hStp hPR
      obtain ⟨nf, hnf, hInn, -⟩ := hAll _ _ _ _ _ hm hPR
      rw [hbv, List.nil_append] at hnf hInn
      rw [hdep, Network.shiftExp_zero] at hInn
      have hrEff : r ∈ Choreo.pnEff H.eff := by simpa [Choreo.pnEff] using hps
      have hPReq := hInn (by simp [pnCExp, hrEff])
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
      have hbh' : e' ∉ ℰn.boundHandlers := by
        rw [hbh]; intro hmem
        obtain ⟨e'', he'', hproj''⟩ := mem_projEffSet_iff.mp hmem
        exact hNB (projEffect_injective hproj'' hEff' ▸ he'')
      set Hn : Network.Handler := .mk e' (projTy H.effVarTy r) (projTy H.contVarTy r) bodyEff
        (projTy H.retVarTy r) bodyRet with hnh
      have hRed := Network.ProcRed.pHandle (𝔽 := projCEffSigs 𝔽) (𝔻 := 𝔻n) ℰn Hn w
        (projCEffSigAt sig i) hbh' hSigN hNameN
      obtain ⟨τ0, ē0, hSub0, hESub0, hZty, hKty⟩ := Network.TypedN.pHandle_continuation (projCEffSigs 𝔽)
        𝔻n hWFFn hWFDn (Θ \ {r}) (projCtx Γ r) ℰn Hn w (projCEffSigAt sig i)
        (projTy T r) (projEffSet ē r) hQty hbh' hSigN hNameN
      -- the network continuation's annotation is the projected resumed type
      have hAnnot : projTy retTy r = Network.substPNamesTy (projCEffSigAt sig i).params
          Hn.eff.params (projCEffSigAt sig i).retType := by
        simp only [projCEffSigAt, hnh, Network.Handler.eff]
        rw [he']
        have hq0 : sig.params[i]? = some (sig.params.getD i "") := by
          simp [List.getD_eq_getElem?_getD, hlt]
        have hr' : H.eff.params[i]? = some r := by
          rw [List.getElem?_eq_getElem hilt]; simpa using hir
        exact projTy_substPNames hWFsig.1 hNodup hLen hq0 hr' hWFsig.2.2.1 hWFsig.2.2.2.2
      obtain ⟨kval, hkv, hKred⟩ := proj_handle_cont_in hWFF hWFD (Θn := Θ \ {r}) hΓ hDn hWFFn hbv hm hk
        hPnRet hNdRet hStp hps hPR hh hAnnot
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
        ((c1.trans c2).trans c3)⟩


/-- The two ways a `let` projects. -/
theorem proj_letIn_shape {Γ : Choreo.TyCtx} {r : PName} {T : Choreo.Ty} {M1 M2 : CExp}
    {P : Exp} (h : ProjCExp 𝔽 𝔻 r Γ (.letIn T M1 M2) P) :
    (∃ P1 P2, P = .app (.val (.lam (projTy T r) P2)) P1 ∧
        ProjCExp 𝔽 𝔻 r Γ M1 P1 ∧
        ProjCExp 𝔽 𝔻 r (T :: Γ) M2 P2 ∧
        (r ∈ pnTy T ∨ r ∈ pnCExp Γ M1)) ∨
      (¬(r ∈ pnTy T ∨ r ∈ pnCExp Γ M1) ∧
        ProjCExp 𝔽 𝔻 r (T :: Γ) M2 (Network.shiftExp 0 1 P)) := by
  cases h with
  | letIn_in _ _ _ _ P1 P2 hp h1 h2 => exact Or.inl ⟨P1, P2, rfl, h1, h2, hp⟩
  | letIn_obs _ _ _ _ P2 hp h2 => exact Or.inr ⟨hp, h2⟩

end Redex
end Choreff

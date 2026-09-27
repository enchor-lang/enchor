import Choreff.Bisim.Global
import Choreff.Deriv.EraseProj

/-!
# Tight handler annotations

Branch `handler-tight`.  A handler's continuation annotation `tk = T' →_{rs} ē₀ t` can
mention a process `r` that has no part in the handler: not a parameter, and in neither
clause except through `k` itself (e.g. `r` occurs only in the handle's result type `t`,
by subsumption).  `pn` counts `pnTy tk`, so such an `r` counts as a participant with
nothing to do — the handler analogue of a slack `let` annotation.

As for `let`, the fix is to *re-tighten*: erase `r` from `tk` (`eraseH`).  This file:
the erased handler is typed at the same type (`handle_erase_typed`).  The order matters:
first narrow `k`'s type (then `r` is gone from the clauses), then strengthen them.
-/

namespace Choreff.Choreo

-- ─── Changing one context entry's type ───────────────────────────────────────

-- Replacing one context entry's type changes `pn` by at most that type's names.
mutual
theorem pnVal_ctx_repl (T T' : Ty) (Γ : TyCtx) : ∀ (Δ : TyCtx) (V : Val),
    pnVal (Δ ++ T' :: Γ) V ⊆ pnVal (Δ ++ T :: Γ) V ∪ pnTy T'
  | Δ, .var i => by
      simp only [pnVal]
      rcases Nat.lt_trichotomy i Δ.length with h | rfl | h
      · rw [List.getElem?_append_left h, List.getElem?_append_left h]
        exact Finset.subset_union_left
      · rw [List.getElem?_append_right (le_refl _), List.getElem?_append_right (le_refl _)]
        simp
      · have hle : Δ.length ≤ i := le_of_lt h
        rw [List.getElem?_append_right hle, List.getElem?_append_right hle]
        obtain ⟨n, hn⟩ : ∃ n, i - Δ.length = n + 1 := ⟨i - Δ.length - 1, by omega⟩
        rw [hn]; simp only [List.getElem?_cons_succ]; exact Finset.subset_union_left
  | Δ, .lam t b => by
      have hb := pnChoreo_ctx_repl T T' Γ (t :: Δ) b
      simp only [List.cons_append] at hb
      simp only [pnVal]
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (Or.inl hx)
      · rcases Finset.mem_union.mp (hb hx) with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
  | _, .com _ _ => by simp [pnVal]
  | _, .const _ _ => by simp [pnVal]

theorem pnCHandler_ctx_repl (T T' : Ty) (Γ : TyCtx) : ∀ (Δ : TyCtx) (h : CHandler),
    pnCHandler (Δ ++ T' :: Γ) h ⊆ pnCHandler (Δ ++ T :: Γ) h ∪ pnTy T'
  | Δ, .mk eff tx tk be tr br => by
      have h1 := pnChoreo_ctx_repl T T' Γ (tk :: tx :: Δ) be
      have h2 := pnChoreo_ctx_repl T T' Γ (tr :: Δ) br
      simp only [List.cons_append] at h1 h2
      simp only [pnCHandler]
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
      · rcases Finset.mem_union.mp (h1 hx) with h | h
        · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
        · exact Or.inr h
      · exact Or.inl (Or.inl (Or.inr hx))
      · rcases Finset.mem_union.mp (h2 hx) with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h

theorem pnChoreo_ctx_repl (T T' : Ty) (Γ : TyCtx) : ∀ (Δ : TyCtx) (M : Choreo),
    pnChoreo (Δ ++ T' :: Γ) M ⊆ pnChoreo (Δ ++ T :: Γ) M ∪ pnTy T'
  | Δ, .val v => by simp only [pnChoreo]; exact pnVal_ctx_repl T T' Γ Δ v
  | Δ, .app v m => by
      have h1 := pnVal_ctx_repl T T' Γ Δ v
      have h2 := pnChoreo_ctx_repl T T' Γ Δ m
      simp only [pnChoreo]
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · rcases Finset.mem_union.mp (h1 hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (h2 hx) with h | h <;> tauto
  | Δ, .letIn t m1 m2 => by
      have h1 := pnChoreo_ctx_repl T T' Γ Δ m1
      have h2 := pnChoreo_ctx_repl T T' Γ (t :: Δ) m2
      simp only [List.cons_append] at h2
      simp only [pnChoreo]
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · tauto
      · rcases Finset.mem_union.mp (h1 hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (h2 hx) with h | h <;> tauto
  | Δ, .ite p m m1 m2 => by
      have h0 := pnChoreo_ctx_repl T T' Γ Δ m
      have h1 := pnChoreo_ctx_repl T T' Γ Δ m1
      have h2 := pnChoreo_ctx_repl T T' Γ Δ m2
      simp only [pnChoreo]
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with ((hx | hx) | hx) | hx
      · tauto
      · rcases Finset.mem_union.mp (h0 hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (h1 hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (h2 hx) with h | h <;> tauto
  | Δ, .select p q l m => by
      have h0 := pnChoreo_ctx_repl T T' Γ Δ m
      simp only [pnChoreo]
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · tauto
      · rcases Finset.mem_union.mp (h0 hx) with h | h <;> tauto
  | Δ, .handle m h => by
      have h0 := pnChoreo_ctx_repl T T' Γ Δ m
      have h1 := pnCHandler_ctx_repl T T' Γ Δ h
      simp only [pnChoreo]
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · rcases Finset.mem_union.mp (h0 hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (h1 hx) with h | h <;> tauto
  | Δ, .raise eff v => by
      have h1 := pnVal_ctx_repl T T' Γ Δ v
      simp only [pnChoreo]
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · tauto
      · rcases Finset.mem_union.mp (h1 hx) with h | h <;> tauto
  | _, .call _ _ => by simp [pnChoreo]
end

-- ─── Erasing a process from a handler's continuation annotation ──────────────

/-- The handler with its continuation annotation replaced. -/
def CHandler.withCont : CHandler → Ty → CHandler
  | .mk e tx _ be tr br, tk' => .mk e tx tk' be tr br

/-- Erase `r` from the continuation annotation. -/
def eraseH (r : PName) (h : CHandler) : CHandler := h.withCont (eraseP r h.contVarTy)

/-- `r` has no part in the handler: not a parameter, and in neither clause except
through the continuation `k` (the effect clause is measured with `k` at `tx`, whose
names are the parameters'). -/
def HSlack (Γ : TyCtx) (r : PName) (h : CHandler) : Prop :=
  r ∉ h.eff.params ∧ r ∉ pnChoreo (h.effVarTy :: h.effVarTy :: Γ) h.effBody ∧
    r ∉ pnChoreo (h.retVarTy :: Γ) h.retBody

section Erase

variable {F : List CEffSig} {D : List CProcDef}

/-- **The erased handler is typed**, at the same type and row. -/
theorem handle_erase_typed (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    {Θ : PCtx} {Γ : TyCtx} (hΓ : ∀ t ∈ Γ, TyEffNodup t) {m : Choreo} {h : CHandler}
    {T : Ty} {ē : List Effect} {r : PName}
    (hT : TypedC F D Θ Γ (.handle m h) T ē) (hs : HSlack Γ r h) :
    TypedC F D Θ Γ (.handle m (eraseH r h)) T ē := by
  obtain ⟨t, ē₀, qs, rs, sig, hSubT, hSubE, hNdTx, hNdTr, hNdTk, hSigMem, hSigName, hSigPs,
    hLen, hNodup, hTx, hTk, hIn, hTkPn, hEffB, hRetB, hBody⟩ := lem_inv_handle hWFF hWFD hΓ hT
  obtain ⟨hrP, hrE, hrR⟩ := hs
  cases h with
  | mk e tx tk be tr br =>
  simp only [CHandler.eff, CHandler.effVarTy, CHandler.contVarTy, CHandler.effBody,
    CHandler.retVarTy, CHandler.retBody] at *
  set T' := substPNamesTy qs e.params sig.retType with hT'
  obtain ⟨-, -, hRetSub, -⟩ := hWFF.2 sig hSigMem
  have hPnT' : pnTy T' ⊆ e.params.toFinset :=
    lem_procsub_in_ty qs e.params sig.retType hLen (hSigPs ▸ hRetSub)
  have hrT' : r ∉ pnTy T' := fun h => hrP (List.mem_toFinset.mp (hPnT' h))
  have hmPn := lem_pn_in_pctx hWFF hWFD hBody
  have hrm : r ∉ pnChoreo Γ m := fun h => hrP (List.mem_toFinset.mp (hmPn.1 h))
  have hrtr : r ∉ pnTy tr := fun h => hrP (List.mem_toFinset.mp (hmPn.2.1 h))
  have hAt : Avoid r t := avoid_of_typed hWFF hWFD hRetB hrR
  have hAk : Avoid r tk := by
    rw [hTk]
    refine ⟨?_, by simpa [pnTy_inner] using hAt.2⟩
    simp only [pnTy_dom, Finset.mem_union, not_or]
    exact ⟨hrT', hAt.1⟩
  have hSubk : TySub (pnTy tk) (eraseP r tk) tk := eraseP_sub hAk (Finset.Subset.refl _) hNdTk
  have hPnk' : pnTy (eraseP r tk) = (pnTy tk).erase r := pnTy_eraseP hAk
  have hrk' : r ∉ pnTy (eraseP r tk) := by rw [hPnk']; simp
  -- the effect clause: narrow `k`, then `r` is gone, then strengthen
  have hE1 := TypedC.narrowCtx hWFF hWFD hEffB
    (Γ' := eraseP r tk :: tx :: Γ) (.cons (Or.inr hSubk) (CtxSub.refl _))
  have hrE' : r ∉ pnChoreo (eraseP r tk :: tx :: Γ) be := by
    intro hx
    rcases Finset.mem_union.mp (pnChoreo_ctx_repl tx (eraseP r tk) (tx :: Γ) [] be hx) with h | h
    · exact hrE h
    · exact hrk' h
  have hE2 := strengthen hWFF hWFD hE1 hrE'
  have hR2 := strengthen hWFF hWFD hRetB hrR
  have hB2 := strengthen hWFF hWFD hBody hrm
  rw [Finset.erase_eq_of_notMem (fun h => hrP (List.mem_toFinset.mp h)),
    eraseP_of_not_mem hrtr] at hB2
  have hRowB : eraseRow r (e :: ē₀) = e :: eraseRow r ē₀ := by
    simp [eraseRow, List.filter_cons, hrP]
  rw [hRowB] at hB2
  rw [← hPnk'] at hE2 hR2
  -- the erased annotation, unfolded
  have hTk' : eraseP r tk = .arrow T' ((rs ++ lostNames r ē₀).filter (· ≠ r)) (eraseRow r ē₀)
      (eraseP r t) := by rw [hTk]; rfl
  have hIn' : e.params.toFinset ⊆ pnTy (eraseP r tk) := by
    rw [hPnk']; intro x hx
    exact Finset.mem_erase.mpr ⟨fun h => hrP (h ▸ List.mem_toFinset.mp hx), hIn hx⟩
  have hTkPn' : pnTy (eraseP r tk) ⊆ Θ := by rw [hPnk']; exact (Finset.erase_subset _ _).trans hTkPn
  have hH : TypedC F D Θ Γ (.handle m (eraseH r (.mk e tx tk be tr br))) (eraseP r t)
      (eraseRow r ē₀) :=
    .handle Θ Γ m (eraseH r (.mk e tx tk be tr br)) (eraseP r t) (eraseRow r ē₀) qs
      ((rs ++ lostNames r ē₀).filter (· ≠ r)) sig hSigMem hSigName hSigPs hLen hNodup hTx hTk'
      hIn' hTkPn' hE2 hR2 hB2
  -- subsume back to the old type and row
  have hPnTk : pnTy tk ⊆ Θ := hTkPn
  have hPnt : pnTy t ⊆ Θ := fun x hx => hPnTk (by rw [hTk]; simp only [pnTy, Finset.mem_union]; tauto)
  have hNdt : TyEffNodup t := by rw [hTk] at hNdTk; exact hNdTk.2.2
  exact .sub _ _ _ _ _ _ _ hH (TySub.trans _ _ _ (eraseP_sub hAt hPnt hNdt) hSubT)
    ⟨hSubE.1, (eraseRow_sub r ē₀).trans hSubE.2.1, hSubE.2.2⟩

end Erase

end Choreff.Choreo

-- ─── Erasure is invisible at a process sharing no effect with `r` ────────────

namespace Choreff

open Choreo (CtxAgree pnTy pnChoreo pnCHandler)

theorem Choreo.eraseP_eq_deriv (q : PName) : ∀ T : Choreo.Ty,
    Deriv.EraseProj.eraseP q T = Choreo.eraseP q T
  | .baseat _ _ => rfl
  | .arrow t ps ē t' => by
      simp only [Deriv.EraseProj.eraseP, Choreo.eraseP, Choreo.eraseP_eq_deriv q t']
      rfl

/-- `projTy_eraseP` (branch `derivation-combos`) for `Choreo.eraseP`. -/
theorem projTy_eraseP_noShared {q r : PName} (hqr : q ≠ r) (T : Choreo.Ty)
    (h : Deriv.EraseProj.NoShared q r T) : projTy (Choreo.eraseP q T) r = projTy T r := by
  rw [← Choreo.eraseP_eq_deriv]; exact Deriv.EraseProj.projTy_eraseP hqr T h

section HandlerErase

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D}

/-- **Erasing `r` from a handler's continuation annotation does not change any other
process's projection**, provided no effect of the annotation mentions both. -/
theorem proj_handle_erase_other {s r : PName} (hrs : r ≠ s) {Γ : Choreo.TyCtx}
    {m : Choreo.Choreo} {h : Choreo.CHandler}
    (hNS : Deriv.EraseProj.NoShared r s h.contVarTy) {P : Network.Proc}
    (hP : ProjChoreo F D hWFF hWFD s Γ (.handle m h) P) :
    ProjChoreo F D hWFF hWFD s Γ (.handle m (Choreo.eraseH r h)) P := by
  cases h with
  | mk e tx tk be tr br =>
  simp only [Choreo.CHandler.contVarTy] at hNS
  have hk : projTy (Choreo.eraseP r tk) s = projTy tk s := projTy_eraseP_noShared hrs tk hNS
  have hmem : s ∈ pnTy (Choreo.eraseP r tk) ↔ s ∈ pnTy tk :=
    Choreo.mem_pnTy_eraseP_iff (Ne.symm hrs) tk
  have a : CtxAgree s (tk :: tx :: Γ) (Choreo.eraseP r tk :: tx :: Γ) :=
    List.Forall₂.cons hmem.symm (Choreo.CtxAgree.refl s _)
  have hpnH : s ∈ pnCHandler Γ (Choreo.eraseH r (.mk e tx tk be tr br)) ↔
      s ∈ pnCHandler Γ (.mk e tx tk be tr br) := by
    show s ∈ pnCHandler Γ (.mk e tx (Choreo.eraseP r tk) be tr br) ↔ _
    simp only [pnCHandler, Finset.mem_union, hmem, Choreo.pnChoreo_agree be a]
  cases hP with
  | handle_in _ _ _ PM nh hps hM hh =>
      cases hh with
      | mk _ _ _ _ _ _ _ eff' bodyEff bodyRet hE hBe hBr =>
        have hh' := ProjHandlerInScope.mk (F := F) (D := D) (hWFF := hWFF) (hWFD := hWFD) (p := s)
          Γ e tx (Choreo.eraseP r tk) tr be br eff' bodyEff bodyRet hE (ProjChoreo.agree a hBe) hBr
        rw [hk] at hh'
        exact .handle_in _ _ _ _ _ hps hM hh'
  | handle_handler _ _ _ PM fixProc hps hpn hM hh =>
      cases hh with
      | mk _ _ _ _ _ _ _ bodyEff bodyRet merged hBe hBr hMerge =>
        have hh' := ProjHandlerOutOfScope.mk (F := F) (D := D) (hWFF := hWFF) (hWFD := hWFD) (p := s)
          Γ e tx (Choreo.eraseP r tk) tr be br bodyEff bodyRet merged (ProjChoreo.agree a hBe) hBr
          hMerge
        rw [hk] at hh'
        exact .handle_handler _ _ _ _ _ hps
          (by simp only [Finset.mem_union] at hpn ⊢; rw [hpnH]; exact hpn) hM hh'
  | handle_bot _ _ _ hps hpn =>
      exact .handle_bot _ _ _ hps (by simp only [Finset.mem_union] at hpn ⊢; rw [hpnH]; exact hpn)

end HandlerErase

end Choreff

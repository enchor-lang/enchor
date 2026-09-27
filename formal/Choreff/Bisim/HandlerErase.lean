import Choreff.Bisim.Transport

/-!
# Erasing a slack process from a handler's continuation annotation

Branch `handler-tight`.  A handler's continuation annotation `tk = T' →_{rs} ē₀ t` can
mention a process `r` that has no part in the handler (`Choreo.HSlack`): not a parameter,
and in neither clause except through `k` itself.  `pn` counts `pnTy tk`, so such an `r`
counts as a participant with nothing to do — the handler analogue of a slack `let`
annotation.  The fix is to *re-tighten*: erase `r` from `tk` (`eraseH`), which keeps the
typing (`handle_erase_typed`).  The order matters: first narrow `k`'s type (then `r` is
gone from the clauses), then strengthen them.
-/

namespace Choreff.Choreo

-- ─── `pn` only reads which context entries mention the process ─────────────

theorem CtxAgree.get {r : PName} : ∀ {Γ Γ' : TyCtx}, CtxAgree r Γ Γ' → ∀ {i : Nat} {T : Ty},
    Γ[i]? = some T → ∃ T', Γ'[i]? = some T' ∧ (r ∈ pnTy T ↔ r ∈ pnTy T')
  | [], [], .nil, _, _, h => by simp at h
  | _ :: _, _ :: _, .cons ha _, 0, _, h => by simp at h; subst h; exact ⟨_, rfl, ha⟩
  | _ :: _, _ :: _, .cons _ hr, i + 1, _, h => CtxAgree.get hr (by simpa using h)

mutual
  theorem pnVal_agree {r : PName} : ∀ {Γ Γ' : TyCtx} (V : Val), CtxAgree r Γ Γ' →
      (r ∈ pnVal Γ V ↔ r ∈ pnVal Γ' V)
    | _, _, .var x, h => by rw [pnVal_var_eq, pnVal_var_eq]; exact h.lookup x
    | _, _, .lam t b, h => by
        simp only [pnVal, Finset.mem_union]
        rw [pnChoreo_agree b (List.Forall₂.cons Iff.rfl h)]
    | _, _, .com _ _, _ => Iff.rfl
    | _, _, .const _ _, _ => Iff.rfl

  theorem pnChoreo_agree {r : PName} : ∀ {Γ Γ' : TyCtx} (M : Choreo), CtxAgree r Γ Γ' →
      (r ∈ pnChoreo Γ M ↔ r ∈ pnChoreo Γ' M)
    | _, _, .val v, h => pnVal_agree v h
    | _, _, .app v m, h => by
        simp only [pnChoreo, Finset.mem_union]; rw [pnVal_agree v h, pnChoreo_agree m h]
    | _, _, .letIn t m1 m2, h => by
        simp only [pnChoreo, Finset.mem_union]
        rw [pnChoreo_agree m1 h, pnChoreo_agree m2 (List.Forall₂.cons Iff.rfl h)]
    | _, _, .ite _ m m1 m2, h => by
        simp only [pnChoreo, Finset.mem_union]
        rw [pnChoreo_agree m h, pnChoreo_agree m1 h, pnChoreo_agree m2 h]
    | _, _, .select _ _ _ m, h => by
        simp only [pnChoreo, Finset.mem_union]; rw [pnChoreo_agree m h]
    | _, _, .handle m hd, h => by
        simp only [pnChoreo, Finset.mem_union]; rw [pnChoreo_agree m h, pnCHandler_agree hd h]
    | _, _, .raise _ v, h => by
        simp only [pnChoreo, Finset.mem_union]; rw [pnVal_agree v h]
    | _, _, .call _ _, _ => Iff.rfl

  theorem pnCHandler_agree {r : PName} : ∀ {Γ Γ' : TyCtx} (hd : CHandler), CtxAgree r Γ Γ' →
      (r ∈ pnCHandler Γ hd ↔ r ∈ pnCHandler Γ' hd)
    | _, _, .mk _ tx tk be tr br, h => by
        simp only [pnCHandler, Finset.mem_union]
        rw [pnChoreo_agree be (List.Forall₂.cons Iff.rfl (List.Forall₂.cons Iff.rfl h)),
          pnChoreo_agree br (List.Forall₂.cons Iff.rfl h)]
end

section Narrow

variable {F : List CEffSig} {D : List CProcDef}

/-- **Choreo narrowing**: typing survives a pointwise-narrower context. -/
theorem TypedC.narrowCtx (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    {Θ : PCtx} {Γ : TyCtx} {M : Choreo} {T : Ty} {ē : List Effect}
    (hM : TypedC F D Θ Γ M T ē) : ∀ {Γ' : TyCtx}, CtxSub Γ' Γ → TypedC F D Θ Γ' M T ē := by
  induction hM with
  | com Θ Γ q r α hq hr => intro Γ' _; exact .com _ _ q r α hq hr
  | sel Θ Γ q r l m t ē hq hr hm ih => intro Γ' hs; exact .sel _ _ q r l _ t ē hq hr (ih hs)
  | var Θ Γ x t hl hpn =>
      intro Γ' hs
      obtain ⟨a, ha, hat⟩ := hs.lookup hl
      rcases hat with rfl | hsub
      · exact .var _ _ x a ha hpn
      · exact .sub _ _ _ a t [] [] (.var _ _ x a ha
          (Finset.Subset.trans (lem_pn_subset_ty_sub _ _ hsub) hpn))
          (TySub.rebase hsub hpn) ⟨by simp [pnEffRow], List.Subset.refl _, by simp [EffRowNodup]⟩
  | const Θ Γ c q hq => intro Γ' _; exact .const _ _ c q hq
  | abs Θ Γ t t' ps ē body hBody hNodup hPn ih =>
      intro Γ' hs; exact .abs _ _ t t' ps ē _ (ih (.cons (Or.inl rfl) hs)) hNodup hPn
  | app Θ Γ v m t t' ps ē hv hm ihv ihm =>
      intro Γ' hs; exact .app _ _ _ _ t t' ps ē (ihv hs) (ihm hs)
  | ite Θ Γ m m1 m2 q t ē hq hm hm1 hm2 ihm ih1 ih2 =>
      intro Γ' hs; exact .ite _ _ _ _ _ q t ē hq (ihm hs) (ih1 hs) (ih2 hs)
  | letIn Θ Γ t1 t2 m1 m2 ē ht hm1 hm2 ih1 ih2 =>
      intro Γ' hs; exact .letIn _ _ t1 t2 _ _ ē ht (ih1 hs) (ih2 (.cons (Or.inl rfl) hs))
  | call Θ Γ f ps qs t ē body hDef hLen hNodup hPn =>
      intro Γ' _; exact .call _ _ f ps qs t ē body hDef hLen hNodup hPn
  | handle Θ Γ m h t ē qs rs sig hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn hEff hRet hm
      ihEff ihRet ihm =>
      intro Γ' hs
      exact .handle _ _ _ h t ē qs rs sig hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn
        (ihEff (.cons (Or.inl rfl) (.cons (Or.inl rfl) hs))) (ihRet (.cons (Or.inl rfl) hs))
        (ihm hs)
  | raise Θ Γ sig eff v hSig hName hLen hNodup hPs hV ihV =>
      intro Γ' hs; exact .raise _ _ sig eff _ hSig hName hLen hNodup hPs (ihV hs)
  | sub Θ Γ m t₁ t₂ ē₁ ē₂ hm hts hes ih =>
      intro Γ' hs; exact .sub _ _ _ _ _ _ _ (ih hs) hts hes

end Narrow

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

/-- What a slack handler gives: `r` is not in the handled body, not in the two binder
types, and avoids the continuation annotation (so erasing it removes `r`). -/
theorem handle_slack_facts (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    {Θ : PCtx} {Γ : TyCtx} (hΓ : ∀ t ∈ Γ, TyEffNodup t) {m : Choreo} {h : CHandler}
    {T : Ty} {ē : List Effect} {r : PName}
    (hT : TypedC F D Θ Γ (.handle m h) T ē) (hs : HSlack Γ r h) :
    r ∉ pnChoreo Γ m ∧ r ∉ pnTy h.effVarTy ∧ r ∉ pnTy h.retVarTy ∧ Avoid r h.contVarTy := by
  obtain ⟨t, ē₀, qs, rs, sig, -, -, -, -, -, hSigMem, -, hSigPs,
    hLen, -, hTx, hTk, -, -, -, hRetB, hBody⟩ := lem_inv_handle hWFF hWFD hΓ hT
  obtain ⟨hrP, -, hrR⟩ := hs
  cases h with
  | mk e tx tk be tr br =>
  simp only [CHandler.eff, CHandler.effVarTy, CHandler.contVarTy, CHandler.effBody,
    CHandler.retVarTy, CHandler.retBody] at *
  obtain ⟨-, hArgSub, hRetSub, -⟩ := hWFF.2 sig hSigMem
  have hPnT' : pnTy (substPNamesTy qs e.params sig.retType) ⊆ e.params.toFinset :=
    lem_procsub_in_ty qs e.params sig.retType hLen (hSigPs ▸ hRetSub)
  have hPnTx : pnTy (substPNamesTy qs e.params sig.argType) ⊆ e.params.toFinset :=
    lem_procsub_in_ty qs e.params sig.argType hLen (hSigPs ▸ hArgSub)
  have hmPn := lem_pn_in_pctx hWFF hWFD hBody
  have hAt : Avoid r t := avoid_of_typed hWFF hWFD hRetB hrR
  refine ⟨fun h => hrP (List.mem_toFinset.mp (hmPn.1 h)),
    fun h => hrP (List.mem_toFinset.mp (hPnTx (hTx ▸ h))),
    fun h => hrP (List.mem_toFinset.mp (hmPn.2.1 h)), ?_⟩
  rw [hTk]
  refine ⟨?_, by simpa [pnTy_inner] using hAt.2⟩
  simp only [pnTy_dom, Finset.mem_union, not_or]
  exact ⟨fun h => hrP (List.mem_toFinset.mp (hPnT' h)), hAt.1⟩

end Erase

theorem eraseH_contVarTy (r : PName) (h : CHandler) :
    (eraseH r h).contVarTy = eraseP r h.contVarTy := by cases h; rfl

theorem HSlack_eraseH {Γ : TyCtx} {s : PName} (r : PName) (h : CHandler) :
    HSlack Γ s (eraseH r h) ↔ HSlack Γ s h := by cases h; exact Iff.rfl

/-- At another process, the erased handler mentions it exactly when the old one did. -/
theorem pnCHandler_eraseH_iff {Γ : TyCtx} {r s : PName} (hsr : s ≠ r) (h : CHandler) :
    s ∈ pnCHandler Γ (eraseH r h) ↔ s ∈ pnCHandler Γ h := by
  cases h with
  | mk e tx tk be tr br =>
  have hmem : s ∈ pnTy (eraseP r tk) ↔ s ∈ pnTy tk := mem_pnTy_eraseP_iff hsr tk
  have a : CtxAgree s (tk :: tx :: Γ) (eraseP r tk :: tx :: Γ) :=
    List.Forall₂.cons hmem.symm (CtxAgree.refl s _)
  show s ∈ pnCHandler Γ (.mk e tx (eraseP r tk) be tr br) ↔ _
  simp only [pnCHandler, Finset.mem_union, hmem, pnChoreo_agree be a]

theorem pnCHandler_eraseH_sub {Γ : TyCtx} (r : PName) (h : CHandler) :
    pnCHandler Γ (eraseH r h) ⊆ pnCHandler Γ h := by
  intro x hx
  by_cases hxr : x = r
  · subst hxr
    cases h with
    | mk e tx tk be tr br =>
    have hb := pnChoreo_ctx_repl tk (eraseP x tk) (tx :: Γ) [] be
    simp only [List.nil_append] at hb
    change x ∈ pnCHandler Γ (.mk e tx (eraseP x tk) be tr br) at hx
    simp only [pnCHandler, Finset.mem_union] at hx ⊢
    rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
    · tauto
    · tauto
    · exact Or.inl (Or.inl (Or.inl (Or.inr (pnTy_eraseP_sub x tk hx))))
    · rcases Finset.mem_union.mp (hb hx) with h | h
      · tauto
      · exact Or.inl (Or.inl (Or.inl (Or.inr (pnTy_eraseP_sub x tk h))))
    · tauto
    · tauto
  · exact (pnCHandler_eraseH_iff hxr h).mp hx

/-- After erasing a slack `r`, the handler does not mention `r` at all. -/
theorem pnCHandler_eraseH_not_mem {Γ : TyCtx} {r : PName} {h : CHandler}
    (hs : HSlack Γ r h) (hx : r ∉ pnTy h.effVarTy) (hr : r ∉ pnTy h.retVarTy)
    (hA : Avoid r h.contVarTy) : r ∉ pnCHandler Γ (eraseH r h) := by
  obtain ⟨hrP, hrE, hrR⟩ := hs
  cases h with
  | mk e tx tk be tr br =>
  simp only [CHandler.eff, CHandler.effVarTy, CHandler.contVarTy, CHandler.effBody,
    CHandler.retVarTy, CHandler.retBody] at *
  have hk : r ∉ pnTy (eraseP r tk) := by rw [pnTy_eraseP hA]; simp
  change r ∉ pnCHandler Γ (.mk e tx (eraseP r tk) be tr br)
  simp only [pnCHandler, pnEff, Finset.mem_union, not_or]
  refine ⟨⟨⟨⟨⟨fun h => hrP (List.mem_toFinset.mp h), hx⟩, hk⟩, ?_⟩, hr⟩, hrR⟩
  intro hb
  rcases Finset.mem_union.mp (pnChoreo_ctx_repl tx (eraseP r tk) (tx :: Γ) [] be hb) with h | h
  · exact hrE h
  · exact hk h


end Choreff.Choreo

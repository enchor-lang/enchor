import Choreff.Choreo.Semantics
import Choreff.Choreo.Typing.Inversion

/-!
# Typing implies tightness

Typed terms are spine-tight (`TypedC.spineTight`).
-/

namespace Choreff.Choreo

-- Replacing one context entry's type changes `pn` by at most that type's names.
mutual
theorem pnVal_ctx_repl (T τ' : Ty) (Γ : TyCtx) : ∀ (Δ : TyCtx) (V : Val),
    pnVal (Δ ++ τ' :: Γ) V ⊆ pnVal (Δ ++ T :: Γ) V ∪ pnTy τ'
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
      have hb := pnCExp_ctx_repl T τ' Γ (t :: Δ) b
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

theorem pnCHandler_ctx_repl (τ τ' : Ty) (Γ : TyCtx) : ∀ (Δ : TyCtx) (H : CHandler),
    pnCHandler (Δ ++ τ' :: Γ) H ⊆ pnCHandler (Δ ++ τ :: Γ) H ∪ pnTy τ'
  | Δ, .mk eff tx tk be tr br => by
      have h1 := pnCExp_ctx_repl τ τ' Γ (tk :: tx :: Δ) be
      have h2 := pnCExp_ctx_repl τ τ' Γ (tr :: Δ) br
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

theorem pnCExp_ctx_repl (T τ' : Ty) (Γ : TyCtx) : ∀ (Δ : TyCtx) (M : CExp),
    pnCExp (Δ ++ τ' :: Γ) M ⊆ pnCExp (Δ ++ T :: Γ) M ∪ pnTy τ'
  | Δ, .val V => by simp only [pnCExp]; exact pnVal_ctx_repl T τ' Γ Δ V
  | Δ, .app V m => by
      have h1 := pnVal_ctx_repl T τ' Γ Δ V
      have h2 := pnCExp_ctx_repl T τ' Γ Δ m
      simp only [pnCExp]
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · rcases Finset.mem_union.mp (h1 hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (h2 hx) with h | h <;> tauto
  | Δ, .letIn t M₁ M₂ => by
      have h1 := pnCExp_ctx_repl T τ' Γ Δ M₁
      have h2 := pnCExp_ctx_repl T τ' Γ (t :: Δ) M₂
      simp only [List.cons_append] at h2
      simp only [pnCExp]
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · tauto
      · rcases Finset.mem_union.mp (h1 hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (h2 hx) with h | h <;> tauto
  | Δ, .ite p m M₁ M₂ => by
      have h0 := pnCExp_ctx_repl T τ' Γ Δ m
      have h1 := pnCExp_ctx_repl T τ' Γ Δ M₁
      have h2 := pnCExp_ctx_repl T τ' Γ Δ M₂
      simp only [pnCExp]
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with ((hx | hx) | hx) | hx
      · tauto
      · rcases Finset.mem_union.mp (h0 hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (h1 hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (h2 hx) with h | h <;> tauto
  | Δ, .select p q l m => by
      have h0 := pnCExp_ctx_repl T τ' Γ Δ m
      simp only [pnCExp]
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · tauto
      · rcases Finset.mem_union.mp (h0 hx) with h | h <;> tauto
  | Δ, .handle m H => by
      have h0 := pnCExp_ctx_repl T τ' Γ Δ m
      have h1 := pnCHandler_ctx_repl T τ' Γ Δ H
      simp only [pnCExp]
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · rcases Finset.mem_union.mp (h0 hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (h1 hx) with h | h <;> tauto
  | Δ, .raise eff V => by
      have h1 := pnVal_ctx_repl T τ' Γ Δ V
      simp only [pnCExp]
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · tauto
      · rcases Finset.mem_union.mp (h1 hx) with h | h <;> tauto
  | _, .call _ _ => by simp [pnCExp]
end

-- ─── Typing implies tightness ───────────────────────────────────────────────
--
-- Every typed choreography is tight at every process: `let` annotations by
-- `pnTy_sub_pnCExp`, handler continuation annotations by `THandle`'s `TkTight`
-- premise.

/-- `THandle`'s tightness premise (`TkTight`, `k` measured at the stub `τ₂ →_p̄^∅ τ`)
gives the same bound with `k` measured at `tx`, the form `HandlerAbsent` uses: the stub only adds
`p̄`, `pn(τ₂) ⊆ p̄` (well-formed signature), and `pn(τ)`, which the return clause, of
type `τ`, already mentions. -/
lemma TkTight.measured_at_tx (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {H : CHandler} {sig : CEffSig} {qs : List PName} {rs : Finset PName} {Θ' : PCtx} {τ : Ty} {ē : EffSet}
    (hSig : sig ∈ 𝔽) (hSigPs : sig.params = qs) (hLen : H.eff.params.length = qs.length)
    (hTk : H.contVarTy = .arrow (substPNamesTy qs H.eff.params sig.retType) rs ē τ)
    (hRet : TypedC 𝔽 𝔻 Θ' (H.retVarTy :: Γ) H.retBody τ ē) (hTT : TkTight Γ H) :
    pnTy H.contVarTy ⊆ H.eff.params.toFinset ∪
      pnCExp (H.effVarTy :: H.effVarTy :: Γ) H.effBody ∪ pnCExp (H.retVarTy :: Γ) H.retBody := by
  have hStub : H.contStub = .arrow (substPNamesTy qs H.eff.params sig.retType) H.eff.params.toFinset ∅ τ := by
    simp only [CHandler.contStub, hTk]
  have hT2 : pnTy (substPNamesTy qs H.eff.params sig.retType) ⊆ H.eff.params.toFinset :=
    procsub_in_ty qs H.eff.params sig.retType hLen (hSigPs ▸ (hWFF.2 sig hSig).2.2.1)
  have hT : pnTy τ ⊆ pnCExp (H.retVarTy :: Γ) H.retBody := pnTy_sub_pnCExp hWFF hWFD hRet
  intro x hx
  have hx' := hTT hx
  simp only [Finset.mem_union] at hx' ⊢
  rcases hx' with (hp | he) | hr
  · exact Or.inl (Or.inl hp)
  · have := pnCExp_ctx_repl H.effVarTy H.contStub (H.effVarTy :: Γ) [] H.effBody
      (by simpa using he)
    simp only [List.nil_append, Finset.mem_union] at this
    rcases this with he' | hs
    · exact Or.inl (Or.inr he')
    · rw [hStub] at hs
      simp only [pnTy, pnEffSet_empty, Finset.union_empty, Finset.mem_union] at hs
      rcases hs with (hp | h2) | ht
      · exact Or.inl (Or.inl hp)
      · exact Or.inl (Or.inl (hT2 h2))
      · exact Or.inr (hT ht)
  · exact Or.inr hr

/-- At an outside observer `p` of a typed handler (`p` is not a parameter but occurs in
the handler), at least one clause mentions `p`.  So the observer's projection
`⟦M₁⟧_p ⊔ ⟦M₂⟧_p` is an offer, never `⊥ ⊔ ⊥`: `p` cannot occur only in the annotations
`tx` and `tr` (both within `p̄`), and if it occurs in `tk` then [THandle]'s tightness
premise puts it in a clause. -/
lemma TypedC.handle_observer_clause (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    (hΓ : WFTyCtx Γ) {M : CExp} {H : CHandler} {τ : Ty} {ē : EffSet} {p : PName}
    (hT : TypedC 𝔽 𝔻 Θ Γ (.handle M H) τ ē) (hps : p ∉ H.eff.params)
    (hpH : p ∈ pnCHandler Γ H) :
    p ∈ pnCExp (H.contVarTy :: H.effVarTy :: Γ) H.effBody ∨
      p ∈ pnCExp (H.retVarTy :: Γ) H.retBody := by
  obtain ⟨t, ē₀, qs, rs, sig, -, -, -, -, -, hSig, -, hSigPs, hLen, -, hT1, hTk, -, -, -, hRet, hm,
    -, hTT⟩ := TypedC.inv_handle hWFF hWFD hΓ hT
  have hTx : pnTy H.effVarTy ⊆ H.eff.params.toFinset := by
    rw [hT1]; exact procsub_in_ty qs H.eff.params sig.argType hLen
      (hSigPs ▸ (hWFF.2 sig hSig).2.1)
  have hTr : pnTy H.retVarTy ⊆ H.eff.params.toFinset :=
    (pnTy_sub_pnCExp hWFF hWFD hm).trans (TypedC.pn_subset_pctx hWFF hWFD hm).1
  have hTk' := TkTight.measured_at_tx hWFF hWFD hSig hSigPs hLen hTk hRet hTT
  have hpp : p ∉ H.eff.params.toFinset := fun hx => hps (List.mem_toFinset.mp hx)
  -- `k` measured at `tx` instead of `tk` adds at most `pn(tx) ⊆ p̄`
  have hEb : p ∈ pnCExp (H.effVarTy :: H.effVarTy :: Γ) H.effBody →
      p ∈ pnCExp (H.contVarTy :: H.effVarTy :: Γ) H.effBody := by
    intro hx
    have := pnCExp_ctx_repl H.contVarTy H.effVarTy (H.effVarTy :: Γ) [] H.effBody
      (by simpa using hx)
    simp only [List.nil_append, Finset.mem_union] at this
    exact this.resolve_right (fun hx' => hpp (hTx hx'))
  cases H with
  | mk eff tx tk eb tr rb =>
    simp only [CHandler.eff, CHandler.effVarTy, CHandler.contVarTy, CHandler.effBody,
      CHandler.retVarTy, CHandler.retBody] at *
    simp only [pnCHandler, pnEff, Finset.mem_union] at hpH
    rcases hpH with ((((hE | hX) | hK) | hB) | hR) | hB'
    · exact absurd hE hpp
    · exact absurd (hTx hX) hpp
    · have := hTk' hK
      simp only [Finset.mem_union] at this
      rcases this with (hP | hB) | hB'
      · exact absurd hP hpp
      · exact Or.inl (hEb hB)
      · exact Or.inr hB'
    · exact Or.inl hB
    · exact absurd (hTr hR) hpp
    · exact Or.inr hB'

lemma TypedC.spineTight (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    (hM : TypedC 𝔽 𝔻 Θ Γ M T ē) (r : PName) : SpineTight r Γ M := by
  induction hM with
  | com | var | const | abs | call | raise => simp [SpineTight]
  | sel _ _ _ _ _ _ _ _ _ _ _ ih => simpa [SpineTight] using ih
  | app _ _ _ _ _ _ _ _ _ _ _ _ _ ih2 => simpa [SpineTight] using ih2
  | ite _ _ _ _ _ _ _ _ _ _ _ _ ih _ _ => simpa [SpineTight] using ih
  | letIn _ _ τ₁ _ M₁ _ _ hm1 _ ih1 ih2 =>
      exact ⟨fun hr ht => hr (pnTy_sub_pnCExp hWFF hWFD hm1 ht), ih1, ih2⟩
  | handle Θ Γ m H t ē rs sig hSig hName hLen hNodup hT1 hTk hScope hEff hRet hm hTT ihEff ihRet ihm =>
      obtain ⟨hIn, hTkPn⟩ := hScope
      generalize hSigPs : sig.params = qs at hLen hT1 hTk
      refine ⟨ihm, fun hs hr => ?_⟩
      obtain ⟨hps, hpe, hpr⟩ := hs
      have := TkTight.measured_at_tx hWFF hWFD hSig hSigPs hLen hTk hRet hTT hr
      simp only [Finset.mem_union, List.mem_toFinset] at this
      rcases this with (h1 | h1) | h1
      · exact hps h1
      · exact hpe h1
      · exact hpr h1
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih

lemma retEarly_absent_not_in_retTy (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    (hΓ : WFTyCtx Γ) (hM : TypedC 𝔽 𝔻 Θ Γ (.handle M H) τ ē)
    {q : PName} (hq : q ∉ pnCExp Γ M) : q ∉ pnTy H.retVarTy := by
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hBody, -⟩ :=
    TypedC.inv_handle hWFF hWFD hΓ hM
  exact fun hx => hq (pnTy_sub_pnCExp hWFF hWFD hBody hx)

end Choreff.Choreo

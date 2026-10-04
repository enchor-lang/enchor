import Choreff.Choreo.Semantics
import Choreff.Choreo.Typing.Inversion

/-!
# pn-tight typing implies tightness

Typed terms are spine-tight (`TypedC.spineTight`, `TypedC.tightC`).
-/

namespace Choreff.Choreo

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

-- ─── pn-tight: typing implies tightness ──────────────────────────────────────
--
-- Every typed choreography is tight at every process: `let` annotations by
-- `pnTy_sub_pnChoreo`, handler continuation annotations by `THandle`'s `TkTight`
-- premise.  So `SpineTight`/`TightC` need never be established by re-tightening.

lemma TypedC.spineTight (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (hM : TypedC F D Θ Γ M T ē) (r : PName) : SpineTight r Γ M := by
  induction hM with
  | com | var | const | abs | call | raise => simp [SpineTight]
  | sel _ _ _ _ _ _ _ _ _ _ _ ih => simpa [SpineTight] using ih
  | app _ _ _ _ _ _ _ _ _ _ _ _ _ ih2 => simpa [SpineTight] using ih2
  | ite _ _ _ _ _ _ _ _ _ _ _ _ ih _ _ => simpa [SpineTight] using ih
  | letIn _ _ t1 _ m1 _ _ _ hm1 _ ih1 ih2 =>
      exact ⟨fun hr ht => hr (pnTy_sub_pnChoreo hWFF hWFD hm1 ht), ih1, ih2⟩
  | handle Θ Γ m h t ē qs rs sig hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn hEff hRet hm hTT ihEff ihRet ihm =>
      refine ⟨ihm, fun hs hr => ?_⟩
      obtain ⟨hps, hpe, hpr⟩ := hs
      have := hTT hr
      simp only [Finset.mem_union, List.mem_toFinset] at this
      rcases this with (h1 | h1) | h1
      · exact hps h1
      · exact hpe h1
      · exact hpr h1
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih

lemma TypedC.tightC (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (hM : TypedC F D Θ Γ M T ē) (r : PName) : TightC r Γ M := by
  induction hM with
  | com | var | const | call => simp [TightC, TightV]
  | abs _ _ _ _ _ _ _ _ _ _ _ ih => simpa [TightC, TightV] using ih
  | raise Θ Γ sig eff v hSig hName hLen hNodup hPs hV ih => simpa [TightC] using ih
  | sel _ _ _ _ _ _ _ _ _ _ _ ih => simpa [TightC] using ih
  | app _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 => exact ⟨by simpa [TightC] using ih1, ih2⟩
  | ite _ _ _ _ _ _ _ _ _ _ _ _ ih ih1 ih2 => exact ⟨ih, ih1, ih2⟩
  | letIn _ _ t1 _ m1 _ _ _ hm1 _ ih1 ih2 =>
      exact ⟨fun hr ht => hr (pnTy_sub_pnChoreo hWFF hWFD hm1 ht), ih1, ih2⟩
  | handle Θ Γ m h t ē qs rs sig hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn hEff hRet hm hTT ihEff ihRet ihm =>
      cases h with
      | mk eff tx tk be tr br => exact ⟨ihm, ihEff, ihRet⟩
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih

-- `retEarly`'s tight successor is its plain successor: no absent parameter occurs in the
-- return type (it is the body's type, whose names all occur in the body).
lemma retEarly_absent_not_in_retTy (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (hΓ : ∀ t ∈ Γ, TyEffNodup t) (hM : TypedC F D Θ Γ (.handle m h) T ē)
    {q : PName} (hq : q ∉ pnChoreo Γ m) : q ∉ pnTy h.retVarTy := by
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hBody, -⟩ :=
    TypedC.inv_handle hWFF hWFD hΓ hM
  exact fun hx => hq (pnTy_sub_pnChoreo hWFF hWFD hBody hx)

end Choreff.Choreo

import EnChor.Prophecy.Par.ToStrong

/-!
# Postponement and bifurcation

`ParRedInt.raise_inv` (Lemma 11 of the appendix), `ParRedInt.postpone_eps` (Lemma 10 for silent steps,
Crary's Lemma 7; Lemma 10 itself is `ParRedInt.postpone`, in `Completeness/Postpone.lean`) and
`ParStar.bifurcate` (Lemma 12, Crary's Lemma 9).
-/

namespace EnChor
open Network (Exp Ty TyCtx PCtx TypedN EffSig ProcDef WFProcDefs WFEffSigs)
open Prophecy (ProphecyRed ProphecyProcRed ProphecyProcRedStar)

namespace Prophecy
variable {𝔽 : List Network.EffSig} {𝔻 : List Network.ProcDef} {Θ : Network.PCtx}

/-- The result type `τ₂` of the effect `F(p̄)`: the signature's result type with the
signature's parameters replaced by `p̄` (Lemma 11, Appendix A). -/
abbrev effRetTy (sig : Network.EffSig) (eff : Effect) : Ty :=
  Network.substPNamesTy sig.params eff.params sig.retType

/-- A variable `z : τ₂` has every type of `raise_{F(p̄)} V`: by [NTRaise] and subsumption,
each type of the raise is a supertype of `τ₂`.  This is what lets `z` stand in for the raise
in Lemma 11's continuation. -/
theorem raise_var_typed (hWFF : WFEffSigs 𝔽)
    {sig : Network.EffSig} (hSig : sig ∈ 𝔽) {eff : Effect} (hName : sig.name = eff.name)
    {v : Network.Val} {τh : Ty} {ēh : EffSet}
    (hTy : TypedN 𝔽 𝔻 Θ [] (.raise eff (.val v)) τh ēh) :
    TypedN 𝔽 𝔻 Θ [effRetTy sig eff] (.val (.var 0)) τh ∅ := by
  obtain ⟨sig'', hSig'', hName'', hLen'', hNodup'', hPs'', -, -, hSubRet⟩ :=
    Network.TypedN.inv_raise 𝔽 𝔻 hWFF Θ [] eff _ τh ēh hTy
  have hsig'' : sig'' = sig := effSig_unique hWFF hSig'' hSig (hName''.trans hName.symm)
  rw [hsig''] at hSubRet hLen''
  refine .sub Θ _ _ _ τh ∅ ∅ (.var Θ _ 0 _ rfl ?_) hSubRet
    ⟨List.Subset.refl _, by simp [Network.pnEffSet]⟩
  have hWFsig := hWFF.2 sig hSig
  exact (Network.procsub_in_ty sig.params eff.params sig.retType
    hLen''.symm hWFsig.2.2).trans hPs''

def RaiseInvConcl (𝔽 : List Network.EffSig) (𝔻 : List Network.ProcDef) (Θ : Network.PCtx)
    (sig : Network.EffSig) (eff : Effect) (τ : Ty) (ē : EffSet)
    (A : Exp) (ℰ : Network.EvalCtx) (v : Network.Val) : Prop :=
  ∃ (ℰ₀ : Network.EvalCtx) (v₀ : Network.Val),
    A = ℰ₀.fill (.raise eff (.val v₀)) ∧
    eff ∉ ℰ₀.boundHandlers ∧
    ParRed 𝔽 𝔻 Θ [] (Network.substPNamesTy sig.params eff.params sig.argType) ∅
      (.val v₀) (.val v) ∧
    ParRed 𝔽 𝔻 Θ [effRetTy sig eff] τ ē
      ((Network.shiftEvalCtx 0 1 ℰ₀).fill (.val (.var 0)))
      ((Network.shiftEvalCtx 0 1 ℰ).fill (.val (.var 0)))

/-- **Lemma 11 (Raise inversion).** -/
theorem ParRedInt.raise_inv (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {sig : Network.EffSig} (hSig : sig ∈ 𝔽) {eff : Effect} (hName : sig.name = eff.name)
    {τ : Ty} {ē : EffSet} {A B : Exp}
    (h : ParRedInt 𝔽 𝔻 Θ [] τ ē A B) :
    ∀ {ℰ : Network.EvalCtx} {v : Network.Val},
      B = ℰ.fill (.raise eff (.val v)) →
      eff ∉ ℰ.boundHandlers →
      RaiseInvConcl 𝔽 𝔻 Θ sig eff τ ē A ℰ v := by
  -- `z : τ₂` can stand in for any raise of `F(p̄)` (`raise_var_typed`)
  have hzTy : ∀ (v₀ : Network.Val) (τh : Ty) (ēh : EffSet),
      TypedN 𝔽 𝔻 Θ [] (.raise eff (.val v₀)) τh ēh →
      TypedN 𝔽 𝔻 Θ [effRetTy sig eff] (.val (.var 0)) τh ∅ :=
    fun _ _ _ h' => raise_var_typed hWFF hSig hName h'
  induction h with
  | val τ' ē' u u' _ =>
      intro ℰ v hEq _
      exact absurd hEq.symm (Network.EvalCtx.fill_raise_ne_val ℰ _ _ _)
  | choose p l A A' τ' ē' hp hPar =>
      intro ℰ v hEq _
      exact absurd hEq.symm Network.EvalCtx.fill_raise_ne_select
  | offer p brs brs' τ' ē' hp hNe hLbl hBrs =>
      intro ℰ v hEq _
      exact absurd hEq.symm Network.EvalCtx.fill_raise_ne_offer
  | fix τk τ' ē' q brs brs' _ _ _ _ _ _ =>
      intro ℰ v hEq _
      exact absurd hEq.symm Network.EvalCtx.fill_raise_ne_fix
  | call f ps qs τ' ē' body hD hLen hNodup hΘ =>
      intro ℰ v hEq _
      exact absurd hEq.symm Network.EvalCtx.fill_raise_ne_call
  | sub A' B' τ₁ τ₂ ē₁ ē₂ _ hT hE ih =>
      intro ℰ v hEq hNB
      obtain ⟨ℰ₀, v₀, hA, hNB₀, hval, hcont⟩ := ih hEq hNB
      exact ⟨ℰ₀, v₀, hA, hNB₀, hval,
        .sub _ _ _ τ₁ τ₂ ē₁ ē₂ hcont hT hE⟩
  | appL P1 P1' P2 P2' τ' τ'' ē' hNV hInt hPar2 ih =>
      intro ℰ v hEq hNB
      have hNV' : ¬ IsVal P1' := fun hv => hNV (hInt.isVal_iff.mpr hv)
      obtain ⟨ℰ₁, rfl, hP1'⟩ := Network.EvalCtx.fill_raise_frame_shape
        (ℱ := Network.Frame.appL P2') (X := P1')
        (fun w hw => hNV' (by rw [hw]; simp [IsVal])) (by simpa [Network.Frame.fill] using hEq.symm)
      have hNB₁ : eff ∉ ℰ₁.boundHandlers := fun hm =>
        hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
      obtain ⟨ℰ₀, v₀, hA, hNB₀, hval, hcont⟩ := ih hP1' hNB₁
      refine ⟨ℰ₀ ++ [.appL P2], v₀, by rw [Network.EvalCtx.fill_snoc, ← hA]; rfl, ?_, hval, ?_⟩
      · intro hm
        rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
        · exact hNB₀ h1
        · simp [Network.EvalCtx.boundHandlers] at h2
      · rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
          Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
        simp only [Network.shiftFrame, Network.Frame.fill]
        exact .app _ _ _ _ _ τ' τ'' ē' hcont
          (by simpa using ParRed.shift (Γ₁ := []) (Δ := [(effRetTy sig eff)]) hWFD hPar2)
  | appR P1 P1' P2 P2' τ' τ'' ē' hInt1 hInt2 ih1 ih2 =>
      intro ℰ v hEq hNB
      by_cases hV : IsVal P1'
      · -- the function is a value, so the raise sits in the argument
        match P1', hV with
        | .val u', _ =>
            obtain ⟨ℰ₁, rfl, hP2'⟩ := Network.EvalCtx.fill_raise_appR_shape hEq.symm
            have hNB₁ : eff ∉ ℰ₁.boundHandlers := fun hm =>
              hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
            obtain ⟨ℰ₀, v₀, hA, hNB₀, hval, hcont⟩ := ih2 hP2' hNB₁
            have hP1val : IsVal P1 := hInt1.isVal_iff.mpr (by simp [IsVal])
            match P1, hP1val with
            | .val u, _ =>
                refine ⟨ℰ₀ ++ [.appR u], v₀,
                  by rw [Network.EvalCtx.fill_snoc, ← hA]; rfl, ?_, hval, ?_⟩
                · intro hm
                  rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
                  · exact hNB₀ h1
                  · simp [Network.EvalCtx.boundHandlers] at h2
                · rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
                    Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
                  simp only [Network.shiftFrame, Network.Frame.fill]
                  exact .app _ _ _ _ _ τ' τ'' ē'
                    (by simpa using ParRed.shift (Γ₁ := []) (Δ := [(effRetTy sig eff)]) hWFD hInt1.toPar)
                    hcont
      · -- the function is not a value: the raise is there
        obtain ⟨ℰ₁, rfl, hP1'⟩ := Network.EvalCtx.fill_raise_frame_shape
          (ℱ := Network.Frame.appL P2') (X := P1')
          (fun w hw => hV (by rw [hw]; simp [IsVal])) (by simpa [Network.Frame.fill] using hEq.symm)
        have hNB₁ : eff ∉ ℰ₁.boundHandlers := fun hm =>
          hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
        obtain ⟨ℰ₀, v₀, hA, hNB₀, hval, hcont⟩ := ih1 hP1' hNB₁
        refine ⟨ℰ₀ ++ [.appL P2], v₀, by rw [Network.EvalCtx.fill_snoc, ← hA]; rfl, ?_, hval, ?_⟩
        · intro hm
          rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
          · exact hNB₀ h1
          · simp [Network.EvalCtx.boundHandlers] at h2
        · rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
            Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
          simp only [Network.shiftFrame, Network.Frame.fill]
          exact .app _ _ _ _ _ τ' τ'' ē' hcont
            (by simpa using ParRed.shift (Γ₁ := []) (Δ := [(effRetTy sig eff)]) hWFD hInt2.toPar)
  | appLBot P1 P1' P2 P2' ē' hNV hInt hPar2 ih =>
      intro ℰ v hEq hNB
      have hNV' : ¬ IsVal P1' := fun hv => hNV (hInt.isVal_iff.mpr hv)
      obtain ⟨ℰ₁, rfl, hP1'⟩ := Network.EvalCtx.fill_raise_frame_shape
        (ℱ := Network.Frame.appL P2') (X := P1')
        (fun w hw => hNV' (by rw [hw]; simp [IsVal])) (by simpa [Network.Frame.fill] using hEq.symm)
      have hNB₁ : eff ∉ ℰ₁.boundHandlers := fun hm =>
        hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
      obtain ⟨ℰ₀, v₀, hA, hNB₀, hval, hcont⟩ := ih hP1' hNB₁
      refine ⟨ℰ₀ ++ [.appL P2], v₀, by rw [Network.EvalCtx.fill_snoc, ← hA]; rfl, ?_, hval, ?_⟩
      · intro hm
        rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
        · exact hNB₀ h1
        · simp [Network.EvalCtx.boundHandlers] at h2
      · rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
          Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
        simp only [Network.shiftFrame, Network.Frame.fill]
        exact .appBot _ _ _ _ _ ē' hcont
          (by simpa using ParRed.shift (Γ₁ := []) (Δ := [(effRetTy sig eff)]) hWFD hPar2)
  | appRBot P1 P1' P2 P2' ē' hInt1 hInt2 ih1 ih2 =>
      intro ℰ v hEq hNB
      by_cases hV : IsVal P1'
      · -- the function is a value, so the raise sits in the argument
        match P1', hV with
        | .val u', _ =>
            obtain ⟨ℰ₁, rfl, hP2'⟩ := Network.EvalCtx.fill_raise_appR_shape hEq.symm
            have hNB₁ : eff ∉ ℰ₁.boundHandlers := fun hm =>
              hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
            obtain ⟨ℰ₀, v₀, hA, hNB₀, hval, hcont⟩ := ih2 hP2' hNB₁
            have hP1val : IsVal P1 := hInt1.isVal_iff.mpr (by simp [IsVal])
            match P1, hP1val with
            | .val u, _ =>
                refine ⟨ℰ₀ ++ [.appR u], v₀,
                  by rw [Network.EvalCtx.fill_snoc, ← hA]; rfl, ?_, hval, ?_⟩
                · intro hm
                  rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
                  · exact hNB₀ h1
                  · simp [Network.EvalCtx.boundHandlers] at h2
                · rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
                    Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
                  simp only [Network.shiftFrame, Network.Frame.fill]
                  exact .appBot _ _ _ _ _ ē'
                    (by simpa using ParRed.shift (Γ₁ := []) (Δ := [(effRetTy sig eff)]) hWFD hInt1.toPar)
                    hcont
      · -- the function is not a value: the raise is there
        obtain ⟨ℰ₁, rfl, hP1'⟩ := Network.EvalCtx.fill_raise_frame_shape
          (ℱ := Network.Frame.appL P2') (X := P1')
          (fun w hw => hV (by rw [hw]; simp [IsVal])) (by simpa [Network.Frame.fill] using hEq.symm)
        have hNB₁ : eff ∉ ℰ₁.boundHandlers := fun hm =>
          hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
        obtain ⟨ℰ₀, v₀, hA, hNB₀, hval, hcont⟩ := ih1 hP1' hNB₁
        refine ⟨ℰ₀ ++ [.appL P2], v₀, by rw [Network.EvalCtx.fill_snoc, ← hA]; rfl, ?_, hval, ?_⟩
        · intro hm
          rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
          · exact hNB₀ h1
          · simp [Network.EvalCtx.boundHandlers] at h2
        · rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
            Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
          simp only [Network.shiftFrame, Network.Frame.fill]
          exact .appBot _ _ _ _ _ ē' hcont
            (by simpa using ParRed.shift (Γ₁ := []) (Δ := [(effRetTy sig eff)]) hWFD hInt2.toPar)
  | ite Pc Pc' P1 P1' P2 P2' τ' ē' hIntC hPar1 hPar2 ihc =>
      intro ℰ v hEq hNB
      obtain ⟨ℰ₁, rfl, hPc'⟩ := EvalCtx.fill_raise_ite_shape hEq.symm
      have hNB₁ : eff ∉ ℰ₁.boundHandlers := fun hm =>
        hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
      obtain ⟨ℰ₀, v₀, hA, hNB₀, hval, hcont⟩ := ihc hPc' hNB₁
      refine ⟨ℰ₀ ++ [.ite P1 P2], v₀, by rw [Network.EvalCtx.fill_snoc, ← hA]; rfl, ?_, hval, ?_⟩
      · intro hm
        rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
        · exact hNB₀ h1
        · simp [Network.EvalCtx.boundHandlers] at h2
      · rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
          Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
        simp only [Network.shiftFrame, Network.Frame.fill]
        exact .ite _ _ _ _ _ _ _ τ' ē' hcont
          (by simpa using ParRed.shift (Γ₁ := []) (Δ := [(effRetTy sig eff)]) hWFD hPar1)
          (by simpa using ParRed.shift (Γ₁ := []) (Δ := [(effRetTy sig eff)]) hWFD hPar2)
  | handle A' B' eff' tx tk tr eb eb' rb rb' τ' ē' sig' hSig' hName' hLen hNodup hTx hTk hEff hRet hIntBody ihBody =>
      generalize hPs : sig'.params = qs at hLen hTx hTk
      intro ℰ v hEq hNB
      obtain ⟨ℰ₁, rfl, hB'⟩ := Network.EvalCtx.fill_raise_handle_shape hEq.symm
      have hNB₁ : eff ∉ ℰ₁.boundHandlers := fun hm =>
        hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
      obtain ⟨ℰ₀, v₀, hA, hNB₀, hval, hcont⟩ := ihBody hB' hNB₁
      refine ⟨ℰ₀ ++ [.handle (.mk eff' tx tk eb tr rb)], v₀,
        by rw [Network.EvalCtx.fill_snoc, ← hA]; rfl, ?_, hval, ?_⟩
      · intro hm
        rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
        · exact hNB₀ h1
        · -- the handler's own effect is not `eff`, since it is not caught in `ℰ`
          refine hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inr ?_))
          simpa [Network.EvalCtx.boundHandlers, Network.Handler.eff] using h2
      · rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
          Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
        simp only [Network.shiftFrame, Network.Frame.fill, Network.shiftHandler]
        exact .handle_qs _ qs _ _ eff' tx tk tr _ _ _ _ τ' ē' sig'
          hSig' hName' hPs hLen hNodup hTx hTk
          (by simpa using ParRed.shift (Γ₁ := [tk, tx]) (Δ := [(effRetTy sig eff)]) hWFD hEff)
          (by simpa using ParRed.shift (Γ₁ := [tr]) (Δ := [(effRetTy sig eff)]) hWFD hRet)
          hcont
  | raise sig' eff' A' B' ē0 hSig' hName' hLen hNodup hPs hInt ih =>
      intro ℰ v hEq hNB
      rcases Network.EvalCtx.fill_raise_raise_shape hEq.symm with ⟨rfl, rfl, hB'⟩ | ⟨ℰ₁, rfl, hB'⟩
      · -- the tracked raise IS this one
        have hAval : IsVal A' := hInt.isVal_iff.mpr (by rw [hB']; simp [IsVal])
        match A', hAval with
        | .val v₀, _ =>
            have hsig : sig' = sig := effSig_unique hWFF hSig' hSig (hName'.trans hName.symm)
            subst hsig
            refine ⟨[], v₀, rfl, by simp [Network.EvalCtx.boundHandlers], ?_, ?_⟩
            · exact hB' ▸ ParRed.effSet_nil_of_isVal hInt.toPar (by simp [IsVal])
            · -- both contexts are empty: the filler relates to itself
              have hParA := ParRed.raise (𝔽 := 𝔽) (𝔻 := 𝔻) (Θ := Θ) []
                sig' eff' (.val v₀) B' ē0 hSig' hName' hLen hNodup hPs hInt.toPar
              have hVar := hzTy _ _ _ (hParA.typed_left)
              simp only [Network.shiftEvalCtx, List.map_nil, Network.EvalCtx.fill_nil]
              refine .sub _ _ _ _ _ ∅ _ (ParRed.refl hVar)
                (Network.TySub.refl Θ _ ?_) ⟨EffSet.empty_subset _, ?_⟩
              · exact (Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ _ _ _ _ hVar).1
              · rw [Network.pnEffSet_insert]
                exact Finset.union_subset hPs
                  (Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ _ _ _ _ hInt.toPar.typed_left).2
      · -- the tracked raise is inside this raise's argument
        have hNB₁ : eff ∉ ℰ₁.boundHandlers := fun hm =>
          hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
        obtain ⟨ℰ₀, v₀, hA, hNB₀, hval, hcont⟩ := ih hB' hNB₁
        refine ⟨ℰ₀ ++ [.raise eff'], v₀,
          by rw [Network.EvalCtx.fill_snoc, ← hA]; rfl, ?_, hval, ?_⟩
        · intro hm
          rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
          · exact hNB₀ h1
          · simp [Network.EvalCtx.boundHandlers] at h2
        · rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
            Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
          simp only [Network.shiftFrame, Network.Frame.fill]
          exact .raise _ sig' eff' _ _ _ hSig' hName' hLen hNodup hPs hcont
  | step τ' ē' X X₁ X' hX hNC hRest ih =>
      intro ℰ v hEq hNB
      obtain ⟨ℰ₁, v₁, hX₁, hNB₁, hval, hcont⟩ := ih hEq hNB
      cases hNC with
      | prune q brs brs' hSub hNe => exact absurd hX₁.symm Network.EvalCtx.fill_raise_ne_offer
      | fixUnfold tk q brs =>
          simp only [Network.substExp] at hX₁
          exact absurd hX₁.symm Network.EvalCtx.fill_raise_ne_offer
      | botVar _ _ => exact absurd hX₁.symm (Network.EvalCtx.fill_raise_ne_val ℰ₁ _ _ _)
      | bottom Q =>
          obtain ⟨ℰ₂, rfl, hQ⟩ := Network.EvalCtx.fill_raise_appR_shape hX₁.symm
          refine ⟨ℰ₂ ++ [.appR .bot], v₁,
            by rw [Network.EvalCtx.fill_snoc, ← hQ]; rfl, ?_, hval, ?_⟩
          · intro hm
            rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
            · exact hNB₁ ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl h1))
            · simp [Network.EvalCtx.boundHandlers] at h2
          · have hT : Network.TypedN 𝔽 𝔻 Θ ((effRetTy sig eff) :: ∅)
                ((Network.shiftEvalCtx 0 1 (ℰ₂ ++ [Network.Frame.appR .bot])).fill
                  (.val (.var 0))) τ' ē' := by
              refine raise_fill_typed hWFF hWFD ?_ (hzTy v₁)
              rw [Network.EvalCtx.fill_snoc, ← hQ]
              exact hX
            refine .step _ τ' ē' _ _ _ hT ?_ hcont
            rw [Network.shiftEvalCtx_snoc, Network.EvalCtx.fill_snoc,
              Network.shiftEvalCtx_snoc, Network.EvalCtx.fill_snoc]
            simp only [Network.shiftFrame, Network.shiftVal, Network.Frame.fill]
            exact .bottom _
      | handleRet Q hd hSide =>
          -- mirror of the `bottom` case: the `(λ x:τ_r. P_ret) •` frame came from a
          -- `handle` frame, and the raise is untouched
          obtain ⟨ē'', hSub'', hNotIn, hQty⟩ := hSide
          obtain ⟨ℰ₂, rfl, hQ⟩ := Network.EvalCtx.fill_raise_appR_shape hX₁.symm
          have hNB₂ : eff ∉ ℰ₂.boundHandlers := fun hm =>
            hNB₁ ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
          have hEffNe : eff ≠ hd.eff := fun hEq' =>
            hNotIn (hEq' ▸ raise_in_effSet hWFF hWFD ℰ₂ eff v₁ hNB₂ (by rw [hQ] at hQty; exact hQty))
          refine ⟨ℰ₂ ++ [.handle hd], v₁,
            by rw [Network.EvalCtx.fill_snoc, ← hQ]; rfl, ?_, hval, ?_⟩
          · intro hm
            rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
            · exact hNB₂ h1
            · simp only [Network.EvalCtx.boundHandlers, EffSet.mem_insert, EffSet.not_mem_empty, or_false] at h2
              exact hEffNe h2
          · have hT : Network.TypedN 𝔽 𝔻 Θ ((effRetTy sig eff) :: ∅)
                ((Network.shiftEvalCtx 0 1 (ℰ₂ ++ [Network.Frame.handle hd])).fill
                  (.val (.var 0))) τ' ē' := by
              refine raise_fill_typed hWFF hWFD ?_ (hzTy v₁)
              rw [Network.EvalCtx.fill_snoc, ← hQ]
              exact hX
            have hTside : Network.TypedN 𝔽 𝔻 Θ ((effRetTy sig eff) :: ∅)
                ((Network.shiftEvalCtx 0 1 ℰ₂).fill (Exp.val (Network.Val.var 0)))
                hd.retVarTy ē'' :=
              raise_fill_typed hWFF hWFD (by rw [hQ] at hQty; exact hQty) (hzTy v₁)
            refine .step _ τ' ē' _ _ _ hT ?_ hcont
            rw [Network.shiftEvalCtx_snoc, Network.EvalCtx.fill_snoc,
              Network.shiftEvalCtx_snoc, Network.EvalCtx.fill_snoc]
            simp only [Network.shiftFrame, Network.shiftVal, Network.Frame.fill]
            have := ProphecyRed.handleRet (𝔽 := 𝔽) (𝔻 := 𝔻) (Θ := Θ) (Γ := [(effRetTy sig eff)])
              (ē := ē') ((Network.shiftEvalCtx 0 1 ℰ₂).fill (Exp.val (Network.Val.var 0)))
              (Network.shiftHandler 0 1 hd)
              ⟨ē'', hSub'', by
                  cases hd with
                  | mk e tx tk be tr br =>
                      simpa [Network.shiftHandler, Network.Handler.eff] using hNotIn,
                by
                  cases hd with
                  | mk e tx tk be tr br =>
                      simpa [Network.shiftHandler, Network.Handler.retVarTy] using hTside⟩
            cases hd with
            | mk e tx tk be tr br =>
                simpa [Network.shiftHandler, Network.Handler.retVarTy, Network.Handler.retBody]
                  using this
      | commute ℱ B0 R hSide =>
          cases B0 with
          | select p l =>
              exact absurd hX₁.symm (by
                simpa [Network.DegenerateFrame.fill, Network.DegenerateFrame.binderCount,
                  Network.shiftFrame_zero] using Network.EvalCtx.fill_raise_ne_select)
          | offer p l =>
              exact absurd hX₁.symm (by
                simpa [Network.DegenerateFrame.fill, Network.DegenerateFrame.binderCount,
                  Network.shiftFrame_zero] using Network.EvalCtx.fill_raise_ne_offer)
          | lamapp t Q =>
              simp only [Network.DegenerateFrame.fill, Network.DegenerateFrame.binderCount] at hX₁
              obtain ⟨ℰ₂, rfl, hQ⟩ := Network.EvalCtx.fill_raise_appR_shape hX₁.symm
              have hNB₂ : eff ∉ ℰ₂.boundHandlers := fun hm =>
                hNB₁ ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
              refine ⟨ℰ₂ ++ [.appR (.lam t R)] ++ [ℱ], v₁, ?_, ?_, hval, ?_⟩
              · rw [Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc, ← hQ]; rfl
              · intro hm
                rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
                · rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp h1 with h3 | h4
                  · exact hNB₂ h3
                  · simp [Network.EvalCtx.boundHandlers] at h4
                · -- `ℱ` cannot be a handler for `eff`: the side condition types
                  -- the argument without it, but the argument raises it
                  cases ℱ with
                  | handle H₀ =>
                      obtain ⟨ē'', hSub'', hNotIn, hQty⟩ := hSide H₀ rfl t Q rfl
                      have hIn : eff ∈ ē'' :=
                        raise_in_effSet hWFF hWFD ℰ₂ eff v₁ hNB₂ (by rw [hQ] at hQty; exact hQty)
                      simp only [Network.EvalCtx.boundHandlers, EffSet.mem_insert, EffSet.not_mem_empty, or_false] at h2
                      exact hNotIn (h2 ▸ hIn)
                  | appL _ => simp [Network.EvalCtx.boundHandlers] at h2
                  | appR _ => simp [Network.EvalCtx.boundHandlers] at h2
                  | ite _ _ => simp [Network.EvalCtx.boundHandlers] at h2
                  | raise _ => simp [Network.EvalCtx.boundHandlers] at h2
              · -- the same `commute`, one binder deeper (cf. raise_prophecy_converse_aux)
                have hT : Network.TypedN 𝔽 𝔻 Θ ((effRetTy sig eff) :: ∅)
                    ((Network.shiftEvalCtx 0 1
                      (ℰ₂ ++ [Network.Frame.appR (.lam t R)] ++ [ℱ])).fill
                        (.val (.var 0))) τ' ē' := by
                  refine raise_fill_typed hWFF hWFD ?_ (hzTy v₁)
                  rw [Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc, ← hQ]
                  exact hX
                have hSC : Network.shiftExp 1 1 ((Network.shiftFrame 0 1 ℱ).fill R)
                    = (Network.shiftFrame 0 1 (Network.shiftFrame 0 1 ℱ)).fill
                        (Network.shiftExp 1 1 R) := by
                  rw [Network.shiftExp_frame_fill]
                  have hC := Network.shift_comm_frame 0 1 1 0 ℱ
                  simp only [Nat.zero_add, Nat.add_zero] at hC
                  rw [hC]
              -- the same `commute`, one binder deeper
                have hCom : ProphecyRed 𝔽 𝔻 Θ [(effRetTy sig eff)] ē'
                    ((Network.shiftFrame 0 1 ℱ).fill
                      ((Network.DegenerateFrame.lamapp t
                        ((Network.shiftEvalCtx 0 1 ℰ₂).fill (.val (.var 0)))).fill
                          (Network.shiftExp 1 1 R)))
                    ((Network.DegenerateFrame.lamapp t
                      ((Network.shiftEvalCtx 0 1 ℰ₂).fill (.val (.var 0)))).fill
                        ((Network.shiftFrame 0 1 (Network.shiftFrame 0 1 ℱ)).fill
                          (Network.shiftExp 1 1 R))) := by
                  refine ProphecyRed.commute (Network.shiftFrame 0 1 ℱ)
                    (Network.DegenerateFrame.lamapp t
                      ((Network.shiftEvalCtx 0 1 ℰ₂).fill (.val (.var 0))))
                    (Network.shiftExp 1 1 R) ?_
                  rintro H hFrEq t' Q' hBEq
                  simp only [Network.DegenerateFrame.lamapp.injEq] at hBEq
                  obtain ⟨rfl, rfl⟩ := hBEq
                  cases ℱ with
                  | handle H₀ =>
                      simp only [Network.shiftFrame, Network.Frame.handle.injEq] at hFrEq
                      subst hFrEq
                      obtain ⟨ē'', hSub'', hNotIn, hQty⟩ := hSide H₀ rfl t Q rfl
                      refine ⟨ē'', hSub'', ?_, ?_⟩
                      · cases H₀ with
                        | mk e tx tk be tr br =>
                            simpa [Network.shiftHandler, Network.Handler.eff] using hNotIn
                      · exact raise_fill_typed hWFF hWFD (by rw [hQ] at hQty; exact hQty) (hzTy v₁)
                  | appL _ => simp [Network.shiftFrame] at hFrEq
                  | appR _ => simp [Network.shiftFrame] at hFrEq
                  | ite _ _ => simp [Network.shiftFrame] at hFrEq
                  | raise _ => simp [Network.shiftFrame] at hFrEq
                refine .step _ τ' ē' _ _ _ hT ?_ hcont
                simp only [Network.shiftEvalCtx_snoc, Network.EvalCtx.fill_snoc]
                -- both sides reduce to the `commute` instance once the concrete
                -- frames are unfolded; `hSC` is the only non-definitional step
                show ProphecyRed 𝔽 𝔻 Θ [(effRetTy sig eff)] ē'
                    ((Network.shiftFrame 0 1 ℱ).fill
                      (Exp.app (Exp.val (Network.Val.lam t (Network.shiftExp 1 1 R)))
                        ((Network.shiftEvalCtx 0 1 ℰ₂).fill (Exp.val (Network.Val.var 0)))))
                    (Exp.app (Exp.val (Network.Val.lam t
                        (Network.shiftExp 1 1 ((Network.shiftFrame 0 1 ℱ).fill R))))
                      ((Network.shiftEvalCtx 0 1 ℰ₂).fill (Exp.val (Network.Val.var 0))))
                rw [hSC]
                exact hCom

-- ─── Lemma 10: postponement ─────────────────────────────────────────────────
--
-- If an internal parallel step is followed by a real step, the real step can be
-- done FIRST, and what is left is a single parallel step.  "A single one" is the
-- whole point: it is what lets bifurcation (Lemma 12) induct on the length of a
-- `⇛*` chain without the chain growing.
--
-- Stated for silent steps, which is what Corollary 3 and Lemma 12 consume.  The
-- labelled version is what the final completeness argument will push through a
-- `com`/`sel` step; it is the same case analysis, but its conclusion needs the
-- target to be typable (a `recv` may return a constant of any type), so
-- it belongs with that argument rather than here.
--
-- Every congruence case is proved.  Two root-contraction cases remain, both
-- needing machinery Crary's proof has no analogue of:
--
--  * `appR` with both sides already values — (p-app) and (p-bot).  Needs
--    inversions for `ParRed` into a value, in the style of `val_target_const`
--    below (if the target is `λ t. body'` the source is `λ t. body` with
--    `body ⇛ body'`; `ProphecyRed.from_val` pins down the only root rule
--    available on a value).  The β sub-case then closes with
--    `ParRed.subst` (Lemma 7), which is what Crary's Lemma 5 is for, and (p-bot) with the
--    `⊥`-typing argument `ncStep_postpone_eps` already uses.
--
--  * `handle` whose body is a raise configuration, i.e. the (p-handle) step.
--    Needs a parallel-step version of `raise_prophecy_converse`: from
--    `A ⇛ᵢₙₜ ℰ[raise_F v]` recover `A = ℰ₀[raise_F v₀]` with `v₀ ⇛ v` and
--    `ℰ₀[y] ⇛ ℰ[y]`.  The single-step version is proved (Prophecy/Substitution),
--    but its continuation clause produces `⇝*`, and postponement needs ONE
--    parallel step, so it has to be redone at `ParRed`.  This is the largest
--    remaining piece of the bifurcation argument.  (p-return) in the same case
--    needs only the value inversion.

/-- Lemma 10 for a silent step (see `ParRedInt.postpone`), which is what Corollary 3 and
Lemma 12 use. -/
theorem ParRedInt.postpone_eps (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {τ : Ty} {ē : EffSet} {P Q R : Exp}
    (h : ParRedInt 𝔽 𝔻 Θ [] τ ē P Q)
    (hStep : Network.ProcEpsStep 𝔽 𝔻 Q R) :
    ∃ Y, Network.ProcEpsStep 𝔽 𝔻 P Y ∧ ParRed 𝔽 𝔻 Θ [] τ ē Y R := by
  induction h generalizing R with
  | step τ' ē' A A₁ A' hA hNC _ ih =>
      -- the root rule commutes with the real step (Lemma 8), and what is left of
      -- it is again a root rule
      obtain ⟨Y₁, hA₁Y₁, hPar⟩ := ih hStep
      obtain ⟨Y, hAY, hcase⟩ := ncStep_postpone_eps hWFF hWFD hA hNC hA₁Y₁
      refine ⟨Y, hAY, ?_⟩
      rcases hcase with rfl | hNC'
      · exact hPar
      · exact .step [] τ' ē' Y Y₁ R
          (Network.ProcStep.preservation 𝔽 𝔻 hWFF hWFD Θ [] A Y τ' ē' hA hAY)
          hNC'.toRed hPar
  | val τ' ē' v v' _ =>
      exact absurd hStep (fun hs => ProcStep.source_not_isVal hs (by simp [IsVal]))
  | appL P1 P1' P2 P2' τ' τ'' ē' hNV hInt hPar2 ih =>
      rcases ProcStep.app_decomp hStep with ⟨A₁, rfl, hA₁⟩ | ⟨B₁, rfl, hB₁, hVal⟩ |
        ⟨hRed, hVal, -⟩
      · obtain ⟨Y1, hY1, hParY⟩ := ih hA₁
        refine ⟨.app Y1 P2, ?_, .app [] Y1 A₁ P2 P2' τ' τ'' ē' hParY hPar2⟩
        simpa [Network.Frame.fill] using
          Network.ProcStep.under_frame (Network.Frame.appL P2) hY1
      · exact absurd (hInt.isVal_iff.mpr hVal) hNV
      · exact absurd (hInt.isVal_iff.mpr hVal) hNV
  | appR P1 P1' P2 P2' τ' τ'' ē' hInt1 hInt2 ih1 ih2 =>
      rcases ProcStep.app_decomp hStep with ⟨A₁, rfl, hA₁⟩ | ⟨B₁, rfl, hB₁, hVal⟩ |
        ⟨hRed, hVal1, hVal2⟩
      · obtain ⟨Y1, hY1, hParY⟩ := ih1 hA₁
        refine ⟨.app Y1 P2, ?_, .app [] Y1 A₁ P2 P2' τ' τ'' ē' hParY hInt2.toPar⟩
        simpa [Network.Frame.fill] using
          Network.ProcStep.under_frame (Network.Frame.appL P2) hY1
      · -- the function side is a value on both ends, so the step is in the argument
        obtain ⟨Y2, hY2, hParY⟩ := ih2 hB₁
        have hP1val : IsVal P1 := hInt1.isVal_iff.mpr hVal
        match P1, hP1val with
        | .val u, _ =>
            refine ⟨.app (.val u) Y2, ?_, .app [] _ _ Y2 B₁ τ' τ'' ē' hInt1.toPar hParY⟩
            simpa [Network.Frame.fill] using
              Network.ProcStep.under_frame (Network.Frame.appR u) hY2
      · -- the root contraction: (p-app) or (p-bot)
        have hP1val : IsVal P1 := hInt1.isVal_iff.mpr hVal1
        have hP2val : IsVal P2 := hInt2.isVal_iff.mpr hVal2
        have hTy1 := hInt1.toPar.typed_left
        have hTy2 := hInt2.toPar.typed_left
        -- the argument's parallel step, re-indexed at the empty row
        have hArgNil : ParRed 𝔽 𝔻 Θ [] τ' ∅ P2 P2' :=
          ParRed.effSet_nil_of_isVal hInt2.toPar hP2val
        match P1, hP1val, P2, hP2val with
        | .val u, _, .val w, _ =>
          cases hRed with
          | pApp ty body' v =>
              obtain ⟨body, τb, ēb, rfl, hBody, hSubArr⟩ :=
                ParRed.val_target_lam hInt1.toPar
              obtain ⟨_t2, _e2, _t2', hEq, hDom, hCod, hEffSub⟩ :=
                Network.TySub.inv_arrow_left hSubArr
              obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq
              -- move the argument to the λ's own domain type
              have hvv : ParRed 𝔽 𝔻 Θ [] ty ∅ (.val w) (.val v) :=
                .sub _ _ _ τ' ty ∅ ∅ hArgNil hDom ⟨List.Subset.refl _, by simp [Network.pnEffSet]⟩
              have hv : Network.TypedN 𝔽 𝔻 Θ [] (.val w) ty ∅ := hvv.typed_left
              refine ⟨Network.substExp 0 w body, .step _ _ [] .ε (.pApp ty body w), ?_⟩
              have hsub := ParRed.subst (Γ₁ := []) hWFD hv hvv hBody
              exact .sub _ _ _ τb τ'' ēb ē' hsub hCod hEffSub
          | pBot =>
              -- `⊥` has no arrow type, so this is the `NTAppBot` case instead
              rcases ParRed.val_target_bot hInt1.toPar with rfl | ⟨i, -, hi⟩
              · cases Network.TySub.bot_left (Network.TypedN.inv_bot 𝔽 𝔻 Θ [] _ _ hTy1) rfl
              · simp at hi
  | appLBot P1 P1' P2 P2' ē' hNV hInt hPar2 ih =>
      rcases ProcStep.app_decomp hStep with ⟨A₁, rfl, hA₁⟩ | ⟨B₁, rfl, hB₁, hVal⟩ |
        ⟨hRed, hVal, -⟩
      · obtain ⟨Y1, hY1, hParY⟩ := ih hA₁
        refine ⟨.app Y1 P2, ?_, .appBot [] Y1 A₁ P2 P2' ē' hParY hPar2⟩
        simpa [Network.Frame.fill] using
          Network.ProcStep.under_frame (Network.Frame.appL P2) hY1
      · exact absurd (hInt.isVal_iff.mpr hVal) hNV
      · exact absurd (hInt.isVal_iff.mpr hVal) hNV
  | appRBot P1 P1' P2 P2' ē' hInt1 hInt2 ih1 ih2 =>
      rcases ProcStep.app_decomp hStep with ⟨A₁, rfl, hA₁⟩ | ⟨B₁, rfl, hB₁, hVal⟩ |
        ⟨hRed, hVal1, hVal2⟩
      · obtain ⟨Y1, hY1, hParY⟩ := ih1 hA₁
        refine ⟨.app Y1 P2, ?_, .appBot [] Y1 A₁ P2 P2' ē' hParY hInt2.toPar⟩
        simpa [Network.Frame.fill] using
          Network.ProcStep.under_frame (Network.Frame.appL P2) hY1
      · obtain ⟨Y2, hY2, hParY⟩ := ih2 hB₁
        have hP1val : IsVal P1 := hInt1.isVal_iff.mpr hVal
        match P1, hP1val with
        | .val u, _ =>
            refine ⟨.app (.val u) Y2, ?_, .appBot [] _ _ Y2 B₁ ē' hInt1.toPar hParY⟩
            simpa [Network.Frame.fill] using
              Network.ProcStep.under_frame (Network.Frame.appR u) hY2
      · -- the root contraction: only (p-bot), since a λ or a `fix` has no type `⊥`
        have hP1val : IsVal P1 := hInt1.isVal_iff.mpr hVal1
        have hP2val : IsVal P2 := hInt2.isVal_iff.mpr hVal2
        have hTy1 := hInt1.toPar.typed_left
        have hTy2 := hInt2.toPar.typed_left
        match P1, hP1val, P2, hP2val with
        | .val u, _, .val w, _ =>
          cases hRed with
          | pApp ty body' v =>
              obtain ⟨body, τb, ēb, rfl, -, hSubArr⟩ := ParRed.val_target_lam hInt1.toPar
              obtain ⟨_, _, _, hEq, -⟩ := Network.TySub.inv_arrow_left hSubArr
              cases hEq
          | pBot =>
              -- the argument is a closed value of type `⊥`, so it is `⊥` itself
              have hw : w = .bot := by
                rcases Network.val_bot hTy2 with ⟨i, rfl⟩ | rfl
                · exact absurd hTy2 (fun hv => var_not_typed hv (by simp))
                · rfl
              subst hw
              rcases ParRed.val_target_bot hInt1.toPar with rfl | ⟨i, -, hi⟩
              · have hRty : Network.TypedN 𝔽 𝔻 Θ [] (.val .bot) .bot ē' :=
                  Network.ProcRed.preservation 𝔽 𝔻 hWFF hWFD Θ [] _ _ .bot ē'
                    (.appBot Θ [] _ _ ē' hTy1 hTy2) .pBot
                exact ⟨.val .bot, .step _ _ [] .ε .pBot, ParRed.refl hRty⟩
              · simp at hi
  | ite Pc Pc' P1 P1' P2 P2' τ' ē' hIntC hPar1 hPar2 ihc =>
      rcases ProcStep.ite_decomp hStep with ⟨C₁, rfl, hC₁⟩ | ⟨hRed, hVal⟩
      · obtain ⟨Yc, hYc, hParY⟩ := ihc hC₁
        refine ⟨.ite Yc P1 P2, ?_, .ite [] Yc C₁ P1 P1' P2 P2' τ' ē' hParY hPar1 hPar2⟩
        simpa [Network.Frame.fill] using
          Network.ProcStep.under_frame (Network.Frame.ite P1 P2) hYc
      · -- the condition is already a boolean constant on both ends
        have hPcVal : IsVal Pc := hIntC.isVal_iff.mpr hVal
        match Pc, hPcVal with
        | .val u, _ =>
            cases hRed with
            | pIfTrue Pt Pe =>
                have : u = .const true := ParRed.val_target_const hIntC.toPar
                subst this
                exact ⟨P1, .step _ _ [] .ε (.pIfTrue P1 P2), hPar1⟩
            | pIfFalse Pt Pe =>
                have : u = .const false := ParRed.val_target_const hIntC.toPar
                subst this
                exact ⟨P2, .step _ _ [] .ε (.pIfFalse P1 P2), hPar2⟩
  | choose p l A A' τ' ē' hp hPar =>
      exact absurd hStep (fun hs => ProcStep.select_silent_absurd hs)
  | offer p brs brs' τ' ē' hp hNe hLbl hBrs =>
      exact absurd hStep (fun hs => ProcStep.offer_silent_absurd hs)
  | fix τk τ' ē' q brs brs' _ _ _ _ _ _ =>
      exact absurd hStep (fun hs => ProcStep.fix_offer_silent_absurd hs)
  | call f ps qs τ' ē' body hD hLen hNodup hΘ =>
      refine ⟨R, hStep, ParRed.refl ?_⟩
      exact Network.ProcStep.preservation 𝔽 𝔻 hWFF hWFD Θ [] _ R _ _
        (.call Θ [] f ps qs τ' ē' body hD hLen hNodup hΘ) hStep
  | handle A A' eff tx tk tr eb eb' rb rb' τ' ē' sig hSig hName hLen hNodup hTx hTk hEff hRet hIntBody ihBody =>
      generalize hPs : sig.params = qs at hLen hTx hTk
      have hΘ := Network.TypedN.handle_params_subset hWFF hWFD hIntBody.toPar.typed_left
      rcases ProcStep.handle_decomp hStep with ⟨A₁, rfl, hA₁⟩ | hRed
      · obtain ⟨Y, hY, hParY⟩ := ihBody hA₁
        refine ⟨.handle Y (.mk eff tx tk eb tr rb), ?_, ?_⟩
        · simpa [Network.Frame.fill] using
            Network.ProcStep.under_frame (Network.Frame.handle (.mk eff tx tk eb tr rb)) hY
        · exact .handle_qs [] qs Y A₁ eff tx tk tr eb eb' rb rb' τ' ē' sig
            hSig hName hPs hLen hNodup hTx hTk hEff hRet hParY
      · cases hRed with
        | pReturn hd v =>
            -- (p-return): the handled body is a value on both ends
            have hAval : IsVal A := hIntBody.isVal_iff.mpr (by simp [IsVal])
            match A, hAval with
            | .val v₀, _ =>
                have hvv : ParRed 𝔽 𝔻 Θ [] tr ∅ (.val v₀) (.val v) :=
                  ParRed.effSet_nil_of_isVal hIntBody.toPar (by simp [IsVal])
                have hv : Network.TypedN 𝔽 𝔻 Θ [] (.val v₀) tr ∅ := hvv.typed_left
                refine ⟨Network.substExp 0 v₀ rb, .step _ _ [] .ε (.pReturn _ v₀), ?_⟩
                exact ParRed.subst (Γ₁ := []) hWFD hv hvv hRet
        | pHandle ℰ hd v sigR hNotBound hSigR hNameR =>
            -- (p-handle): the body is a raise configuration, so by the parallel
            -- raise inversion the source is one too
            obtain ⟨ℰ₀, v₀, hAeq, hNB₀, hval, hcont⟩ :=
              ParRedInt.raise_inv hWFF hWFD hSigR hNameR hIntBody rfl hNotBound
            subst hAeq
            have hsig : sigR = sig := effSig_unique hWFF hSigR hSig (hNameR.trans hName.symm)
            subst hsig
            -- put the handler's annotations in canonical form, so that `tk`
            -- inside the handler and `tk` as an index stay in step
            subst hPs; subst hTx; subst hTk
            refine ⟨_, .step _ _ [] .ε
              (Network.ProcRed.pHandle ℰ₀
                (.mk eff (Network.substPNamesTy sigR.params eff.params sigR.argType)
                  (.arrow (Network.substPNamesTy sigR.params eff.params sigR.retType) ē' τ')
                  eb tr rb) v₀ sigR hNB₀ hSigR hNameR), ?_⟩
            -- substitute the raised value, then the continuation
            have hInner := ParRed.subst
              (Γ₁ := [.arrow (Network.substPNamesTy sigR.params eff.params sigR.retType) ē' τ'])
              hWFD (hval.typed_left) hval hEff
            simp only [List.length_cons, List.length_nil] at hInner
            have hPnArrow : Network.pnTy
                (.arrow (Network.substPNamesTy sigR.params eff.params sigR.retType) ē' τ') ⊆ Θ := by
              have hb := Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ _ eb τ' ē'
                (hEff.typed_left)
              have hWFsig := hWFF.2 sigR hSigR
              have hret : Network.pnTy
                  (Network.substPNamesTy sigR.params eff.params sigR.retType) ⊆ Θ :=
                (Network.procsub_in_ty sigR.params eff.params sigR.retType hLen
                  hWFsig.2.2).trans hΘ
              exact Finset.union_subset (Finset.union_subset hret hb.1) hb.2
            have hvvCont : ParRed 𝔽 𝔻 Θ []
                (.arrow (Network.substPNamesTy sigR.params eff.params sigR.retType) ē' τ') ∅
                (.val (.lam (Network.substPNamesTy sigR.params eff.params sigR.retType)
                  (.handle ((Network.shiftEvalCtx 0 1 ℰ₀).fill (.val (.var 0)))
                    (Network.shiftHandler 0 1
                      (.mk eff (Network.substPNamesTy sigR.params eff.params sigR.argType)
                        (.arrow (Network.substPNamesTy sigR.params eff.params sigR.retType) ē' τ')
                        eb tr rb)))))
                (.val (.lam (Network.substPNamesTy sigR.params eff.params sigR.retType)
                  (.handle ((Network.shiftEvalCtx 0 1 ℰ).fill (.val (.var 0)))
                    (Network.shiftHandler 0 1
                      (.mk eff (Network.substPNamesTy sigR.params eff.params sigR.argType)
                        (.arrow (Network.substPNamesTy sigR.params eff.params sigR.retType) ē' τ')
                        eb' tr rb'))))) := by
              refine .abs _ _ τ' ē' _ _ ?_ hPnArrow
              simp only [Network.shiftHandler]
              refine .handle_qs _ sigR.params _ _ eff _ _ tr _ _ _ _ τ' ē' sigR
                hSigR hNameR rfl hLen hNodup rfl rfl ?_ ?_ hcont
              · have := ParRed.shift (𝔽 := 𝔽) (𝔻 := 𝔻) (Θ := Θ)
                  (Γ₁ := [.arrow (Network.substPNamesTy sigR.params eff.params sigR.retType) ē' τ',
                    Network.substPNamesTy sigR.params eff.params sigR.argType])
                  (Δ := [Network.substPNamesTy sigR.params eff.params sigR.retType])
                  (Γ := []) hWFD hEff
                simpa using this
              · have := ParRed.shift (𝔽 := 𝔽) (𝔻 := 𝔻) (Θ := Θ) (Γ₁ := [tr])
                  (Δ := [Network.substPNamesTy sigR.params eff.params sigR.retType])
                  (Γ := []) hWFD hRet
                simpa using this
            exact ParRed.subst (Γ₁ := []) hWFD (hvvCont.typed_left) hvvCont hInner
  | raise sig eff A A' ē0 hSig hName hLen hNodup hPs hInt ih =>
      obtain ⟨A₁, rfl, hA₁⟩ := ProcStep.raise_decomp hStep
      obtain ⟨Y, hY, hParY⟩ := ih hA₁
      refine ⟨.raise eff Y, ?_, .raise [] sig eff Y A₁ _ hSig hName hLen hNodup hPs hParY⟩
      simpa [Network.Frame.fill] using
        Network.ProcStep.under_frame (Network.Frame.raise eff) hY
  | sub A A' τ₁ τ₂ ē₁ ē₂ _ hT hE ih =>
      obtain ⟨Y, hY, hParY⟩ := ih hStep
      exact ⟨Y, hY, .sub [] Y R τ₁ τ₂ ē₁ ē₂ hParY hT hE⟩

-- ─── Corollary 3 and Lemma 12 (bifurcation) ─────────────────────────────────

/-- **Corollary 3.**  Postponement, with the leftover put back into internal form by the
Main Lemma (Lemma 9). -/
theorem ParRedInt.postpone_int (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {τ : Ty} {ē : EffSet} {P Q R : Exp}
    (h : ParRedInt 𝔽 𝔻 Θ [] τ ē P Q)
    (hStep : Network.ProcEpsStep 𝔽 𝔻 Q R) :
    ∃ Y, Network.ProcEpsStar 𝔽 𝔻 P Y ∧ ParRedInt 𝔽 𝔻 Θ [] τ ē Y R := by
  obtain ⟨Y₀, hPY₀, hPar⟩ := h.postpone_eps hWFF hWFD hStep
  obtain ⟨-, S, hStar, hInt⟩ := hPar.toStrong hWFF hWFD rfl
  exact ⟨S, (Relation.ReflTransGen.single hPY₀).trans hStar, hInt⟩

/-- …along a whole evaluation sequence. -/
theorem ParRedInt.postpone_star (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {τ : Ty} {ē : EffSet} {P Q R : Exp}
    (h : ParRedInt 𝔽 𝔻 Θ [] τ ē P Q)
    (hStar : Network.ProcEpsStar 𝔽 𝔻 Q R) :
    ∃ Y, Network.ProcEpsStar 𝔽 𝔻 P Y ∧ ParRedInt 𝔽 𝔻 Θ [] τ ē Y R := by
  induction hStar generalizing P with
  | refl => exact ⟨P, .refl, h⟩
  | @tail B C _ hstep ih =>
      obtain ⟨Y, hPY, hInt⟩ := ih h
      obtain ⟨Z, hYZ, hIntZ⟩ := hInt.postpone_int hWFF hWFD hstep
      exact ⟨Z, hPY.trans hYZ, hIntZ⟩

abbrev ParStar (𝔽 : List Network.EffSig) (𝔻 : List Network.ProcDef) (Θ : Network.PCtx)
    (Γ : Network.TyCtx) (τ : Ty) (ē : EffSet) : Exp → Exp → Prop :=
  Relation.ReflTransGen (ParRed 𝔽 𝔻 Θ Γ τ ē)

abbrev ParIntStar (𝔽 : List Network.EffSig) (𝔻 : List Network.ProcDef) (Θ : Network.PCtx)
    (Γ : Network.TyCtx) (τ : Ty) (ē : EffSet) : Exp → Exp → Prop :=
  Relation.ReflTransGen (ParRedInt 𝔽 𝔻 Θ Γ τ ē)

/-- **Lemma 12 (Bifurcation).**  A parallel-reduction sequence can be rearranged
into real evaluation steps followed by internal steps only.  This is what the
network-level completeness argument runs on: once the chain `𝒩 ⇝* ⟦M⟧` is in
this shape, pushing it past a real step never turns a prophecy step into a real
one, so the induction on chain length terminates. -/
theorem ParStar.bifurcate (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {τ : Ty} {ē : EffSet} {P Q : Exp}
    (h : ParStar 𝔽 𝔻 Θ [] τ ē P Q) :
    ∃ S, Network.ProcEpsStar 𝔽 𝔻 P S ∧ ParIntStar 𝔽 𝔻 Θ [] τ ē S Q := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨Q, .refl, .refl⟩
  | @head A B hAB _ ih =>
      -- `A ⇛ B ⇛* Q`: split the first step by Lemma 9, then push its internal
      -- remainder past the evaluation steps the tail starts with
      obtain ⟨S, hBS, hIntStar⟩ := ih
      obtain ⟨-, S₀, hAS₀, hInt₀⟩ := hAB.toStrong hWFF hWFD rfl
      obtain ⟨S₁, hS₀S₁, hIntS₁⟩ := hInt₀.postpone_star hWFF hWFD hBS
      exact ⟨S₁, hAS₀.trans hS₀S₁, .head hIntS₁ hIntStar⟩

end Prophecy

end EnChor

import Choreff.Prophecy.Par.ToStrong

/-!
# Postponement and bifurcation

`ParRedInt.raise_inv`, `ParRedInt.postpone` (Crary's Lemma 7) and `ParStar.bifurcate` (Lemma 9).
-/

namespace Choreff
open Network (Proc Ty TyCtx PCtx TypedN EffSig ProcDef WFProcDefs WFEffSigs)
open Prophecy (ProphecyRed ProphecyProcRed ProphecyProcRedStar)

namespace Prophecy
variable {FSig : List Network.EffSig} {D : List Network.ProcDef} {Θ : Network.PCtx}

def RaiseInvConcl (FSig : List Network.EffSig) (D : List Network.ProcDef) (Θ : Network.PCtx)
    (sig : Network.EffSig) (eff : Effect) (τ : Ty) (ē : List Effect)
    (A : Proc) (ctx : Network.EvalCtx) (v : Network.Val) : Prop :=
  ∃ (ctx₀ : Network.EvalCtx) (v₀ : Network.Val),
    A = ctx₀.fill (.raise eff (.val v₀)) ∧
    eff ∉ ctx₀.boundHandlers ∧
    ParRed FSig D Θ [] (Network.substPNamesTy sig.params eff.params sig.argType) []
      (.val v₀) (.val v) ∧
    ∀ (τret : Ty),
      (∀ (τh : Ty) (ēh : List Effect),
        Network.TypedN FSig D Θ [] (.raise eff (.val v₀)) τh ēh →
        Network.TypedN FSig D Θ (τret :: []) (.val (.var 0)) τh []) →
      ParRed FSig D Θ (τret :: []) τ ē
        ((Network.shiftEvalCtx 0 1 ctx₀).fill (.val (.var 0)))
        ((Network.shiftEvalCtx 0 1 ctx).fill (.val (.var 0)))

theorem ParRedInt.raise_inv (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {sig : Network.EffSig} (hSig : sig ∈ FSig) {eff : Effect} (hName : sig.name = eff.name)
    {τ : Ty} {ē : List Effect} {A B : Proc}
    (h : ParRedInt FSig D Θ [] τ ē A B) :
    ∀ {ctx : Network.EvalCtx} {v : Network.Val},
      B = ctx.fill (.raise eff (.val v)) →
      eff ∉ ctx.boundHandlers →
      RaiseInvConcl FSig D Θ sig eff τ ē A ctx v := by
  induction h with
  | val τ' ē' u u' _ =>
      intro ctx v hEq _
      exact absurd hEq.symm (Network.EvalCtx.fill_raise_ne_val ctx _ _ _)
  | choose p l A A' τ' ē' hp hPar =>
      intro ctx v hEq _
      exact absurd hEq.symm Network.EvalCtx.fill_raise_ne_select
  | offer p brs brs' τ' ē' hp hNe hLbl hBrs =>
      intro ctx v hEq _
      exact absurd hEq.symm Network.EvalCtx.fill_raise_ne_offer
  | mu τk τ' ē' q brs brs' _ _ _ _ _ _ =>
      intro ctx v hEq _
      exact absurd hEq.symm Network.EvalCtx.fill_raise_ne_mu
  | muBot τk τ' ē' _ _ _ =>
      intro ctx v hEq _
      exact absurd hEq.symm Network.EvalCtx.fill_raise_ne_mu
  | call f ps qs τ' ē' body hD hLen hNodup hΘ =>
      intro ctx v hEq _
      exact absurd hEq.symm Network.EvalCtx.fill_raise_ne_call
  | sub A' B' τ₁ τ₂ ē₁ ē₂ _ hT hE ih =>
      intro ctx v hEq hNB
      obtain ⟨ctx₀, v₀, hA, hNB₀, hval, hcont⟩ := ih hEq hNB
      exact ⟨ctx₀, v₀, hA, hNB₀, hval,
        fun τret hFill => .sub _ _ _ τ₁ τ₂ ē₁ ē₂ (hcont τret hFill) hT hE⟩
  | appL P1 P1' P2 P2' τ' τ'' ē' hNV hInt hPar2 ih =>
      intro ctx v hEq hNB
      have hNV' : ¬ IsVal P1' := fun hv => hNV (hInt.isVal_iff.mpr hv)
      obtain ⟨ctx₁, rfl, hP1'⟩ := Network.EvalCtx.fill_raise_frame_shape
        (Fr := Network.Frame.appL P2') (X := P1')
        (fun w hw => hNV' (by rw [hw]; simp [IsVal])) (by simpa [Network.Frame.fill] using hEq.symm)
      have hNB₁ : eff ∉ ctx₁.boundHandlers := fun hm =>
        hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
      obtain ⟨ctx₀, v₀, hA, hNB₀, hval, hcont⟩ := ih hP1' hNB₁
      refine ⟨ctx₀ ++ [.appL P2], v₀, by rw [Network.EvalCtx.fill_snoc, ← hA]; rfl, ?_, hval, ?_⟩
      · intro hm
        rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
        · exact hNB₀ h1
        · simp [Network.EvalCtx.boundHandlers] at h2
      · intro τret hFill
        rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
          Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
        simp only [Network.shiftFrame, Network.Frame.fill]
        exact .app _ _ _ _ _ τ' τ'' ē' (hcont τret hFill)
          (by simpa using ParRed.shift (Γ₁ := []) (Δ := [τret]) hWFD hPar2)
  | appR P1 P1' P2 P2' τ' τ'' ē' hInt1 hInt2 ih1 ih2 =>
      intro ctx v hEq hNB
      by_cases hV : IsVal P1'
      · -- the function is a value, so the raise sits in the argument
        match P1', hV with
        | .val u', _ =>
            obtain ⟨ctx₁, rfl, hP2'⟩ := Network.EvalCtx.fill_raise_appR_shape hEq.symm
            have hNB₁ : eff ∉ ctx₁.boundHandlers := fun hm =>
              hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
            obtain ⟨ctx₀, v₀, hA, hNB₀, hval, hcont⟩ := ih2 hP2' hNB₁
            have hP1val : IsVal P1 := hInt1.isVal_iff.mpr (by simp [IsVal])
            match P1, hP1val with
            | .val u, _ =>
                refine ⟨ctx₀ ++ [.appR u], v₀,
                  by rw [Network.EvalCtx.fill_snoc, ← hA]; rfl, ?_, hval, ?_⟩
                · intro hm
                  rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
                  · exact hNB₀ h1
                  · simp [Network.EvalCtx.boundHandlers] at h2
                · intro τret hFill
                  rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
                    Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
                  simp only [Network.shiftFrame, Network.Frame.fill]
                  exact .app _ _ _ _ _ τ' τ'' ē'
                    (by simpa using ParRed.shift (Γ₁ := []) (Δ := [τret]) hWFD hInt1.toPar)
                    (hcont τret hFill)
      · -- the function is not a value: the raise is there
        obtain ⟨ctx₁, rfl, hP1'⟩ := Network.EvalCtx.fill_raise_frame_shape
          (Fr := Network.Frame.appL P2') (X := P1')
          (fun w hw => hV (by rw [hw]; simp [IsVal])) (by simpa [Network.Frame.fill] using hEq.symm)
        have hNB₁ : eff ∉ ctx₁.boundHandlers := fun hm =>
          hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
        obtain ⟨ctx₀, v₀, hA, hNB₀, hval, hcont⟩ := ih1 hP1' hNB₁
        refine ⟨ctx₀ ++ [.appL P2], v₀, by rw [Network.EvalCtx.fill_snoc, ← hA]; rfl, ?_, hval, ?_⟩
        · intro hm
          rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
          · exact hNB₀ h1
          · simp [Network.EvalCtx.boundHandlers] at h2
        · intro τret hFill
          rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
            Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
          simp only [Network.shiftFrame, Network.Frame.fill]
          exact .app _ _ _ _ _ τ' τ'' ē' (hcont τret hFill)
            (by simpa using ParRed.shift (Γ₁ := []) (Δ := [τret]) hWFD hInt2.toPar)
  | appLBot P1 P1' P2 P2' ē' hNV hInt hPar2 ih =>
      intro ctx v hEq hNB
      have hNV' : ¬ IsVal P1' := fun hv => hNV (hInt.isVal_iff.mpr hv)
      obtain ⟨ctx₁, rfl, hP1'⟩ := Network.EvalCtx.fill_raise_frame_shape
        (Fr := Network.Frame.appL P2') (X := P1')
        (fun w hw => hNV' (by rw [hw]; simp [IsVal])) (by simpa [Network.Frame.fill] using hEq.symm)
      have hNB₁ : eff ∉ ctx₁.boundHandlers := fun hm =>
        hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
      obtain ⟨ctx₀, v₀, hA, hNB₀, hval, hcont⟩ := ih hP1' hNB₁
      refine ⟨ctx₀ ++ [.appL P2], v₀, by rw [Network.EvalCtx.fill_snoc, ← hA]; rfl, ?_, hval, ?_⟩
      · intro hm
        rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
        · exact hNB₀ h1
        · simp [Network.EvalCtx.boundHandlers] at h2
      · intro τret hFill
        rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
          Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
        simp only [Network.shiftFrame, Network.Frame.fill]
        exact .appBot _ _ _ _ _ ē' (hcont τret hFill)
          (by simpa using ParRed.shift (Γ₁ := []) (Δ := [τret]) hWFD hPar2)
  | appRBot P1 P1' P2 P2' ē' hInt1 hInt2 ih1 ih2 =>
      intro ctx v hEq hNB
      by_cases hV : IsVal P1'
      · -- the function is a value, so the raise sits in the argument
        match P1', hV with
        | .val u', _ =>
            obtain ⟨ctx₁, rfl, hP2'⟩ := Network.EvalCtx.fill_raise_appR_shape hEq.symm
            have hNB₁ : eff ∉ ctx₁.boundHandlers := fun hm =>
              hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
            obtain ⟨ctx₀, v₀, hA, hNB₀, hval, hcont⟩ := ih2 hP2' hNB₁
            have hP1val : IsVal P1 := hInt1.isVal_iff.mpr (by simp [IsVal])
            match P1, hP1val with
            | .val u, _ =>
                refine ⟨ctx₀ ++ [.appR u], v₀,
                  by rw [Network.EvalCtx.fill_snoc, ← hA]; rfl, ?_, hval, ?_⟩
                · intro hm
                  rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
                  · exact hNB₀ h1
                  · simp [Network.EvalCtx.boundHandlers] at h2
                · intro τret hFill
                  rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
                    Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
                  simp only [Network.shiftFrame, Network.Frame.fill]
                  exact .appBot _ _ _ _ _ ē'
                    (by simpa using ParRed.shift (Γ₁ := []) (Δ := [τret]) hWFD hInt1.toPar)
                    (hcont τret hFill)
      · -- the function is not a value: the raise is there
        obtain ⟨ctx₁, rfl, hP1'⟩ := Network.EvalCtx.fill_raise_frame_shape
          (Fr := Network.Frame.appL P2') (X := P1')
          (fun w hw => hV (by rw [hw]; simp [IsVal])) (by simpa [Network.Frame.fill] using hEq.symm)
        have hNB₁ : eff ∉ ctx₁.boundHandlers := fun hm =>
          hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
        obtain ⟨ctx₀, v₀, hA, hNB₀, hval, hcont⟩ := ih1 hP1' hNB₁
        refine ⟨ctx₀ ++ [.appL P2], v₀, by rw [Network.EvalCtx.fill_snoc, ← hA]; rfl, ?_, hval, ?_⟩
        · intro hm
          rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
          · exact hNB₀ h1
          · simp [Network.EvalCtx.boundHandlers] at h2
        · intro τret hFill
          rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
            Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
          simp only [Network.shiftFrame, Network.Frame.fill]
          exact .appBot _ _ _ _ _ ē' (hcont τret hFill)
            (by simpa using ParRed.shift (Γ₁ := []) (Δ := [τret]) hWFD hInt2.toPar)
  | ite Pc Pc' P1 P1' P2 P2' τ' ē' hIntC hPar1 hPar2 ihc =>
      intro ctx v hEq hNB
      obtain ⟨ctx₁, rfl, hPc'⟩ := EvalCtx.fill_raise_ite_shape hEq.symm
      have hNB₁ : eff ∉ ctx₁.boundHandlers := fun hm =>
        hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
      obtain ⟨ctx₀, v₀, hA, hNB₀, hval, hcont⟩ := ihc hPc' hNB₁
      refine ⟨ctx₀ ++ [.ite P1 P2], v₀, by rw [Network.EvalCtx.fill_snoc, ← hA]; rfl, ?_, hval, ?_⟩
      · intro hm
        rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
        · exact hNB₀ h1
        · simp [Network.EvalCtx.boundHandlers] at h2
      · intro τret hFill
        rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
          Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
        simp only [Network.shiftFrame, Network.Frame.fill]
        exact .ite _ _ _ _ _ _ _ τ' ē' (hcont τret hFill)
          (by simpa using ParRed.shift (Γ₁ := []) (Δ := [τret]) hWFD hPar1)
          (by simpa using ParRed.shift (Γ₁ := []) (Δ := [τret]) hWFD hPar2)
  | handle A' B' eff' tx tk tr eb eb' rb rb' τ' ē' sig' hSig' hName' hLen hNodup hTx hTk hEff hRet hIntBody ihBody =>
      generalize hPs : sig'.params = qs at hLen hTx hTk
      intro ctx v hEq hNB
      obtain ⟨ctx₁, rfl, hB'⟩ := Network.EvalCtx.fill_raise_handle_shape hEq.symm
      have hNB₁ : eff ∉ ctx₁.boundHandlers := fun hm =>
        hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
      obtain ⟨ctx₀, v₀, hA, hNB₀, hval, hcont⟩ := ihBody hB' hNB₁
      refine ⟨ctx₀ ++ [.handle (.mk eff' tx tk eb tr rb)], v₀,
        by rw [Network.EvalCtx.fill_snoc, ← hA]; rfl, ?_, hval, ?_⟩
      · intro hm
        rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
        · exact hNB₀ h1
        · -- the handler's own effect is not `eff`, since it is not caught in `ctx`
          refine hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inr ?_))
          simpa [Network.EvalCtx.boundHandlers, Network.Handler.eff] using h2
      · intro τret hFill
        rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
          Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
        simp only [Network.shiftFrame, Network.Frame.fill, Network.shiftHandler]
        exact .handle_qs _ qs _ _ eff' tx tk tr _ _ _ _ τ' ē' sig'
          hSig' hName' hPs hLen hNodup hTx hTk
          (by simpa using ParRed.shift (Γ₁ := [tk, tx]) (Δ := [τret]) hWFD hEff)
          (by simpa using ParRed.shift (Γ₁ := [tr]) (Δ := [τret]) hWFD hRet)
          (hcont τret hFill)
  | raise sig' eff' A' B' hSig' hName' hLen hNodup hPs hInt ih =>
      intro ctx v hEq hNB
      rcases Network.EvalCtx.fill_raise_raise_shape hEq.symm with ⟨rfl, rfl, hB'⟩ | ⟨ctx₁, rfl, hB'⟩
      · -- the tracked raise IS this one
        have hAval : IsVal A' := hInt.isVal_iff.mpr (by rw [hB']; simp [IsVal])
        match A', hAval with
        | .val v₀, _ =>
            have hsig : sig' = sig := effSig_unique hWFF hSig' hSig (hName'.trans hName.symm)
            subst hsig
            refine ⟨[], v₀, rfl, by simp [Network.EvalCtx.boundHandlers], ?_, ?_⟩
            · exact hB' ▸ hInt.toPar
            · intro τret hFill
              -- both contexts are empty: the filler relates to itself
              have hParA := ParRed.raise (FSig := FSig) (D := D) (Θ := Θ) []
                sig' eff' (.val v₀) B' hSig' hName' hLen hNodup hPs hInt.toPar
              have hVar := hFill _ _ (hParA.typed_left)
              simp only [Network.shiftEvalCtx, List.map_nil, Network.EvalCtx.fill_nil]
              refine .sub _ _ _ _ _ [] _ (ParRed.refl hVar)
                (Network.TySub.refl Θ _ ?_) ⟨List.nil_subset _, ?_⟩
              · exact (Network.TypedN.pn_subset_pctx FSig D hWFF hWFD Θ _ _ _ _ hVar).1
              · simpa [Network.pnEffSet, Network.pnEff] using hPs
      · -- the tracked raise is inside this raise's argument
        have hNB₁ : eff ∉ ctx₁.boundHandlers := fun hm =>
          hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
        obtain ⟨ctx₀, v₀, hA, hNB₀, hval, hcont⟩ := ih hB' hNB₁
        refine ⟨ctx₀ ++ [.raise eff'], v₀,
          by rw [Network.EvalCtx.fill_snoc, ← hA]; rfl, ?_, hval, ?_⟩
        · intro hm
          rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
          · exact hNB₀ h1
          · simp [Network.EvalCtx.boundHandlers] at h2
        · intro τret hFill
          rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
            Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
          simp only [Network.shiftFrame, Network.Frame.fill]
          exact .raise _ sig' eff' _ _ hSig' hName' hLen hNodup hPs (hcont τret hFill)
  | step τ' ē' X X₁ X' hX hNC hRest ih =>
      intro ctx v hEq hNB
      obtain ⟨ctx₁, v₁, hX₁, hNB₁, hval, hcont⟩ := ih hEq hNB
      cases hNC with
      | prune q brs brs' hSub hNe => exact absurd hX₁.symm Network.EvalCtx.fill_raise_ne_offer
      | muUnfold tk q brs =>
          simp only [Network.substProc] at hX₁
          exact absurd hX₁.symm Network.EvalCtx.fill_raise_ne_offer
      | botVar _ _ => exact absurd hX₁.symm (Network.EvalCtx.fill_raise_ne_val ctx₁ _ _ _)
      | bottom Q =>
          obtain ⟨ctx₂, rfl, hQ⟩ := Network.EvalCtx.fill_raise_appR_shape hX₁.symm
          refine ⟨ctx₂ ++ [.appR .bot], v₁,
            by rw [Network.EvalCtx.fill_snoc, ← hQ]; rfl, ?_, hval, ?_⟩
          · intro hm
            rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
            · exact hNB₁ ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl h1))
            · simp [Network.EvalCtx.boundHandlers] at h2
          · intro τret hFill
            have hT : Network.TypedN FSig D Θ (τret :: [])
                ((Network.shiftEvalCtx 0 1 (ctx₂ ++ [Network.Frame.appR .bot])).fill
                  (.val (.var 0))) τ' ē' := by
              refine raise_fill_typed hWFF hWFD ?_ hFill
              rw [Network.EvalCtx.fill_snoc, ← hQ]
              exact hX
            refine .step _ τ' ē' _ _ _ hT ?_ (hcont τret hFill)
            rw [Network.shiftEvalCtx_snoc, Network.EvalCtx.fill_snoc,
              Network.shiftEvalCtx_snoc, Network.EvalCtx.fill_snoc]
            simp only [Network.shiftFrame, Network.shiftVal, Network.Frame.fill]
            exact .bottom _
      | handleRet Q hd hSide =>
          -- mirror of the `bottom` case: the `(λ x:τ_r. P_ret) •` frame came from a
          -- `handle` frame, and the raise is untouched
          obtain ⟨ē'', hSub'', hNotIn, hQty⟩ := hSide
          obtain ⟨ctx₂, rfl, hQ⟩ := Network.EvalCtx.fill_raise_appR_shape hX₁.symm
          have hNB₂ : eff ∉ ctx₂.boundHandlers := fun hm =>
            hNB₁ ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
          have hEffNe : eff ≠ hd.eff := fun hEq' =>
            hNotIn (hEq' ▸ raise_in_effSet hWFF hWFD ctx₂ eff v₁ hNB₂ (by rw [hQ] at hQty; exact hQty))
          refine ⟨ctx₂ ++ [.handle hd], v₁,
            by rw [Network.EvalCtx.fill_snoc, ← hQ]; rfl, ?_, hval, ?_⟩
          · intro hm
            rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
            · exact hNB₂ h1
            · simp only [Network.EvalCtx.boundHandlers, List.mem_singleton] at h2
              exact hEffNe h2
          · intro τret hFill
            have hT : Network.TypedN FSig D Θ (τret :: [])
                ((Network.shiftEvalCtx 0 1 (ctx₂ ++ [Network.Frame.handle hd])).fill
                  (.val (.var 0))) τ' ē' := by
              refine raise_fill_typed hWFF hWFD ?_ hFill
              rw [Network.EvalCtx.fill_snoc, ← hQ]
              exact hX
            have hTside : Network.TypedN FSig D Θ (τret :: [])
                ((Network.shiftEvalCtx 0 1 ctx₂).fill (Proc.val (Network.Val.var 0)))
                hd.retVarTy ē'' :=
              raise_fill_typed hWFF hWFD (by rw [hQ] at hQty; exact hQty) hFill
            refine .step _ τ' ē' _ _ _ hT ?_ (hcont τret hFill)
            rw [Network.shiftEvalCtx_snoc, Network.EvalCtx.fill_snoc,
              Network.shiftEvalCtx_snoc, Network.EvalCtx.fill_snoc]
            simp only [Network.shiftFrame, Network.shiftVal, Network.Frame.fill]
            have := ProphecyRed.handleRet (FSig := FSig) (D := D) (Θ := Θ) (Γ := [τret])
              (ē := ē') ((Network.shiftEvalCtx 0 1 ctx₂).fill (Proc.val (Network.Val.var 0)))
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
      | commute Fr B0 R hSide =>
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
              obtain ⟨ctx₂, rfl, hQ⟩ := Network.EvalCtx.fill_raise_appR_shape hX₁.symm
              have hNB₂ : eff ∉ ctx₂.boundHandlers := fun hm =>
                hNB₁ ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
              refine ⟨ctx₂ ++ [.appR (.lam t R)] ++ [Fr], v₁, ?_, ?_, hval, ?_⟩
              · rw [Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc, ← hQ]; rfl
              · intro hm
                rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hm with h1 | h2
                · rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp h1 with h3 | h4
                  · exact hNB₂ h3
                  · simp [Network.EvalCtx.boundHandlers] at h4
                · -- `Fr` cannot be a handler for `eff`: the side condition types
                  -- the argument without it, but the argument raises it
                  cases Fr with
                  | handle h₀ =>
                      obtain ⟨ē'', hSub'', hNotIn, hQty⟩ := hSide h₀ rfl t Q rfl
                      have hIn : eff ∈ ē'' :=
                        raise_in_effSet hWFF hWFD ctx₂ eff v₁ hNB₂ (by rw [hQ] at hQty; exact hQty)
                      simp only [Network.EvalCtx.boundHandlers, List.mem_singleton] at h2
                      exact hNotIn (h2 ▸ hIn)
                  | appL _ => simp [Network.EvalCtx.boundHandlers] at h2
                  | appR _ => simp [Network.EvalCtx.boundHandlers] at h2
                  | ite _ _ => simp [Network.EvalCtx.boundHandlers] at h2
                  | raise _ => simp [Network.EvalCtx.boundHandlers] at h2
              · intro τret hFill
                -- the same `commute`, one binder deeper (cf. raise_prophecy_converse_aux)
                have hT : Network.TypedN FSig D Θ (τret :: [])
                    ((Network.shiftEvalCtx 0 1
                      (ctx₂ ++ [Network.Frame.appR (.lam t R)] ++ [Fr])).fill
                        (.val (.var 0))) τ' ē' := by
                  refine raise_fill_typed hWFF hWFD ?_ hFill
                  rw [Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc, ← hQ]
                  exact hX
                have hSC : Network.shiftProc 1 1 ((Network.shiftFrame 0 1 Fr).fill R)
                    = (Network.shiftFrame 0 1 (Network.shiftFrame 0 1 Fr)).fill
                        (Network.shiftProc 1 1 R) := by
                  rw [Network.shiftProc_frame_fill]
                  have hC := Network.shift_comm_frame 0 1 1 0 Fr
                  simp only [Nat.zero_add, Nat.add_zero] at hC
                  rw [hC]
              -- the same `commute`, one binder deeper
                have hCom : ProphecyRed FSig D Θ [τret] ē'
                    ((Network.shiftFrame 0 1 Fr).fill
                      ((Network.DegenerateFrame.lamapp t
                        ((Network.shiftEvalCtx 0 1 ctx₂).fill (.val (.var 0)))).fill
                          (Network.shiftProc 1 1 R)))
                    ((Network.DegenerateFrame.lamapp t
                      ((Network.shiftEvalCtx 0 1 ctx₂).fill (.val (.var 0)))).fill
                        ((Network.shiftFrame 0 1 (Network.shiftFrame 0 1 Fr)).fill
                          (Network.shiftProc 1 1 R))) := by
                  refine ProphecyRed.commute (Network.shiftFrame 0 1 Fr)
                    (Network.DegenerateFrame.lamapp t
                      ((Network.shiftEvalCtx 0 1 ctx₂).fill (.val (.var 0))))
                    (Network.shiftProc 1 1 R) ?_
                  rintro h hFrEq t' Q' hBEq
                  simp only [Network.DegenerateFrame.lamapp.injEq] at hBEq
                  obtain ⟨rfl, rfl⟩ := hBEq
                  cases Fr with
                  | handle h₀ =>
                      simp only [Network.shiftFrame, Network.Frame.handle.injEq] at hFrEq
                      subst hFrEq
                      obtain ⟨ē'', hSub'', hNotIn, hQty⟩ := hSide h₀ rfl t Q rfl
                      refine ⟨ē'', hSub'', ?_, ?_⟩
                      · cases h₀ with
                        | mk e tx tk be tr br =>
                            simpa [Network.shiftHandler, Network.Handler.eff] using hNotIn
                      · exact raise_fill_typed hWFF hWFD (by rw [hQ] at hQty; exact hQty) hFill
                  | appL _ => simp [Network.shiftFrame] at hFrEq
                  | appR _ => simp [Network.shiftFrame] at hFrEq
                  | ite _ _ => simp [Network.shiftFrame] at hFrEq
                  | raise _ => simp [Network.shiftFrame] at hFrEq
                refine .step _ τ' ē' _ _ _ hT ?_ (hcont τret hFill)
                simp only [Network.shiftEvalCtx_snoc, Network.EvalCtx.fill_snoc]
                -- both sides reduce to the `commute` instance once the concrete
                -- frames are unfolded; `hSC` is the only non-definitional step
                show ProphecyRed FSig D Θ [τret] ē'
                    ((Network.shiftFrame 0 1 Fr).fill
                      (Proc.app (Proc.val (Network.Val.lam t (Network.shiftProc 1 1 R)))
                        ((Network.shiftEvalCtx 0 1 ctx₂).fill (Proc.val (Network.Val.var 0)))))
                    (Proc.app (Proc.val (Network.Val.lam t
                        (Network.shiftProc 1 1 ((Network.shiftFrame 0 1 Fr).fill R))))
                      ((Network.shiftEvalCtx 0 1 ctx₂).fill (Proc.val (Network.Val.var 0))))
                rw [hSC]
                exact hCom

-- ─── Lemma 7: postponement ──────────────────────────────────────────────────
--
-- If an internal parallel step is followed by a real step, the real step can be
-- done FIRST, and what is left is a single parallel step.  "A single one" is the
-- whole point: it is what lets bifurcation (Lemma 9) induct on the length of a
-- `⇛*` chain without the chain growing.
--
-- Stated for silent steps, which is what Corollary 8 and Lemma 9 consume.  The
-- labelled version is what the final completeness argument will push through a
-- `com`/`sel` step; it is the same case analysis, but its conclusion needs the
-- target to be typable (Gap 1 — a `recv` may return a constant of any type), so
-- it belongs with that argument rather than here.
--
-- Every congruence case is proved.  Two root-contraction cases remain, both
-- needing machinery Crary's proof has no analogue of:
--
--  * `appR` with both sides already values — (p-app), (fix) and (p-bot).  Needs
--    inversions for `ParRed` into a value, in the style of `val_target_const`
--    below (if the target is `λ t. body'` the source is `λ t. body` with
--    `body ⇛ body'`; `ProphecyRed.from_val` pins down the only root rule
--    available on a value).  The β and fix sub-cases then close with
--    `ParRed.subst`, which is what Crary's Lemma 5 is for, and (p-bot) with the
--    `⊥`-typing argument `ncStep_postpone` already uses.
--
--  * `handle` whose body is a raise configuration, i.e. the (p-handle) step.
--    Needs a parallel-step version of `raise_prophecy_converse`: from
--    `A ⇛ᵢₙₜ ℰ[raise_F v]` recover `A = ℰ₀[raise_F v₀]` with `v₀ ⇛ v` and
--    `ℰ₀[y] ⇛ ℰ[y]`.  The single-step version is proved (Prophecy/Substitution),
--    but its continuation clause produces `⇝*`, and postponement needs ONE
--    parallel step, so it has to be redone at `ParRed`.  This is the largest
--    remaining piece of the bifurcation argument.  (p-return) in the same case
--    needs only the value inversion.

theorem ParRedInt.postpone (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {τ : Ty} {ē : List Effect} {P Q R : Proc}
    (h : ParRedInt FSig D Θ [] τ ē P Q)
    (hStep : SilentStep FSig D Q R) :
    ∃ Y, SilentStep FSig D P Y ∧ ParRed FSig D Θ [] τ ē Y R := by
  induction h generalizing R with
  | step τ' ē' A A₁ A' hA hNC _ ih =>
      -- the root rule commutes with the real step (Lemma R), and what is left of
      -- it is again a root rule
      obtain ⟨Y₁, hA₁Y₁, hPar⟩ := ih hStep
      obtain ⟨Y, hAY, hcase⟩ := ncStep_postpone hWFF hWFD hA hNC hA₁Y₁
      refine ⟨Y, hAY, ?_⟩
      rcases hcase with rfl | hNC'
      · exact hPar
      · exact .step [] τ' ē' Y Y₁ R
          (Network.ProcStep.preservation FSig D hWFF hWFD Θ [] A Y τ' ē' hA hAY)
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
      · -- the root contraction: (p-app), (fix) or (p-bot)
        have hP1val : IsVal P1 := hInt1.isVal_iff.mpr hVal1
        have hP2val : IsVal P2 := hInt2.isVal_iff.mpr hVal2
        have hTy1 := hInt1.toPar.typed_left
        have hTy2 := hInt2.toPar.typed_left
        -- the argument's parallel step, re-indexed at the empty row
        have hArgNil : ParRed FSig D Θ [] τ' [] P2 P2' :=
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
              have hvv : ParRed FSig D Θ [] ty [] (.val w) (.val v) :=
                .sub _ _ _ τ' ty [] [] hArgNil hDom ⟨List.Subset.refl _, by simp [Network.pnEffSet]⟩
              have hv : Network.TypedN FSig D Θ [] (.val w) ty [] := hvv.typed_left
              refine ⟨Network.substProc 0 w body, .step _ _ [] .silent (.pApp ty body w), ?_⟩
              have hsub := ParRed.subst (Γ₁ := []) hWFD hv hvv hBody
              exact .sub _ _ _ τb τ'' ēb ē' hsub hCod hEffSub
          | pFix tf ty body' v =>
              obtain ⟨body, τb, ēb, rfl, rfl, hBody, hFix, hSubArr⟩ :=
                ParRed.val_target_fix hInt1.toPar
              obtain ⟨_t2, _e2, _t2', hEq, hDom, hCod, hEffSub⟩ :=
                Network.TySub.inv_arrow_left hSubArr
              obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq
              have hvv : ParRed FSig D Θ [] ty [] (.val w) (.val v) :=
                .sub _ _ _ τ' ty [] [] hArgNil hDom ⟨List.Subset.refl _, by simp [Network.pnEffSet]⟩
              have hv : Network.TypedN FSig D Θ [] (.val w) ty [] := hvv.typed_left
              have hvFix : Network.TypedN FSig D Θ [] (.val (.fix (.arrow ty ēb τb) ty body))
                  (.arrow ty ēb τb) [] := hFix.typed_left
              refine ⟨Network.substProc 0 w (Network.substProc 1 (.fix (.arrow ty ēb τb) ty body) body),
                .step _ _ [] .silent (.pFix (.arrow ty ēb τb) ty body w), ?_⟩
              -- substitute the recursive value at index 1, then the argument at 0
              have hInner := ParRed.subst (Γ₁ := [ty]) hWFD hvFix hFix hBody
              simp only [List.length_cons, List.length_nil] at hInner
              have hOuter := ParRed.subst (Γ₁ := []) hWFD hv hvv hInner
              exact .sub _ _ _ τb τ'' ēb ē' hOuter hCod hEffSub
          | pBot =>
              -- `⊥` has no arrow type, so this is the `NTAppBot` case instead
              rcases ParRed.val_target_bot hInt1.toPar with rfl | ⟨i, -, hi⟩
              · cases Network.TySub.bot_left (Network.TypedN.inv_bot FSig D Θ [] _ _ hTy1) rfl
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
      · -- the root contraction: only (p-bot), since a λ or μ has no type `⊥`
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
          | pFix tf ty body' v =>
              obtain ⟨body, τb, ēb, rfl, rfl, -, -, hSubArr⟩ := ParRed.val_target_fix hInt1.toPar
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
              · have hRty : Network.TypedN FSig D Θ [] (.val .bot) .bot ē' :=
                  Network.ProcRed.preservation FSig D hWFF hWFD Θ [] _ _ .bot ē'
                    (.appBot Θ [] _ _ ē' hTy1 hTy2) .pBot
                exact ⟨.val .bot, .step _ _ [] .silent .pBot, ParRed.refl hRty⟩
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
                have : u = .const (.bool true) := ParRed.val_target_const hIntC.toPar
                subst this
                exact ⟨P1, .step _ _ [] .silent (.pIfTrue P1 P2), hPar1⟩
            | pIfFalse Pt Pe =>
                have : u = .const (.bool false) := ParRed.val_target_const hIntC.toPar
                subst this
                exact ⟨P2, .step _ _ [] .silent (.pIfFalse P1 P2), hPar2⟩
  | choose p l A A' τ' ē' hp hPar =>
      exact absurd hStep (fun hs => ProcStep.select_silent_absurd hs)
  | offer p brs brs' τ' ē' hp hNe hLbl hBrs =>
      exact absurd hStep (fun hs => ProcStep.offer_silent_absurd hs)
  | mu τk τ' ē' q brs brs' _ _ _ _ _ _ =>
      exact absurd hStep (fun hs => ProcStep.mu_offer_silent_absurd hs)
  | muBot τk τ' ē' hk hPn hB =>
      -- `μk. ⊥ ↦ ⊥` is the same real step on both sides
      refine ⟨R, hStep, ParRed.refl ?_⟩
      exact Network.ProcStep.preservation FSig D hWFF hWFD Θ [] _ R _ _
        (.mu Θ [] τk τ' ē' _ hk hPn (by simp [Network.MuBody]) hB) hStep
  | call f ps qs τ' ē' body hD hLen hNodup hΘ =>
      refine ⟨R, hStep, ParRed.refl ?_⟩
      exact Network.ProcStep.preservation FSig D hWFF hWFD Θ [] _ R _ _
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
                have hvv : ParRed FSig D Θ [] tr [] (.val v₀) (.val v) :=
                  ParRed.effSet_nil_of_isVal hIntBody.toPar (by simp [IsVal])
                have hv : Network.TypedN FSig D Θ [] (.val v₀) tr [] := hvv.typed_left
                refine ⟨Network.substProc 0 v₀ rb, .step _ _ [] .silent (.pReturn _ v₀), ?_⟩
                exact ParRed.subst (Γ₁ := []) hWFD hv hvv hRet
        | pHandle ctx hd v sigR hNotBound hSigR hNameR =>
            -- (p-handle): the body is a raise configuration, so by the parallel
            -- raise inversion the source is one too
            obtain ⟨ctx₀, v₀, hAeq, hNB₀, hval, hcont⟩ :=
              ParRedInt.raise_inv hWFF hWFD hSigR hNameR hIntBody rfl hNotBound
            subst hAeq
            have hsig : sigR = sig := effSig_unique hWFF hSigR hSig (hNameR.trans hName.symm)
            subst hsig
            -- put the handler's annotations in canonical form, so that `tk`
            -- inside the handler and `tk` as an index stay in step
            subst hPs; subst hTx; subst hTk
            -- `#0` types at whatever the raise's continuation expects
            have hFill : ∀ (τh : Ty) (ēh : List Effect),
                Network.TypedN FSig D Θ [] (.raise eff (.val v₀)) τh ēh →
                Network.TypedN FSig D Θ
                  [Network.substPNamesTy sigR.params eff.params sigR.retType]
                  (.val (.var 0)) τh [] := by
              intro τh ēh hTy
              obtain ⟨sig'', hSig'', hName'', hLen'', hNodup'', hPs'', -, -, hSubRet⟩ :=
                Network.TypedN.inv_raise FSig D hWFF Θ [] eff _ τh ēh hTy
              have hsig'' : sig'' = sigR :=
                effSig_unique hWFF hSig'' hSigR (hName''.trans hNameR.symm)
              rw [hsig''] at hSubRet hLen''
              refine .sub Θ _ _ _ τh [] [] (.var Θ _ 0 _ rfl ?_) hSubRet
                ⟨List.Subset.refl _, by simp [Network.pnEffSet]⟩
              have hWFsig := hWFF.2 sigR hSigR
              exact (Network.procsub_in_ty sigR.params eff.params sigR.retType
                hLen''.symm hWFsig.2.2).trans hPs''
            refine ⟨_, .step _ _ [] .silent
              (Network.ProcRed.pHandle ctx₀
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
              have hb := Network.TypedN.pn_subset_pctx FSig D hWFF hWFD Θ _ eb τ' ē'
                (hEff.typed_left)
              have hWFsig := hWFF.2 sigR hSigR
              have hret : Network.pnTy
                  (Network.substPNamesTy sigR.params eff.params sigR.retType) ⊆ Θ :=
                (Network.procsub_in_ty sigR.params eff.params sigR.retType hLen
                  hWFsig.2.2).trans hΘ
              exact Finset.union_subset (Finset.union_subset hret hb.1) hb.2
            have hvvCont : ParRed FSig D Θ []
                (.arrow (Network.substPNamesTy sigR.params eff.params sigR.retType) ē' τ') []
                (.val (.lam (Network.substPNamesTy sigR.params eff.params sigR.retType)
                  (.handle ((Network.shiftEvalCtx 0 1 ctx₀).fill (.val (.var 0)))
                    (Network.shiftHandler 0 1
                      (.mk eff (Network.substPNamesTy sigR.params eff.params sigR.argType)
                        (.arrow (Network.substPNamesTy sigR.params eff.params sigR.retType) ē' τ')
                        eb tr rb)))))
                (.val (.lam (Network.substPNamesTy sigR.params eff.params sigR.retType)
                  (.handle ((Network.shiftEvalCtx 0 1 ctx).fill (.val (.var 0)))
                    (Network.shiftHandler 0 1
                      (.mk eff (Network.substPNamesTy sigR.params eff.params sigR.argType)
                        (.arrow (Network.substPNamesTy sigR.params eff.params sigR.retType) ē' τ')
                        eb' tr rb'))))) := by
              refine .abs _ _ τ' ē' _ _ ?_ hPnArrow
              simp only [Network.shiftHandler]
              refine .handle_qs _ sigR.params _ _ eff _ _ tr _ _ _ _ τ' ē' sigR
                hSigR hNameR rfl hLen hNodup rfl rfl ?_ ?_ (hcont _ hFill)
              · have := ParRed.shift (FSig := FSig) (D := D) (Θ := Θ)
                  (Γ₁ := [.arrow (Network.substPNamesTy sigR.params eff.params sigR.retType) ē' τ',
                    Network.substPNamesTy sigR.params eff.params sigR.argType])
                  (Δ := [Network.substPNamesTy sigR.params eff.params sigR.retType])
                  (Γ := []) hWFD hEff
                simpa using this
              · have := ParRed.shift (FSig := FSig) (D := D) (Θ := Θ) (Γ₁ := [tr])
                  (Δ := [Network.substPNamesTy sigR.params eff.params sigR.retType])
                  (Γ := []) hWFD hRet
                simpa using this
            exact ParRed.subst (Γ₁ := []) hWFD (hvvCont.typed_left) hvvCont hInner
  | raise sig eff A A' hSig hName hLen hNodup hPs hInt ih =>
      obtain ⟨A₁, rfl, hA₁⟩ := ProcStep.raise_decomp hStep
      obtain ⟨Y, hY, hParY⟩ := ih hA₁
      refine ⟨.raise eff Y, ?_, .raise [] sig eff Y A₁ hSig hName hLen hNodup hPs hParY⟩
      simpa [Network.Frame.fill] using
        Network.ProcStep.under_frame (Network.Frame.raise eff) hY
  | sub A A' τ₁ τ₂ ē₁ ē₂ _ hT hE ih =>
      obtain ⟨Y, hY, hParY⟩ := ih hStep
      exact ⟨Y, hY, .sub [] Y R τ₁ τ₂ ē₁ ē₂ hParY hT hE⟩

-- ─── Corollary 8 and Lemma 9 (bifurcation) ──────────────────────────────────

/-- Postponement, with the leftover put back into internal form by Lemma 6. -/
theorem ParRedInt.postpone_int (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {τ : Ty} {ē : List Effect} {P Q R : Proc}
    (h : ParRedInt FSig D Θ [] τ ē P Q)
    (hStep : SilentStep FSig D Q R) :
    ∃ Y, SilentStar FSig D P Y ∧ ParRedInt FSig D Θ [] τ ē Y R := by
  obtain ⟨Y₀, hPY₀, hPar⟩ := h.postpone hWFF hWFD hStep
  obtain ⟨-, S, hStar, hInt⟩ := hPar.toStrong hWFF hWFD rfl
  exact ⟨S, (Relation.ReflTransGen.single hPY₀).trans hStar, hInt⟩

/-- …along a whole evaluation sequence. -/
theorem ParRedInt.postpone_star (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {τ : Ty} {ē : List Effect} {P Q R : Proc}
    (h : ParRedInt FSig D Θ [] τ ē P Q)
    (hStar : SilentStar FSig D Q R) :
    ∃ Y, SilentStar FSig D P Y ∧ ParRedInt FSig D Θ [] τ ē Y R := by
  induction hStar generalizing P with
  | refl => exact ⟨P, .refl, h⟩
  | @tail B C _ hstep ih =>
      obtain ⟨Y, hPY, hInt⟩ := ih h
      obtain ⟨Z, hYZ, hIntZ⟩ := hInt.postpone_int hWFF hWFD hstep
      exact ⟨Z, hPY.trans hYZ, hIntZ⟩

abbrev ParStar (FSig : List Network.EffSig) (D : List Network.ProcDef) (Θ : Network.PCtx)
    (Γ : Network.TyCtx) (τ : Ty) (ē : List Effect) : Proc → Proc → Prop :=
  Relation.ReflTransGen (ParRed FSig D Θ Γ τ ē)

abbrev ParIntStar (FSig : List Network.EffSig) (D : List Network.ProcDef) (Θ : Network.PCtx)
    (Γ : Network.TyCtx) (τ : Ty) (ē : List Effect) : Proc → Proc → Prop :=
  Relation.ReflTransGen (ParRedInt FSig D Θ Γ τ ē)

/-- **Lemma 9 (Bifurcation).**  A parallel-reduction sequence can be rearranged
into real evaluation steps followed by internal steps only.  This is what the
network-level completeness argument runs on: once the chain `𝒩 ⇝* ⟦M⟧` is in
this shape, pushing it past a real step never turns a prophecy step into a real
one, so the induction on chain length terminates. -/
theorem ParStar.bifurcate (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {τ : Ty} {ē : List Effect} {P Q : Proc}
    (h : ParStar FSig D Θ [] τ ē P Q) :
    ∃ S, SilentStar FSig D P S ∧ ParIntStar FSig D Θ [] τ ē S Q := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨Q, .refl, .refl⟩
  | @head A B hAB _ ih =>
      -- `A ⇛ B ⇛* Q`: split the first step by Lemma 6, then push its internal
      -- remainder past the evaluation steps the tail starts with
      obtain ⟨S, hBS, hIntStar⟩ := ih
      obtain ⟨-, S₀, hAS₀, hInt₀⟩ := hAB.toStrong hWFF hWFD rfl
      obtain ⟨S₁, hS₀S₁, hIntS₁⟩ := hInt₀.postpone_star hWFF hWFD hBS
      exact ⟨S₁, hAS₀.trans hS₀S₁, .head hIntS₁ hIntStar⟩

end Prophecy

end Choreff

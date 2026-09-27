import Choreff.Network.Semantics
import Choreff.Network.Typing
import Choreff.Network.Properties
import Choreff.Prophecy.Defs
import Choreff.Prophecy.Ctx

namespace Choreff

open Network (Proc Ty TypedN pnProc pnBranches pnHandler EffSig ProcDef WFProcDefs WFEffSigs)
open Prophecy (DegenerateCtx DegenerateFrame DegenerateHdlCtx TypedDegenerateCtx
  ProphecyRed ProphecyProcRed)

variable {FSig : List EffSig} {D : List ProcDef} {Θ : Network.PCtx}

-- A `⊥`-typed variable can be retyped as `⊥` itself: its derivation is `var`
-- (at exactly `⊥`) followed by `sub`s, and `bot` starts from the same `⊥ | []`.
theorem lem_var_bot_retype {Γ : Network.TyCtx} {i : Nat} {τ : Ty} {ē : List Effect}
    (hΓ : Γ[i]? = some .bot) (h : TypedN FSig D Θ Γ (.val (.var i)) τ ē) :
    TypedN FSig D Θ Γ (.val .bot) τ ē := by
  generalize hS : (Proc.val (.var i)) = S at h
  induction h with
  | var Γ' x τ' hx _ =>
      simp only [Proc.val.injEq, Network.Val.var.injEq] at hS
      subst hS
      have : τ' = .bot := Option.some.inj (hx.symm.trans hΓ)
      subst this
      exact .bot _ _
  | sub _ _ _ _ _ _ _ hTy hE ih => exact .sub _ _ _ _ _ _ _ (ih hΓ hS) hTy hE
  | _ => simp at hS

-- One notion of reduction preserves typing.  `compute` is `procRed_preservation`;
-- `prune` and `bottom` are the appendix's short arguments; `commute` is the case
-- the effect-based side condition exists for.
theorem prophecyRed_preservation
    (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {R R' : Proc}
    (hR : TypedN FSig D Θ Γ R τ ē)
    (hStep : ProphecyRed FSig D Θ Γ ē R R') :
    TypedN FSig D Θ Γ R' τ ē := by
  cases hStep with
  | compute R R' hRed =>
      exact Network.procRed_preservation FSig D hWFF hWFD Θ Γ R R' τ ē hR hRed
  | prune q brs brs' hSub hNe =>
      -- every branch already has type τ | ē, so dropping some is harmless —
      -- provided at least one survives (`NTOffer` needs a non-empty list).
      obtain ⟨hp, -, hBrs⟩ := Network.lem_inv_offer FSig D Θ Γ q brs τ ē hR
      exact .offer Θ Γ q brs' τ ē hp hNe (fun l P hmem => hBrs l P (hSub.subset hmem))
  | narrow τ₀ τ' B Q hs hp hQ =>
      -- (λ x:τ₀. B) Q : τ | ē  ⟹  (λ x:τ'. B) Q : τ | ē: narrow `B`'s context
      obtain ⟨ē', hē', hQ'⟩ := hQ
      have hPnR := Network.lem_pn_in_pctx FSig D hWFF hWFD Θ Γ _ τ ē hR
      obtain ⟨t, hL, -⟩ := Network.lem_inv_app FSig D hWFF hWFD Θ Γ _ Q τ ē hR
      obtain ⟨e₀, b, hsub, hB⟩ := Network.lem_inv_lam FSig D _ _ _ _ _ _ hL
      obtain ⟨_, _, _, heq, -, hb, he⟩ := Network.lem_TySub_inv_arrow_left hsub
      cases heq
      have hB' : TypedN FSig D Θ (τ' :: Γ) B b e₀ :=
        Network.narrowing hB
          (List.Forall₂.cons (Or.inr ⟨hs, hp⟩) (List.forall₂_same.mpr (fun _ _ => Or.inl rfl)))
      have hpb := (Network.lem_TySub_pn_both Θ hb).1
      have hpe : Network.pnEffRow e₀ ⊆ Θ := (Network.lem_pnEffRow_mono he.1).trans he.2
      have hL' : TypedN FSig D Θ Γ (.val (.lam τ' B)) (.arrow τ' ē τ) ē :=
        .sub _ _ _ _ _ [] ē
          (.abs _ _ _ _ _ _ hB' (by
            simp only [Network.pnTy]
            exact Finset.union_subset (Finset.union_subset hp hpb) hpe))
          (.arrow _ _ _ _ _ _ (Network.TySub.refl Θ τ' hp) hb he)
          ⟨by simp, he.2⟩
      exact .app _ _ _ _ _ _ _ hL'
        (.sub _ _ _ _ _ _ _ hQ' (Network.TySub.refl Θ τ' hp) ⟨hē', hPnR.2⟩)
  | muUnfold t q brs => exact Network.lem_mu_unfold_typed FSig D hWFF hWFD hR
  | bottom P0 =>
      -- ⊥ P₀ : τ | ē  ⟹  (λ x:⊥. ⊥) P₀ : τ | ē
      obtain ⟨t, hBot, hP0⟩ :=
        Network.lem_inv_app FSig D hWFF hWFD Θ Γ (.val .bot) P0 τ ē hR
      have hBotSub := Network.lem_inv_bot FSig D Θ Γ (.arrow t ē τ) ē hBot
      have hDom : Network.TySub Θ t .bot := Network.lem_TySub_bot_domain t τ ē hBotSub rfl
      have hCod : Network.TySub Θ .bot τ := Network.lem_TySub_bot_codomain t τ ē hBotSub rfl
      have hPn := Network.lem_pn_in_pctx FSig D hWFF hWFD Θ Γ _ τ ē hR
      -- λ x:⊥. ⊥  :  ⊥ →^[] ⊥ | []
      have hLam : TypedN FSig D Θ Γ (.val (.lam .bot (.val .bot))) (.arrow .bot [] .bot) [] :=
        .abs Θ Γ .bot .bot [] _ (.bot Θ _) (by simp [Network.pnTy, Network.pnEffRow])
      -- …widened to  t →^ē τ | ē
      refine .app Θ Γ _ P0 t τ ē ?_ hP0
      exact .sub Θ Γ _ _ _ [] ē hLam
        (.arrow t .bot .bot τ [] ē hDom hCod ⟨List.nil_subset _, hPn.2⟩)
        ⟨List.nil_subset _, hPn.2⟩
  | handleRet P0 hd hSide =>
      -- an inert handler is its return clause: `handle P h : τ | ē` gives
      -- `retBody : τ0 | ē0` under `retVarTy :: Γ` with `τ0 ≤ τ`, `ē0 ⊆ ē`, and the
      -- side condition types `P` without the handled effect
      obtain ⟨τ0, ē0, qs, sig, hτ0, hē0, -, -, -, -, -, -, -, -, -, hRet, hP⟩ :=
        Network.lem_inv_handle FSig D hWFF hWFD Θ Γ P0 hd τ ē hR
      obtain ⟨ē', hē'sub, -, hP'⟩ := hSide
      have hPnR := Network.lem_pn_in_pctx FSig D hWFF hWFD Θ Γ _ τ ē hR
      have hPnP := Network.lem_pn_in_pctx FSig D hWFF hWFD Θ Γ _ hd.retVarTy ē' hP'
      have hPnRet := Network.lem_pn_in_pctx FSig D hWFF hWFD Θ _ _ τ0 ē0 hRet
      have hLam : TypedN FSig D Θ Γ (.val (.lam hd.retVarTy hd.retBody))
          (.arrow hd.retVarTy ē0 τ0) [] := by
        refine .abs Θ Γ hd.retVarTy τ0 ē0 hd.retBody hRet ?_
        intro x hx
        simp only [Network.pnTy, Finset.mem_union] at hx
        rcases hx with (hx | hx) | hx
        exacts [hPnP.1 hx, hPnRet.1 hx, hPnRet.2 hx]
      refine .app Θ Γ _ P0 hd.retVarTy τ ē ?_ ?_
      · exact .sub Θ Γ _ _ _ [] ē hLam
          (.arrow hd.retVarTy hd.retVarTy τ0 τ ē0 ē
            (Network.TySub.refl Θ _ hPnP.1) hτ0 ⟨hē0.1, hPnR.2⟩)
          ⟨List.nil_subset _, hPnR.2⟩
      · exact .sub Θ Γ P0 _ _ ē' ē hP' (Network.TySub.refl Θ _ hPnP.1)
          ⟨hē'sub, hPnR.2⟩
  | botVar i hΓ => exact lem_var_bot_retype hΓ hR
  | botLam =>
      -- λ x:⊥. ⊥ : τ | ē  ⟹  ⊥ : τ | ē.  Inversion pins τ to an arrow whose
      -- domain is below ⊥ and whose codomain is above ⊥, which is exactly what
      -- `bot_unfold` followed by one `arrow` step needs.
      obtain ⟨ēb, τb, hArrSub, hBody⟩ :=
        Network.lem_inv_lam FSig D Θ Γ .bot (.val .bot) τ ē hR
      have hBotTb : Network.TySub Θ .bot τb :=
        Network.lem_inv_bot FSig D Θ (.bot :: Γ) τb ēb hBody
      obtain ⟨t2, e2, t2', rfl, hDomSub, hCoSub, hEffSub⟩ :=
        Network.lem_TySub_inv_arrow_left hArrSub
      have hPn := Network.lem_pn_in_pctx FSig D hWFF hWFD Θ Γ _ _ ē hR
      refine .sub Θ Γ _ .bot (.arrow t2 e2 t2') [] ē (.bot Θ Γ) ?_
        ⟨List.nil_subset _, hPn.2⟩
      refine Network.TySub.trans _ _ _ Network.TySub.bot_unfold ?_
      exact Network.TySub.arrow t2 .bot .bot t2' [] e2 hDomSub
        (Network.TySub.trans _ _ _ hBotTb hCoSub) ⟨List.nil_subset _, hEffSub.2⟩
  | commute Fr B P hSide =>
      -- Split the frame off as a singleton `TypedEC`, then rebuild around ℬ.
      have hFill : (Network.EvalCtx.fill [Fr] (B.fill P)) = Fr.fill (B.fill P) := rfl
      obtain ⟨τ', ē', hEC, hInner⟩ :=
        Network.lem_effectsToContexts FSig D hWFF hWFD Θ Γ [Fr] τ ē (B.fill P)
          (by rw [hFill]; exact hR)
      have hPnR := Network.lem_pn_in_pctx FSig D hWFF hWFD Θ Γ _ τ ē hR
      cases B with
      | select p l =>
          -- ℬ binds nothing and does not touch the row: just swap the two layers.
          simp only [DegenerateFrame.fill] at hInner ⊢
          simp only [DegenerateFrame.binderCount, Network.shiftFrame_zero]
          obtain ⟨hp, hP⟩ := Network.lem_inv_choose Θ Γ p l P τ' ē' hInner
          exact .choose Θ Γ p l _ τ ē hp
            (Network.lem_contextSub FSig D hWFF hWFD Θ Γ [Fr] _ _ _ _ hEC P hP)
      | offer p l =>
          simp only [DegenerateFrame.fill] at hInner ⊢
          simp only [DegenerateFrame.binderCount, Network.shiftFrame_zero]
          obtain ⟨hp, -, hBrs⟩ := Network.lem_inv_offer FSig D Θ Γ p [(l, P)] τ' ē' hInner
          refine .offer Θ Γ p _ τ ē hp (by simp) ?_
          intro l' P' hmem
          simp only [List.mem_singleton, Prod.mk.injEq] at hmem
          obtain ⟨-, rfl⟩ := hmem
          exact Network.lem_contextSub FSig D hWFF hWFD Θ Γ [Fr] _ _ _ _ hEC P
            (hBrs l P (by simp))
      | lamapp t Q =>
          -- The hole crosses ℬ's binder, so the frame is weakened to `t :: Γ`.
          simp only [DegenerateFrame.fill] at hInner ⊢
          simp only [DegenerateFrame.binderCount]
          obtain ⟨ta, hLam, hQ⟩ :=
            Network.lem_inv_app FSig D hWFF hWFD Θ Γ (.val (.lam t P)) Q τ' ē' hInner
          obtain ⟨ēb, τb, hArrSub, hP⟩ :=
            Network.lem_inv_lam FSig D Θ Γ t P (.arrow ta ē' τ') ē' hLam
          obtain ⟨t2, e2, t2', hEqArr, hDomSub, hCoSub, hEffSub⟩ :=
            Network.lem_TySub_inv_arrow_left hArrSub
          simp only [Ty.arrow.injEq] at hEqArr
          obtain ⟨rfl, rfl, rfl⟩ := hEqArr
          -- P at the hole's type/row, in the extended context
          have hP' : TypedN FSig D Θ (t :: Γ) P τ' ē' :=
            .sub Θ (t :: Γ) P τb τ' ēb ē' hP hCoSub hEffSub
          -- the frame, weakened past ℬ's binder
          have hEC' := Network.lem_weakening_TypedEC FSig D Θ Γ [t] [Fr] τ' τ ē' ē hEC
          simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil,
            List.singleton_append] at hEC'
          have hBody := Network.lem_contextSub FSig D hWFF hWFD Θ (t :: Γ)
            [Network.shiftFrame 0 1 Fr] τ' τ ē' ē hEC' P hP'
          -- `Q` at the *outer* row: this is what the side condition supplies
          -- when `Fr` is a handler, and `lem_TypedEC_effRow` otherwise.
          have hPnT : Network.pnTy t ⊆ Θ := (Network.lem_TySub_pn_both Θ hDomSub).2
          have hQ' : TypedN FSig D Θ Γ Q t ē := by
            cases Fr with
            | handle hd =>
                obtain ⟨ē'', hSubset, -, hQty⟩ := hSide hd rfl t Q rfl
                exact .sub Θ Γ Q t t ē'' ē hQty (Network.TySub.refl Θ t hPnT)
                  ⟨hSubset, hPnR.2⟩
            | appL _ =>
                refine .sub Θ Γ Q ta t ē' ē hQ hDomSub ⟨?_, hPnR.2⟩
                intro e he
                rcases Network.lem_TypedEC_effRow hEC e he with h1 | h2
                · exact h1
                · simp [Network.EvalCtx.boundHandlers] at h2
            | appR _ =>
                refine .sub Θ Γ Q ta t ē' ē hQ hDomSub ⟨?_, hPnR.2⟩
                intro e he
                rcases Network.lem_TypedEC_effRow hEC e he with h1 | h2
                · exact h1
                · simp [Network.EvalCtx.boundHandlers] at h2
            | ite _ _ =>
                refine .sub Θ Γ Q ta t ē' ē hQ hDomSub ⟨?_, hPnR.2⟩
                intro e he
                rcases Network.lem_TypedEC_effRow hEC e he with h1 | h2
                · exact h1
                · simp [Network.EvalCtx.boundHandlers] at h2
            | raise _ =>
                refine .sub Θ Γ Q ta t ē' ē hQ hDomSub ⟨?_, hPnR.2⟩
                intro e he
                rcases Network.lem_TypedEC_effRow hEC e he with h1 | h2
                · exact h1
                · simp [Network.EvalCtx.boundHandlers] at h2
          refine .app Θ Γ _ Q t τ ē ?_ hQ'
          have hAbs : TypedN FSig D Θ Γ
              (.val (.lam t ((Network.shiftFrame 0 1 Fr).fill P))) (.arrow t ē τ) [] := by
            refine .abs Θ Γ t τ ē _ hBody ?_
            simp only [Network.pnTy]
            exact Finset.union_subset (Finset.union_subset hPnT hPnR.1) hPnR.2
          exact .sub Θ Γ _ _ _ [] ē hAbs
            (Network.TySub.refl Θ _ (by
              simp only [Network.pnTy]
              exact Finset.union_subset (Finset.union_subset hPnT hPnR.1) hPnR.2))
            ⟨List.nil_subset _, hPnR.2⟩

-- With the typed prophecy relation the source's typing is already recorded by
-- `ProphecyProcRed.step` (`hCtx` types the context, `hP` the redex), so this is
-- a local argument about `ProphecyRed` plus context re-assembly — no
-- type-erasure reasoning, which is what the effect-based `commute` side
-- condition buys.
theorem preservation_prophecy
    {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} (P P' : Proc)
    (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    (hRed : ProphecyProcRed FSig D Θ Γ τ ē P P') :
    TypedN FSig D Θ Γ P' τ ē := by
  cases hRed with
  | step R R' O τ₁ ē₁ hCtx hP hStep =>
      exact Prophecy.TypedDegenerateCtx.fill_typed hWFF hWFD hCtx R'
        (prophecyRed_preservation hWFF hWFD hP hStep)
  | retype _ _ _ hP' _ => exact hP'

-- …and along a whole reduction sequence.
theorem preservation_prophecy_star
    {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P P' : Proc}
    (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    (h : Prophecy.ProphecyProcRedStar FSig D Θ Γ τ ē P P')
    (hT : TypedN FSig D Θ Γ P τ ē) :
    TypedN FSig D Θ Γ P' τ ē := by
  induction h with
  | refl A => exact hT
  | trans A B C hStep _ ih => exact ih (preservation_prophecy A B hWFF hWFD hStep)

end Choreff

import Choreff.Prophecy.Par

-- Completeness, single process (`lem:completeness-step` of the appendix).
--
-- Gap 1 first.  The conclusion is a *typed* `⇝*`, so the process the source
-- reaches must be well typed — and for a `recv` step that does not follow from
-- the source's typing: `NTRecv` types `recv p : ⊥ → τ` for ANY τ, and
-- `ProcRed.recv` returns ANY constant.  The repair is to assume the target of
-- the real step is typable (the network-level theorem gets this from projection
-- completeness) and to transfer that typing back:
--
--   `recv_retype`: if `ℰ[recv_q ⊥]` is typed at (σ | ρ) and `ℰ[c]` is typed at
--   all, then `ℰ[c]` is typed at (σ | ρ) — the same evaluation context, which is
--   what every case of the completeness step supplies, since the real step and
--   the prophecy step never overlap.
--
-- The work is at the innermost frame: it caps the hole's type, and only
-- `base α` sits above or below `base α`.

namespace Choreff

open Network (Proc Ty TyCtx PCtx TypedN pnProc EffSig ProcDef WFProcDefs WFEffSigs)
open Prophecy (ProphecyRed ProphecyProcRed ProphecyProcRedStar)

namespace Prophecy

variable {FSig : List Network.EffSig} {D : List Network.ProcDef} {Θ : Network.PCtx}

-- ─── Base and bot types have no proper sub/supertypes ───────────────────────

theorem TySub.base_right {X Y : Ty} {α : BaseTy} (h : Network.TySub Θ X Y) (hY : Y = .base α) :
    X = .base α := by
  induction h with
  | base α' => exact hY
  | trans u1 u2 u3 h12 h23 ih12 ih23 => exact ih12 (ih23 hY)
  | _ => exact absurd hY (by simp)

theorem TySub.base_left {X Y : Ty} {α : BaseTy} (h : Network.TySub Θ X Y) (hX : X = .base α) :
    Y = .base α := by
  induction h with
  | base α' => exact hX
  | trans u1 u2 u3 h12 h23 ih12 ih23 => exact ih23 (ih12 hX)
  | _ => exact absurd hX (by simp)

theorem TySub.bot_right {X Y : Ty} (h : Network.TySub Θ X Y) (hY : Y = .bot) : X = .bot := by
  induction h with
  | bot => rfl
  | trans u1 u2 u3 h12 h23 ih12 ih23 => exact ih12 (ih23 hY)
  | _ => exact absurd hY (by simp)

-- ─── Value inversions the domain swap needs ─────────────────────────────────

theorem lem_inv_send {Γ : Network.TyCtx} {p : PName} {τ : Ty} {ē : List Effect}
    (h : TypedN FSig D Θ Γ (.val (.send p)) τ ē) :
    ∃ t : Ty, p ∈ Θ ∧ Network.pnTy t ⊆ Θ ∧ Network.TySub Θ (.arrow t [] .bot) τ := by
  generalize hM : (Proc.val (Network.Val.send p)) = M at h
  induction h with
  | send Γ' p' t hp hPn =>
      cases hM
      exact ⟨t, hp, hPn, Network.TySub.refl Θ _ (by
        simpa [Network.pnTy, Network.pnEffRow] using hPn)⟩
  | sub Γ' P τ1 τ2 ē1 ē2 _ hT _ ih =>
      obtain ⟨t, hp, hPn, hSub⟩ := ih hM
      exact ⟨t, hp, hPn, Network.TySub.trans _ _ _ hSub hT⟩
  | _ => exact absurd hM (by simp)

theorem lem_inv_recv {Γ : Network.TyCtx} {p : PName} {τ : Ty} {ē : List Effect}
    (h : TypedN FSig D Θ Γ (.val (.recv p)) τ ē) :
    ∃ t : Ty, p ∈ Θ ∧ Network.pnTy t ⊆ Θ ∧ Network.TySub Θ (.arrow .bot [] t) τ := by
  generalize hM : (Proc.val (Network.Val.recv p)) = M at h
  induction h with
  | recv Γ' p' t hp hPn =>
      cases hM
      exact ⟨t, hp, hPn, Network.TySub.refl Θ _ (by
        simpa [Network.pnTy, Network.pnEffRow] using hPn)⟩
  | sub Γ' P τ1 τ2 ē1 ē2 _ hT _ ih =>
      obtain ⟨t, hp, hPn, hSub⟩ := ih hM
      exact ⟨t, hp, hPn, Network.TySub.trans _ _ _ hSub hT⟩
  | _ => exact absurd hM (by simp)

theorem lem_inv_const {Γ : Network.TyCtx} {c : Const} {τ : Ty} {ē : List Effect}
    (h : TypedN FSig D Θ Γ (.val (.const c)) τ ē) :
    Network.TySub Θ (.base (Network.constTy c)) τ := by
  generalize hM : (Proc.val (Network.Val.const c)) = M at h
  induction h with
  | const Γ' c' => cases hM; exact Network.TySub.base _
  | sub Γ' P τ1 τ2 ē1 ē2 _ hT _ ih => exact Network.TySub.trans _ _ _ (ih hM) hT
  | _ => exact absurd hM (by simp)

-- `lem_inv_lam` / `lem_inv_fix` do not return the abstraction's `pn` premise,
-- which rebuilding the value below needs, so these re-derive it.

theorem lem_inv_lam_pn {Γ : Network.TyCtx} {t : Ty} {body : Proc} {τ : Ty} {ē : List Effect}
    (h : TypedN FSig D Θ Γ (.val (.lam t body)) τ ē) :
    ∃ (τb : Ty) (ēb : List Effect),
      Network.pnTy (.arrow t ēb τb) ⊆ Θ ∧
      TypedN FSig D Θ (t :: Γ) body τb ēb ∧
      Network.TySub Θ (.arrow t ēb τb) τ := by
  generalize hM : (Proc.val (Network.Val.lam t body)) = M at h
  induction h with
  | abs Γ' t' τ' ē' b hb hPn =>
      cases hM
      exact ⟨τ', ē', hPn, hb, Network.TySub.refl Θ _ hPn⟩
  | sub Γ' P τ1 τ2 ē1 ē2 _ hT _ ih =>
      obtain ⟨τb, ēb, hPn, hb, hSub⟩ := ih hM
      exact ⟨τb, ēb, hPn, hb, Network.TySub.trans _ _ _ hSub hT⟩
  | _ => exact absurd hM (by simp)

theorem lem_inv_fix_pn {Γ : Network.TyCtx} {tf t : Ty} {body : Proc} {τ : Ty} {ē : List Effect}
    (h : TypedN FSig D Θ Γ (.val (.fix tf t body)) τ ē) :
    ∃ (τb : Ty) (ēb : List Effect),
      tf = .arrow t ēb τb ∧
      Network.pnTy (.arrow t ēb τb) ⊆ Θ ∧
      TypedN FSig D Θ (t :: .arrow t ēb τb :: Γ) body τb ēb ∧
      Network.TySub Θ (.arrow t ēb τb) τ := by
  generalize hM : (Proc.val (Network.Val.fix tf t body)) = M at h
  induction h with
  | fix Γ' t' τ' ē' b hb hPn =>
      cases hM
      exact ⟨τ', ē', rfl, hPn, hb, Network.TySub.refl Θ _ hPn⟩
  | sub Γ' P τ1 τ2 ē1 ē2 _ hT _ ih =>
      obtain ⟨τb, ēb, hEq, hPn, hb, hSub⟩ := ih hM
      exact ⟨τb, ēb, hEq, hPn, hb, Network.TySub.trans _ _ _ hSub hT⟩
  | _ => exact absurd hM (by simp)

/-- Two typings of the same closed value at arrow types can be crossed: take the
domain from one and the row and codomain from the other.  This is what lets an
`appR` frame accept a received constant in place of the `recv` redex. -/
theorem val_arrow_domain_swap (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {v : Network.Val} {A A' B B' : Ty} {ē ē' : List Effect}
    (h1 : TypedN FSig D Θ [] (.val v) (.arrow A ē B) [])
    (h2 : TypedN FSig D Θ [] (.val v) (.arrow A' ē' B') []) :
    TypedN FSig D Θ [] (.val v) (.arrow A' ē B) [] := by
  cases v with
  | var i => exact absurd h1 (fun hv => var_not_typed hv (by simp))
  | const c =>
      exact absurd (TySub.base_left (lem_inv_const h1) rfl) (by simp)
  | lam t body =>
      obtain ⟨τb, ēb, hPn, hb, hSub1⟩ := lem_inv_lam_pn h1
      obtain ⟨τb', ēb', -, -, hSub2⟩ := lem_inv_lam_pn h2
      obtain ⟨_a1, _b1, _c1, hEq1, hDom1, hCod1, hEff1⟩ := Network.lem_TySub_inv_arrow_left hSub1
      obtain ⟨_a2, _b2, _c2, hEq2, hDom2, -, -⟩ := Network.lem_TySub_inv_arrow_left hSub2
      obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq1
      obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq2
      exact .sub Θ [] _ (.arrow t ēb τb) _ [] [] (.abs Θ [] t τb ēb body hb hPn)
        (.arrow A' t τb B ēb ē hDom2 hCod1 hEff1) ⟨List.Subset.refl _, by simp [Network.pnEffRow]⟩
  | fix tf t body =>
      obtain ⟨τb, ēb, rfl, hPn, hb, hSub1⟩ := lem_inv_fix_pn h1
      obtain ⟨τb', ēb', _hEqf, -, -, hSub2⟩ := lem_inv_fix_pn h2
      obtain ⟨_a3, _b3, _c3, hEq1, hDom1, hCod1, hEff1⟩ := Network.lem_TySub_inv_arrow_left hSub1
      obtain ⟨_a4, _b4, _c4, hEq2, hDom2, -, -⟩ := Network.lem_TySub_inv_arrow_left hSub2
      obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq1
      obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq2
      exact .sub Θ [] _ (.arrow t ēb τb) _ [] [] (.fix Θ [] t τb ēb body hb hPn)
        (.arrow A' t τb B ēb ē hDom2 hCod1 hEff1) ⟨List.Subset.refl _, by simp [Network.pnEffRow]⟩
  | send p =>
      obtain ⟨t, hp, hPnT, hSub1⟩ := lem_inv_send h1
      obtain ⟨_a5, _b5, _c5, hEq1, hDom1, hCod1, hEff1⟩ := Network.lem_TySub_inv_arrow_left hSub1
      obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq1
      -- `send` accepts any domain, so take `A'`
      have hPnA' : Network.pnTy A' ⊆ Θ := by
        have hpn := (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ [] _ _ _ h2).1
        intro x hx
        exact hpn (by simp only [Network.pnTy, Finset.mem_union]; tauto)
      exact .sub Θ [] _ (.arrow A' [] .bot) _ [] [] (.send Θ [] p A' hp hPnA')
        (.arrow A' A' .bot B [] ē (Network.TySub.refl Θ A' hPnA') hCod1 hEff1)
        ⟨List.Subset.refl _, by simp [Network.pnEffRow]⟩
  | recv p =>
      -- the domain is `⊥` on both sides, so there is nothing to swap
      obtain ⟨t, hp, hPnT, hSub1⟩ := lem_inv_recv h1
      obtain ⟨_a6, _b6, _c6, hEq1, hDom1, -, -⟩ := Network.lem_TySub_inv_arrow_left hSub1
      obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq1
      obtain ⟨t2, hp2, hPnT2, hSub2⟩ := lem_inv_recv h2
      obtain ⟨_a7, _b7, _c7, hEq2, hDom2, -, -⟩ := Network.lem_TySub_inv_arrow_left hSub2
      obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq2
      have hA : A = .bot := TySub.bot_right hDom1 rfl
      have hA' : A' = .bot := TySub.bot_right hDom2 rfl
      subst hA; subst hA'
      exact h1
  | bot =>
      have hDom1 := Network.lem_TySub_bot_domain A B ē (Network.lem_inv_bot FSig D Θ [] _ _ h1) rfl
      have hDom2 := Network.lem_TySub_bot_domain A' B' ē' (Network.lem_inv_bot FSig D Θ [] _ _ h2) rfl
      have hA : A = .bot := TySub.bot_right hDom1 rfl
      have hA' : A' = .bot := TySub.bot_right hDom2 rfl
      subst hA; subst hA'
      exact h1

-- ─── Retyping a received constant ───────────────────────────────────────────

/-- One frame: the innermost frame caps the hole's type, and the cap is the same
for both fills, so a constant that types under it in one derivation types under
it in the other. -/
theorem frame_recv_retype (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {f : Network.Frame} {q : PName} {c : Const} {τm τm' : Ty} {ēm ēm' : List Effect}
    (hRecv : TypedN FSig D Θ [] (f.fill (.app (.val (.recv q)) (.val .bot))) τm ēm)
    (hConst : TypedN FSig D Θ [] (f.fill (.val (.const c))) τm' ēm') :
    TypedN FSig D Θ [] (f.fill (.val (.const c))) τm ēm := by
  have hPnOuter := Network.lem_pn_in_pctx FSig D hWFF hWFD Θ [] _ τm ēm hRecv
  cases f with
  | appL Q =>
      -- the hole is the function, so it would have to be an arrow
      simp only [Network.Frame.fill] at hRecv hConst
      obtain ⟨t, hFun, -⟩ := Network.lem_inv_app FSig D hWFF hWFD Θ [] _ _ _ _ hConst
      exact absurd (TySub.base_left (lem_inv_const hFun) rfl) (by simp)
  | appR v =>
      simp only [Network.Frame.fill] at hRecv hConst ⊢
      obtain ⟨t, hFun, -⟩ := Network.lem_inv_app FSig D hWFF hWFD Θ [] _ _ _ _ hRecv
      obtain ⟨t', hFun', hArg'⟩ := Network.lem_inv_app FSig D hWFF hWFD Θ [] _ _ _ _ hConst
      have hv1 := Network.lem_val_EffectFree FSig D Θ [] v _ _ hFun
      have hv2 := Network.lem_val_EffectFree FSig D Θ [] v _ _ hFun'
      -- the domain from the constant's derivation, the rest from the recv's
      have hSwap := val_arrow_domain_swap hWFF hWFD hv1 hv2
      have hArgNil := Network.lem_val_EffectFree FSig D Θ [] (.const c) _ _ hArg'
      have hPnT' : Network.pnTy t' ⊆ Θ :=
        (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ [] _ _ _ hArgNil).1
      refine .app Θ [] _ _ t' τm ēm ?_ ?_
      · exact .sub Θ [] _ _ _ [] ēm hSwap
          (Network.TySub.refl Θ _ (by
            simp only [Network.pnTy, Finset.union_subset_iff]
            exact ⟨⟨hPnT', hPnOuter.1⟩, hPnOuter.2⟩))
          ⟨List.nil_subset _, hPnOuter.2⟩
      · exact .sub Θ [] _ _ _ [] ēm hArgNil (Network.TySub.refl Θ _ hPnT')
          ⟨List.nil_subset _, hPnOuter.2⟩
  | ite Pt Pe =>
      simp only [Network.Frame.fill] at hRecv hConst ⊢
      obtain ⟨-, hT, hE⟩ := Network.lem_inv_ite FSig D Θ [] _ _ _ _ _ hRecv
      obtain ⟨hC', -, -⟩ := Network.lem_inv_ite FSig D Θ [] _ _ _ _ _ hConst
      have hBool : Network.constTy c = "Bool" := by
        have := TySub.base_left (lem_inv_const hC') rfl
        simpa using this.symm
      refine .ite Θ [] _ _ _ τm ēm ?_ hT hE
      exact .sub Θ [] _ _ _ [] ēm (hBool ▸ Network.TypedN.const Θ [] c)
        (Network.TySub.base _) ⟨List.nil_subset _, hPnOuter.2⟩
  | handle hd =>
      simp only [Network.Frame.fill] at hRecv hConst ⊢
      obtain ⟨τ0, ē0, qs, sig, hSubT, hSubE, hSig, hName, hPsq, hLen, hNodup, hTx, hTk, hΘ,
        hEff, hRet, hBodyR⟩ := Network.lem_inv_handle FSig D hWFF hWFD Θ [] _ _ _ _ hRecv
      obtain ⟨_τ1, _ē1, _qs1, _sig1, _s1, _s2, _s3, _s4, _s5, _s6, _s7, _s8, _s9, _s10,
        _s11, _s12, hBody'⟩ :=
        Network.lem_inv_handle FSig D hWFF hWFD Θ [] _ _ _ _ hConst
      have hBodyNil := Network.lem_val_EffectFree FSig D Θ [] (.const c) _ _ hBody'
      have hPnRet : Network.pnTy hd.retVarTy ⊆ Θ :=
        (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ [] _ _ _ hBodyNil).1
      have hPnE0 : Network.pnEffRow (hd.eff :: ē0) ⊆ Θ :=
        (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ [] _ _ _ hBodyR).2
      refine .sub Θ [] _ τ0 τm ē0 ēm ?_ hSubT hSubE
      exact .handle Θ [] qs _ _ τ0 ē0 sig hSig hName hPsq hLen hNodup hTx hTk hΘ hEff hRet
        (.sub Θ [] _ _ _ [] (hd.eff :: ē0) hBodyNil (Network.TySub.refl Θ _ hPnRet)
          ⟨List.nil_subset _, hPnE0⟩)
  | raise e =>
      simp only [Network.Frame.fill] at hRecv hConst ⊢
      obtain ⟨sig, hSig, hName, hLen, hNodup, hPs, hMem, -, hSubRet⟩ :=
        Network.lem_inv_raise FSig D hWFF Θ [] e _ _ _ hRecv
      obtain ⟨sig', hSig', hName', -, -, -, -, hArg', -⟩ :=
        Network.lem_inv_raise FSig D hWFF Θ [] e _ _ _ hConst
      have hsig : sig' = sig := effSig_unique hWFF hSig' hSig (hName'.trans hName.symm)
      subst hsig
      refine .sub Θ [] _ _ τm [e] ēm (.raise Θ [] sig' e _ hSig' hName' hLen hNodup hPs hArg')
        hSubRet ⟨?_, hPnOuter.2⟩
      intro x hx
      simpa using (List.mem_singleton.mp hx) ▸ hMem

/-- …and through a whole evaluation context, which is the shape the completeness
step supplies (the prophecy step and the real step never overlap, so the context
around the `recv` is literally the same on both sides). -/
theorem recv_retype (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {f : Network.Frame} {rest : Network.EvalCtx} {q : PName} {c : Const}
    {σ σ' : Ty} {ρ ρ' : List Effect}
    (hRecv : TypedN FSig D Θ []
      (Network.EvalCtx.fill (f :: rest) (.app (.val (.recv q)) (.val .bot))) σ ρ)
    (hConst : TypedN FSig D Θ []
      (Network.EvalCtx.fill (f :: rest) (.val (.const c))) σ' ρ') :
    TypedN FSig D Θ [] (Network.EvalCtx.fill (f :: rest) (.val (.const c))) σ ρ := by
  -- `fill` folds from the left, so the head frame is the innermost one
  have hSplitR : Network.EvalCtx.fill (f :: rest) (.app (.val (.recv q)) (.val .bot))
      = Network.EvalCtx.fill rest (f.fill (.app (.val (.recv q)) (.val .bot))) := rfl
  have hSplitC : Network.EvalCtx.fill (f :: rest) (Proc.val (.const c))
      = Network.EvalCtx.fill rest (f.fill (.val (.const c))) := rfl
  rw [hSplitR] at hRecv
  rw [hSplitC] at hConst ⊢
  obtain ⟨τm, ēm, hEC, hIn⟩ :=
    Network.lem_effectsToContexts FSig D hWFF hWFD Θ [] rest σ ρ _ hRecv
  obtain ⟨τm', ēm', _hEC', hIn'⟩ :=
    Network.lem_effectsToContexts FSig D hWFF hWFD Θ [] rest σ' ρ' _ hConst
  exact Network.lem_contextSub FSig D hWFF hWFD Θ [] rest τm σ ēm ρ hEC _
    (frame_recv_retype hWFF hWFD hIn hIn')

end Prophecy

end Choreff

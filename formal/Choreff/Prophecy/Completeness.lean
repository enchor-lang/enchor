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

/-- `frame_recv_retype` across a retyping: the two frames only agree up to erasure.  The
cap on the hole is a λ's or `fix`'s domain, a handler's return binder, `Bool`, or an
effect's argument type; a constant fits it only if it is a base type, and erasure keeps
base annotations (`Network.eraseTy`), so the source's cap is the target's. -/
theorem frame_recv_retype_erase (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {f₀ f₁ : Network.Frame} {q : PName} {c : Const} {τm τm' : Ty} {ēm ēm' : List Effect}
    (hf : Network.eraseFrame f₀ = Network.eraseFrame f₁)
    (hRecv : TypedN FSig D Θ [] (f₀.fill (.app (.val (.recv q)) (.val .bot))) τm ēm)
    (hConst : TypedN FSig D Θ [] (f₁.fill (.val (.const c))) τm' ēm') :
    TypedN FSig D Θ [] (f₀.fill (.val (.const c))) τm ēm := by
  have hPnOuter := Network.lem_pn_in_pctx FSig D hWFF hWFD Θ [] _ τm ēm hRecv
  cases f₀ <;> cases f₁ <;> simp only [Network.eraseFrame, reduceCtorEq, Network.Frame.appR.injEq,
    Network.Frame.handle.injEq, Network.Frame.raise.injEq] at hf
  case appL.appL Q₀ Q₁ =>
      simp only [Network.Frame.fill] at hConst
      obtain ⟨t, hFun, -⟩ := Network.lem_inv_app FSig D hWFF hWFD Θ [] _ _ _ _ hConst
      exact absurd (TySub.base_left (lem_inv_const hFun) rfl) (by simp)
  case raise.raise e₀ e₁ =>
      subst hf
      exact frame_recv_retype hWFF hWFD hRecv hConst
  case ite.ite A₀ B₀ A₁ B₁ =>
      simp only [Network.Frame.fill] at hRecv hConst ⊢
      obtain ⟨-, hT, hE⟩ := Network.lem_inv_ite FSig D Θ [] _ _ _ _ _ hRecv
      obtain ⟨hC', -, -⟩ := Network.lem_inv_ite FSig D Θ [] _ _ _ _ _ hConst
      have hBool : Network.constTy c = "Bool" := by
        have := TySub.base_left (lem_inv_const hC') rfl
        simpa using this.symm
      refine .ite Θ [] _ _ _ τm ēm ?_ hT hE
      exact .sub Θ [] _ _ _ [] ēm (hBool ▸ Network.TypedN.const Θ [] c)
        (Network.TySub.base _) ⟨List.nil_subset _, hPnOuter.2⟩
  case handle.handle hd₀ hd₁ =>
      simp only [Network.Frame.fill] at hRecv hConst ⊢
      obtain ⟨τ0, ē0, qs, sig, hSubT, hSubE, hSig, hName, hPsq, hLen, hNodup, hTx, hTk, hΘ,
        hEff, hRet, hBodyR⟩ := Network.lem_inv_handle FSig D hWFF hWFD Θ [] _ _ _ _ hRecv
      obtain ⟨_τ1, _ē1, _qs1, _sig1, _s1, _s2, _s3, _s4, _s5, _s6, _s7, _s8, _s9, _s10,
        _s11, _s12, hBody'⟩ :=
        Network.lem_inv_handle FSig D hWFF hWFD Θ [] _ _ _ _ hConst
      have hBody1 := Network.lem_val_EffectFree FSig D Θ [] (.const c) _ _ hBody'
      have hr1 : hd₁.retVarTy = .base (Network.constTy c) :=
        TySub.base_left (lem_inv_const hBody1) rfl
      have hr0 : hd₀.retVarTy = .base (Network.constTy c) := Network.eraseTy_eq_base (by
        rw [← Network.eraseHandler_retVarTy, hf, Network.eraseHandler_retVarTy, hr1]; rfl)
      have hBodyNil : TypedN FSig D Θ [] (.val (.const c)) hd₀.retVarTy [] :=
        hr0 ▸ Network.TypedN.const Θ [] c
      have hPnRet : Network.pnTy hd₀.retVarTy ⊆ Θ :=
        (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ [] _ _ _ hBodyNil).1
      have hPnE0 : Network.pnEffRow (hd₀.eff :: ē0) ⊆ Θ :=
        (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ [] _ _ _ hBodyR).2
      refine .sub Θ [] _ τ0 τm ē0 ēm ?_ hSubT hSubE
      exact .handle Θ [] qs _ _ τ0 ē0 sig hSig hName hPsq hLen hNodup hTx hTk hΘ hEff hRet
        (.sub Θ [] _ _ _ [] (hd₀.eff :: ē0) hBodyNil (Network.TySub.refl Θ _ hPnRet)
          ⟨List.nil_subset _, hPnE0⟩)
  case appR.appR v₀ v₁ =>
      -- the argument's type in the constant's derivation is its base type
      have hConst' := hConst
      simp only [Network.Frame.fill] at hConst'
      obtain ⟨A, hFun1, hArg1⟩ := Network.lem_inv_app FSig D hWFF hWFD Θ [] _ _ _ _ hConst'
      have hA : A = .base (Network.constTy c) := TySub.base_left (lem_inv_const hArg1) rfl
      subst hA
      have hRecv' := hRecv
      simp only [Network.Frame.fill] at hRecv'
      obtain ⟨A0, hFun0, -⟩ := Network.lem_inv_app FSig D hWFF hWFD Θ [] _ _ _ _ hRecv'
      cases v₀ with
      | lam t₀ B₀ =>
          simp only [Network.eraseVal] at hf
          obtain ⟨t₁, B₁, rfl, ht, -⟩ := Network.eraseVal_eq_lam hf.symm
          obtain ⟨τ1, ē1, -, -, hSub1⟩ := lem_inv_lam_pn hFun1
          obtain ⟨_a, _b, _c, hEq, hDom, -, -⟩ := Network.lem_TySub_inv_arrow_left hSub1
          obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq
          have ht₁ : t₁ = .base (Network.constTy c) := TySub.base_left hDom rfl
          have ht₀ : t₀ = .base (Network.constTy c) :=
            Network.eraseTy_eq_base (ht.symm.trans (by rw [ht₁]; rfl))
          subst ht₀
          obtain ⟨τ0, ē0, hPn0, hB0, -⟩ := lem_inv_lam_pn hFun0
          have hPnE : Network.pnEffRow ē0 ⊆ Θ := fun x hx => hPn0 (by
            simp only [Network.pnTy, Finset.mem_union]; exact Or.inr hx)
          refine frame_recv_retype hWFF hWFD hRecv (τm' := τ0) (ēm' := ē0) ?_
          exact .app Θ [] _ _ (.base (Network.constTy c)) τ0 ē0
            (.sub Θ [] _ _ _ [] ē0 (.abs Θ [] _ τ0 ē0 B₀ hB0 hPn0) (Network.TySub.refl Θ _ hPn0)
              ⟨List.nil_subset _, hPnE⟩)
            (.sub Θ [] _ _ _ [] ē0 (Network.TypedN.const Θ [] c) (Network.TySub.base _)
              ⟨List.nil_subset _, hPnE⟩)
      | fix tf₀ t₀ B₀ =>
          simp only [Network.eraseVal] at hf
          obtain ⟨tf₁, t₁, B₁, rfl, -, ht, -⟩ := Network.eraseVal_eq_fix hf.symm
          obtain ⟨τ1, ē1, rfl, -, -, hSub1⟩ := lem_inv_fix_pn hFun1
          obtain ⟨_a, _b, _c, hEq, hDom, -, -⟩ := Network.lem_TySub_inv_arrow_left hSub1
          obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq
          have ht₁ : t₁ = .base (Network.constTy c) := TySub.base_left hDom rfl
          have ht₀ : t₀ = .base (Network.constTy c) :=
            Network.eraseTy_eq_base (ht.symm.trans (by rw [ht₁]; rfl))
          subst ht₀
          obtain ⟨τ0, ē0, rfl, hPn0, hB0, -⟩ := lem_inv_fix_pn hFun0
          have hPnE : Network.pnEffRow ē0 ⊆ Θ := fun x hx => hPn0 (by
            simp only [Network.pnTy, Finset.mem_union]; exact Or.inr hx)
          refine frame_recv_retype hWFF hWFD hRecv (τm' := τ0) (ēm' := ē0) ?_
          exact .app Θ [] _ _ (.base (Network.constTy c)) τ0 ē0
            (.sub Θ [] _ _ _ [] ē0 (.fix Θ [] _ τ0 ē0 B₀ hB0 hPn0) (Network.TySub.refl Θ _ hPn0)
              ⟨List.nil_subset _, hPnE⟩)
            (.sub Θ [] _ _ _ [] ē0 (Network.TypedN.const Θ [] c) (Network.TySub.base _)
              ⟨List.nil_subset _, hPnE⟩)
      | var i => rw [Network.eraseVal_inj_var hf.symm] at hConst; exact frame_recv_retype hWFF hWFD hRecv hConst
      | send p => rw [Network.eraseVal_eq_send hf.symm] at hConst; exact frame_recv_retype hWFF hWFD hRecv hConst
      | recv p => rw [Network.eraseVal_eq_recv hf.symm] at hConst; exact frame_recv_retype hWFF hWFD hRecv hConst
      | const k => rw [Network.eraseVal_eq_const hf.symm] at hConst; exact frame_recv_retype hWFF hWFD hRecv hConst
      | bot => rw [Network.eraseVal_eq_bot hf.symm] at hConst; exact frame_recv_retype hWFF hWFD hRecv hConst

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

-- ═══ Every prophecy step is a parallel step ═════════════════════════════════
--
-- Bifurcation runs on `ParRed` chains; the completeness hypotheses are `⇝*`
-- chains.  A prophecy step is one root rule under a degenerate context, so this
-- is congruence closure — first through evaluation contexts, then through
-- degenerate ones — with `ParRed.refl` on every sibling.

theorem ParRed.evalCtx (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : Network.TyCtx} {ctx : Network.EvalCtx} {τ1 τ2 : Ty} {ē1 ē2 : List Effect}
    (hEC : Network.TypedEC FSig D Θ Γ ctx τ1 τ2 ē1 ē2) :
    ∀ {Y Y' : Proc}, ParRed FSig D Θ Γ τ1 ē1 Y Y' →
      ParRed FSig D Θ Γ τ2 ē2 (ctx.fill Y) (ctx.fill Y') := by
  induction hEC with
  | empty τ ē _ _ => intro Y Y' h; exact h
  | appL rest P2 τ2 τ3 τres ē ēres hP2 _ ih =>
      intro Y Y' h
      exact ih (.app Γ _ _ _ _ τ2 τ3 ē h (ParRed.refl hP2))
  | appR rest v τ2 τ3 τres ē ēres hv _ ih =>
      intro Y Y' h
      have hPnē := (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ Γ _ _ _ (h.typed_left hWFF hWFD)).2
      have hPnV := (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ Γ _ _ _ hv).1
      exact ih (.app Γ _ _ _ _ τ2 τ3 ē
        (.sub Γ _ _ _ _ [] ē (ParRed.refl hv) (Network.TySub.refl Θ _ hPnV)
          ⟨List.nil_subset _, hPnē⟩) h)
  | ite rest Pt Pe τ2 τres ē ēres hPt hPe _ ih =>
      intro Y Y' h
      exact ih (.ite Γ _ _ _ _ _ _ τ2 ē h (ParRed.refl hPt) (ParRed.refl hPe))
  | handle rest hd τ2 τres ē ēres qs sig hSig hName hPs hLen hNodup hTx hTk hΘ _ hEff hRet _ ih =>
      intro Y Y' hY
      cases hd with
      | mk eff tx tk eb tr rb =>
          exact ih (.handle Γ qs _ _ eff tx tk tr eb eb rb rb τ2 ē sig hSig hName hPs hLen hNodup
            hTx hTk hΘ (ParRed.refl hEff) (ParRed.refl hRet) hY)
  | raise rest τres ēres sig eff hSig hName hLen hNodup hPs _ ih =>
      intro Y Y' h
      exact ih (.raise Γ sig eff _ _ hSig hName hLen hNodup hPs h)
  | sub ctx τ1 τ2 τ1' τ2' ē1 ē2 ē1' ē2' hT1 hT2 hE1 hE2 _ ih =>
      intro Y Y' h
      exact .sub Γ _ _ _ _ _ _ (ih (.sub Γ _ _ _ _ _ _ h hT1 hE1)) hT2 hE2

/-- Replacing one branch of an offer: the index-wise premises of `ParRed.offer`. -/
theorem brs_update {before after : List (BrLabel × Proc)} {l : BrLabel} {A A' : Proc}
    (Rel : Proc → Proc → Prop) (hA : Rel A A')
    (hRefl : ∀ l' P, (l', P) ∈ before ++ after → Rel P P) :
    (∀ i : Nat, ((before ++ (l, A) :: after)[i]?).map Prod.fst
        = ((before ++ (l, A') :: after)[i]?).map Prod.fst) ∧
    (∀ (i : Nat) (l' : BrLabel) (P P' : Proc),
      (before ++ (l, A) :: after)[i]? = some (l', P) →
      (before ++ (l, A') :: after)[i]? = some (l', P') → Rel P P') := by
  constructor
  · intro i
    rcases lt_trichotomy i before.length with hi | rfl | hi
    · rw [List.getElem?_append_left hi, List.getElem?_append_left hi]
    · simp
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      obtain ⟨k, rfl⟩ : ∃ k, i = before.length + (k + 1) := ⟨i - before.length - 1, by omega⟩
      simp
  · intro i l' P P' h1 h2
    rcases lt_trichotomy i before.length with hi | rfl | hi
    · rw [List.getElem?_append_left hi] at h1 h2
      rw [h1] at h2
      cases h2
      exact hRefl l' P (List.mem_append_left _ (List.mem_of_getElem? h1))
    · simp at h1 h2
      obtain ⟨-, rfl⟩ := h1
      obtain ⟨-, rfl⟩ := h2
      exact hA
    · rw [List.getElem?_append_right (by omega)] at h1 h2
      obtain ⟨k, hk⟩ : ∃ k, i - before.length = k + 1 := ⟨i - before.length - 1, by omega⟩
      rw [hk] at h1 h2
      simp only [List.getElem?_cons_succ] at h1 h2
      rw [h1] at h2
      cases h2
      exact hRefl l' P (List.mem_append_right _ (List.mem_of_getElem? h1))

theorem ParRed.under (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : Network.TyCtx} {O : DegenerateCtx} {τ₁ τ₂ : Ty} {ē₁ ē₂ : List Effect}
    (hCtx : TypedDegenerateCtx FSig D Θ Γ O τ₁ ē₁ τ₂ ē₂) :
    ∀ {X X' : Proc}, ParRed FSig D Θ (O.tyCtx ++ Γ) τ₁ ē₁ X X' →
      ParRed FSig D Θ Γ τ₂ ē₂ (O.fill X) (O.fill X') := by
  induction hCtx with
  | hole Γ τ ē => intro X X' h; simpa [DegenerateCtx.tyCtx, DegenerateCtx.fill] using h
  | frame Γ Fr C τ₁ τm τ₂ ē₁ ēm ē₂ _ hEC ih =>
      intro X X' h
      exact ParRed.evalCtx hWFF hWFD hEC (ih (by simpa [DegenerateCtx.tyCtx] using h))
  | dfSelect Γ p l C τ₁ τ₂ ē₁ ē₂ hp _ ih =>
      intro X X' h
      exact .choose Γ p l _ _ τ₂ ē₂ hp
        (ih (by simpa [DegenerateCtx.tyCtx, DegenerateFrame.tyCtx] using h))
  | dfOffer Γ p l C τ₁ τ₂ ē₁ ē₂ hp _ ih =>
      intro X X' h
      have hC := ih (by simpa [DegenerateCtx.tyCtx, DegenerateFrame.tyCtx] using h)
      obtain ⟨hL, hB⟩ := brs_update (before := []) (after := []) (l := l)
        (ParRed FSig D Θ Γ τ₂ ē₂) hC (by simp)
      exact .offer Γ p _ _ τ₂ ē₂ hp (by simp) (by simpa using hL) (by simpa using hB)
  | dfLamapp Γ t Q C τ₁ τ₂ ē₁ ē hC hQ hPn ih =>
      intro X X' h
      have hBody := ih (by
        simpa [DegenerateCtx.tyCtx, DegenerateFrame.tyCtx, List.append_assoc] using h)
      have hPnē := (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ Γ _ _ _ hQ).2
      exact .app Γ _ _ _ _ t τ₂ ē
        (.sub Γ _ _ _ _ [] ē (.abs Γ t τ₂ ē _ _ hBody hPn) (Network.TySub.refl Θ _ hPn)
          ⟨List.nil_subset _, hPnē⟩)
        (ParRed.refl hQ)
  | offer Γ p before after l C τ₁ τ₂ ē₁ ē₂ hp hBrs _ ih =>
      intro X X' h
      have hC := ih (by simpa [DegenerateCtx.tyCtx] using h)
      obtain ⟨hL, hB⟩ := brs_update (before := before) (after := after) (l := l)
        (ParRed FSig D Θ Γ τ₂ ē₂) hC (fun l' P hm => ParRed.refl (hBrs l' P hm))
      simp only [DegenerateCtx.fill, List.append_assoc, List.singleton_append]
      exact .offer Γ p _ _ τ₂ ē₂ hp (by simp) hL hB
  | lam Γ t τ' ē' C τ₁ ē₁ _ hPn ih =>
      intro X X' h
      exact .abs Γ t τ' ē' _ _ (ih (by simpa [DegenerateCtx.tyCtx] using h)) hPn
  | appR Γ P' C τ₁ τm τ₂ ē₁ ē hP' _ ih =>
      intro X X' h
      exact .app Γ _ _ _ _ τm τ₂ ē (ParRed.refl hP') (ih (by simpa [DegenerateCtx.tyCtx] using h))
  | ifThen Γ P' P2 C τ₁ τ₂ ē₁ ē₂ hP' hP2 _ ih =>
      intro X X' h
      exact .ite Γ _ _ _ _ _ _ τ₂ ē₂ (ParRed.refl hP')
        (ih (by simpa [DegenerateCtx.tyCtx] using h)) (ParRed.refl hP2)
  | ifElse Γ P' P1 C τ₁ τ₂ ē₁ ē₂ hP' hP1 _ ih =>
      intro X X' h
      exact .ite Γ _ _ _ _ _ _ τ₂ ē₂ (ParRed.refl hP') (ParRed.refl hP1)
        (ih (by simpa [DegenerateCtx.tyCtx] using h))
  | handleEff Γ P' eff tx tk tr C P_ret τ₁ τ₂ ē₁ ē₂ qs sig hSig hName hPs hLen hNodup hTx hTk hΘ
      _ hRet hP' ih =>
      intro X X' h
      exact .handle Γ qs _ _ eff tx tk tr _ _ _ _ τ₂ ē₂ sig hSig hName hPs hLen hNodup hTx hTk hΘ
        (ih (by simpa [DegenerateCtx.tyCtx, DegenerateHdlCtx.tyCtx, List.append_assoc] using h))
        (ParRed.refl hRet) (ParRed.refl hP')
  | handleRet Γ P' eff tx tk tr P_eff C τ₁ τ₂ ē₁ ē₂ qs sig hSig hName hPs hLen hNodup hTx hTk hΘ
      hEff _ hP' ih =>
      intro X X' h
      exact .handle Γ qs _ _ eff tx tk tr _ _ _ _ τ₂ ē₂ sig hSig hName hPs hLen hNodup hTx hTk hΘ
        (ParRed.refl hEff)
        (ih (by simpa [DegenerateCtx.tyCtx, DegenerateHdlCtx.tyCtx, List.append_assoc] using h))
        (ParRed.refl hP')
  | fix Γ t τ' ē' C τ₁ ē₁ _ hPn ih =>
      intro X X' h
      exact .fix Γ t τ' ē' _ _
        (ih (by simpa [DegenerateCtx.tyCtx, List.append_assoc] using h)) hPn
  | mu Γ t p before after l C τ₁ τ₂ ē₁ ē₂ ht hPn hp hBrs _ ih =>
      intro X X' h
      have hC := ih (by simpa [DegenerateCtx.tyCtx, List.append_assoc] using h)
      obtain ⟨hL, hB⟩ := brs_update (before := before) (after := after) (l := l)
        (ParRed FSig D Θ (t :: .bot :: Γ) τ₂ ē₂) hC (fun l' P hm => ParRed.refl (hBrs l' P hm))
      simp only [DegenerateCtx.fill, List.append_assoc, List.singleton_append]
      exact .mu Γ t τ₂ ē₂ p _ _ ht hPn hp (by simp) hL hB
  | sub Γ C τ₁ τ₂ τ₁' τ₂' ē₁ ē₂ ē₁' ē₂' hT1 hT2 hE1 hE2 _ ih =>
      intro X X' h
      exact .sub Γ _ _ _ _ _ _ (ih (.sub _ _ _ _ _ _ _ h hT1 hE1)) hT2 hE2

theorem ParRed.ofProphecy (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P P' : Proc}
    (h : ProphecyProcRed FSig D Θ Γ τ ē P P') : ParRed FSig D Θ Γ τ ē P P' := by
  cases h with
  | step R R' O τ₁ ē₁ hCtx hR hStep =>
      exact ParRed.under hWFF hWFD hCtx
        (.step _ τ₁ ē₁ R R' R' hR hStep (ParRed.refl (prophecyRed_preservation hWFF hWFD hR hStep)))
  | retype _ _ hP hP' hE => exact .ann _ _ _ _ _ _ hP hP' hE (ParRed.refl hP')

theorem ParStar.ofProphecyStar (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P P' : Proc}
    (h : ProphecyProcRedStar FSig D Θ Γ τ ē P P') : ParStar FSig D Θ Γ τ ē P P' := by
  induction h with
  | refl A => exact .refl
  | trans A B C hStep _ ih => exact .head (ParRed.ofProphecy hWFF hWFD hStep) ih

theorem ParStar.toStar (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P P' : Proc}
    (h : ParStar FSig D Θ Γ τ ē P P') : ProphecyProcRedStar FSig D Θ Γ τ ē P P' := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact ih.append (hstep.toStar hWFF hWFD)

-- ═══ The typing side of labelled postponement ═══════════════════════════════

/-- After a real step, a result that types at all types at the source's own type —
with one exception: a bare `recv` redex (nothing around it), whose result is a
constant the source's type need not admit.  Callers handle that case from the
enclosing frame. -/
theorem step_result_typed_of (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Q R : Proc} {μ : Network.PLabel} {τ : Ty} {ē : List Effect}
    (hQ : TypedN FSig D Θ [] Q τ ē) (hStep : Network.ProcStep FSig D Q μ R)
    (hRecvOK : ∀ (f : Network.Frame) (rest : Network.EvalCtx) (q : PName) (c : Const),
      Q = Network.EvalCtx.fill (f :: rest) (.app (.val (.recv q)) (.val .bot)) →
      R = Network.EvalCtx.fill (f :: rest) (.val (.const c)) →
      TypedN FSig D Θ [] R τ ē) :
    TypedN FSig D Θ [] R τ ē ∨
      ∃ q c, Q = .app (.val (.recv q)) (.val .bot) ∧ R = .val (.const c) := by
  by_cases hl : μ = .silent
  · subst hl
    exact Or.inl (Network.procStep_preservation FSig D hWFF hWFD Θ [] Q R τ ē hQ hStep)
  cases hStep with
  | step X X' ctx l hRed =>
      obtain ⟨σ, ρ, hEC, hX⟩ :=
        Network.lem_effectsToContexts FSig D hWFF hWFD Θ [] ctx τ ē X hQ
      have hPnX := Network.lem_pn_in_pctx FSig D hWFF hWFD Θ [] _ σ ρ hX
      cases hRed with
      | send p c =>
          -- `send` returns `⊥`, which sits below every type `send p c` can have
          refine Or.inl (Network.lem_contextSub FSig D hWFF hWFD Θ [] ctx σ τ ρ ē hEC _ ?_)
          obtain ⟨t, hFun, -⟩ := Network.lem_inv_app FSig D hWFF hWFD Θ [] _ _ _ _ hX
          obtain ⟨t', -, -, hSub⟩ := lem_inv_send hFun
          obtain ⟨_a, _b, _c, hEq, -, hCod, -⟩ := Network.lem_TySub_inv_arrow_left hSub
          obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq
          exact .sub Θ [] _ _ _ [] ρ (.bot Θ []) hCod ⟨List.nil_subset _, hPnX.2⟩
      | recv p c =>
          rcases ctx with _ | ⟨f, rest⟩
          · exact Or.inr ⟨p, c, rfl, rfl⟩
          · exact Or.inl (hRecvOK f rest p c rfl rfl)
      | choice =>
          exact Or.inl (Network.lem_contextSub FSig D hWFF hWFD Θ [] ctx σ τ ρ ē hEC _
            (Network.lem_inv_choose Θ [] _ _ _ σ ρ hX).2)
      | offer =>
          rename_i hmem
          exact Or.inl (Network.lem_contextSub FSig D hWFF hWFD Θ [] ctx σ τ ρ ē hEC _
            ((Network.lem_inv_offer FSig D Θ [] _ _ σ ρ hX).2.2 _ _ hmem))
      | muOffer =>
          rename_i hmem
          exact Or.inl (Network.lem_contextSub FSig D hWFF hWFD Θ [] ctx σ τ ρ ē hEC _
            (Network.lem_muOffer_typed FSig D hWFF hWFD hX hmem))
      | _ => exact absurd rfl hl

theorem step_result_typed (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Q R : Proc} {μ : Network.PLabel} {τ τ' : Ty} {ē ē' : List Effect}
    (hQ : TypedN FSig D Θ [] Q τ ē) (hStep : Network.ProcStep FSig D Q μ R)
    (hR : TypedN FSig D Θ [] R τ' ē') :
    TypedN FSig D Θ [] R τ ē ∨
      ∃ q c, Q = .app (.val (.recv q)) (.val .bot) ∧ R = .val (.const c) :=
  step_result_typed_of hWFF hWFD hQ hStep fun _ _ _ _ hQe hRe => by
    subst hQe; subst hRe; exact recv_retype hWFF hWFD hQ hR

/-- `recv_retype` across a retyping: the two contexts agree only up to erasure. -/
theorem recv_retype_erase (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {f₀ : Network.Frame} {rest₀ ctx₁ : Network.EvalCtx} {q : PName} {c : Const}
    {σ σ' : Ty} {ρ ρ' : List Effect}
    (hctx : Network.eraseCtx (f₀ :: rest₀) = Network.eraseCtx ctx₁)
    (hRecv : TypedN FSig D Θ []
      (Network.EvalCtx.fill (f₀ :: rest₀) (.app (.val (.recv q)) (.val .bot))) σ ρ)
    (hConst : TypedN FSig D Θ [] (ctx₁.fill (.val (.const c))) σ' ρ') :
    TypedN FSig D Θ [] (Network.EvalCtx.fill (f₀ :: rest₀) (.val (.const c))) σ ρ := by
  cases ctx₁ with
  | nil => simp [Network.eraseCtx] at hctx
  | cons f₁ rest₁ =>
      simp only [Network.eraseCtx, List.map_cons, List.cons.injEq] at hctx
      obtain ⟨hf, -⟩ := hctx
      change TypedN FSig D Θ [] (Network.EvalCtx.fill rest₀ (f₀.fill (.app (.val (.recv q)) (.val .bot)))) σ ρ
        at hRecv
      change TypedN FSig D Θ [] (Network.EvalCtx.fill rest₁ (f₁.fill (.val (.const c)))) σ' ρ' at hConst
      change TypedN FSig D Θ [] (Network.EvalCtx.fill rest₀ (f₀.fill (.val (.const c)))) σ ρ
      obtain ⟨τm, ēm, hEC, hIn⟩ :=
        Network.lem_effectsToContexts FSig D hWFF hWFD Θ [] rest₀ σ ρ _ hRecv
      obtain ⟨τm', ēm', -, hIn'⟩ :=
        Network.lem_effectsToContexts FSig D hWFF hWFD Θ [] rest₁ σ' ρ' _ hConst
      exact Network.lem_contextSub FSig D hWFF hWFD Θ [] rest₀ τm σ ēm ρ hEC _
        (frame_recv_retype_erase hWFF hWFD hf hIn hIn')

/-- Lockstep with typing: if the retyped term's step lands on a term typed at the shared
indices, so does the source's.  Only a received constant needs an argument
(`recv_retype_erase`); a bare `recv` redex carries no annotation, so both sides are
literally the same there. -/
theorem ProcStep.erase_lockstep_typed (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {A A₁ Y₁ : Proc} {μ : Network.PLabel} {τ : Ty} {ē : List Effect}
    (hA : TypedN FSig D Θ [] A τ ē) (hE : Network.eraseProc A = Network.eraseProc A₁)
    (hStep : Network.ProcStep FSig D A₁ μ Y₁) (hY₁ : TypedN FSig D Θ [] Y₁ τ ē) :
    ∃ Y, Network.ProcStep FSig D A μ Y ∧ Network.eraseProc Y = Network.eraseProc Y₁ ∧
      TypedN FSig D Θ [] Y τ ē := by
  cases hStep with
  | step R₁ X₁ ctx₁ l hRed =>
      rw [Network.eraseProc_ctx_fill] at hE
      obtain ⟨ctx₀, R₀, rfl, hctx, hR⟩ := Network.eraseProc_eq_ctx_fill ctx₁ hE
      obtain ⟨X₀, hRed₀, hX⟩ := Network.ProcRed.erase_lockstep hR hRed
      have hStepA : Network.ProcStep FSig D (ctx₀.fill R₀) μ (ctx₀.fill X₀) := .step _ _ ctx₀ μ hRed₀
      refine ⟨_, hStepA, by
        rw [Network.eraseProc_ctx_fill, Network.eraseProc_ctx_fill, hctx, hX], ?_⟩
      have hRecvOK : ∀ (f : Network.Frame) (rest : Network.EvalCtx) (q : PName) (c : Const),
          ctx₀.fill R₀ = Network.EvalCtx.fill (f :: rest) (.app (.val (.recv q)) (.val .bot)) →
          ctx₀.fill X₀ = Network.EvalCtx.fill (f :: rest) (.val (.const c)) →
          TypedN FSig D Θ [] (ctx₀.fill X₀) τ ē := by
        intro f rest q c hQe hRe
        rw [hRe]; rw [hQe] at hA
        -- the retyped side lands on the same constant under an erasure-equal context
        have hEY : Network.eraseProc (Network.EvalCtx.fill (f :: rest) (.val (.const c))) =
            Network.eraseProc (ctx₁.fill X₁) := by
          rw [← hRe, Network.eraseProc_ctx_fill, Network.eraseProc_ctx_fill, hctx, hX]
        rw [Network.eraseProc_ctx_fill] at hEY
        obtain ⟨ctx₂, R₂, hY₁eq, hctx₂, hR₂⟩ :=
          Network.eraseProc_eq_ctx_fill (f :: rest) hEY.symm
        obtain ⟨u, rfl, hu⟩ := Network.eraseProc_eq_val hR₂
        rw [Network.eraseVal_eq_const hu] at hY₁eq
        rw [hY₁eq] at hY₁
        exact recv_retype_erase hWFF hWFD hctx₂.symm hA hY₁
      rcases step_result_typed_of hWFF hWFD hA hStepA hRecvOK with hOk | ⟨q, c, hQe, hRe⟩
      · exact hOk
      · -- a bare `recv` redex: no context, and the retyped side is the same constant
        rw [hRe]
        have hEY : Network.eraseProc (ctx₁.fill X₁) = .val (.const c) := by
          rw [Network.eraseProc_ctx_fill, ← hctx, ← hX, ← Network.eraseProc_ctx_fill, hRe]; rfl
        obtain ⟨u, hY₁eq, hu⟩ := Network.eraseProc_eq_val hEY
        rw [hY₁eq, Network.eraseVal_eq_const hu] at hY₁
        exact hY₁

-- ─── Inversions into `send` / `recv`, and the domain swap at `ParRed` ───────

theorem ParRed.val_target_send {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect}
    {u : Network.Val} {p : PName}
    (h : ParRed FSig D Θ Γ τ ē (.val u) (.val (.send p))) : u = .send p := by
  generalize hS : (Proc.val u) = S at h
  generalize hT : (Proc.val (Network.Val.send p)) = T at h
  induction h generalizing u with
  | send Γ' p' t' _ _ => cases hS; cases hT; rfl
  | sub Γ' A B τ₁ τ₂ ē₁ ē₂ _ _ _ ih => exact ih hS hT
  | step Γ' τ' ē' A A₁ A' hA hRed _ ih =>
      subst hS
      obtain ⟨-, rfl⟩ := ProphecyRed.from_val hRed
      exact absurd (ih rfl hT) (by simp)
  | ann Γ' τ' ē' A A₁ A' _ _ hE _ ih =>
      subst hS
      obtain ⟨u₁, rfl, hu⟩ := Network.eraseProc_eq_val hE.symm
      exact Network.eraseVal_eq_send (hu.symm.trans (by rw [ih rfl hT]; rfl))
  | _ => exfalso; simp at hT

theorem ParRed.val_target_recv {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect}
    {u : Network.Val} {p : PName}
    (h : ParRed FSig D Θ Γ τ ē (.val u) (.val (.recv p))) : u = .recv p := by
  generalize hS : (Proc.val u) = S at h
  generalize hT : (Proc.val (Network.Val.recv p)) = T at h
  induction h generalizing u with
  | recv Γ' p' t' _ _ => cases hS; cases hT; rfl
  | sub Γ' A B τ₁ τ₂ ē₁ ē₂ _ _ _ ih => exact ih hS hT
  | step Γ' τ' ē' A A₁ A' hA hRed _ ih =>
      subst hS
      obtain ⟨-, rfl⟩ := ProphecyRed.from_val hRed
      exact absurd (ih rfl hT) (by simp)
  | ann Γ' τ' ē' A A₁ A' _ _ hE _ ih =>
      subst hS
      obtain ⟨u₁, rfl, hu⟩ := Network.eraseProc_eq_val hE.symm
      exact Network.eraseVal_eq_recv (hu.symm.trans (by rw [ih rfl hT]; rfl))
  | _ => exfalso; simp at hT

/-- `val_arrow_domain_swap` across a parallel step: re-index a value's parallel
step at the domain its *target* can take.  Needed when the argument of an
application is the `recv` redex itself and the received constant fixes the
domain, which is therefore a base type.  That is what lets a retyped source follow:
retyping keeps base annotations (`Network.eraseTy`). -/
theorem ParRed.val_domain_swap (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {v v' : Network.Val} {A A' B B' : Ty} {ē ē' : List Effect} {α : BaseTy}
    (h : ParRed FSig D Θ [] (.arrow A ē B) [] (.val v) (.val v'))
    (h2 : TypedN FSig D Θ [] (.val v') (.arrow A' ē' B') []) (hA' : A' = .base α) :
    ParRed FSig D Θ [] (.arrow A' ē B) [] (.val v) (.val v') := by
  have h1 := h.typed_left hWFF hWFD
  cases v' with
  | var i => exact absurd h2 (fun hv => var_not_typed hv (by simp))
  | const c => exact absurd (TySub.base_left (lem_inv_const h2) rfl) (by simp)
  | lam t b' =>
      obtain ⟨t₀, B₀, b, τb, ēb, rfl, hEr, -, hBody, hSub1⟩ := ParRed.val_target_lam hWFF hWFD h
      obtain ⟨_τ2, _ē2, hPn2, -, hSub2⟩ := lem_inv_lam_pn h2
      obtain ⟨_a1, _b1, _c1, hEq1, -, hCod1, hEff1⟩ := Network.lem_TySub_inv_arrow_left hSub1
      obtain ⟨_a2, _b2, _c2, hEq2, hDom2, -, -⟩ := Network.lem_TySub_inv_arrow_left hSub2
      obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq1
      obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq2
      have hPnB := Network.lem_pn_in_pctx FSig D hWFF hWFD Θ _ _ _ _ (hBody.typed_left hWFF hWFD)
      have hPnT : Network.pnTy t ⊆ Θ := fun x hx => hPn2 (by
        simp only [Network.pnTy, Finset.mem_union]; tauto)
      have hPn : Network.pnTy (.arrow t ēb τb) ⊆ Θ :=
        Finset.union_subset (Finset.union_subset hPnT hPnB.1) hPnB.2
      have hTgt : ParRed FSig D Θ [] (.arrow A' ē B) [] (.val (.lam t b)) (.val (.lam t b')) :=
        .sub _ _ _ (.arrow t ēb τb) _ [] [] (.abs [] t τb ēb b b' hBody hPn)
          (.arrow A' t τb B ēb ē hDom2 hCod1 hEff1) ⟨List.Subset.refl _, by simp [Network.pnEffRow]⟩
      -- the source's domain annotation is the same base type
      subst hA'
      have ht : t = .base α := TySub.base_left hDom2 rfl
      subst ht
      have ht₀ : t₀ = .base α := by
        simp only [Network.eraseVal, Network.Val.lam.injEq] at hEr
        exact Network.eraseTy_eq_base (hEr.1.trans rfl)
      subst ht₀
      obtain ⟨τ0, ē0, hPn0, hB0, -⟩ := lem_inv_lam_pn h1
      exact .ann _ _ _ _ _ _
        (val_arrow_domain_swap hWFF hWFD h1 (.abs Θ [] _ τ0 ē0 B₀ hB0 hPn0))
        (hTgt.typed_left hWFF hWFD) (congrArg Proc.val hEr) hTgt
  | fix tf t b' =>
      obtain ⟨tf₀, t₀, B₀, b, τb, ēb, rfl, rfl, hEr, -, -, hFix, hSub1⟩ :=
        ParRed.val_target_fix hWFF hWFD h
      obtain ⟨_τ2, _ē2, _hEq, -, -, hSub2⟩ := lem_inv_fix_pn h2
      obtain ⟨_a1, _b1, _c1, hEq1, -, hCod1, hEff1⟩ := Network.lem_TySub_inv_arrow_left hSub1
      obtain ⟨_a2, _b2, _c2, hEq2, hDom2, -, -⟩ := Network.lem_TySub_inv_arrow_left hSub2
      obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq1
      obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq2
      have hTgt : ParRed FSig D Θ [] (.arrow A' ē B) [] _ _ :=
        .sub _ _ _ _ _ [] [] hFix (.arrow A' t τb B ēb ē hDom2 hCod1 hEff1)
          ⟨List.Subset.refl _, by simp [Network.pnEffRow]⟩
      subst hA'
      have ht : t = .base α := TySub.base_left hDom2 rfl
      subst ht
      have ht₀ : t₀ = .base α := by
        simp only [Network.eraseVal, Network.Val.fix.injEq] at hEr
        exact Network.eraseTy_eq_base (hEr.2.1.trans rfl)
      subst ht₀
      obtain ⟨τ0, ē0, rfl, hPn0, hB0, -⟩ := lem_inv_fix_pn h1
      exact .ann _ _ _ _ _ _
        (val_arrow_domain_swap hWFF hWFD h1 (.fix Θ [] _ τ0 ē0 B₀ hB0 hPn0))
        (hTgt.typed_left hWFF hWFD) (congrArg Proc.val hEr) hTgt
  | send p =>
      obtain rfl := ParRed.val_target_send h
      exact ParRed.refl (val_arrow_domain_swap hWFF hWFD h1 h2)
  | recv p =>
      obtain rfl := ParRed.val_target_recv h
      exact ParRed.refl (val_arrow_domain_swap hWFF hWFD h1 h2)
  | bot =>
      -- the target's domain is `⊥`, and so is the source's
      have hA' : A' = .bot := TySub.bot_right
        (Network.lem_TySub_bot_domain A' B' ē' (Network.lem_inv_bot FSig D Θ [] _ _ h2) rfl) rfl
      have hA : A = .bot := by
        rcases ParRed.val_target_bot h with rfl | rfl | ⟨i, -, hi⟩
        · exact TySub.bot_right
            (Network.lem_TySub_bot_domain A B ē (Network.lem_inv_bot FSig D Θ [] _ _ h1) rfl) rfl
        · obtain ⟨_τ1, _ē1, -, -, hSub1⟩ := lem_inv_lam_pn h1
          obtain ⟨_a, _b, _c, hEq, hDom, -, -⟩ := Network.lem_TySub_inv_arrow_left hSub1
          obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq
          exact TySub.bot_right hDom rfl
        · simp at hi
      subst hA; subst hA'
      exact h

-- ─── Lemma R, labelled ──────────────────────────────────────────────────────

theorem ProcStep.select_red {p : PName} {l : BrLabel} {A X : Proc} {μ : Network.PLabel}
    (h : Network.ProcStep FSig D (.select p l A) μ X) :
    Network.ProcRed FSig D (.select p l A) μ X := by
  generalize hS : (Proc.select p l A) = S at h
  cases h with
  | step R R' ctx lbl hRed =>
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, f, rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hS ⊢; subst hS; exact hRed
      · rw [Network.EvalCtx.fill_snoc] at hS
        cases f <;> simp [Network.Frame.fill] at hS

theorem ProcStep.offer_red {p : PName} {brs : List (BrLabel × Proc)} {X : Proc}
    {μ : Network.PLabel} (h : Network.ProcStep FSig D (.offer p brs) μ X) :
    Network.ProcRed FSig D (.offer p brs) μ X := by
  generalize hS : (Proc.offer p brs) = S at h
  cases h with
  | step R R' ctx lbl hRed =>
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, f, rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hS ⊢; subst hS; exact hRed
      · rw [Network.EvalCtx.fill_snoc] at hS
        cases f <;> simp [Network.Frame.fill] at hS

theorem ProcStep.mu_red {t : Ty} {B X : Proc} {μ : Network.PLabel}
    (h : Network.ProcStep FSig D (.mu t B) μ X) :
    Network.ProcRed FSig D (.mu t B) μ X := by
  generalize hS : (Proc.mu t B) = S at h
  cases h with
  | step R R' ctx lbl hRed =>
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, f, rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hS ⊢; subst hS; exact hRed
      · rw [Network.EvalCtx.fill_snoc] at hS
        cases f <;> simp [Network.Frame.fill] at hS

/-- A root prophecy rule followed by a labelled real step: the real step can go
first.  Unlike `ncStep_postpone` the result must be *typed* by hand, since
typing is not preserved by a `recv` step; `hY₁` supplies what is needed. -/
theorem ncStep_postpone_label (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {τ : Ty} {ē : List Effect} {P P₁ Y₁ : Proc} {μ : Network.PLabel}
    (hμ : μ ≠ .silent)
    (hP : TypedN FSig D Θ [] P τ ē)
    (hNC : ProphecyRedNC FSig D Θ [] ē P P₁)
    (hStep : Network.ProcStep FSig D P₁ μ Y₁)
    (hY₁ : TypedN FSig D Θ [] Y₁ τ ē) :
    ∃ Y, Network.ProcStep FSig D P μ Y ∧ TypedN FSig D Θ [] Y τ ē ∧
      (Y = Y₁ ∨ ProphecyRedNC FSig D Θ [] ē Y Y₁) := by
  cases hNC with
  | prune q brs brs' hSub hNe =>
      have hRed := ProcStep.offer_red hStep
      cases hRed
      rename_i l hmem
      exact ⟨Y₁, .step _ _ [] _ (.offer q l brs Y₁ (hSub.subset hmem)), hY₁, Or.inl rfl⟩
  | muUnfold t q brs =>
      -- the unrolled offer fires a branch; the `μ` fires the same one (`muOffer`)
      simp only [Network.substProc] at hStep
      have hRed := ProcStep.offer_red hStep
      cases hRed
      rename_i l hmem
      rw [Network.substBrs_eq_map, List.mem_map] at hmem
      obtain ⟨⟨l1, b1⟩, hb1, hEq1⟩ := hmem
      simp only [Prod.mk.injEq] at hEq1
      obtain ⟨rfl, rfl⟩ := hEq1
      rw [Network.substBrs_eq_map, List.mem_map] at hb1
      obtain ⟨⟨l0, b0⟩, hb0, hEq0⟩ := hb1
      simp only [Prod.mk.injEq] at hEq0
      obtain ⟨rfl, rfl⟩ := hEq0
      exact ⟨_, .step _ _ [] _ (.muOffer t q l0 brs b0 hb0), hY₁, Or.inl rfl⟩
  | botLam => exact absurd hStep (fun h => ProcStep.source_not_isVal h (by simp [IsVal]))
  | botVar i hΓ => simp at hΓ
  | bottom Q =>
      rcases ProcStep.app_decomp hStep with ⟨A₁, -, hA₁⟩ | ⟨Q₁, rfl, hQ₁, -⟩ | ⟨hRed, -, -⟩
      · exact absurd hA₁ (fun h => ProcStep.source_not_isVal h (by simp [IsVal]))
      · refine ⟨.app (.val .bot) Q₁, ?_, ?_, Or.inr (.bottom Q₁)⟩
        · simpa [Network.Frame.fill] using
            Network.ProcStep.under_frame (Network.Frame.appR .bot) hQ₁
        · -- `⊥` keeps its typing from the source; the argument's from `Y₁`
          obtain ⟨t, hFun, -⟩ := Network.lem_inv_app FSig D hWFF hWFD Θ [] _ _ _ _ hP
          have ht : t = .bot := TySub.bot_right
            (Network.lem_TySub_bot_domain t τ ē (Network.lem_inv_bot FSig D Θ [] _ _ hFun) rfl) rfl
          subst ht
          obtain ⟨t', hFun', hArg'⟩ := Network.lem_inv_app FSig D hWFF hWFD Θ [] _ _ _ _ hY₁
          obtain ⟨_ē1, _τ1, hSubL, -⟩ := Network.lem_inv_lam FSig D Θ [] _ _ _ _ hFun'
          obtain ⟨_a, _b, _c, hEq, hDom, -, -⟩ := Network.lem_TySub_inv_arrow_left hSubL
          obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq
          have ht' : t' = .bot := TySub.bot_right hDom rfl
          subst ht'
          exact .app Θ [] _ _ .bot τ ē hFun hArg'
      · cases hRed <;> exact absurd rfl hμ
  | narrow τ₀ τ' B Q hs hp hSide =>
      rcases ProcStep.app_decomp hStep with ⟨A₁, -, hA₁⟩ | ⟨Q₁, rfl, hQ₁, -⟩ | ⟨hRed, -, -⟩
      · exact absurd hA₁ (fun h => ProcStep.source_not_isVal h (by simp [IsVal]))
      · -- the labelled step is in the argument; fire it under the unnarrowed λ,
        -- then narrow again
        obtain ⟨t'', hFun'', hArg''⟩ := Network.lem_inv_app FSig D hWFF hWFD Θ [] _ _ _ _ hY₁
        obtain ⟨_ē3, _τ3, hSubL, -⟩ := Network.lem_inv_lam FSig D Θ [] _ _ _ _ hFun''
        obtain ⟨_a, _b, _c, hEq3, hDomT, -, -⟩ := Network.lem_TySub_inv_arrow_left hSubL
        obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq3
        have hQ₁t : ∀ (ρ : List Effect) (s : Ty), Network.TySub Θ s τ' →
            TypedN FSig D Θ [] Q s ρ → TypedN FSig D Θ [] Q₁ s ρ := by
          intro ρ s hst hQs
          rcases step_result_typed hWFF hWFD hQs hQ₁ hArg'' with hOk | ⟨q, c, rfl, rfl⟩
          · exact hOk
          · have hc := TySub.base_left (lem_inv_const hArg'') rfl
            subst hc
            have htb := TySub.base_left hDomT rfl
            rw [htb] at hst
            have hsb := TySub.base_right hst rfl
            subst hsb
            have hPnρ := (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ [] _ _ _ hQs).2
            exact .sub Θ [] _ _ _ [] ρ (.const Θ [] c) (Network.TySub.base _)
              ⟨List.nil_subset _, hPnρ⟩
        obtain ⟨ē'', hSub'', hQty⟩ := hSide
        have hQ₁ty : TypedN FSig D Θ [] Q₁ τ' ē'' :=
          hQ₁t _ _ (Network.TySub.refl Θ τ' hp) hQty
        -- the unnarrowed λ, typed at `τ₀ →^ē τ`
        have hPnR := Network.lem_pn_in_pctx FSig D hWFF hWFD Θ [] _ τ ē hP
        obtain ⟨t, hL, -⟩ := Network.lem_inv_app FSig D hWFF hWFD Θ [] _ Q τ ē hP
        obtain ⟨e₀, b, hsub, hB⟩ := Network.lem_inv_lam FSig D _ _ _ _ _ _ hL
        obtain ⟨_, _, _, heq, -, hb, he⟩ := Network.lem_TySub_inv_arrow_left hsub
        cases heq
        have hp₀ := (Network.lem_TySub_pn_both Θ hs).2
        have hpb := (Network.lem_TySub_pn_both Θ hb).1
        have hpe : Network.pnEffRow e₀ ⊆ Θ := (Network.lem_pnEffRow_mono he.1).trans he.2
        have hL' : TypedN FSig D Θ [] (.val (.lam τ₀ B)) (.arrow τ₀ ē τ) ē :=
          .sub _ _ _ _ _ [] ē
            (.abs _ _ _ _ _ _ hB (by
              simp only [Network.pnTy]
              exact Finset.union_subset (Finset.union_subset hp₀ hpb) hpe))
            (.arrow _ _ _ _ _ _ (Network.TySub.refl Θ τ₀ hp₀) hb he)
            ⟨by simp, he.2⟩
        refine ⟨.app (.val (.lam τ₀ B)) Q₁, ?_, ?_, Or.inr ?_⟩
        · simpa [Network.Frame.fill] using
            Network.ProcStep.under_frame (Network.Frame.appR (.lam τ₀ B)) hQ₁
        · exact .app _ _ _ _ _ _ _ hL' (.sub _ _ _ _ _ _ _ hQ₁ty hs ⟨hSub'', hPnR.2⟩)
        · exact .narrow τ₀ τ' B Q₁ hs hp ⟨ē'', hSub'', hQ₁ty⟩
      · cases hRed <;> exact absurd rfl hμ
  | handleRet Q hd hSide =>
      rcases ProcStep.app_decomp hStep with ⟨A₁, -, hA₁⟩ | ⟨Q₁, rfl, hQ₁, -⟩ | ⟨hRed, -, -⟩
      · exact absurd hA₁ (fun h => ProcStep.source_not_isVal h (by simp [IsVal]))
      · -- the labelled step is inside the handled body; fire it under the `handle`
        obtain ⟨t'', hFun'', hArg''⟩ := Network.lem_inv_app FSig D hWFF hWFD Θ [] _ _ _ _ hY₁
        obtain ⟨_ē3, _τ3, hSubL, -⟩ := Network.lem_inv_lam FSig D Θ [] _ _ _ _ hFun''
        obtain ⟨_a, _b, _c, hEq3, hDomT, -, -⟩ := Network.lem_TySub_inv_arrow_left hSubL
        obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq3
        have hQ₁t : ∀ (ρ : List Effect) (s : Ty), Network.TySub Θ s hd.retVarTy →
            TypedN FSig D Θ [] Q s ρ → TypedN FSig D Θ [] Q₁ s ρ := by
          intro ρ s hst hQs
          rcases step_result_typed hWFF hWFD hQs hQ₁ hArg'' with hOk | ⟨q, c, rfl, rfl⟩
          · exact hOk
          · have hc := TySub.base_left (lem_inv_const hArg'') rfl
            subst hc
            have htb := TySub.base_left hDomT rfl
            rw [htb] at hst
            have hsb := TySub.base_right hst rfl
            subst hsb
            have hPnρ := (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ [] _ _ _ hQs).2
            exact .sub Θ [] _ _ _ [] ρ (.const Θ [] c) (Network.TySub.base _)
              ⟨List.nil_subset _, hPnρ⟩
        obtain ⟨τ0, ē0, qs, sig, hτ0, hē0, hSig, hName, hSigPs, hLen, hNodup, hTx, hTk,
          hΘ, hEff, hRet, hBody⟩ := Network.lem_inv_handle FSig D hWFF hWFD Θ [] Q hd τ ē hP
        have hPnBody := (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ [] _ _ _ hBody).1
        have hRefl : Network.TySub Θ hd.retVarTy hd.retVarTy :=
          Network.TySub.refl Θ _ hPnBody
        have hPnR := (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ [] _ τ ē hP).2
        refine ⟨.handle Q₁ hd, ?_, ?_, Or.inr ?_⟩
        · simpa [Network.Frame.fill] using
            Network.ProcStep.under_frame (Network.Frame.handle hd) hQ₁
        · refine .sub Θ [] _ τ0 τ ē0 ē ?_ hτ0 hē0
          exact .handle Θ [] qs Q₁ hd τ0 ē0 sig hSig hName hSigPs hLen hNodup hTx hTk hΘ
            hEff hRet (hQ₁t _ _ hRefl hBody)
        · obtain ⟨ē'', hSub'', hNotIn, hQty⟩ := hSide
          exact .handleRet Q₁ hd ⟨ē'', hSub'', hNotIn, hQ₁t _ _ hRefl hQty⟩
      · cases hRed <;> exact absurd rfl hμ
  | commute F B R₀ hSide =>
      cases B with
      | select q l =>
          simp only [DegenerateFrame.fill, DegenerateFrame.binderCount,
            Network.shiftFrame_zero] at hStep ⊢
          have hRed := ProcStep.select_red hStep
          cases hRed
          exact ⟨_, Network.ProcStep.under_frame F (.step _ _ [] _ (.choice q l R₀)), hY₁,
            Or.inl rfl⟩
      | offer q l =>
          simp only [DegenerateFrame.fill, DegenerateFrame.binderCount,
            Network.shiftFrame_zero] at hStep ⊢
          have hRed := ProcStep.offer_red hStep
          cases hRed
          rename_i l' hmem
          simp only [List.mem_singleton, Prod.mk.injEq] at hmem
          obtain ⟨rfl, rfl⟩ := hmem
          exact ⟨_, Network.ProcStep.under_frame F
            (.step _ _ [] _ (.offer q l' [(l', R₀)] R₀ (by simp))), hY₁, Or.inl rfl⟩
      | lamapp t Q =>
          simp only [DegenerateFrame.fill, DegenerateFrame.binderCount] at hStep ⊢
          rcases ProcStep.app_decomp hStep with ⟨A₁, -, hA₁⟩ | ⟨Q₁, rfl, hQ₁, -⟩ | ⟨hRed, -, -⟩
          · exact absurd hA₁ (fun h => ProcStep.source_not_isVal h (by simp [IsVal]))
          · -- the step is in the argument: fire it under `ℱ[(λ x:t. R₀) •]`
            -- first, then `commute` again
            -- typing facts about `Q₁`, from `Y₁`
            obtain ⟨t'', hFun'', hArg''⟩ := Network.lem_inv_app FSig D hWFF hWFD Θ [] _ _ _ _ hY₁
            obtain ⟨_ē3, _τ3, hSubL, -⟩ := Network.lem_inv_lam FSig D Θ [] _ _ _ _ hFun''
            obtain ⟨_a, _b, _c, hEq, hDomT, -, -⟩ := Network.lem_TySub_inv_arrow_left hSubL
            obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq
            -- `Q₁` at `t` and any row covering its own
            have hQ₁t : ∀ (ρ : List Effect) (s : Ty), Network.TySub Θ s t →
                TypedN FSig D Θ [] Q s ρ → TypedN FSig D Θ [] Q₁ s ρ := by
              intro ρ s hst hQs
              rcases step_result_typed hWFF hWFD hQs hQ₁ hArg'' with hOk | ⟨q, c, rfl, rfl⟩
              · exact hOk
              · -- `Q` is the `recv` redex itself: the constant fixes the domain
                have hc := TySub.base_left (lem_inv_const hArg'') rfl
                subst hc
                have htb := TySub.base_left hDomT rfl
                subst htb
                have hsb := TySub.base_right hst rfl
                subst hsb
                have hPnρ := (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ [] _ _ _ hQs).2
                exact .sub Θ [] _ _ _ [] ρ (.const Θ [] c) (Network.TySub.base _)
                  ⟨List.nil_subset _, hPnρ⟩
            refine ⟨F.fill (.app (.val (.lam t R₀)) Q₁), ?_, ?_, Or.inr ?_⟩
            · exact Network.ProcStep.under_frame F
                (by simpa [Network.Frame.fill] using
                  Network.ProcStep.under_frame (Network.Frame.appR (.lam t R₀)) hQ₁)
            · -- retype the source with the new argument, through `ℱ`
              obtain ⟨σ, ρ, hEC, hIn⟩ :=
                Network.lem_effectsToContexts FSig D hWFF hWFD Θ [] [F] τ ē _
                  (by simpa [Network.EvalCtx.fill] using hP)
              obtain ⟨s, hLam, hArg⟩ := Network.lem_inv_app FSig D hWFF hWFD Θ [] _ _ _ _ hIn
              obtain ⟨_ē4, _τ4, hSubL', -⟩ := Network.lem_inv_lam FSig D Θ [] _ _ _ _ hLam
              obtain ⟨_a', _b', _c', hEq', hDomS, -, -⟩ := Network.lem_TySub_inv_arrow_left hSubL'
              obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq'
              have hT := Network.lem_contextSub FSig D hWFF hWFD Θ [] [F] σ τ ρ ē hEC _
                (.app Θ [] _ _ s σ ρ hLam (hQ₁t ρ s hDomS hArg))
              simpa [Network.EvalCtx.fill] using hT
            · refine .commute F (.lamapp t Q₁) R₀ ?_
              rintro h hF t' Q' hB
              simp only [DegenerateFrame.lamapp.injEq] at hB
              obtain ⟨rfl, rfl⟩ := hB
              obtain ⟨ē'', hSub'', hNotIn, hQty⟩ := hSide h hF t Q rfl
              exact ⟨ē'', hSub'', hNotIn,
                hQ₁t ē'' t (Network.TySub.refl Θ t (by
                  have := (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ [] _ _ _ hQty).1
                  exact this)) hQty⟩
          · cases hRed <;> exact absurd rfl hμ

-- ─── Lemma 7, labelled ──────────────────────────────────────────────────────

/-- An internal step into a bare `recv` redex starts from that same redex: no
root rule produces one, and the argument cannot have been `λ x:⊥. ⊥` (it must
type at `⊥`). -/
theorem ParRedInt.recv_redex_source (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {σ : Ty} {ρ : List Effect} {A B : Proc} {q : PName}
    (h : ParRedInt FSig D Θ [] σ ρ A B) (hB : B = .app (.val (.recv q)) (.val .bot)) :
    A = .app (.val (.recv q)) (.val .bot) := by
  induction h with
  | step τ' ē' X X₁ X' hX hNC _ ih =>
      -- no root rule produces a `recv` redex
      have hX₁ := ih hB
      cases hNC with
      | commute F B0 R hSide => cases B0 <;> simp [DegenerateFrame.fill] at hX₁
      | muUnfold t q brs => simp [Network.substProc] at hX₁
      | _ => simp at hX₁
  | ann τ' ē' X X₁ X' _ _ hE _ ih =>
      -- a `recv` redex carries no annotation, so retyping fixes it
      rw [ih hB] at hE
      obtain ⟨F, G, rfl, hF, hG⟩ := Network.eraseProc_eq_app hE
      obtain ⟨u, rfl, hu⟩ := Network.eraseProc_eq_val hF
      obtain ⟨w, rfl, hw⟩ := Network.eraseProc_eq_val hG
      rw [Network.eraseVal_eq_recv hu, Network.eraseVal_eq_bot hw]
  | val τ' ē' v v' _ => simp at hB
  | appL P1 P1' P2 P2' τ' τ'' ē' hNV hInt _ _ =>
      simp only [Proc.app.injEq] at hB
      exact absurd (hInt.isVal_iff.mpr (by rw [hB.1]; simp [IsVal])) hNV
  | appR P1 P1' P2 P2' τ' τ'' ē' hInt1 hInt2 _ _ =>
      simp only [Proc.app.injEq] at hB
      obtain ⟨rfl, rfl⟩ := hB
      have hV1 : IsVal P1 := hInt1.isVal_iff.mpr (by simp [IsVal])
      have hV2 : IsVal P2 := hInt2.isVal_iff.mpr (by simp [IsVal])
      match P1, hV1, P2, hV2 with
      | .val u, _, .val w, _ =>
          obtain rfl := ParRed.val_target_recv hInt1.toPar
          rcases ParRed.val_target_bot hInt2.toPar with rfl | rfl | ⟨i, -, hi⟩
          · rfl
          rotate_left
          · simp at hi
          · -- `recv`'s domain is `⊥`, which `λ x:⊥. ⊥` does not inhabit
            exfalso
            have hTy1 := hInt1.toPar.typed_left hWFF hWFD
            have hTy2 := hInt2.toPar.typed_left hWFF hWFD
            obtain ⟨t, -, -, hSubR⟩ := lem_inv_recv hTy1
            obtain ⟨_a, _b, _c, hEq, hDom, -, -⟩ := Network.lem_TySub_inv_arrow_left hSubR
            obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq
            have hτ' : τ' = .bot := TySub.bot_right hDom rfl
            subst hτ'
            obtain ⟨_ē1, _τ1, hSubL, -⟩ := Network.lem_inv_lam FSig D Θ [] _ _ _ _ hTy2
            exact absurd (TySub.bot_right hSubL rfl) (by simp)
  | sub A' B' τ₁ τ₂ ē₁ ē₂ _ _ _ ih => exact ih hB
  | _ => simp at hB


/-- Unrolling both sides of a parallel step on a recursive offer, at corresponding
branches: the continuation `λ_:⊥. μk. …` is related by the `μ`'s own parallel step. -/
theorem ParRed.mu_unfold (hWFD : WFProcDefs FSig D) (hWFF : WFEffSigs FSig)
    {Γ : Network.TyCtx} {τk τ : Ty} {ē : List Effect} {q : PName}
    {brs brs' : List (BrLabel × Proc)} {b b' : Proc}
    (hMu : ParRed FSig D Θ Γ τ ē (.mu τk (.offer q brs)) (.mu τk (.offer q brs')))
    (hk : τk = .arrow .bot ē τ) (hPn : Network.pnTy τk ⊆ Θ)
    (hb : ParRed FSig D Θ (τk :: .bot :: Γ) τ ē b b') :
    ParRed FSig D Θ Γ τ ē
      (Network.substProc 0 (.lam .bot (Network.shiftProc 0 1 (.mu τk (.offer q brs))))
        (Network.substProc 1 .bot b))
      (Network.substProc 0 (.lam .bot (Network.shiftProc 0 1 (.mu τk (.offer q brs'))))
        (Network.substProc 1 .bot b')) := by
  -- x := ⊥
  have h1 := ParRed.subst (Γ₁ := [τk]) (Γ := Γ) hWFD (.bot Θ Γ) (.bot Γ) hb
  -- k := λ_:⊥. μ…, one parallel step
  have hK : ParRed FSig D Θ Γ τk []
      (.val (.lam .bot (Network.shiftProc 0 1 (.mu τk (.offer q brs)))))
      (.val (.lam .bot (Network.shiftProc 0 1 (.mu τk (.offer q brs'))))) := by
    have hS := ParRed.shift (Γ₁ := []) (Δ := [.bot]) (Γ := Γ) hWFD hMu
    have hA := ParRed.abs (FSig := FSig) (D := D) (Θ := Θ) Γ .bot τ ē _ _
      (by simpa using hS) (by rw [← hk]; exact hPn)
    rwa [← hk] at hA
  have h2 := ParRed.subst (Γ₁ := []) (Γ := Γ) hWFD (hK.typed_left hWFF hWFD) hK
    (by simpa using h1)
  simpa using h2

theorem ParRedInt.postpone_label (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {τ : Ty} {ē : List Effect} {P Q R : Proc} {μ : Network.PLabel} (hμ : μ ≠ .silent)
    (h : ParRedInt FSig D Θ [] τ ē P Q)
    (hStep : Network.ProcStep FSig D Q μ R)
    (hR : TypedN FSig D Θ [] R τ ē) :
    ∃ Y, Network.ProcStep FSig D P μ Y ∧ ParRed FSig D Θ [] τ ē Y R := by
  induction h generalizing R with
  | step τ' ē' A A₁ A' hA hNC _ ih =>
      obtain ⟨Y₁, hA₁Y₁, hPar⟩ := ih hStep hR
      obtain ⟨Y, hAY, hY, hcase⟩ :=
        ncStep_postpone_label hWFF hWFD hμ hA hNC hA₁Y₁ (hPar.typed_left hWFF hWFD)
      refine ⟨Y, hAY, ?_⟩
      rcases hcase with rfl | hNC'
      · exact hPar
      · exact .step [] τ' ē' Y Y₁ R hY hNC'.toRed hPar
  | ann τ' ē' A A₁ A' hA hA₁ hE _ ih =>
      -- retyping commutes with the labelled step; a received constant fits the source
      -- because erasure keeps base annotations
      obtain ⟨Y₁, hA₁Y₁, hPar⟩ := ih hStep hR
      obtain ⟨Y, hAY, hYE, hY⟩ :=
        ProcStep.erase_lockstep_typed hWFF hWFD hA hE hA₁Y₁ (hPar.typed_left hWFF hWFD)
      exact ⟨Y, hAY, .ann [] τ' ē' Y Y₁ R hY (hPar.typed_left hWFF hWFD) hYE hPar⟩
  | val τ' ē' v v' _ =>
      exact absurd hStep (fun hs => ProcStep.source_not_isVal hs (by simp [IsVal]))
  | appL P1 P1' P2 P2' τ' τ'' ē' hNV hInt hPar2 ih =>
      rcases ProcStep.app_decomp hStep with ⟨A₁, rfl, hA₁⟩ | ⟨B₁, rfl, -, hVal⟩ |
        ⟨-, hVal, -⟩
      · obtain ⟨t, hFunR, -⟩ := Network.lem_inv_app FSig D hWFF hWFD Θ [] _ _ _ _ hR
        rcases step_result_typed hWFF hWFD (hInt.toPar.typed_right hWFF hWFD) hA₁ hFunR with
          hOk | ⟨q, c, rfl, rfl⟩
        · obtain ⟨Y1, hY1, hParY⟩ := ih hA₁ hOk
          refine ⟨.app Y1 P2, ?_, .app [] Y1 A₁ P2 P2' τ' τ'' ē' hParY hPar2⟩
          simpa [Network.Frame.fill] using
            Network.ProcStep.under_frame (Network.Frame.appL P2) hY1
        · exact absurd (TySub.base_left (lem_inv_const hFunR) rfl) (by simp)
      · exact absurd (hInt.isVal_iff.mpr hVal) hNV
      · exact absurd (hInt.isVal_iff.mpr hVal) hNV
  | appR P1 P1' P2 P2' τ' τ'' ē' hInt1 hInt2 ih1 ih2 =>
      rcases ProcStep.app_decomp hStep with ⟨A₁, rfl, hA₁⟩ | ⟨B₁, rfl, hB₁, hVal⟩ |
        ⟨hRed, hVal1, hVal2⟩
      · obtain ⟨t, hFunR, -⟩ := Network.lem_inv_app FSig D hWFF hWFD Θ [] _ _ _ _ hR
        rcases step_result_typed hWFF hWFD (hInt1.toPar.typed_right hWFF hWFD) hA₁ hFunR with
          hOk | ⟨q, c, rfl, rfl⟩
        · obtain ⟨Y1, hY1, hParY⟩ := ih1 hA₁ hOk
          refine ⟨.app Y1 P2, ?_, .app [] Y1 A₁ P2 P2' τ' τ'' ē' hParY hInt2.toPar⟩
          simpa [Network.Frame.fill] using
            Network.ProcStep.under_frame (Network.Frame.appL P2) hY1
        · exact absurd (TySub.base_left (lem_inv_const hFunR) rfl) (by simp)
      · -- the step is in the argument
        obtain ⟨t, hFunR, hArgR⟩ := Network.lem_inv_app FSig D hWFF hWFD Θ [] _ _ _ _ hR
        have hP1val : IsVal P1 := hInt1.isVal_iff.mpr hVal
        match P1, hP1val, P1', hVal with
        | .val u, _, .val u', _ =>
          rcases step_result_typed hWFF hWFD (hInt2.toPar.typed_right hWFF hWFD) hB₁ hArgR with
            hOk | ⟨q, c, rfl, rfl⟩
          · obtain ⟨Y2, hY2, hParY⟩ := ih2 hB₁ hOk
            refine ⟨.app (.val u) Y2, ?_, .app [] _ _ Y2 B₁ τ' τ'' ē' hInt1.toPar hParY⟩
            simpa [Network.Frame.fill] using
              Network.ProcStep.under_frame (Network.Frame.appR u) hY2
          · -- the argument is the `recv` redex itself: the received constant fixes
            -- the domain, so re-index the function's step there
            obtain rfl := ParRedInt.recv_redex_source hWFF hWFD hInt2 rfl
            have hRecvStep : Network.ProcStep FSig D
                (.app (.val u) (.app (.val (.recv q)) (.val .bot))) μ (.app (.val u) (.val (.const c))) := by
              have hr := Network.ProcStep.under_frame (F := FSig) (D := D)
                (Network.Frame.appR u) hB₁
              simpa [Network.Frame.fill] using hr
            refine ⟨_, hRecvStep, ?_⟩
            have hPnē := (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ [] _ _ _ hR).2
            have hFunNil := Network.lem_val_EffectFree FSig D Θ [] u' _ _ hFunR
            have hSwap := ParRed.val_domain_swap hWFF hWFD
              (ParRed.effRow_nil_of_isVal hWFF hWFD hInt1.toPar (by simp [IsVal])) hFunNil
              (TySub.base_left (lem_inv_const hArgR) rfl)
            have hPnArr := (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ [] _ _ _ hFunNil).1
            exact .app [] _ _ _ _ t τ'' ē'
              (.sub [] _ _ _ _ [] ē' hSwap (Network.TySub.refl Θ _ hPnArr)
                ⟨List.nil_subset _, hPnē⟩)
              (ParRed.refl hArgR)
      · -- a root labelled contraction: `send` or `recv`, with nothing to postpone
        have hV1 : IsVal P1 := hInt1.isVal_iff.mpr hVal1
        have hV2 : IsVal P2 := hInt2.isVal_iff.mpr hVal2
        match P1, hV1, P2, hV2, P1', hVal1, P2', hVal2 with
        | .val u, _, .val w, _, .val u', _, .val w', _ =>
          cases hRed with
          | send p c =>
              obtain rfl := ParRed.val_target_send hInt1.toPar
              obtain rfl := ParRed.val_target_const hInt2.toPar
              exact ⟨_, .step _ _ [] _ (.send p c), ParRed.refl hR⟩
          | recv p c =>
              have hsrc := ParRedInt.recv_redex_source hWFF hWFD
                (.appR [] _ _ _ _ τ' τ'' ē' hInt1 hInt2) rfl
              simp only [Proc.app.injEq, Proc.val.injEq] at hsrc
              obtain ⟨rfl, rfl⟩ := hsrc
              exact ⟨_, .step _ _ [] _ (.recv p c), ParRed.refl hR⟩
          | _ => exact absurd rfl hμ
  | ite Pc Pc' P1 P1' P2 P2' τ' ē' hIntC hPar1 hPar2 ihc =>
      rcases ProcStep.ite_decomp hStep with ⟨C₁, rfl, hC₁⟩ | ⟨hRed, -⟩
      · obtain ⟨hCR, -, -⟩ := Network.lem_inv_ite FSig D Θ [] _ _ _ _ _ hR
        obtain ⟨Yc, hYc, hParY⟩ := ihc hC₁ hCR
        refine ⟨.ite Yc P1 P2, ?_, .ite [] Yc C₁ P1 P1' P2 P2' τ' ē' hParY hPar1 hPar2⟩
        simpa [Network.Frame.fill] using
          Network.ProcStep.under_frame (Network.Frame.ite P1 P2) hYc
      · cases hRed <;> exact absurd rfl hμ
  | choose p l A A' τ' ē' hp hPar =>
      have hRed := ProcStep.select_red hStep
      cases hRed
      exact ⟨A, .step _ _ [] _ (.choice p l A), hPar⟩
  | offer p brs brs' τ' ē' hp hNe hLbl hBrs =>
      have hRed := ProcStep.offer_red hStep
      cases hRed
      rename_i l hmem
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hmem
      have hL := hLbl i
      rw [hi] at hL
      cases hb : brs[i]? with
      | none => rw [hb] at hL; simp at hL
      | some b =>
          rw [hb] at hL
          have hb1 : b.1 = l := by simpa using hL
          have hbi : brs[i]? = some (l, b.2) := by rw [hb, ← hb1]
          exact ⟨b.2, .step _ _ [] _ (.offer p l brs b.2 (List.mem_of_getElem? hbi)),
            hBrs i l b.2 R hbi hi⟩
  | mu τk τ' ē' q brs brs' hk hPn hq hNe hLbl hBrs =>
      -- the source fires the same branch; the continuations are related through the
      -- `μ`'s own parallel step
      have hRed := ProcStep.mu_red hStep
      cases hRed with
      | muOffer _ _ l _ b' hmem =>
          obtain ⟨i, hi⟩ := List.getElem?_of_mem hmem
          have hL := hLbl i
          rw [hi] at hL
          cases hb : brs[i]? with
          | none => rw [hb] at hL; simp at hL
          | some b =>
              rw [hb] at hL
              have hb1 : b.1 = l := by simpa using hL
              have hbi : brs[i]? = some (l, b.2) := by rw [hb, ← hb1]
              refine ⟨_, .step _ _ [] _ (.muOffer τk q l brs b.2 (List.mem_of_getElem? hbi)), ?_⟩
              exact ParRed.mu_unfold hWFD hWFF (.mu [] τk τ' ē' q brs brs' hk hPn hq hNe hLbl hBrs)
                hk hPn (hBrs i l b.2 b' hbi hi)
  | muBot τk τ' ē' _ _ _ =>
      have hRed := ProcStep.mu_red hStep
      cases hRed; exact absurd rfl hμ
  | call f ps qs τ' ē' body hD hLen hNodup hΘ =>
      have hRed := ProcStep.call_decomp hStep
      cases hRed; exact absurd rfl hμ
  | handle qs A A' eff tx tk tr eb eb' rb rb' τ' ē' sig
      hSig hName hPs hLen hNodup hTx hTk hΘ hEff hRet hIntBody ihBody =>
      rcases ProcStep.handle_decomp hStep with ⟨A₁, rfl, hA₁⟩ | hRed
      · obtain ⟨τ0, ē0, qs0, sig0, -, hSubE, -, -, -, -, -, -, -, -, -, -, hBodyR⟩ :=
          Network.lem_inv_handle FSig D hWFF hWFD Θ [] _ _ _ _ hR
        have hPnBody := (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ [] _ _ _
          (hIntBody.toPar.typed_right hWFF hWFD)).2
        have hBodyR' : TypedN FSig D Θ [] A₁ tr (eff :: ē') :=
          .sub Θ [] _ _ _ _ _ hBodyR
            (Network.TySub.refl Θ _ (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ [] _ _ _ hBodyR).1)
            ⟨fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (hSubE.1 hx'), hPnBody⟩
        obtain ⟨Y, hY, hParY⟩ := ihBody hA₁ hBodyR'
        refine ⟨.handle Y (.mk eff tx tk eb tr rb), ?_, ?_⟩
        · simpa [Network.Frame.fill] using
            Network.ProcStep.under_frame (Network.Frame.handle (.mk eff tx tk eb tr rb)) hY
        · exact .handle [] qs Y A₁ eff tx tk tr eb eb' rb rb' τ' ē' sig
            hSig hName hPs hLen hNodup hTx hTk hΘ hEff hRet hParY
      · cases hRed <;> exact absurd rfl hμ
  | raise sig eff A A' hSig hName hLen hNodup hPs hInt ih =>
      obtain ⟨A₁, rfl, hA₁⟩ := ProcStep.raise_decomp hStep
      obtain ⟨sig', hSig', hName', -, -, -, -, hArgR, -⟩ :=
        Network.lem_inv_raise FSig D hWFF Θ [] eff _ _ _ hR
      have hsig : sig' = sig := effSig_unique hWFF hSig' hSig (hName'.trans hName.symm)
      subst hsig
      obtain ⟨Y, hY, hParY⟩ := ih hA₁ hArgR
      refine ⟨.raise eff Y, ?_, .raise [] sig' eff Y A₁ hSig hName hLen hNodup hPs hParY⟩
      simpa [Network.Frame.fill] using
        Network.ProcStep.under_frame (Network.Frame.raise eff) hY
  | sub A A' τ₁ τ₂ ē₁ ē₂ hInt hT hE ih =>
      rcases step_result_typed hWFF hWFD (hInt.toPar.typed_right hWFF hWFD) hStep hR with
        hOk | ⟨q, c, rfl, rfl⟩
      · obtain ⟨Y, hY, hParY⟩ := ih hStep hOk
        exact ⟨Y, hY, .sub [] Y R τ₁ τ₂ ē₁ ē₂ hParY hT hE⟩
      · obtain rfl := ParRedInt.recv_redex_source hWFF hWFD hInt rfl
        exact ⟨_, hStep, ParRed.refl hR⟩

-- ═══ Completeness, single process ═══════════════════════════════════════════

/-- Push an internal chain past one real step, one internal step at a time
(splitting off the step nearest the real one).  Each postponement leaves a
single parallel step AFTER the real step, where it never needs pushing again —
that is why this induction terminates where the naive one does not. -/
theorem ParIntStar.push (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {τ : Ty} {ē : List Effect} {S P₁ : Proc}
    (h : ParIntStar FSig D Θ [] τ ē S P₁) :
    ∀ {μ : Network.PLabel} {P₂ : Proc}, Network.ProcStep FSig D P₁ μ P₂ →
      TypedN FSig D Θ [] P₂ τ ē →
      ∃ P₃, Network.ProcStep FSig D S μ P₃ ∧ ParStar FSig D Θ [] τ ē P₃ P₂ := by
  induction h with
  | refl =>
      intro μ P₂ hStep hP₂
      exact ⟨P₂, hStep, .refl⟩
  | @tail X P₁ _ hInt ih =>
      intro μ P₂ hStep hP₂
      -- postpone the last internal step
      have hYP₂ : ∃ Y, Network.ProcStep FSig D X μ Y ∧ ParRed FSig D Θ [] τ ē Y P₂ := by
        by_cases hμ : μ = .silent
        · subst hμ; exact hInt.postpone hWFF hWFD hStep
        · exact hInt.postpone_label hWFF hWFD hμ hStep hP₂
      obtain ⟨Y, hXY, hParY⟩ := hYP₂
      obtain ⟨P₃, hS₃, hPar₃⟩ := ih hXY (hParY.typed_left hWFF hWFD)
      exact ⟨P₃, hS₃, hPar₃.tail hParY⟩

/-- **Completeness, single process** (`lem:completeness-step`, generalised to a
whole `⇝*` chain).  If `P ⇝* P₁` and `P₁` takes a real step `μ` to a `P₂` typed
at the chain's type, then `P` takes silent steps and then `μ`, reaching a
process that `⇝*`-reduces to `P₂`.

The typing premise on `P₂` is Gap 1: after a `recv` step it does not follow
from `P₁`'s typing, since `recv p : ⊥ → τ` for any τ. -/
theorem proc_completeness (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {τ : Ty} {ē : List Effect} {P P₁ P₂ : Proc} {μ : Network.PLabel}
    (hChain : ProphecyProcRedStar FSig D Θ [] τ ē P P₁)
    (hStep : Network.ProcStep FSig D P₁ μ P₂)
    (hP₂ : TypedN FSig D Θ [] P₂ τ ē) :
    ∃ S P₃, SilentStar FSig D P S ∧ Network.ProcStep FSig D S μ P₃ ∧
      ProphecyProcRedStar FSig D Θ [] τ ē P₃ P₂ := by
  obtain ⟨S, hPS, hIntStar⟩ := (ParStar.ofProphecyStar hWFF hWFD hChain).bifurcate hWFF hWFD
  obtain ⟨P₃, hS₃, hPar₃⟩ := hIntStar.push hWFF hWFD hStep hP₂
  exact ⟨S, P₃, hPS, hS₃, hPar₃.toStar hWFF hWFD⟩

-- ═══ Completeness, network level (thm:prophecy-completeness) ════════════════
--
-- Networks are related pointwise, at a fixed per-process process context `Θn`
-- and type assignment `T` (for projected networks: `Θ \ {p}` and the projections
-- of the choreography's type, which choreography preservation keeps fixed).
-- Pointwise is the natural form here: prophecy steps on different processes
-- commute trivially, and each real network step touches at most two processes.

def NetProphecyStar (FSig : List Network.EffSig) (D : List Network.ProcDef)
    (Θn : PName → Network.PCtx)
    (T : PName → Ty × List Effect) (N N' : Network.Network) : Prop :=
  ∀ p, (N.lookup p = none ∧ N'.lookup p = none) ∨
    ∃ P P', N.lookup p = some P ∧ N'.lookup p = some P' ∧
      ProphecyProcRedStar FSig D (Θn p) [] (T p).1 (T p).2 P P'

theorem NetProphecyStar.source {Θn : PName → Network.PCtx}
    {T : PName → Ty × List Effect} {N N₁ : Network.Network}
    (h : NetProphecyStar FSig D Θn T N N₁) {p : PName} {X : Proc}
    (hX : N₁.lookup p = some X) :
    ∃ P, N.lookup p = some P ∧ ProphecyProcRedStar FSig D (Θn p) [] (T p).1 (T p).2 P X := by
  rcases h p with ⟨-, hn⟩ | ⟨P, P', hP, hP', hc⟩
  · rw [hX] at hn; cases hn
  · rw [hX] at hP'; cases hP'; exact ⟨P, hP, hc⟩

theorem NetStepSilent_Star.trans {N₁ N₂ N₃ : Network.Network}
    (h1 : Network.NetStepSilent_Star FSig D N₁ N₂) (h2 : Network.NetStepSilent_Star FSig D N₂ N₃) :
    Network.NetStepSilent_Star FSig D N₁ N₃ := by
  induction h1 with
  | refl => exact h2
  | step A B C hAB _ ih => exact .step A B N₃ hAB (ih h2)

/-- A process's silent steps are network steps, touching only that process. -/
theorem silentStar_net {N : Network.Network} {p : PName} {P S : Proc}
    (hStar : SilentStar FSig D P S) (hLk : N.lookup p = some P) :
    ∃ N', Network.NetStepSilent_Star FSig D N N' ∧ N'.lookup p = some S ∧
      ∀ q, q ≠ p → N'.lookup q = N.lookup q := by
  induction hStar using Relation.ReflTransGen.head_induction_on generalizing N with
  | refl => exact ⟨N, .refl N, hLk, fun _ _ => rfl⟩
  | head hstep _ ih =>
      cases hstep with
      | step R R' ctx l hRed =>
          obtain ⟨N', hStar', hN'p, hN'q⟩ :=
            ih (N := N.insert p (ctx.fill R')) (Finmap.lookup_insert _)
          refine ⟨N', .step _ _ _ (.tau p ctx R R' N hLk hRed) hStar', hN'p, ?_⟩
          intro q hq
          rw [hN'q q hq, Finmap.lookup_insert_of_ne _ hq]

/-- Two evaluation contexts cannot expose two different "leaf" redexes of the
same term (leaves: nothing but values at an evaluation position inside).  Used
to rule out a process communicating with itself. -/
theorem EvalCtx.leaf_unique {ctx2 : Network.EvalCtx} {X1 X2 : Proc}
    (hX1 : ∀ (f : Network.Frame) (Z : Proc), X1 = f.fill Z → IsVal Z)
    (hX2 : ∀ (f : Network.Frame) (Z : Proc), X2 = f.fill Z → IsVal Z)
    (hNV1 : ¬ IsVal X1) (hNV2 : ¬ IsVal X2) :
    ∀ (ctx1 : Network.EvalCtx), ctx1.fill X1 = ctx2.fill X2 → X1 = X2 := by
  intro ctx1
  induction ctx1 using List.reverseRecOn generalizing ctx2 with
  | nil =>
      intro h
      rw [Network.EvalCtx.fill_nil] at h
      rcases Network.EvalCtx.eq_nil_or_snoc ctx2 with rfl | ⟨rest, f, rfl⟩
      · simpa using h
      · rw [Network.EvalCtx.fill_snoc] at h
        exact absurd (hX1 f _ h) (EvalCtx.fill_not_isVal hNV2)
  | append_singleton rest1 f1 ih =>
      intro h
      rw [Network.EvalCtx.fill_snoc] at h
      rcases Network.EvalCtx.eq_nil_or_snoc ctx2 with rfl | ⟨rest2, f2, rfl⟩
      · rw [Network.EvalCtx.fill_nil] at h
        exact absurd (hX2 f1 _ h.symm) (EvalCtx.fill_not_isVal hNV1)
      · rw [Network.EvalCtx.fill_snoc] at h
        have hn1 : ∀ w, Network.EvalCtx.fill rest1 X1 ≠ Proc.val w := fun w hw =>
          EvalCtx.fill_not_isVal (ctx := rest1) hNV1 (by rw [hw]; simp [IsVal])
        have hn2 : ∀ w, Network.EvalCtx.fill rest2 X2 ≠ Proc.val w := fun w hw =>
          EvalCtx.fill_not_isVal (ctx := rest2) hNV2 (by rw [hw]; simp [IsVal])
        obtain ⟨-, hInner⟩ := Network.Frame.fill_inj_of_ne_val hn1 hn2 h
        exact ih hInner

/-- The sources of labelled notions of reduction are leaves. -/
theorem ProcRed.labelled_leaf {X X' : Proc} {μ : Network.PLabel} (hμ : μ ≠ .silent)
    (h : Network.ProcRed FSig D X μ X') :
    (∀ (f : Network.Frame) (Z : Proc), X = f.fill Z → IsVal Z) ∧ ¬ IsVal X := by
  refine ⟨?_, ProcRed.not_isVal h⟩
  intro f Z hf
  cases h <;> first
    | exact absurd rfl hμ
    | (cases f <;> simp [Network.Frame.fill] at hf <;>
        first | (rw [← hf.1]; simp [IsVal]) | (rw [← hf.2]; simp [IsVal]))

theorem net_completeness (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Θn : PName → Network.PCtx}
    {T : PName → Ty × List Effect} {N N₁ Ñ : Network.Network} {lbl : Network.NLabel}
    (hRel : NetProphecyStar FSig D Θn T N N₁)
    (hStep : Network.NetStep FSig D N₁ lbl Ñ)
    (hTy : ∀ p P, Ñ.lookup p = some P → TypedN FSig D (Θn p) [] P (T p).1 (T p).2) :
    ∃ N₂ N', Network.NetStepSilent_Star FSig D N N₂ ∧ Network.NetStep FSig D N₂ lbl N' ∧
      NetProphecyStar FSig D Θn T N' Ñ := by
  cases hStep with
  | tau p ctx P P' _ hLk hRed =>
      obtain ⟨Pn, hPn, hChain⟩ := hRel.source hLk
      obtain ⟨S, P₃, hPS, hS₃, hP₃⟩ := proc_completeness hWFF hWFD hChain
        (.step P P' ctx .silent hRed) (hTy p _ (Finmap.lookup_insert _))
      obtain ⟨N₂, hN₂, hN₂p, hN₂q⟩ := silentStar_net hPS hPn
      cases hS₃ with
      | step R R' ctx' _ hRed' =>
          refine ⟨N₂, _, hN₂, .tau p ctx' R R' N₂ hN₂p hRed', ?_⟩
          intro q
          by_cases hq : q = p
          · subst hq
            exact Or.inr ⟨_, _, Finmap.lookup_insert _, Finmap.lookup_insert _, hP₃⟩
          · rw [Finmap.lookup_insert_of_ne _ hq, hN₂q q hq, Finmap.lookup_insert_of_ne _ hq]
            exact hRel q
  | com p q ctx1 ctx2 P1 P1' P2 P2' _ c h1 h2 hRed1 hRed2 =>
      by_cases hpq : p = q
      · -- a process cannot expose both a `send` and a `recv` redex
        subst hpq
        have heq : ctx1.fill P1 = ctx2.fill P2 := by
          rw [h1] at h2; exact Option.some.inj h2
        obtain ⟨hL1, hNV1⟩ := ProcRed.labelled_leaf (by simp) hRed1
        obtain ⟨hL2, hNV2⟩ := ProcRed.labelled_leaf (by simp) hRed2
        have hP := EvalCtx.leaf_unique hL1 hL2 hNV1 hNV2 ctx1 heq
        subst hP
        cases hRed1; cases hRed2
      · obtain ⟨Pp, hPp, hChainP⟩ := hRel.source h1
        obtain ⟨Pq, hPq, hChainQ⟩ := hRel.source h2
        obtain ⟨Sp, P3p, hPSp, hSp3, hP3p⟩ := proc_completeness hWFF hWFD hChainP
          (.step P1 P1' ctx1 _ hRed1)
          (hTy p _ (by rw [Finmap.lookup_insert_of_ne _ hpq, Finmap.lookup_insert]))
        obtain ⟨Sq, P3q, hPSq, hSq3, hP3q⟩ := proc_completeness hWFF hWFD hChainQ
          (.step P2 P2' ctx2 _ hRed2) (hTy q _ (Finmap.lookup_insert _))
        obtain ⟨Na, hNa, hNap, hNaq⟩ := silentStar_net hPSp hPp
        obtain ⟨N₂, hNb, hNbq, hNbo⟩ :=
          silentStar_net hPSq (by rw [hNaq q (Ne.symm hpq)]; exact hPq)
        have hNbp : N₂.lookup p = some Sp := by rw [hNbo p hpq]; exact hNap
        cases hSp3 with
        | step R1 R1' c1 _ hR1 =>
        cases hSq3 with
        | step R2 R2' c2 _ hR2 =>
          refine ⟨N₂, _, NetStepSilent_Star.trans hNa hNb,
            .com p q c1 c2 R1 R1' R2 R2' N₂ c hNbp hNbq hR1 hR2, ?_⟩
          intro r
          by_cases hrq : r = q
          · subst hrq
            exact Or.inr ⟨_, _, Finmap.lookup_insert _, Finmap.lookup_insert _, hP3q⟩
          · rw [Finmap.lookup_insert_of_ne _ hrq, Finmap.lookup_insert_of_ne _ hrq]
            by_cases hrp : r = p
            · subst hrp
              exact Or.inr ⟨_, _, Finmap.lookup_insert _, Finmap.lookup_insert _, hP3p⟩
            · rw [Finmap.lookup_insert_of_ne _ hrp, Finmap.lookup_insert_of_ne _ hrp,
                hNbo r hrq, hNaq r hrp]
              exact hRel r
  | select p q ctx1 ctx2 P1 P1' P2 P2' _ l h1 h2 hRed1 hRed2 =>
      by_cases hpq : p = q
      · subst hpq
        have heq : ctx1.fill P1 = ctx2.fill P2 := by
          rw [h1] at h2; exact Option.some.inj h2
        obtain ⟨hL1, hNV1⟩ := ProcRed.labelled_leaf (by simp) hRed1
        obtain ⟨hL2, hNV2⟩ := ProcRed.labelled_leaf (by simp) hRed2
        have hP := EvalCtx.leaf_unique hL1 hL2 hNV1 hNV2 ctx1 heq
        subst hP
        cases hRed1; cases hRed2
      · obtain ⟨Pp, hPp, hChainP⟩ := hRel.source h1
        obtain ⟨Pq, hPq, hChainQ⟩ := hRel.source h2
        obtain ⟨Sp, P3p, hPSp, hSp3, hP3p⟩ := proc_completeness hWFF hWFD hChainP
          (.step P1 P1' ctx1 _ hRed1)
          (hTy p _ (by rw [Finmap.lookup_insert_of_ne _ hpq, Finmap.lookup_insert]))
        obtain ⟨Sq, P3q, hPSq, hSq3, hP3q⟩ := proc_completeness hWFF hWFD hChainQ
          (.step P2 P2' ctx2 _ hRed2) (hTy q _ (Finmap.lookup_insert _))
        obtain ⟨Na, hNa, hNap, hNaq⟩ := silentStar_net hPSp hPp
        obtain ⟨N₂, hNb, hNbq, hNbo⟩ :=
          silentStar_net hPSq (by rw [hNaq q (Ne.symm hpq)]; exact hPq)
        have hNbp : N₂.lookup p = some Sp := by rw [hNbo p hpq]; exact hNap
        cases hSp3 with
        | step R1 R1' c1 _ hR1 =>
        cases hSq3 with
        | step R2 R2' c2 _ hR2 =>
          refine ⟨N₂, _, NetStepSilent_Star.trans hNa hNb,
            .select p q c1 c2 R1 R1' R2 R2' N₂ l hNbp hNbq hR1 hR2, ?_⟩
          intro r
          by_cases hrq : r = q
          · subst hrq
            exact Or.inr ⟨_, _, Finmap.lookup_insert _, Finmap.lookup_insert _, hP3q⟩
          · rw [Finmap.lookup_insert_of_ne _ hrq, Finmap.lookup_insert_of_ne _ hrq]
            by_cases hrp : r = p
            · subst hrp
              exact Or.inr ⟨_, _, Finmap.lookup_insert _, Finmap.lookup_insert _, hP3p⟩
            · rw [Finmap.lookup_insert_of_ne _ hrp, Finmap.lookup_insert_of_ne _ hrp,
                hNbo r hrq, hNaq r hrp]
              exact hRel r

-- ─── Discharging the typing premise downstream ──────────────────────────────
--
-- In the bisimulation proof the premise on `Ñ` comes from projection
-- completeness, `Ñ ⇝* ⟦M₂⟧` with `⟦M₂⟧` typed: a non-empty typed chain starts
-- from a typed term (its first step records the source's typing), and an empty
-- one is an equality.

theorem ProphecyProcRedStar.source_typed (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P P' : Proc}
    (h : ProphecyProcRedStar FSig D Θ Γ τ ē P P') (hP' : TypedN FSig D Θ Γ P' τ ē) :
    TypedN FSig D Θ Γ P τ ē := by
  cases h with
  | refl => exact hP'
  | trans _ _ _ hStep _ =>
      cases hStep with
      | step R R' O τ₁ ē₁ hCtx hR _ => exact TypedDegenerateCtx.fill_typed hWFF hWFD hCtx R hR
      | retype _ _ hP _ _ => exact hP

theorem NetProphecyStar.typed_of_target (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Θn : PName → Network.PCtx} {T : PName → Ty × List Effect} {N N' : Network.Network}
    (h : NetProphecyStar FSig D Θn T N N')
    (hTy : ∀ p P, N'.lookup p = some P → TypedN FSig D (Θn p) [] P (T p).1 (T p).2) :
    ∀ p P, N.lookup p = some P → TypedN FSig D (Θn p) [] P (T p).1 (T p).2 := by
  intro p P hP
  rcases h p with ⟨hn, -⟩ | ⟨P₀, P', hP₀, hP', hc⟩
  · rw [hP] at hn; cases hn
  · rw [hP] at hP₀; cases hP₀
    exact hc.source_typed hWFF hWFD (hTy p P' hP')

end Prophecy

end Choreff

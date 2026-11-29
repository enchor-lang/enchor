import Choreff.Prophecy.Par

/-!
# Retyping after `recv`

Inversions for `send`/`recv`, `recv_retype`, and lifting `ParRed` through contexts.
-/

-- Completeness, single process.
--
-- Typing first.  The conclusion is a *typed* `⇝*`, so the process the source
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
-- `Bool` sits above or below `Bool`.

namespace Choreff

open Network (Exp Ty TyCtx PCtx TypedN EffSig ProcDef WFProcDefs WFEffSigs)
open Prophecy (ProphecyRed ProphecyProcRed ProphecyProcRedStar)

namespace Prophecy

variable {𝔽 : List Network.EffSig} {𝔻 : List Network.ProcDef} {Θ : Network.PCtx}

-- ─── Base and bot types have no proper sub/supertypes ───────────────────────

theorem TySub.bool_right {X Y : Ty} (h : Network.TySub Θ X Y) (hY : Y = .bool) :
    X = .bool := by
  induction h with
  | bool => exact hY
  | trans u1 u2 u3 h12 h23 ih12 ih23 => exact ih12 (ih23 hY)
  | _ => exact absurd hY (by simp)

theorem TySub.bool_left {X Y : Ty} (h : Network.TySub Θ X Y) (hX : X = .bool) :
    Y = .bool := by
  induction h with
  | bool => exact hX
  | trans u1 u2 u3 h12 h23 ih12 ih23 => exact ih23 (ih12 hX)
  | _ => exact absurd hX (by simp)

theorem TySub.bot_right {X Y : Ty} (h : Network.TySub Θ X Y) (hY : Y = .bot) : X = .bot := by
  induction h with
  | bot => rfl
  | trans u1 u2 u3 h12 h23 ih12 ih23 => exact ih12 (ih23 hY)
  | _ => exact absurd hY (by simp)

-- ─── Value inversions the domain swap needs ─────────────────────────────────

lemma inv_send {Γ : Network.TyCtx} {p : PName} {τ : Ty} {ē : EffSet}
    (h : TypedN 𝔽 𝔻 Θ Γ (.val (.send p)) τ ē) :
    ∃ t : Ty, p ∈ Θ ∧ Network.pnTy t ⊆ Θ ∧ Network.TySub Θ (.arrow t ∅ .bot) τ := by
  generalize hM : (Exp.val (Network.Val.send p)) = M at h
  induction h with
  | send Γ' p' t hp hPn =>
      cases hM
      exact ⟨t, hp, hPn, Network.TySub.refl Θ _ (by
        simpa [Network.pnTy, Network.pnEffSet] using hPn)⟩
  | sub Γ' P τ1 τ2 ē1 ē2 _ hT _ ih =>
      obtain ⟨t, hp, hPn, hSub⟩ := ih hM
      exact ⟨t, hp, hPn, Network.TySub.trans _ _ _ hSub hT⟩
  | _ => exact absurd hM (by simp)

lemma inv_recv {Γ : Network.TyCtx} {p : PName} {τ : Ty} {ē : EffSet}
    (h : TypedN 𝔽 𝔻 Θ Γ (.val (.recv p)) τ ē) :
    ∃ t : Ty, p ∈ Θ ∧ Network.pnTy t ⊆ Θ ∧ Network.TySub Θ (.arrow .bot ∅ t) τ := by
  generalize hM : (Exp.val (Network.Val.recv p)) = M at h
  induction h with
  | recv Γ' p' t hp hPn =>
      cases hM
      exact ⟨t, hp, hPn, Network.TySub.refl Θ _ (by
        simpa [Network.pnTy, Network.pnEffSet] using hPn)⟩
  | sub Γ' P τ1 τ2 ē1 ē2 _ hT _ ih =>
      obtain ⟨t, hp, hPn, hSub⟩ := ih hM
      exact ⟨t, hp, hPn, Network.TySub.trans _ _ _ hSub hT⟩
  | _ => exact absurd hM (by simp)

lemma inv_const {Γ : Network.TyCtx} {c : Bool} {τ : Ty} {ē : EffSet}
    (h : TypedN 𝔽 𝔻 Θ Γ (.val (.const c)) τ ē) :
    Network.TySub Θ .bool τ := by
  generalize hM : (Exp.val (Network.Val.const c)) = M at h
  induction h with
  | const Γ' c' => cases hM; exact Network.TySub.bool
  | sub Γ' P τ1 τ2 ē1 ē2 _ hT _ ih => exact Network.TySub.trans _ _ _ (ih hM) hT
  | _ => exact absurd hM (by simp)

-- `TypedN.inv_lam` / `TypedN.inv_fix` do not return the abstraction's `pn` premise,
-- which rebuilding the value below needs, so these re-derive it.

lemma inv_lam_pn {Γ : Network.TyCtx} {t : Ty} {body : Exp} {τ : Ty} {ē : EffSet}
    (h : TypedN 𝔽 𝔻 Θ Γ (.val (.lam t body)) τ ē) :
    ∃ (τb : Ty) (ēb : EffSet),
      Network.pnTy (.arrow t ēb τb) ⊆ Θ ∧
      TypedN 𝔽 𝔻 Θ (t :: Γ) body τb ēb ∧
      Network.TySub Θ (.arrow t ēb τb) τ := by
  generalize hM : (Exp.val (Network.Val.lam t body)) = M at h
  induction h with
  | abs Γ' t' τ' ē' b hb hPn =>
      cases hM
      exact ⟨τ', ē', hPn, hb, Network.TySub.refl Θ _ hPn⟩
  | sub Γ' P τ1 τ2 ē1 ē2 _ hT _ ih =>
      obtain ⟨τb, ēb, hPn, hb, hSub⟩ := ih hM
      exact ⟨τb, ēb, hPn, hb, Network.TySub.trans _ _ _ hSub hT⟩
  | _ => exact absurd hM (by simp)

/-- Two typings of the same closed value at arrow types can be crossed: take the
domain from one and the row and codomain from the other.  This is what lets an
`appR` frame accept a received constant in place of the `recv` redex. -/
theorem val_arrow_domain_swap (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {v : Network.Val} {A A' B B' : Ty} {ē ē' : EffSet}
    (h1 : TypedN 𝔽 𝔻 Θ [] (.val v) (.arrow A ē B) ∅)
    (h2 : TypedN 𝔽 𝔻 Θ [] (.val v) (.arrow A' ē' B') ∅) :
    TypedN 𝔽 𝔻 Θ [] (.val v) (.arrow A' ē B) ∅ := by
  cases v with
  | var i => exact absurd h1 (fun hv => var_not_typed hv (by simp))
  | const c =>
      exact absurd (TySub.bool_left (inv_const h1) rfl) (by simp)
  | lam t body =>
      obtain ⟨τb, ēb, hPn, hb, hSub1⟩ := inv_lam_pn h1
      obtain ⟨τb', ēb', -, -, hSub2⟩ := inv_lam_pn h2
      obtain ⟨_a1, _b1, _c1, hEq1, hDom1, hCod1, hEff1⟩ := Network.TySub.inv_arrow_left hSub1
      obtain ⟨_a2, _b2, _c2, hEq2, hDom2, -, -⟩ := Network.TySub.inv_arrow_left hSub2
      obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq1
      obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq2
      exact .sub Θ [] _ (.arrow t ēb τb) _ ∅ ∅ (.abs Θ [] t τb ēb body hb hPn)
        (.arrow A' t τb B ēb ē hDom2 hCod1 hEff1) ⟨List.Subset.refl _, by simp [Network.pnEffSet]⟩
  | send p =>
      obtain ⟨t, hp, hPnT, hSub1⟩ := inv_send h1
      obtain ⟨_a5, _b5, _c5, hEq1, hDom1, hCod1, hEff1⟩ := Network.TySub.inv_arrow_left hSub1
      obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq1
      -- `send` accepts any domain, so take `A'`
      have hPnA' : Network.pnTy A' ⊆ Θ := by
        have hpn := (Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ h2).1
        intro x hx
        exact hpn (by simp only [Network.pnTy, Finset.mem_union]; tauto)
      exact .sub Θ [] _ (.arrow A' ∅ .bot) _ ∅ ∅ (.send Θ [] p A' hp hPnA')
        (.arrow A' A' .bot B ∅ ē (Network.TySub.refl Θ A' hPnA') hCod1 hEff1)
        ⟨List.Subset.refl _, by simp [Network.pnEffSet]⟩
  | recv p =>
      -- the domain is `⊥` on both sides, so there is nothing to swap
      obtain ⟨t, hp, hPnT, hSub1⟩ := inv_recv h1
      obtain ⟨_a6, _b6, _c6, hEq1, hDom1, -, -⟩ := Network.TySub.inv_arrow_left hSub1
      obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq1
      obtain ⟨t2, hp2, hPnT2, hSub2⟩ := inv_recv h2
      obtain ⟨_a7, _b7, _c7, hEq2, hDom2, -, -⟩ := Network.TySub.inv_arrow_left hSub2
      obtain ⟨rfl, rfl, rfl⟩ := Ty.arrow.injEq .. ▸ hEq2
      have hA : A = .bot := TySub.bot_right hDom1 rfl
      have hA' : A' = .bot := TySub.bot_right hDom2 rfl
      subst hA; subst hA'
      exact h1
  | bot => cases Network.TySub.bot_left (Network.TypedN.inv_bot 𝔽 𝔻 Θ [] _ _ h1) rfl

-- ─── Retyping a received constant ───────────────────────────────────────────

/-- One frame: the innermost frame caps the hole's type, and the cap is the same
for both fills, so a constant that types under it in one derivation types under
it in the other. -/
theorem frame_recv_retype (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {ℱ : Network.Frame} {q : PName} {c : Bool} {τm τm' : Ty} {ēm ēm' : EffSet}
    (hRecv : TypedN 𝔽 𝔻 Θ [] (ℱ.fill (.app (.val (.recv q)) (.val .bot))) τm ēm)
    (hConst : TypedN 𝔽 𝔻 Θ [] (ℱ.fill (.val (.const c))) τm' ēm') :
    TypedN 𝔽 𝔻 Θ [] (ℱ.fill (.val (.const c))) τm ēm := by
  have hPnOuter := Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ [] _ τm ēm hRecv
  cases ℱ with
  | appL Q =>
      -- the hole is the function, so it would have to be an arrow
      simp only [Network.Frame.fill] at hRecv hConst
      obtain ⟨t, hFun, -⟩ := Network.TypedN.inv_app_val 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ _ hConst
      exact absurd (TySub.bool_left (inv_const hFun) rfl) (by simp)
  | appR v =>
      simp only [Network.Frame.fill] at hRecv hConst ⊢
      -- a constant has no type `⊥`, so the constant's application is typed by `NTApp`…
      obtain ⟨t', hFun', hArg'⟩ :=
        (Network.TypedN.inv_app 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ _ hConst).resolve_right
          (fun ⟨_, _, h⟩ => by simpa using Network.val_bot h)
      -- …so `v` has an arrow type, hence no type `⊥`, and so is the `recv`'s
      have hvNB : ¬ ((∃ i, v = .var i) ∨ v = .bot) := by
        rintro (⟨i, rfl⟩ | rfl)
        · exact var_not_typed hFun' (by simp)
        · cases Network.TySub.bot_left (Network.TypedN.inv_bot 𝔽 𝔻 Θ [] _ _ hFun') rfl
      obtain ⟨t, hFun, -⟩ := Network.TypedN.inv_app_val 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ _ hRecv hvNB
      have hv1 := Network.TypedN.val_effectFree 𝔽 𝔻 Θ [] v _ _ hFun
      have hv2 := Network.TypedN.val_effectFree 𝔽 𝔻 Θ [] v _ _ hFun'
      -- the domain from the constant's derivation, the rest from the recv's
      have hSwap := val_arrow_domain_swap hWFF hWFD hv1 hv2
      have hArgNil := Network.TypedN.val_effectFree 𝔽 𝔻 Θ [] (.const c) _ _ hArg'
      have hPnT' : Network.pnTy t' ⊆ Θ :=
        (Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ hArgNil).1
      refine .app Θ [] _ _ t' τm ēm ?_ ?_
      · exact .sub Θ [] _ _ _ ∅ ēm hSwap
          (Network.TySub.refl Θ _ (by
            simp only [Network.pnTy, Finset.union_subset_iff]
            exact ⟨⟨hPnT', hPnOuter.1⟩, hPnOuter.2⟩))
          ⟨EffSet.empty_subset _, hPnOuter.2⟩
      · exact .sub Θ [] _ _ _ ∅ ēm hArgNil (Network.TySub.refl Θ _ hPnT')
          ⟨EffSet.empty_subset _, hPnOuter.2⟩
  | ite Pt Pe =>
      simp only [Network.Frame.fill] at hRecv hConst ⊢
      obtain ⟨-, hT, hE⟩ := Network.TypedN.inv_ite 𝔽 𝔻 Θ [] _ _ _ _ _ hRecv
      obtain ⟨hC', -, -⟩ := Network.TypedN.inv_ite 𝔽 𝔻 Θ [] _ _ _ _ _ hConst
      refine .ite Θ [] _ _ _ τm ēm ?_ hT hE
      exact .sub Θ [] _ _ _ ∅ ēm (Network.TypedN.const Θ [] c)
        (Network.TySub.bool) ⟨EffSet.empty_subset _, hPnOuter.2⟩
  | handle hd =>
      simp only [Network.Frame.fill] at hRecv hConst ⊢
      obtain ⟨τ0, ē0, qs, sig, hSubT, hSubE, hSig, hName, hPsq, hLen, hNodup, hTx, hTk, hΘ,
        hEff, hRet, hBodyR⟩ := Network.TypedN.inv_handle 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ _ hRecv
      obtain ⟨_τ1, _ē1, _qs1, _sig1, _s1, _s2, _s3, _s4, _s5, _s6, _s7, _s8, _s9, _s10,
        _s11, _s12, hBody'⟩ :=
        Network.TypedN.inv_handle 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ _ hConst
      have hBodyNil := Network.TypedN.val_effectFree 𝔽 𝔻 Θ [] (.const c) _ _ hBody'
      have hPnRet : Network.pnTy hd.retVarTy ⊆ Θ :=
        (Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ hBodyNil).1
      have hPnE0 : Network.pnEffSet (insert hd.eff ē0) ⊆ Θ :=
        (Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ [] _ _ _ hBodyR).2
      refine .sub Θ [] _ τ0 τm ē0 ēm ?_ hSubT hSubE
      exact .handle_qs Θ [] qs _ _ τ0 ē0 sig hSig hName hPsq hLen hNodup hTx hTk hEff hRet
        (.sub Θ [] _ _ _ ∅ (insert hd.eff ē0) hBodyNil (Network.TySub.refl Θ _ hPnRet)
          ⟨EffSet.empty_subset _, hPnE0⟩)
  | raise e =>
      simp only [Network.Frame.fill] at hRecv hConst ⊢
      obtain ⟨sig, hSig, hName, hLen, hNodup, hPs, hMem, -, hSubRet⟩ :=
        Network.TypedN.inv_raise 𝔽 𝔻 hWFF Θ [] e _ _ _ hRecv
      obtain ⟨sig', hSig', hName', -, -, -, -, hArg', -⟩ :=
        Network.TypedN.inv_raise_val 𝔽 𝔻 hWFF Θ [] e _ _ _ hConst
      have hsig : sig' = sig := effSig_unique hWFF hSig' hSig (hName'.trans hName.symm)
      subst hsig
      refine .sub Θ [] _ _ τm {e} ēm (.raise Θ [] sig' e _ ∅ hSig' hName' hLen hNodup hPs hArg')
        hSubRet ⟨?_, hPnOuter.2⟩
      intro x hx
      simpa using (List.mem_singleton.mp hx) ▸ hMem

/-- …and through a whole evaluation context, which is the shape the completeness
step supplies (the prophecy step and the real step never overlap, so the context
around the `recv` is literally the same on both sides). -/
theorem recv_retype (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {ℱ : Network.Frame} {rest : Network.EvalCtx} {q : PName} {c : Bool}
    {σ σ' : Ty} {ρ ρ' : EffSet}
    (hRecv : TypedN 𝔽 𝔻 Θ ∅
      (Network.EvalCtx.fill (ℱ :: rest) (.app (.val (.recv q)) (.val .bot))) σ ρ)
    (hConst : TypedN 𝔽 𝔻 Θ ∅
      (Network.EvalCtx.fill (ℱ :: rest) (.val (.const c))) σ' ρ') :
    TypedN 𝔽 𝔻 Θ [] (Network.EvalCtx.fill (ℱ :: rest) (.val (.const c))) σ ρ := by
  -- `fill` folds from the left, so the head frame is the innermost one
  have hSplitR : Network.EvalCtx.fill (ℱ :: rest) (.app (.val (.recv q)) (.val .bot))
      = Network.EvalCtx.fill rest (ℱ.fill (.app (.val (.recv q)) (.val .bot))) := rfl
  have hSplitC : Network.EvalCtx.fill (ℱ :: rest) (Exp.val (.const c))
      = Network.EvalCtx.fill rest (ℱ.fill (.val (.const c))) := rfl
  rw [hSplitR] at hRecv
  rw [hSplitC] at hConst ⊢
  obtain ⟨τm, ēm, hEC, hIn⟩ :=
    Network.TypedN.decompose_fill 𝔽 𝔻 hWFF hWFD Θ [] rest σ ρ _ hRecv
  obtain ⟨τm', ēm', _hEC', hIn'⟩ :=
    Network.TypedN.decompose_fill 𝔽 𝔻 hWFF hWFD Θ [] rest σ' ρ' _ hConst
  exact Network.TypedEC.fill_typed 𝔽 𝔻 hWFF hWFD Θ [] rest τm σ ēm ρ hEC _
    (frame_recv_retype hWFF hWFD hIn hIn')

-- ═══ Every prophecy step is a parallel step ═════════════════════════════════
--
-- Bifurcation runs on `ParRed` chains; the completeness hypotheses are `⇝*`
-- chains.  A prophecy step is one root rule under a network context, so this
-- is congruence closure — first through evaluation contexts, then through
-- degenerate ones — with `ParRed.refl` on every sibling.

theorem ParRed.evalCtx (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {Γ : Network.TyCtx} {ℰ : Network.EvalCtx} {τ1 τ2 : Ty} {ē1 ē2 : EffSet}
    (hEC : Network.TypedEC 𝔽 𝔻 Θ Γ ℰ τ1 τ2 ē1 ē2) :
    ∀ {Y Y' : Exp}, ParRed 𝔽 𝔻 Θ Γ τ1 ē1 Y Y' →
      ParRed 𝔽 𝔻 Θ Γ τ2 ē2 (ℰ.fill Y) (ℰ.fill Y') := by
  induction hEC with
  | empty τ ē _ _ => intro Y Y' h; exact h
  | appL rest P2 τ2 τ3 τres ē ēres hP2 _ ih =>
      intro Y Y' h
      exact ih (.app Γ _ _ _ _ τ2 τ3 ē h (ParRed.refl hP2))
  | appR rest v τ2 τ3 τres ē ēres hv _ ih =>
      intro Y Y' h
      have hPnē := (Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ Γ _ _ _ (h.typed_left)).2
      have hPnV := (Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ Γ _ _ _ hv).1
      exact ih (.app Γ _ _ _ _ τ2 τ3 ē
        (.sub Γ _ _ _ _ ∅ ē (ParRed.refl hv) (Network.TySub.refl Θ _ hPnV)
          ⟨EffSet.empty_subset _, hPnē⟩) h)
  | appLBot rest P2 τres ē ēres hP2 _ ih =>
      intro Y Y' h
      exact ih (.appBot Γ _ _ _ _ ē h (ParRed.refl hP2))
  | appRBot rest v τres ē ēres hv _ ih =>
      intro Y Y' h
      have hPnē := (Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ Γ _ _ _ (h.typed_left)).2
      exact ih (.appBot Γ _ _ _ _ ē
        (.sub Γ _ _ _ _ ∅ ē (ParRed.refl hv) .bot ⟨EffSet.empty_subset _, hPnē⟩) h)
  | ite rest Pt Pe τ2 τres ē ēres hPt hPe _ ih =>
      intro Y Y' h
      exact ih (.ite Γ _ _ _ _ _ _ τ2 ē h (ParRed.refl hPt) (ParRed.refl hPe))
  | handle rest hd τ2 τres ē ēres sig hSig hName hLen hNodup hTx hTk hΘ _ hEff hRet _ ih =>
      generalize hPs : sig.params = qs at hLen hTx hTk
      intro Y Y' hY
      cases hd with
      | mk eff tx tk eb tr rb =>
          exact ih (.handle_qs Γ qs _ _ eff tx tk tr eb eb rb rb τ2 ē sig hSig hName hPs hLen hNodup
            hTx hTk (ParRed.refl hEff) (ParRed.refl hRet) hY)
  | raise rest τres ē0 ēres sig eff hSig hName hLen hNodup hPs _ ih =>
      intro Y Y' h
      exact ih (.raise Γ sig eff _ _ _ hSig hName hLen hNodup hPs h)
  | sub ℰ τ1 τ2 τ1' τ2' ē1 ē2 ē1' ē2' hT1 hT2 hE1 hE2 _ ih =>
      intro Y Y' h
      exact .sub Γ _ _ _ _ _ _ (ih (.sub Γ _ _ _ _ _ _ h hT1 hE1)) hT2 hE2

/-- Replacing one branch of an offer: the index-wise premises of `ParRed.offer`. -/
theorem brs_update {before after : List (BrLabel × Exp)} {l : BrLabel} {A A' : Exp}
    (Rel : Exp → Exp → Prop) (hA : Rel A A')
    (hRefl : ∀ l' P, (l', P) ∈ before ++ after → Rel P P) :
    (∀ i : Nat, ((before ++ (l, A) :: after)[i]?).map Prod.fst
        = ((before ++ (l, A') :: after)[i]?).map Prod.fst) ∧
    (∀ (i : Nat) (l' : BrLabel) (P P' : Exp),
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

theorem ParRed.under (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {Γ : Network.TyCtx} {O : Network.Context} {τ₁ τ₂ : Ty} {ē₁ ē₂ : EffSet}
    (hCtx : Network.TypedContext 𝔽 𝔻 Θ Γ O τ₁ ē₁ τ₂ ē₂) :
    ∀ {X X' : Exp}, ParRed 𝔽 𝔻 Θ (O.tyCtx ++ Γ) τ₁ ē₁ X X' →
      ParRed 𝔽 𝔻 Θ Γ τ₂ ē₂ (O.fill X) (O.fill X') := by
  induction hCtx with
  | hole Γ τ ē => intro X X' h; simpa [Network.Context.tyCtx, Network.Context.fill] using h
  | frame Γ ℱ C τ₁ τm τ₂ ē₁ ēm ē₂ _ hEC ih =>
      intro X X' h
      exact ParRed.evalCtx hWFF hWFD hEC (ih (by simpa [Network.Context.tyCtx] using h))
  | dfSelect Γ p l C τ₁ τ₂ ē₁ ē₂ hp _ ih =>
      intro X X' h
      exact .choose Γ p l _ _ τ₂ ē₂ hp
        (ih (by simpa [Network.Context.tyCtx, Network.DegenerateFrame.tyCtx] using h))
  | dfOffer Γ p l C τ₁ τ₂ ē₁ ē₂ hp _ ih =>
      intro X X' h
      have hC := ih (by simpa [Network.Context.tyCtx, Network.DegenerateFrame.tyCtx] using h)
      obtain ⟨hL, hB⟩ := brs_update (before := []) (after := []) (l := l)
        (ParRed 𝔽 𝔻 Θ Γ τ₂ ē₂) hC (by simp)
      exact .offer Γ p _ _ τ₂ ē₂ hp (by simp) (by simpa using hL) (by simpa using hB)
  | dfLamapp Γ t Q C τ₁ τ₂ ē₁ ē hC hQ hPn ih =>
      intro X X' h
      have hBody := ih (by
        simpa [Network.Context.tyCtx, Network.DegenerateFrame.tyCtx, List.append_assoc] using h)
      have hPnē := (Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ Γ _ _ _ hQ).2
      exact .app Γ _ _ _ _ t τ₂ ē
        (.sub Γ _ _ _ _ ∅ ē (.abs Γ t τ₂ ē _ _ hBody hPn) (Network.TySub.refl Θ _ hPn)
          ⟨EffSet.empty_subset _, hPnē⟩)
        (ParRed.refl hQ)
  | offer Γ p before after l C τ₁ τ₂ ē₁ ē₂ hp hBrs _ ih =>
      intro X X' h
      have hC := ih (by simpa [Network.Context.tyCtx] using h)
      obtain ⟨hL, hB⟩ := brs_update (before := before) (after := after) (l := l)
        (ParRed 𝔽 𝔻 Θ Γ τ₂ ē₂) hC (fun l' P hm => ParRed.refl (hBrs l' P hm))
      simp only [Network.Context.fill, List.append_assoc, List.singleton_append]
      exact .offer Γ p _ _ τ₂ ē₂ hp (by simp) hL hB
  | lam Γ t τ' ē' C τ₁ ē₁ _ hPn ih =>
      intro X X' h
      exact .abs Γ t τ' ē' _ _ (ih (by simpa [Network.Context.tyCtx] using h)) hPn
  | appR Γ P' C τ₁ τm τ₂ ē₁ ē hP' _ ih =>
      intro X X' h
      exact .app Γ _ _ _ _ τm τ₂ ē (ParRed.refl hP') (ih (by simpa [Network.Context.tyCtx] using h))
  | appRBot Γ P' C τ₁ ē₁ ē hP' _ ih =>
      intro X X' h
      exact .appBot Γ _ _ _ _ ē (ParRed.refl hP') (ih (by simpa [Network.Context.tyCtx] using h))
  | ifThen Γ P' P2 C τ₁ τ₂ ē₁ ē₂ hP' hP2 _ ih =>
      intro X X' h
      exact .ite Γ _ _ _ _ _ _ τ₂ ē₂ (ParRed.refl hP')
        (ih (by simpa [Network.Context.tyCtx] using h)) (ParRed.refl hP2)
  | ifElse Γ P' P1 C τ₁ τ₂ ē₁ ē₂ hP' hP1 _ ih =>
      intro X X' h
      exact .ite Γ _ _ _ _ _ _ τ₂ ē₂ (ParRed.refl hP') (ParRed.refl hP1)
        (ih (by simpa [Network.Context.tyCtx] using h))
  | handleEff Γ P' eff tx tk tr C P_ret τ₁ τ₂ ē₁ ē₂ sig hSig hName hLen hNodup hTx hTk _ hRet hP' ih =>
      generalize hPs : sig.params = qs at hLen hTx hTk
      intro X X' h
      exact .handle_qs Γ qs _ _ eff tx tk tr _ _ _ _ τ₂ ē₂ sig hSig hName hPs hLen hNodup hTx hTk
        (ih (by simpa [Network.Context.tyCtx, Network.HdlContext.tyCtx, List.append_assoc] using h))
        (ParRed.refl hRet) (ParRed.refl hP')
  | handleRet Γ P' eff tx tk tr P_eff C τ₁ τ₂ ē₁ ē₂ sig hSig hName hLen hNodup hTx hTk hEff _ hP' ih =>
      generalize hPs : sig.params = qs at hLen hTx hTk
      intro X X' h
      exact .handle_qs Γ qs _ _ eff tx tk tr _ _ _ _ τ₂ ē₂ sig hSig hName hPs hLen hNodup hTx hTk
        (ParRed.refl hEff)
        (ih (by simpa [Network.Context.tyCtx, Network.HdlContext.tyCtx, List.append_assoc] using h))
        (ParRed.refl hP')
  | fix Γ t p before after l C τ₁ τ₂ ē₁ ē₂ ht hPn hp hBrs _ ih =>
      intro X X' h
      have hC := ih (by simpa [Network.Context.tyCtx, List.append_assoc] using h)
      obtain ⟨hL, hB⟩ := brs_update (before := before) (after := after) (l := l)
        (ParRed 𝔽 𝔻 Θ (t :: Γ) τ₂ ē₂) hC (fun l' P hm => ParRed.refl (hBrs l' P hm))
      simp only [Network.Context.fill, List.append_assoc, List.singleton_append]
      exact .fix Γ t τ₂ ē₂ p _ _ ht hPn hp (by simp) hL hB
  | sub Γ C τ₁ τ₂ τ₁' τ₂' ē₁ ē₂ ē₁' ē₂' hT1 hT2 hE1 hE2 _ ih =>
      intro X X' h
      exact .sub Γ _ _ _ _ _ _ (ih (.sub _ _ _ _ _ _ _ h hT1 hE1)) hT2 hE2

theorem ParRed.ofProphecy (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {Γ : Network.TyCtx} {τ : Ty} {ē : EffSet} {P P' : Exp}
    (h : ProphecyProcRed 𝔽 𝔻 Θ Γ τ ē P P') : ParRed 𝔽 𝔻 Θ Γ τ ē P P' := by
  cases h with
  | step R R' O τ₁ ē₁ hCtx hR hStep =>
      exact ParRed.under hWFF hWFD hCtx
        (.step _ τ₁ ē₁ R R' R' hR hStep (ParRed.refl (prophecyRed_preservation hWFF hWFD hR hStep)))

/-- **Lemma 6**, `⇝* ⊆ ⇒*`. -/
theorem ParStar.ofProphecyStar (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {Γ : Network.TyCtx} {τ : Ty} {ē : EffSet} {P P' : Exp}
    (h : ProphecyProcRedStar 𝔽 𝔻 Θ Γ τ ē P P') : ParStar 𝔽 𝔻 Θ Γ τ ē P P' := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head A B hStep _ ih => exact .head (ParRed.ofProphecy hWFF hWFD hStep) ih

/-- **Lemma 6**, `⇒* ⊆ ⇝*`. -/
theorem ParStar.toStar (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {Γ : Network.TyCtx} {τ : Ty} {ē : EffSet} {P P' : Exp}
    (h : ParStar 𝔽 𝔻 Θ Γ τ ē P P') : ProphecyProcRedStar 𝔽 𝔻 Θ Γ τ ē P P' := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.trans (hstep.toStar hWFF hWFD)

end Prophecy
end Choreff

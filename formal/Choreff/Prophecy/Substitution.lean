import Choreff.Prophecy.Preservation
import Choreff.Prophecy.Substitution.Step

/-!
# Prophecy reduction and substitution

`prophecy_sub` (`lem:prophecy-sub`) and `sub_prophecy` (`lem:sub-prophecy`).
-/

namespace Choreff
open Network (Proc Ty TyCtx PCtx TypedN EffSig ProcDef WFProcDefs WFEffSigs)
open Prophecy (ProphecyRed ProphecyProcRed ProphecyProcRedStar)
open Network (substProc substVal ClosedProc)
variable {FSig : List Network.EffSig} {D : List Network.ProcDef} {Θ : PCtx}

lemma prophecy_sub (hWFD : WFProcDefs FSig D)
    {Γ₁ Γ : TyCtx} {v : Network.Val} {τ₂ : Ty} {ē₂ : List Effect}
    (hv : Network.TypedN FSig D Θ Γ (.val v) τ₂ ē₂)
    {τ : Ty} {ē : List Effect} {P P' : Proc}
    (hRed : ProphecyProcRed FSig D Θ (Γ₁ ++ τ₂ :: Γ) τ ē P P') :
    ProphecyProcRed FSig D Θ (Γ₁ ++ Γ) τ ē
      (substProc Γ₁.length v P) (substProc Γ₁.length v P') ∨
    substProc Γ₁.length v P = substProc Γ₁.length v P' := by
  cases hRed with
  | step R R' O τ₁ ē₁ hCtx hR hStep =>
      -- The hole sits at `(O.tyCtx ++ Γ₁) ++ τ₂ :: Γ`, so its substitution index
      -- is `O.tyCtx.length + Γ₁.length` — which is `Γ₁.length + O.depth`, the
      -- index `Network.Context.subst_fill` produces.
      have hIdx : Γ₁.length + O.depth = (O.tyCtx ++ Γ₁).length := by
        rw [O.depth_eq_tyCtx_length, List.length_append]; omega
      rw [Network.Context.subst_fill, Network.Context.subst_fill, hIdx]
      have hS := prophecyRed_subst hWFD hv (by rw [← List.append_assoc] at hStep; exact hStep)
      rcases hS with hS | hEq
      · refine .inl (.step _ _ (O.subst Γ₁.length v) τ₁ ē₁ (typedDegCtx_subst hv hCtx) ?_
          (by rw [Network.Context.tyCtx_subst, ← List.append_assoc]; exact hS))
        rw [Network.Context.tyCtx_subst, ← List.append_assoc]
        exact Network.TypedN.subst_general FSig D Θ (O.tyCtx ++ Γ₁) Γ R v τ₁ τ₂ ē₁ ē₂
          (by rw [← List.append_assoc] at hR; exact hR) hv
      · exact .inr (by rw [hEq])

-- Weakening for context typing — the `shift` counterpart of
-- `Network.TypedContext.subst`, mirroring `Network.TypedEC.weaken`.
theorem typedDegCtx_weaken
    {Γ₁ Δ Γ : TyCtx} {O : Network.Context} {τ₁ τ : Ty} {ē₁ ē : List Effect}
    (hCtx : Network.TypedContext FSig D Θ (Γ₁ ++ Γ) O τ₁ ē₁ τ ē) :
    Network.TypedContext FSig D Θ (Γ₁ ++ Δ ++ Γ)
      (O.shift Γ₁.length Δ.length) τ₁ ē₁ τ ē := by
  generalize hΓ : Γ₁ ++ Γ = Γ' at hCtx
  induction hCtx generalizing Γ₁ with
  | hole Γ' t r => exact .hole _ t r
  | frame Γ' Fr C _ _ _ _ _ _ _ hFr ih =>
      subst hΓ
      refine .frame _ (Network.shiftFrame Γ₁.length Δ.length Fr) _ _ _ _ _ _ _
        (ih rfl) ?_
      have := Network.TypedEC.weaken_general Γ₁ Δ Γ hFr
      simpa [Network.shiftEvalCtx] using this
  | dfSelect Γ' p l C _ _ _ _ hp _ ih =>
      subst hΓ; exact .dfSelect _ p l _ _ _ _ _ hp (ih rfl)
  | dfOffer Γ' p l C _ _ _ _ hp _ ih =>
      subst hΓ; exact .dfOffer _ p l _ _ _ _ _ hp (ih rfl)
  | dfLamapp Γ' t Q C _ _ _ e _ hQ hPn ih =>
      subst hΓ
      exact .dfLamapp _ t _ _ _ _ _ _ (ih (Γ₁ := t :: Γ₁) rfl)
        (Network.TypedN.weaken_general FSig D Θ Γ Δ Γ₁ Q t e hQ) hPn
  | offer Γ' p bs as l C _ t' _ e' hp hBrs _ ih =>
      subst hΓ
      refine .offer _ p _ _ l _ _ _ _ _ hp ?_ (ih rfl)
      intro l' P' hmem
      rw [Network.shiftBrs_eq_map, Network.shiftBrs_eq_map, ← List.map_append,
        List.mem_map] at hmem
      obtain ⟨b, hb, hEq⟩ := hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hEq
      exact Network.TypedN.weaken_general FSig D Θ Γ Δ Γ₁ b.2 t' e' (hBrs b.1 b.2 hb)
  | lam Γ' t τ' ē' C _ _ _ hPn ih =>
      subst hΓ; exact .lam _ t τ' ē' _ _ _ (ih (Γ₁ := t :: Γ₁) rfl) hPn
  | appR Γ' P' C _ _ _ _ e hP' _ ih =>
      subst hΓ
      exact .appR _ _ _ _ _ _ _ _
        (Network.TypedN.weaken_general FSig D Θ Γ Δ Γ₁ P' _ e hP') (ih rfl)
  | appRBot Γ' P' C _ _ e hP' _ ih =>
      subst hΓ
      exact .appRBot _ _ _ _ _ _
        (Network.TypedN.weaken_general FSig D Θ Γ Δ Γ₁ P' _ e hP') (ih rfl)
  | ifThen Γ' P' P2 C _ t' _ e' hP' hP2 _ ih =>
      subst hΓ
      exact .ifThen _ _ _ _ _ _ _ _
        (Network.TypedN.weaken_general FSig D Θ Γ Δ Γ₁ P' _ e' hP')
        (Network.TypedN.weaken_general FSig D Θ Γ Δ Γ₁ P2 t' e' hP2) (ih rfl)
  | ifElse Γ' P' P1 C _ t' _ e' hP' hP1 _ ih =>
      subst hΓ
      exact .ifElse _ _ _ _ _ _ _ _
        (Network.TypedN.weaken_general FSig D Θ Γ Δ Γ₁ P' _ e' hP')
        (Network.TypedN.weaken_general FSig D Θ Γ Δ Γ₁ P1 t' e' hP1) (ih rfl)
  | handleEff Γ' P' eff tx tk tr C P_ret _ t' _ e' sig hSig hName hLen hNodup hTx hTk _ hRet hP'T ih =>
      generalize hSigPs : sig.params = qs at hLen hTx hTk
      subst hΓ
      refine .handleEff_qs _ _ eff tx tk tr _ _ _ _ _ _ qs sig
        hSig hName hSigPs hLen hNodup hTx hTk (ih (Γ₁ := tk :: tx :: Γ₁) rfl) ?_ ?_
      · exact Network.TypedN.weaken_general FSig D Θ Γ Δ (tr :: Γ₁) P_ret t' e' hRet
      · exact Network.TypedN.weaken_general FSig D Θ Γ Δ Γ₁ P' tr (eff :: e') hP'T
  | handleRet Γ' P' eff tx tk tr P_eff C _ t' _ e' sig hSig hName hLen hNodup hTx hTk hEff _ hP'T ih =>
      generalize hSigPs : sig.params = qs at hLen hTx hTk
      subst hΓ
      refine .handleRet_qs _ _ eff tx tk tr _ _ _ _ _ _ qs sig
        hSig hName hSigPs hLen hNodup hTx hTk ?_ (ih (Γ₁ := tr :: Γ₁) rfl) ?_
      · exact Network.TypedN.weaken_general FSig D Θ Γ Δ (tk :: tx :: Γ₁) P_eff t' e' hEff
      · exact Network.TypedN.weaken_general FSig D Θ Γ Δ Γ₁ P' tr (eff :: e') hP'T
  | fix Γ' t τ' ē' C _ _ _ hPn ih =>
      subst hΓ
      exact .fix _ t τ' ē' _ _ _ (ih (Γ₁ := t :: .arrow t ē' τ' :: Γ₁) rfl) hPn
  | mu Γ' t p bs as l C _ t' _ e' ht hPn hp hBrs _ ih =>
      subst hΓ
      refine .mu _ t p _ _ l _ _ _ _ _ ht hPn hp ?_ (ih (Γ₁ := t :: .bot :: Γ₁) rfl)
      intro l' P' hmem
      rw [Network.shiftBrs_eq_map, Network.shiftBrs_eq_map, ← List.map_append,
        List.mem_map] at hmem
      obtain ⟨b, hb, hEq⟩ := hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hEq
      simpa using Network.TypedN.weaken_general FSig D Θ Γ Δ (t :: .bot :: Γ₁) b.2 t' e'
        (hBrs b.1 b.2 hb)
  | sub Γ' C _ _ _ _ _ _ _ _ hT1 hT2 hE1 hE2 _ ih =>
      exact .sub _ _ _ _ _ _ _ _ _ _ hT1 hT2 hE1 hE2 (ih hΓ)

theorem prophecyRed_shift
    (hWFD : WFProcDefs FSig D) {Γ₁ Δ Γ : TyCtx} {ē : List Effect} {R R' : Proc}
    (hStep : ProphecyRed FSig D Θ (Γ₁ ++ Γ) ē R R') :
    ProphecyRed FSig D Θ (Γ₁ ++ Δ ++ Γ) ē
      (Network.shiftProc Γ₁.length Δ.length R)
      (Network.shiftProc Γ₁.length Δ.length R') := by
  cases hStep with
  | compute R R' hRed =>
      exact .compute _ _ (Network.ProcRed.shift hWFD Γ₁.length Δ.length hRed)
  | prune q brs brs' hSub hNe =>
      simp only [Network.shiftProc]
      refine .prune q _ _ ?_ ?_
      · rw [Network.shiftBrs_eq_map, Network.shiftBrs_eq_map]
        exact hSub.map _
      · cases brs' with
        | nil => exact absurd rfl hNe
        | cons b rest => simp [Network.shiftBrs]
  | commute Fr B P hSide =>
      rw [Network.shiftProc_frame_fill, Network.DegenerateFrame.shift_fill,
          Network.DegenerateFrame.shift_fill, Network.shiftProc_frame_fill]
      have hFrame :
          Network.shiftFrame (Γ₁.length + B.binderCount) Δ.length
              (Network.shiftFrame 0 B.binderCount Fr)
            = Network.shiftFrame 0 (B.shift Γ₁.length Δ.length).binderCount
                (Network.shiftFrame Γ₁.length Δ.length Fr) := by
        rw [Network.DegenerateFrame.binderCount_shift]
        have := Network.shift_comm_frame Γ₁.length Δ.length B.binderCount 0 Fr
        simpa using this.symm
      rw [hFrame]
      refine .commute (Network.shiftFrame Γ₁.length Δ.length Fr)
        (B.shift Γ₁.length Δ.length) _ ?_
      -- Shifting keeps a handler's effect, and weakening keeps the witness row.
      rintro h hFr t Q hB
      cases B with
      | select p l => exact absurd hB (by simp [Network.DegenerateFrame.shift])
      | offer p l => exact absurd hB (by simp [Network.DegenerateFrame.shift])
      | lamapp t0 Q0 =>
          simp only [Network.DegenerateFrame.shift, Network.DegenerateFrame.lamapp.injEq] at hB
          obtain ⟨rfl, rfl⟩ := hB
          cases Fr with
          | handle h₀ =>
              simp only [Network.shiftFrame, Network.Frame.handle.injEq] at hFr
              subst hFr
              obtain ⟨ē', hSubset, hNotIn, hQ⟩ := hSide h₀ rfl t0 Q0 rfl
              refine ⟨ē', hSubset, ?_, ?_⟩
              · cases h₀ with
                | mk e tx tk be tr br =>
                    simpa [Network.shiftHandler, Network.Handler.eff] using hNotIn
              · exact Network.TypedN.weaken_general FSig D Θ Γ Δ Γ₁ Q0 t0 ē' hQ
          | appL _ => simp [Network.shiftFrame] at hFr
          | appR _ => simp [Network.shiftFrame] at hFr
          | ite _ _ => simp [Network.shiftFrame] at hFr
          | raise _ => simp [Network.shiftFrame] at hFr
  | handleRet P0 hd hSide =>
      obtain ⟨ē', hSubset, hNotIn, hQ⟩ := hSide
      simp only [Network.shiftProc, Network.shiftVal]
      have := ProphecyRed.handleRet (FSig := FSig) (D := D) (Θ := Θ)
        (Γ := Γ₁ ++ Δ ++ Γ) (ē := ē)
        (Network.shiftProc Γ₁.length Δ.length P0)
        (Network.shiftHandler Γ₁.length Δ.length hd)
        ⟨ē', hSubset, by
            cases hd with
            | mk e tx tk be tr br =>
                simpa [Network.shiftHandler, Network.Handler.eff] using hNotIn,
          by
            cases hd with
            | mk e tx tk be tr br =>
                simpa [Network.shiftHandler, Network.Handler.retVarTy] using
                  Network.TypedN.weaken_general FSig D Θ Γ Δ Γ₁ P0 _ ē' hQ⟩
      cases hd with
      | mk e tx tk be tr br =>
          simpa [Network.shiftHandler, Network.Handler.retVarTy, Network.Handler.retBody]
            using this
  | bottom R =>
      simp only [Network.shiftProc, Network.shiftVal]
      exact .bottom _
  | muUnfold t q brs =>
      rw [Network.shiftProc_mu_unfold, Network.shiftProc_mu]
      exact .muUnfold _ _ _
  | botVar j hj =>
      simp only [Network.shiftProc, Network.shiftVal]
      refine .botVar _ ?_
      by_cases hlt : j < Γ₁.length
      · simp only [hlt, if_true]
        rw [List.append_assoc, List.getElem?_append_left hlt]
        rwa [List.getElem?_append_left hlt] at hj
      · simp only [hlt, if_false]
        rw [List.getElem?_append_right (by omega)] at hj
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          List.getElem?_append_right (by omega)]
        rw [← hj]; congr 1; omega

theorem prophecyProcRed_shift
    (hWFD : WFProcDefs FSig D) {Γ₁ Δ Γ : TyCtx} {τ : Ty} {ē : List Effect}
    {P P' : Proc}
    (hRed : ProphecyProcRed FSig D Θ (Γ₁ ++ Γ) τ ē P P') :
    ProphecyProcRed FSig D Θ (Γ₁ ++ Δ ++ Γ) τ ē
      (Network.shiftProc Γ₁.length Δ.length P)
      (Network.shiftProc Γ₁.length Δ.length P') := by
  cases hRed with
  | step R R' O τ₁ ē₁ hCtx hR hStep =>
      have hIdx : Γ₁.length + O.depth = (O.tyCtx ++ Γ₁).length := by
        rw [O.depth_eq_tyCtx_length, List.length_append]; omega
      rw [Network.Context.shift_fill, Network.Context.shift_fill, hIdx]
      refine .step _ _ (O.shift Γ₁.length Δ.length) τ₁ ē₁ (typedDegCtx_weaken hCtx) ?_ ?_
      · rw [Network.Context.tyCtx_shift, ← List.append_assoc, ← List.append_assoc]
        exact Network.TypedN.weaken_general FSig D Θ Γ Δ (O.tyCtx ++ Γ₁) R τ₁ ē₁
          (by rw [← List.append_assoc] at hR; exact hR)
      · rw [Network.Context.tyCtx_shift, ← List.append_assoc, ← List.append_assoc]
        exact prophecyRed_shift hWFD (by rw [← List.append_assoc] at hStep; exact hStep)

-- An unhandled `raise` forces its effect into the row.  This is what discharges
-- the "impossible" `commute` case of `raise_prophecy_converse`: with the
-- effect-based side condition, `ℬ`'s argument types without `h.eff`, so it
-- cannot be an unhandled raise of `h.eff`.
lemma raise_in_effSet
    (hWFF : Network.WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : TyCtx} (ctx : Network.EvalCtx) (eff : Effect) (v : Network.Val)
    {τ : Ty} {ē : List Effect}
    (hNotBound : eff ∉ ctx.boundHandlers)
    (hTyped : Network.TypedN FSig D Θ Γ
      (ctx.fill (Proc.raise eff (Proc.val v))) τ ē) :
    eff ∈ ē := by
  obtain ⟨τ', ē', hEC, hInner⟩ :=
    Network.TypedN.decompose_fill FSig D hWFF hWFD Θ Γ ctx τ ē _ hTyped
  obtain ⟨sig, -, -, -, -, -, hMem, -, -⟩ :=
    Network.TypedN.inv_raise FSig D hWFF Θ Γ eff (Proc.val v) τ' ē' hInner
  rcases Network.TypedEC.effSet hEC eff hMem with h1 | h2
  · exact h1
  · exact absurd h2 hNotBound

-- ─── lem:raise-prophecy ──────────────────────────────────────────────────────

-- Fixed relative to the earlier statement in two ways: the last clause filled
-- `ctx` with an unrelated auto-bound `P`, and it quantified over an arbitrary
-- `P'`.  The latter cannot be unrestricted — the clause has to *re-fire*
-- `commute` with `P'` in the argument, so `P'`'s own effects matter.  The
-- appendix's `y` is a fresh variable, i.e. effect-free, which is exactly what
-- `ProcRed.pHandle` plugs in (`.val (.var 0)`).
-- Typing for the continuation body: replace the applied raise inside `ctx` by
-- the continuation's parameter.  `hFill` says `#0` can stand in for the raise
-- application at *any* of its types — which is what the caller gets from
-- `TypedN.inv_raise` (every typing of an applied raise has codomain above the
-- canonical `substPNamesTy sig.params eff.params sig.retType`, and that is
-- exactly the parameter type `ProcRed.pHandle` gives the continuation).
theorem raise_fill_typed
    (hWFF : Network.WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : TyCtx} {ctx : Network.EvalCtx} {eff : Effect} {v : Network.Val}
    {τ τret : Ty} {ē : List Effect}
    (hWhole : Network.TypedN FSig D Θ Γ
      (ctx.fill (Proc.raise eff (Proc.val v))) τ ē)
    (hFill : ∀ (τh : Ty) (ēh : List Effect),
      Network.TypedN FSig D Θ Γ (Proc.raise eff (Proc.val v)) τh ēh →
      Network.TypedN FSig D Θ (τret :: Γ) (Proc.val (Network.Val.var 0)) τh []) :
    Network.TypedN FSig D Θ (τret :: Γ)
      ((Network.shiftEvalCtx 0 1 ctx).fill (Proc.val (Network.Val.var 0))) τ ē := by
  obtain ⟨τh, ēh, hEC, hA⟩ :=
    Network.TypedN.decompose_fill FSig D hWFF hWFD Θ Γ ctx τ ē _ hWhole
  have hPn := Network.TypedN.pn_subset_pctx FSig D hWFF hWFD Θ Γ _ τh ēh hA
  have hVar := hFill τh ēh hA
  have hEC' := Network.TypedEC.weaken FSig D Θ Γ [τret] ctx τh τ ēh ē hEC
  simp only [List.length_cons, List.length_nil, List.singleton_append] at hEC'
  exact Network.TypedEC.fill_typed FSig D hWFF hWFD Θ (τret :: Γ)
    (Network.shiftEvalCtx 0 1 ctx) τh τ ēh ē hEC' _
    (.sub Θ _ _ τh τh [] ēh hVar (Network.TySub.refl Θ τh hPn.1)
      ⟨List.nil_subset _, hPn.2⟩)

-- The shape of `raise_prophecy`'s induction, isolated so that `O` can be the
-- recursion target.  `hEq` is the only interesting hypothesis: it says the
-- network context `O` and the evaluation context `ctx` decompose the *same*
-- term, and the whole proof is the case analysis of how they can overlap.
--
-- `EvalCtx.fill` folds from the left, so `ctx` is taken apart with
-- `EvalCtx.eq_nil_or_snoc` / `EvalCtx.fill_snoc` (outermost frame last), which
-- is the order `Network.Context.frame` presents its own frame in.
--
-- Written as structural recursion on `O` rather than with `induction`, since
-- `Network.Context` is mutually inductive with `Network.HdlContext`.  No case
-- recurses into a `Network.HdlContext`: when `O = handle P' hc` the raise sits in
-- the scrutinee `P'` and the step is inside the handler, so the two never
-- interleave.

-- Fixed relative to the earlier statement in three ways:
--   * the last clause filled `ctx` with an unrelated auto-bound `P`;
--   * the three reductions were all indexed at the whole term's `τ | ē`.  The
--     value reduction happens at the raised effect's *argument* type and the
--     empty row, so `τarg` is bound existentially here;
--   * the last clause quantified over an arbitrary filler.  Both call sites
--     (appendix `lem:completeness-step`) use it in exactly one way — to close
--     `ℰ[y] ⇝* ℰ'[y]` under the `λ y. C` congruence, where `y` is the
--     continuation's own parameter — so it is stated at precisely that
--     instance.  Note the contexts must be the *shifted* ones: an evaluation
--     context binds nothing, but the continuation λ does, and `ProcRed.pHandle`
--     shifts `ctx` by 1 to move it under that binder.  (Generalising back to an
--     arbitrary filler under an arbitrary weakening is the same proof, with
--     `shiftEvalCtx 0 Δ.length` in place of `shiftEvalCtx 0 1`.)

-- The converse's induction.  The decomposition analysis is the *mirror* of
-- `raise_prophecy_aux`'s — there `ctx.fill A = O.fill R`, here
-- `ctx.fill A = O.fill R'` — so the case structure is the same.  Two things
-- differ:
--
--   * the conclusion is a disjunction, and the sub-cases where `O`'s hole sits
--     directly under an evaluation frame (so `O` *is* an evaluation context)
--     give the left disjunct: `P₀` simply takes an ordinary silent step.  In
--     `raise_prophecy` those same sub-cases were impossible, because there a
--     value cannot step; here the contractum may perfectly well *be* a value.
--   * the value clause runs the other way (`v' ⇝* v`).

-- ─── lem:raise-prophecy-converse ─────────────────────────────────────────────

-- Per the appendix: the `raise` shape is on the *target*, and the conclusion is
-- a disjunction — either the source already takes an ordinary silent step, or it
-- too is a `raise` configuration.  `lem:completeness-step` branches on that.

-- ─── lem:prophecy-closed ─────────────────────────────────────────────────────

-- With the typed relation this is a corollary of preservation rather than a
-- separate induction: a step at the empty term context lands at the empty term
-- context, and `TypedN.shift_eq` turns that into shift-invariance.

-- ─── lem:sub-prophecy ────────────────────────────────────────────────────────

-- Walks an `offer`'s branch list left to right: branches before the hole are
-- already rewritten to `v'`, those after are still at `v` — the appendix's
-- `{l_j : P_j[x:=Q']}_{j<i} ∪ {l_j : P_j[x:=Q]}_{j>i}`.
theorem sub_prophecy_brs
    (hWFF : Network.WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ₁ Γ : TyCtx} {v v' : Network.Val} {τ₂ : Ty}
    (hv : Network.TypedN FSig D Θ Γ (.val v) τ₂ [])
    (hv' : Network.TypedN FSig D Θ Γ (.val v') τ₂ [])
    {p : PName} {τ : Ty} {ē : List Effect} (hp : p ∈ Θ) :
    ∀ (brs before : List (BrLabel × Proc)),
      (∀ l P, (l, P) ∈ brs → Network.TypedN FSig D Θ (Γ₁ ++ τ₂ :: Γ) P τ ē) →
      (∀ l P, (l, P) ∈ before → Network.TypedN FSig D Θ (Γ₁ ++ Γ) P τ ē) →
      (∀ l P, (l, P) ∈ brs →
        ProphecyProcRedStar FSig D Θ (Γ₁ ++ Γ) τ ē
          (substProc Γ₁.length v P) (substProc Γ₁.length v' P)) →
      ProphecyProcRedStar FSig D Θ (Γ₁ ++ Γ) τ ē
        (.offer p (before ++ Network.substBrs Γ₁.length v brs))
        (.offer p (before ++ Network.substBrs Γ₁.length v' brs))
  | [], before, _, _, _ => by simp only [Network.substBrs]; exact .refl _
  | (l, b) :: rest, before, hBrs, hBefore, hIH => by
      -- the still-unrewritten tail, and the newly rewritten head, are well typed
      have hTail : ∀ (w : Network.Val), Network.TypedN FSig D Θ Γ (.val w) τ₂ [] →
          ∀ l' P', (l', P') ∈ Network.substBrs Γ₁.length w rest →
            Network.TypedN FSig D Θ (Γ₁ ++ Γ) P' τ ē := by
        intro w hw l' P' hmem
        rw [Network.substBrs_eq_map, List.mem_map] at hmem
        obtain ⟨c, hc, hEq⟩ := hmem
        obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hEq
        exact Network.TypedN.subst_general FSig D Θ Γ₁ Γ c.2 w τ τ₂ ē []
          (hBrs c.1 c.2 (List.mem_cons_of_mem _ hc)) hw
      have hHead' : Network.TypedN FSig D Θ (Γ₁ ++ Γ) (substProc Γ₁.length v' b) τ ē :=
        Network.TypedN.subst_general FSig D Θ Γ₁ Γ b v' τ τ₂ ē []
          (hBrs l b (by simp)) hv'
      have head := ProphecyProcRedStar.under hWFF hWFD
        (O := .offer p before l .hole (Network.substBrs Γ₁.length v rest))
        (.offer (Γ₁ ++ Γ) p before _ l .hole τ τ ē ē hp
          (by
            intro l' P' hmem
            rcases List.mem_append.mp hmem with h1 | h2
            · exact hBefore l' P' h1
            · exact hTail v hv l' P' h2)
          (.hole _ τ ē))
        (hIH l b (by simp))
      have tail := sub_prophecy_brs hWFF hWFD hv hv' hp rest
        (before ++ [(l, substProc Γ₁.length v' b)])
        (fun l' P' hmem => hBrs l' P' (List.mem_cons_of_mem _ hmem))
        (by
          intro l' P' hmem
          rcases List.mem_append.mp hmem with h1 | h2
          · exact hBefore l' P' h1
          · simp only [List.mem_singleton, Prod.mk.injEq] at h2
            obtain ⟨-, rfl⟩ := h2
            exact hHead')
        (fun l' P' hmem => hIH l' P' (List.mem_cons_of_mem _ hmem))
      simp only [Network.Context.fill, List.append_assoc, List.singleton_append] at head tail
      simp only [Network.substBrs]
      exact ProphecyProcRedStar.append head tail

theorem sub_prophecy_brs_mu
    (hWFF : Network.WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ₁ Γ : TyCtx} {v v' : Network.Val} {τ₂ : Ty}
    (hv : Network.TypedN FSig D Θ Γ (.val v) τ₂ [])
    (hv' : Network.TypedN FSig D Θ Γ (.val v') τ₂ [])
    {p : PName} {τ : Ty} {ē : List Effect} (hp : p ∈ Θ)
    {tk : Ty} (hk : tk = .arrow .bot ē τ) (hPnk : Network.pnTy tk ⊆ Θ) :
    ∀ (brs before : List (BrLabel × Proc)),
      (∀ l P, (l, P) ∈ brs → Network.TypedN FSig D Θ (tk :: .bot :: Γ₁ ++ τ₂ :: Γ) P τ ē) →
      (∀ l P, (l, P) ∈ before → Network.TypedN FSig D Θ (tk :: .bot :: Γ₁ ++ Γ) P τ ē) →
      (∀ l P, (l, P) ∈ brs →
        ProphecyProcRedStar FSig D Θ (tk :: .bot :: Γ₁ ++ Γ) τ ē
          (substProc (Γ₁.length + 2) v P) (substProc (Γ₁.length + 2) v' P)) →
      ProphecyProcRedStar FSig D Θ (Γ₁ ++ Γ) τ ē
        (.mu tk (.offer p (before ++ Network.substBrs (Γ₁.length + 2) v brs)))
        (.mu tk (.offer p (before ++ Network.substBrs (Γ₁.length + 2) v' brs)))
  | [], before, _, _, _ => by simp only [Network.substBrs]; exact .refl _
  | (l, b) :: rest, before, hBrs, hBefore, hIH => by
      have hTail : ∀ (w : Network.Val), Network.TypedN FSig D Θ Γ (.val w) τ₂ [] →
          ∀ l' P', (l', P') ∈ Network.substBrs (Γ₁.length + 2) w rest →
            Network.TypedN FSig D Θ (tk :: .bot :: Γ₁ ++ Γ) P' τ ē := by
        intro w hw l' P' hmem
        rw [Network.substBrs_eq_map, List.mem_map] at hmem
        obtain ⟨c, hc, hEq⟩ := hmem
        obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hEq
        simpa using Network.TypedN.subst_general FSig D Θ (tk :: .bot :: Γ₁) Γ c.2 w
          τ τ₂ ē [] (hBrs c.1 c.2 (List.mem_cons_of_mem _ hc)) hw
      have hHead' : Network.TypedN FSig D Θ (tk :: .bot :: Γ₁ ++ Γ)
          (substProc (Γ₁.length + 2) v' b) τ ē := by
        simpa using Network.TypedN.subst_general FSig D Θ (tk :: .bot :: Γ₁) Γ b v'
          τ τ₂ ē [] (hBrs l b (by simp)) hv'
      have head := ProphecyProcRedStar.under hWFF hWFD
        (O := .mu tk p before l .hole (Network.substBrs (Γ₁.length + 2) v rest))
        (.mu (Γ₁ ++ Γ) tk p before _ l .hole τ τ ē ē hk hPnk hp
            (by
              intro l' P' hmem
              rcases List.mem_append.mp hmem with h1 | h2
              · exact hBefore l' P' h1
              · exact hTail v hv l' P' h2)
            (.hole _ τ ē))
        (by simpa [Network.Context.tyCtx] using hIH l b (by simp))
      have tail := sub_prophecy_brs_mu hWFF hWFD hv hv' hp hk hPnk rest
        (before ++ [(l, substProc (Γ₁.length + 2) v' b)])
        (fun l' P' hmem => hBrs l' P' (List.mem_cons_of_mem _ hmem))
        (by
          intro l' P' hmem
          rcases List.mem_append.mp hmem with h1 | h2
          · exact hBefore l' P' h1
          · simp only [List.mem_singleton, Prod.mk.injEq] at h2
            obtain ⟨-, rfl⟩ := h2
            exact hHead')
        (fun l' P' hmem => hIH l' P' (List.mem_cons_of_mem _ hmem))
      simp only [Network.Context.fill, List.append_assoc, List.singleton_append] at head tail
      simp only [Network.substBrs]
      exact ProphecyProcRedStar.append head tail

theorem sub_prophecy_aux
    (hWFF : Network.WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ₁ Γ : TyCtx} {v v' : Network.Val} {τ₂ : Ty}
    (hv : Network.TypedN FSig D Θ Γ (.val v) τ₂ [])
    (hRed : ProphecyProcRed FSig D Θ Γ τ₂ [] (.val v) (.val v'))
    {P : Proc} {τ : Ty} {ē : List Effect}
    (hP : Network.TypedN FSig D Θ (Γ₁ ++ τ₂ :: Γ) P τ ē) :
    ProphecyProcRedStar FSig D Θ (Γ₁ ++ Γ) τ ē
      (substProc Γ₁.length v P) (substProc Γ₁.length v' P) ∧
    -- an offer's branches, one by one (what the `μ` case needs: its congruence only
    -- reaches into branches)
    ∀ q brs, P = .offer q brs → ∀ l b, (l, b) ∈ brs →
      ProphecyProcRedStar FSig D Θ (Γ₁ ++ Γ) τ ē
        (substProc Γ₁.length v b) (substProc Γ₁.length v' b) := by
  -- `v'` is well typed too — this is where `sub_prophecy` needs preservation.
  have hv' : Network.TypedN FSig D Θ Γ (.val v') τ₂ [] :=
    preservation_prophecy _ _ hWFF hWFD hRed
  generalize hΓ : Γ₁ ++ τ₂ :: Γ = Γ' at hP
  induction hP generalizing Γ₁ with
  | bot Γ' => refine ⟨?_, fun _ _ hEqO => by cases hEqO⟩; simp only [substProc, substVal]; exact .refl _
  | const Γ' c => refine ⟨?_, fun _ _ hEqO => by cases hEqO⟩; simp only [substProc, substVal]; exact .refl _
  | send Γ' q t hq hPn => refine ⟨?_, fun _ _ hEqO => by cases hEqO⟩; simp only [substProc, substVal]; exact .refl _
  | recv Γ' q t hq hPn => refine ⟨?_, fun _ _ hEqO => by cases hEqO⟩; simp only [substProc, substVal]; exact .refl _
  | raise Γ' sig eff P0 hSig hName hLen hNodup hPs hP0 ihP0 =>
      refine ⟨?_, fun _ _ hEqO => by cases hEqO⟩
      subst hΓ
      simp only [substProc]
      have hWFsig := hWFF.2 sig hSig
      have hPnRet : Network.pnTy (Network.substPNamesTy sig.params eff.params sig.retType) ⊆ Θ :=
        (Network.procsub_in_ty sig.params eff.params sig.retType hLen.symm
          hWFsig.2.2).trans hPs
      have hPnEff : Network.pnEffSet [eff] ⊆ Θ := by
        simpa [Network.pnEffSet, Network.pnEff] using hPs
      exact ProphecyProcRedStar.under hWFF hWFD (O := .frame (Network.Frame.raise eff) .hole)
        (.frame (Γ₁ ++ Γ) (Network.Frame.raise eff) .hole _ _ _ _ _ _
          (.hole _ _ _)
          (Network.TypedEC.raise [] _ _ sig eff hSig hName hLen hNodup hPs
            (Network.TypedEC.empty _ _ hPnRet hPnEff)))
        (ihP0 rfl).1
  | call Γ' f ps qs t ē' body _ _ _ _ => refine ⟨?_, fun _ _ hEqO => by cases hEqO⟩; simp only [substProc]; exact .refl _
  | var Γ' x t hLookup hPn =>
      refine ⟨?_, fun _ _ hEqO => by cases hEqO⟩
      subst hΓ
      simp only [substProc, substVal]
      by_cases hx : x = Γ₁.length
      · -- the substituted slot: this is the only place `hRed` is used, and it
        -- must hold at every shift because the hole sits under `Γ₁` binders.
        subst hx
        have hτ : t = τ₂ := by
          rw [List.getElem?_append_right (le_refl _)] at hLookup
          exact (by simpa using hLookup : τ₂ = t).symm
        subst hτ
        simp only [beq_self_eq_true, if_true]
        have := prophecyProcRed_shift (Γ₁ := []) (Δ := Γ₁) (Γ := Γ) hWFD hRed
        simpa [Network.shiftProc] using ProphecyProcRedStar.single this
      · have hne : (x == Γ₁.length) = false := by simpa using hx
        simp only [hne, Bool.false_eq_true, if_false]
        exact .refl _
  | abs Γ' ta ta' ēa body hBody hPn ih =>
      refine ⟨?_, fun _ _ hEqO => by cases hEqO⟩
      subst hΓ
      simp only [substProc, substVal]
      exact ProphecyProcRedStar.under hWFF hWFD (O := .lam ta .hole)
        (.lam (Γ₁ ++ Γ) ta ta' ēa .hole ta' ēa (.hole _ ta' ēa) hPn)
        (ih (Γ₁ := ta :: Γ₁) rfl).1
  | app Γ' P1 P2 ta ta' ēa h1 h2 ih1 ih2 =>
      refine ⟨?_, fun _ _ hEqO => by cases hEqO⟩
      subst hΓ
      simp only [substProc]
      have hP2v := Network.TypedN.subst_general FSig D Θ Γ₁ Γ P2 v ta τ₂ ēa [] h2 hv
      have hP1v' := Network.TypedN.subst_general FSig D Θ Γ₁ Γ P1 v'
        (.arrow ta ēa ta') τ₂ ēa [] h1 hv'
      have hPnArr := Network.TypedN.pn_subset_pctx FSig D hWFF hWFD Θ _ _ _ _ h1
      have hPnTa' : Network.pnTy ta' ⊆ Θ := by
        have := hPnArr.1
        simp only [Network.pnTy, Finset.union_subset_iff] at this
        exact this.1.2
      refine ProphecyProcRedStar.append
        (ProphecyProcRedStar.under hWFF hWFD
          (O := .frame (.appL (substProc Γ₁.length v P2)) .hole)
          (.frame (Γ₁ ++ Γ) _ .hole _ _ _ _ _ _ (.hole _ _ ēa)
            (.appL [] _ ta ta' ta' ēa ēa hP2v (.empty ta' ēa hPnTa' hPnArr.2)))
          (ih1 rfl).1)
        (ProphecyProcRedStar.under hWFF hWFD
          (O := .appR (substProc Γ₁.length v' P1) .hole)
          (.appR (Γ₁ ++ Γ) _ .hole ta ta ta' ēa ēa hP1v' (.hole _ ta ēa))
          (ih2 rfl).1)
  | appBot Γ' P1 P2 ēa h1 h2 ih1 ih2 =>
      refine ⟨?_, fun _ _ hEqO => by cases hEqO⟩
      subst hΓ
      simp only [substProc]
      have hP2v := Network.TypedN.subst_general FSig D Θ Γ₁ Γ P2 v .bot τ₂ ēa [] h2 hv
      have hP1v' := Network.TypedN.subst_general FSig D Θ Γ₁ Γ P1 v' .bot τ₂ ēa [] h1 hv'
      have hPnE := (Network.TypedN.pn_subset_pctx FSig D hWFF hWFD Θ _ _ _ _ h1).2
      refine ProphecyProcRedStar.append
        (ProphecyProcRedStar.under hWFF hWFD
          (O := .frame (.appL (substProc Γ₁.length v P2)) .hole)
          (.frame (Γ₁ ++ Γ) _ .hole _ _ _ _ _ _ (.hole _ _ ēa)
            (.appLBot [] _ .bot ēa ēa hP2v (.empty .bot ēa (by simp [Network.pnTy]) hPnE)))
          (ih1 rfl).1)
        (ProphecyProcRedStar.under hWFF hWFD
          (O := .appR (substProc Γ₁.length v' P1) .hole)
          (.appRBot (Γ₁ ++ Γ) _ .hole .bot ēa ēa hP1v' (.hole _ .bot ēa))
          (ih2 rfl).1)
  | ite Γ' P0 P1 P2 ta ēa h0 h1 h2 ih0 ih1 ih2 =>
      refine ⟨?_, fun _ _ hEqO => by cases hEqO⟩
      subst hΓ
      simp only [substProc]
      have hP0v' := Network.TypedN.subst_general FSig D Θ Γ₁ Γ P0 v'
        (.base "Bool") τ₂ ēa [] h0 hv'
      have hP1v := Network.TypedN.subst_general FSig D Θ Γ₁ Γ P1 v ta τ₂ ēa [] h1 hv
      have hP1v' := Network.TypedN.subst_general FSig D Θ Γ₁ Γ P1 v' ta τ₂ ēa [] h1 hv'
      have hP2v := Network.TypedN.subst_general FSig D Θ Γ₁ Γ P2 v ta τ₂ ēa [] h2 hv
      have hPnIte := Network.TypedN.pn_subset_pctx FSig D hWFF hWFD Θ _ _ _ _ h1
      refine ProphecyProcRedStar.append
        (ProphecyProcRedStar.under hWFF hWFD
          (O := .frame (.ite (substProc Γ₁.length v P1) (substProc Γ₁.length v P2)) .hole)
          (.frame (Γ₁ ++ Γ) _ .hole _ _ _ _ _ _ (.hole _ _ ēa)
            (.ite [] _ _ ta ta ēa ēa hP1v hP2v (.empty ta ēa hPnIte.1 hPnIte.2)))
          (ih0 rfl).1)
        (ProphecyProcRedStar.append
          (ProphecyProcRedStar.under hWFF hWFD
            (O := .ifThen (substProc Γ₁.length v' P0) .hole (substProc Γ₁.length v P2))
            (.ifThen (Γ₁ ++ Γ) _ _ .hole ta ta ēa ēa hP0v' hP2v (.hole _ ta ēa))
            (ih1 rfl).1)
          (ProphecyProcRedStar.under hWFF hWFD
            (O := .ifElse (substProc Γ₁.length v' P0) (substProc Γ₁.length v' P1) .hole)
            (.ifElse (Γ₁ ++ Γ) _ _ .hole ta ta ēa ēa hP0v' hP1v' (.hole _ ta ēa))
            (ih2 rfl).1))
  | choose Γ' q l P0 ta ēa hq h0 ih =>
      refine ⟨?_, fun _ _ hEqO => by cases hEqO⟩
      subst hΓ
      simp only [substProc]
      exact ProphecyProcRedStar.under hWFF hWFD (O := .degFrame (.select q l) .hole)
        (.dfSelect (Γ₁ ++ Γ) q l .hole ta ta ēa ēa hq (.hole _ ta ēa))
        (ih rfl).1
  | offer Γ' q brs ta ēa hq hNe hBrs ih =>
      subst hΓ
      refine ⟨?_, fun q' brs' hEq l b hmem => ?_⟩
      swap
      · simp only [Network.Proc.offer.injEq] at hEq
        obtain ⟨rfl, rfl⟩ := hEq
        exact (ih l b hmem rfl).1
      simp only [substProc]
      have := sub_prophecy_brs hWFF hWFD hv hv' hq brs [] hBrs (by simp)
        (fun l P hmem => (ih l P hmem rfl).1)
      simpa using this
  | fix Γ' ta ta' ēa body hBody hPn ih =>
      refine ⟨?_, fun _ _ hEqO => by cases hEqO⟩
      subst hΓ
      simp only [substProc, substVal]
      exact ProphecyProcRedStar.under hWFF hWFD (O := .fix (.arrow ta ēa ta') ta .hole)
        (.fix (Γ₁ ++ Γ) ta ta' ēa .hole ta' ēa (.hole _ ta' ēa) hPn)
        (ih (Γ₁ := ta :: .arrow ta ēa ta' :: Γ₁) rfl).1
  | handle Γ' P0 hd ta ēa sig hSig hName hLen hNodup hTx hTk hEffBody hRetBody hP0 ihEff ihRet ih0 =>
      generalize hSigPs : sig.params = qs at hLen hTx hTk
      have hΘ := Network.TypedN.handle_params_subset hWFF hWFD hP0
      refine ⟨?_, fun _ _ hEqO => by cases hEqO⟩
      subst hΓ
      cases hd with
      | mk eff tx tk be tr br =>
        simp only [Network.Handler.eff, Network.Handler.effVarTy, Network.Handler.contVarTy,
          Network.Handler.retVarTy, Network.Handler.effBody, Network.Handler.retBody] at *
        simp only [substProc, Network.substHandler]
        have hP0v' := Network.TypedN.subst_general FSig D Θ Γ₁ Γ P0 v' tr τ₂
          (eff :: ēa) [] hP0 hv'
        have hEffv := Network.TypedN.subst_general FSig D Θ (tk :: tx :: Γ₁) Γ be v
          ta τ₂ ēa [] (by simpa using hEffBody) hv
        have hEffv' := Network.TypedN.subst_general FSig D Θ (tk :: tx :: Γ₁) Γ be v'
          ta τ₂ ēa [] (by simpa using hEffBody) hv'
        have hRetv := Network.TypedN.subst_general FSig D Θ (tr :: Γ₁) Γ br v
          ta τ₂ ēa [] (by simpa using hRetBody) hv
        simp only [List.length_cons] at hEffv hEffv' hRetv
        have hPnH := Network.TypedN.pn_subset_pctx FSig D hWFF hWFD Θ _ _ _ _ hRetv
        have hPnTr := (Network.TypedN.pn_subset_pctx FSig D hWFF hWFD Θ _ _ _ _ hP0).1
        refine ProphecyProcRedStar.append
          (ProphecyProcRedStar.under hWFF hWFD
            (O := .frame (.handle (Network.Handler.mk eff tx tk
              (substProc (Γ₁.length + 2) v be) tr (substProc (Γ₁.length + 1) v br))) .hole)
            (.frame (Γ₁ ++ Γ) _ .hole _ _ _ _ _ _ (.hole _ tr (eff :: ēa))
              (.handle_qs [] _ ta ta ēa ēa qs sig hSig (by simpa) hSigPs (by simpa) (by simpa)
                (by simpa using hTx) (by simpa using hTk) (by simpa)
                (by simpa [Network.Handler.retVarTy] using hPnTr) (by simpa using hEffv)
                (by simpa using hRetv) (.empty ta ēa hPnH.1 hPnH.2)))
            (ih0 rfl).1)
          (ProphecyProcRedStar.append
            (ProphecyProcRedStar.under hWFF hWFD
              (O := .handle (substProc Γ₁.length v' P0)
                (.handler eff tx tk .hole tr (substProc (Γ₁.length + 1) v br)))
              (.handleEff_qs (Γ₁ ++ Γ) _ eff tx tk tr .hole _ ta ta ēa ēa qs sig
                hSig (by simpa) hSigPs (by simpa) (by simpa) (by simpa using hTx)
                (by simpa using hTk) (.hole _ ta ēa) (by simpa using hRetv)
                (by simpa using hP0v'))
              (ihEff (Γ₁ := tk :: tx :: Γ₁) rfl).1)
            (ProphecyProcRedStar.under hWFF hWFD
              (O := .handle (substProc Γ₁.length v' P0)
                (.return_ eff tx tk (substProc (Γ₁.length + 2) v' be) tr .hole))
              (.handleRet_qs (Γ₁ ++ Γ) _ eff tx tk tr _ .hole ta ta ēa ēa qs sig
                hSig (by simpa) hSigPs (by simpa) (by simpa) (by simpa using hTx)
                (by simpa using hTk) (by simpa using hEffv') (.hole _ ta ēa)
                (by simpa using hP0v'))
              (ihRet (Γ₁ := tr :: Γ₁) rfl).1))
  | sub Γ' P0 t1 t2 e1 e2 hInner hTySub hEffSub ih =>
      obtain ⟨h1, h2⟩ := ih hΓ
      exact ⟨ProphecyProcRedStar.sub hWFF hWFD hTySub hEffSub h1,
        fun q brs hEq l b hmem => ProphecyProcRedStar.sub hWFF hWFD hTySub hEffSub
          (h2 q brs hEq l b hmem)⟩
  | mu Γ' tk ta ēa P0 hk hPn hMB hBody ih =>
      subst hΓ
      refine ⟨?_, fun _ _ hEqO => by cases hEqO⟩
      obtain ⟨-, hBr⟩ := ih (Γ₁ := tk :: .bot :: Γ₁) rfl
      obtain ⟨q, brs, rfl⟩ | rfl : (∃ q brs, P0 = .offer q brs) ∨ P0 = .val .bot := by
        match P0, hMB with
        | .val .bot, _ => exact .inr rfl
        | .offer q brs, _ => exact .inl ⟨q, brs, rfl⟩
      · obtain ⟨hq, -, hBrs⟩ := Network.TypedN.inv_offer FSig D Θ _ q brs ta ēa hBody
        simp only [substProc]
        have := sub_prophecy_brs_mu hWFF hWFD hv hv' hq hk hPn brs [] hBrs (by simp)
          (fun l b hmem => by simpa using hBr q brs rfl l b hmem)
        simpa using this
      · simp only [substProc, substVal]; exact .refl _

/-- `lem:sub-prophecy`. -/
lemma sub_prophecy
    (hWFF : Network.WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ₁ Γ : TyCtx} {v v' : Network.Val} {τ₂ : Ty}
    (hv : Network.TypedN FSig D Θ Γ (.val v) τ₂ [])
    (hRed : ProphecyProcRed FSig D Θ Γ τ₂ [] (.val v) (.val v'))
    {P : Proc} {τ : Ty} {ē : List Effect}
    (hP : Network.TypedN FSig D Θ (Γ₁ ++ τ₂ :: Γ) P τ ē) :
    ProphecyProcRedStar FSig D Θ (Γ₁ ++ Γ) τ ē
      (substProc Γ₁.length v P) (substProc Γ₁.length v' P) :=
  (sub_prophecy_aux hWFF hWFD hv hRed hP).1

end Choreff

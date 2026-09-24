import Choreff.Projection.Properties

/-!
# A counterexample to projection soundness (type slack in a `let`)

**Status on branch `derivation-bisim`: resolved** by annotation-free blocking
(`com_first` below).  The second counterexample (early `return`) still stands.

    M  =  let x : (Bool@r →_{[p]} Bool@r) = M₁ in com_{p,s} (true@p)
    M₁ =  if_r (com_{q,r} (true@q)) then (λy:Bool@r. y) else (λy:Bool@r. y)

`p` occurs in the annotation `Bool@r →_{[p]} Bool@r` only through its participant
list (the same slack as `BotSlack.lean`; an effect row `[E(p)]` would do too), and
nowhere in `M₁`.  So:

* the choreography blocks `p` on the `let`: `step_p(let x:T = M₁ in •)` needs
  `p ∉ pn(T) ∪ pn(M₁)`, and `p ∈ pn(T)`.  Every step of `M` is `com_{q,r}`
  (`only_step`); in particular `com_{p,s}` cannot fire first;
* the projection treats `p` as a participant of the `let` (`letIn_in`, since
  `p ∈ pn(T)`), but `⟦M₁⟧_p = ⊥`, so `p` β-reduces immediately (a `τ`), and is then
  at `send_s true`; `s` is at `recv_p ⊥` (`letIn_obs`).

So the network can perform `com_{p,s}` before `com_{q,r}`, which the choreography
cannot: `⟦M⟧` and `M` are not weakly bisimilar, whatever the relation.
-/

namespace Choreff.SlackSoundness

open Choreo (TypedC ChoreoStep EvalCtx)

abbrev p : PName := "p"
abbrev q : PName := "q"
abbrev r : PName := "r"
abbrev s : PName := "s"

abbrev Br : Choreo.Ty := .baseat "Bool" r
abbrev Tt : Choreo.Ty := .arrow Br [p] [] Br          -- `p` only as slack
abbrev lamR : Choreo.Val := .lam Br (.val (.var 0))
abbrev cond : Choreo.Choreo := .app (.com q r) (.val (.const (.bool true) q))
abbrev M₁ : Choreo.Choreo := .ite r cond (.val lamR) (.val lamR)
abbrev Mb : Choreo.Choreo := .app (.com p s) (.val (.const (.bool true) p))
abbrev M : Choreo.Choreo := .letIn Tt M₁ Mb

abbrev F : List Choreo.CEffSig := []
abbrev D : List Choreo.CProcDef := []
abbrev Θ : Choreo.PCtx := {p, q, r, s}

theorem hWFF : Choreo.WFEffSigs F := by simp [Choreo.WFEffSigs]
theorem hWFD : Choreo.WFProcDefs F D := by simp [Choreo.WFProcDefs]

-- ─── `M` is well typed ───────────────────────────────────────────────────────

theorem typed_lamR : TypedC F D Θ [] (.val lamR) Tt [] :=
  .abs Θ [] Br Br [p] [] _
    (.var _ _ 0 Br rfl (by simp [Choreo.pnTy]))
    (by simp [Choreo.TyEffNodup]) (by simp [Choreo.pnTy, Choreo.pnEffRow])

theorem typed_cond : TypedC F D Θ [] cond (.baseat "Bool" r) [] :=
  .app Θ [] _ _ (.baseat "Bool" q) (.baseat "Bool" r) [] []
    (.com Θ [] q r "Bool" (by decide) (by decide))
    (.const Θ [] (.bool true) q (by decide))

theorem typed_M : TypedC F D Θ [] M (.baseat "Bool" s) [] :=
  .letIn Θ [] Tt _ M₁ Mb [] (by simp [Choreo.pnTy, Choreo.pnEffRow])
    (.ite Θ [] cond _ _ r Tt [] (by decide) typed_cond typed_lamR typed_lamR)
    (.app Θ [Tt] _ _ (.baseat "Bool" p) (.baseat "Bool" s) [] []
      (.com Θ [Tt] p s "Bool" (by decide) (by decide))
      (.const Θ [Tt] (.bool true) p (by decide)))

-- ─── the projections at `p` and `s` ──────────────────────────────────────────

abbrev sendP : Network.Proc := .app (.val (.send s)) (.val (.const (.bool true)))
abbrev recvS : Network.Proc := .app (.val (.recv p)) (.val .bot)

theorem proj_M_p :
    ProjChoreo F D hWFF hWFD p [] M (.app (.val (.lam (projTy Tt p) sendP)) (.val .bot)) := by
  have hlam : ProjChoreo F D hWFF hWFD p [] (.val lamR) (.val .bot) :=
    .val _ _ _ (.lam_bot [] Br _ (.val .bot)
      (by simp [Choreo.pnTy, Choreo.pnChoreo, Choreo.pnVal]; decide)
      (.val _ _ _ (.var_bot _ 0 rfl (by simp [Choreo.pnTy]; decide))))
  refine .letIn_in [] Tt M₁ Mb (.val .bot) sendP
    (Or.inl (by simp [Choreo.pnTy, Choreo.pnEffRow])) ?_ ?_
  · exact .ite_obs_out [] cond _ _ (.val .bot) (.val .bot) (.val .bot)
      (by simp [Choreo.pnChoreo, Choreo.pnVal]; decide) r (by decide) hlam hlam .merge_bot
  · exact .app_in [Tt] (.com p s) _ (.send s) _
      (Or.inl (by simp [Choreo.pnVal])) (.com_send [Tt] s (by decide))
      (.val _ _ _ (.const_in [Tt] (.bool true)))

theorem proj_M_s : ProjChoreo F D hWFF hWFD s [] M recvS := by
  refine .letIn_obs [] Tt M₁ Mb recvS
    (by simp [Choreo.pnTy, Choreo.pnChoreo, Choreo.pnVal, Choreo.pnEffRow]; decide) ?_
  simp only [Network.shiftProc, Network.shiftVal]
  exact .app_in [Tt] (.com p s) _ (.recv p) _
    (Or.inl (by simp [Choreo.pnVal])) (.com_recv [Tt] p (by decide))
    (.val _ _ _ (.const_bot [Tt] p (.bool true) (by decide)))

-- ─── …which step: a τ at `p`, then `com_{p,s}` ──────────────────────────────

theorem p_tau :
    Network.ProcRed [] [] (.app (.val (.lam (projTy Tt p) sendP)) (.val .bot)) .silent sendP := by
  simpa [Network.substProc, Network.substVal] using
    Network.ProcRed.pApp (F := []) (D := []) (projTy Tt p) sendP .bot

theorem p_send : Network.ProcRed [] [] sendP (.sendL s (.bool true)) (.val .bot) :=
  .send s _

theorem s_recv :
    Network.ProcRed [] [] recvS (.recvL p (.bool true)) (.val (.const (.bool true))) :=
  .recv p _

-- ─── resolved (branch `derivation-bisim`): the choreography can do `com_{p,s}` ───
--
-- With annotation-free blocking (`AnsCtx.blk`), `let x:T = M₁ in •` no longer blocks
-- `p ∈ pn(T) \ pn(M₁)`, so `com_{p,s}` fires first, as in the network.  (What used to
-- be `only_step` — "every step of `M` is `com_{q,r}`" — is now false.)

theorem com_first : ChoreoStep F D [] M (.com p s) (.letIn Tt M₁ (.val (.const (.bool true) s))) := by
  have hp : p ∉ Choreo.AnsCtx.blk [] (.letA Tt M₁) := by
    simp [Choreo.AnsCtx.blk, Choreo.pnChoreo, Choreo.pnVal, Choreo.pnTy]; decide
  have hs : s ∉ Choreo.AnsCtx.blk [] (.letA Tt M₁) := by
    simp [Choreo.AnsCtx.blk, Choreo.pnChoreo, Choreo.pnVal, Choreo.pnTy]; decide
  exact .com p s (.ans (.letA Tt M₁) .nil) _ _ (.com p s _)
    (.ans _ _ _ _ hp (.hole _ _)) (.ans _ _ _ _ hs (.hole _ _))

theorem fill_eq_val {ctx : EvalCtx} {m : Choreo.Choreo} {v : Choreo.Val}
    (h : ctx.fill m = .val v) : ctx = .nil ∧ m = .val v := by
  cases ctx with
  | nil => exact ⟨rfl, h⟩
  | frame f rest => cases f <;> simp [EvalCtx.fill, Choreo.Frame.fill] at h
  | ans a rest => cases a <;> simp [EvalCtx.fill, Choreo.AnsCtx.fill] at h


-- ═══ A second counterexample, without slack: an early `return` ══════════════
--
--     M  =  handle (com_{p,q} (true@p)) with H
--     H  =  { E(p,q,r) ↦ λ(x,k). select_{r,s} eff ()@s,
--             return   ↦ λ x.  select_{r,s} ret ()@s }
--
-- The choreography's only step is `com_{p,q}`: the handler returns only once the
-- body is a value.  But `r`, a handler participant with no part in the body,
-- projects to `handle ⊥ with ⟦H⟧_r`, which returns at once and selects `ret`
-- towards `s`; `s`, an observer (out of scope), projects to `fix … ⊥`, which
-- unrolls to the merged offer `&_r {eff, ret}`.  So the network can perform
-- `select_{r,s} ret` before `com_{p,q}`.

namespace Early

abbrev sigE : Choreo.CEffSig := ⟨"E", ["a", "b", "c"], .baseat "Unit" "a", .baseat "Unit" "a"⟩
abbrev F : List Choreo.CEffSig := [sigE]
abbrev effE : Effect := ⟨"E", [p, q, r]⟩
abbrev Up : Choreo.Ty := .baseat "Unit" p
abbrev Us : Choreo.Ty := .baseat "Unit" s
abbrev tk : Choreo.Ty := .arrow Up [p, q, r] [] Us
abbrev tr : Choreo.Ty := .baseat "Bool" q
abbrev effB : Choreo.Choreo := .select r s "eff" (.val (.const .unit s))
abbrev retB : Choreo.Choreo := .select r s "ret" (.val (.const .unit s))
abbrev H : Choreo.CHandler := .mk effE Up tk effB tr retB
abbrev body : Choreo.Choreo := .app (.com p q) (.val (.const (.bool true) p))
abbrev M : Choreo.Choreo := .handle body H

theorem hWFF : Choreo.WFEffSigs F := by
  simp [Choreo.WFEffSigs, Choreo.WFEffSig, Choreo.pnTy, Choreo.TyEffNodup]
theorem hWFD : Choreo.WFProcDefs F D := by simp [Choreo.WFProcDefs]

@[local simp] theorem ne_pq : (p : PName) ≠ q := by decide
@[local simp] theorem ne_pr : (p : PName) ≠ r := by decide
@[local simp] theorem ne_ps : (p : PName) ≠ s := by decide
@[local simp] theorem ne_qp : (q : PName) ≠ p := by decide
@[local simp] theorem ne_qr : (q : PName) ≠ r := by decide
@[local simp] theorem ne_qs : (q : PName) ≠ s := by decide
@[local simp] theorem ne_rp : (r : PName) ≠ p := by decide
@[local simp] theorem ne_rq : (r : PName) ≠ q := by decide
@[local simp] theorem ne_rs : (r : PName) ≠ s := by decide
@[local simp] theorem ne_sp : (s : PName) ≠ p := by decide
@[local simp] theorem ne_sq : (s : PName) ≠ q := by decide
@[local simp] theorem ne_sr : (s : PName) ≠ r := by decide

-- unfolding the handler's fields, for `simp`/`decide`
attribute [local simp] Choreo.CHandler.eff Choreo.CHandler.effVarTy Choreo.CHandler.contVarTy
  Choreo.CHandler.retVarTy Choreo.CHandler.effBody Choreo.CHandler.retBody

theorem typed_M : TypedC F D Θ [] M Us [] := by
  refine .handle Θ [] body H Us [] ["a", "b", "c"] [p, q, r] sigE (by simp) rfl rfl rfl
    (by simp) rfl rfl (by simp [Choreo.pnTy, Choreo.pnEffRow]; decide)
    (by simp [Choreo.pnTy, Choreo.pnEffRow]; decide) ?_ ?_ ?_
  · exact .sel _ _ r s "eff" _ Us [] (by simp [Choreo.pnTy, Choreo.pnEffRow])
      (by simp [Choreo.pnTy, Choreo.pnEffRow])
      (.const _ _ .unit s (by simp [Choreo.pnTy, Choreo.pnEffRow]))
  · exact .sel _ _ r s "ret" _ Us [] (by simp [Choreo.pnTy, Choreo.pnEffRow])
      (by simp [Choreo.pnTy, Choreo.pnEffRow])
      (.const _ _ .unit s (by simp [Choreo.pnTy, Choreo.pnEffRow]))
  · refine .sub _ [] body tr tr [] [effE] ?_ (.baseat "Bool" q (by simp)) ?_
    · exact .app _ [] _ _ (.baseat "Bool" p) tr [] []
        (.com _ [] p q "Bool" (by simp) (by simp)) (.const _ [] (.bool true) p (by simp))
    · exact ⟨by simp [Choreo.pnEffRow, Choreo.pnEff], by simp,
        by simp [Choreo.EffRowNodup]⟩

-- ─── `r`: returns at once, then selects `ret` towards `s` ───────────────────

abbrev effE' : Effect := ⟨"E" ++ "_" ++ toString 2, [p, q]⟩
abbrev selEff : Network.Proc := .select s "eff" (.val .bot)
abbrev selRet : Network.Proc := .select s "ret" (.val .bot)
abbrev nhR : Network.Handler :=
  .mk effE' (projTy Up r) (projTy tk r) selEff (projTy tr r) selRet

theorem proj_M_r : ProjChoreo F D hWFF hWFD r [] M (.handle (.val .bot) nhR) := by
  refine .handle_in [] body H _ nhR (by simp) ?_ ?_
  · exact .app_bot [] _ _ .bot (.val .bot) (by simp [Choreo.pnVal, Choreo.pnChoreo])
      (.com_bot [] p q (by simp) (by simp)) (.val _ _ _ (.const_bot [] p _ (by simp)))
  · refine .mk [] effE Up tk tr effB retB effE' selEff selRet (by rfl) ?_ ?_
    · exact .select_sender _ s "eff" _ _ (by simp) (.val _ _ _ (.const_bot _ s .unit (by simp)))
    · exact .select_sender _ s "ret" _ _ (by simp) (.val _ _ _ (.const_bot _ s .unit (by simp)))

theorem r_return :
    Network.ProcRed (projCEffSigs F) [] (.handle (.val .bot) nhR) .silent selRet := by
  simpa [Network.substProc, Network.substVal] using
    Network.ProcRed.pReturn (F := projCEffSigs F) (D := []) nhR .bot

theorem r_select : Network.ProcRed (projCEffSigs F) [] selRet (.selectL s "ret") (.val .bot) :=
  .choice s "ret" _

-- ─── `s`: unrolls its handler projection and waits on `&_r {eff, ret}` ──────

abbrev offEff : Network.Proc := .offer r [("eff", .val (.const .unit))]
abbrev offRet : Network.Proc := .offer r [("ret", .val (.const .unit))]
abbrev merged : Network.Proc := .offer r [("eff", .val (.const .unit)), ("ret", .val (.const .unit))]
abbrev fixS : Network.Val :=
  .fix (projTy tk s) (projTy tr s)
    (.app (.val (.lam (projTy tk s) merged))
      (.val (.lam (projTy Up s) (.app (.val (.var 2)) (.val .bot)))))

theorem proj_M_s : ProjChoreo F D hWFF hWFD s [] M (.app (.val fixS) (.val .bot)) := by
  refine .handle_handler [] body H _ fixS (by simp)
    (by simp [Choreo.pnChoreo, Choreo.pnCHandler, Choreo.pnVal, Choreo.pnTy, Choreo.pnEffRow,
      Choreo.pnEff]) ?_ ?_
  · exact .app_bot [] _ _ .bot (.val .bot) (by simp [Choreo.pnVal, Choreo.pnChoreo])
      (.com_bot [] p q (by simp) (by simp)) (.val _ _ _ (.const_bot [] p _ (by simp)))
  · refine .mk [] effE Up tk tr effB retB offEff offRet merged ?_ ?_ ?_
    · exact .select_receiver _ r "eff" _ _ (by simp) (.val _ _ _ (.const_in _ .unit))
    · exact .select_receiver _ r "ret" _ _ (by simp) (.val _ _ _ (.const_in _ .unit))
    · simpa [Network.shiftProc, Network.shiftBrs, Network.shiftVal] using
        MergeProc.merge_offer [("eff", .val (.const .unit))] [("ret", .val (.const .unit))] r
          (by simp) (by simp) (by decide)

theorem s_unroll : ∃ X, Network.ProcRed (projCEffSigs F) [] (.app (.val fixS) (.val .bot)) .silent X ∧
    Network.ProcRed (projCEffSigs F) [] X .silent merged := by
  refine ⟨_, .pFix _ _ _ _, ?_⟩
  simp only [Network.substProc, Network.substVal, Network.substBrs]
  simpa [Network.substProc, Network.substVal, Network.substBrs] using
    Network.ProcRed.pApp (F := projCEffSigs F) (D := []) (projTy tk s) merged _

theorem s_offer : Network.ProcRed (projCEffSigs F) [] merged (.offerL r "ret") (.val (.const .unit)) :=
  .offer r "ret" _ _ (by simp)

-- ─── the choreography can only do `com_{p,q}` ───────────────────────────────

theorem decomp {ctx : EvalCtx} {m : Choreo.Choreo} (h : ctx.fill m = M) :
    m = M ∨ m = body ∨ m = .val (.const (.bool true) p) := by
  rcases ctx with _ | ⟨f, rest⟩ | ⟨a, rest⟩
  · exact Or.inl h
  · cases f <;> simp only [EvalCtx.fill, Choreo.Frame.fill, Choreo.Choreo.handle.injEq,
      reduceCtorEq] at h
    obtain ⟨h1, -⟩ := h
    rcases rest with _ | ⟨f', rest'⟩ | ⟨a', rest'⟩
    · exact Or.inr (Or.inl h1)
    · cases f' <;> simp only [EvalCtx.fill, Choreo.Frame.fill, Choreo.Choreo.app.injEq,
        reduceCtorEq] at h1
      exact Or.inr (Or.inr (fill_eq_val h1.2).2)
    · cases a' <;> simp [EvalCtx.fill, Choreo.AnsCtx.fill] at h1
  · cases a <;> simp [EvalCtx.fill, Choreo.AnsCtx.fill] at h

/-- The body contains no `raise`, so the `handle` rule cannot fire. -/
theorem body_ne_raise {ctx : EvalCtx} {e : Effect} {v : Choreo.Val} :
    ctx.fill (.raise e v) ≠ body := by
  intro h
  rcases ctx with _ | ⟨f, rest⟩ | ⟨a, rest⟩
  · simp [EvalCtx.fill] at h
  · cases f <;> simp only [EvalCtx.fill, Choreo.Frame.fill, Choreo.Choreo.app.injEq,
      reduceCtorEq] at h
    have := (fill_eq_val h.2).2
    simp at this
  · cases a <;> simp [EvalCtx.fill, Choreo.AnsCtx.fill] at h

/-- **With the (return-early) rule the choreography can now match `r`'s early
return.**  `r` is a handler participant with no part in the body, so the handler
can never fire for it; the rule turns the `handle` into a `let`, and `r`'s
projection of that `let` is exactly `⟦retBody⟧_r` — the process `ProcRed.pReturn`
produces (`r_return` above). -/
theorem early_step :
    ChoreoStep F D [] M .tau (.letIn H.retVarTy body H.retBody) := by
  have hr : r ∈ H.eff.params.toFinset \ Choreo.pnChoreo ([] : Choreo.TyCtx) body := by
    simp [Choreo.pnChoreo, Choreo.pnVal]
  exact ChoreoStep.tau r _ EvalCtx.nil _ _
    (Choreo.ChoreoRed.retEarly H body (by simp [Choreo.pnChoreo, Choreo.pnVal]; decide)
      (by
        intro s hs hns hty
        -- `H.retVarTy = Bool@q`, and `q` is in the body
        simp only [Choreo.CHandler.retVarTy, Choreo.pnTy, Finset.mem_singleton] at hty
        subst hty
        exact hns (by simp [Choreo.pnChoreo, Choreo.pnVal]))) hr
    (Choreo.Steppable.hole r [])

/-- The remaining gap (see `DERIVATION_BISIM.md`, stage 5): after the early
return, the *present* handler participants `p`, `q` project the peeled `let` to
`(λx. ⟦retBody⟧) ⟦body⟧`, while their network processes are still
`handle ⟦body⟧ with ⟦H⟧`.  Bridging those needs a prophecy rule
"an inert handler is its return clause". -/
theorem present_projection_differs :
    ∃ (P : Network.Proc) (nh : Network.Handler),
      ProjChoreo F D hWFF hWFD q [] M (.handle P nh) := by
  have hbody : ProjChoreo F D hWFF hWFD q [] body
      (.app (.val (.recv p)) (.val .bot)) :=
    .app_in [] _ _ _ _ (by simp [Choreo.pnVal])
      (.com_recv [] p (by simp)) (.val _ _ _ (.const_bot [] p _ (by simp)))
  have hh : ProjHandlerInScope F D hWFF hWFD q [] H
      (.mk ⟨"E" ++ "_" ++ toString 1, [p, r]⟩ (projTy Up q) (projTy tk q) (.val .bot)
        (projTy tr q) (.val .bot)) :=
    .mk [] effE Up tk tr effB retB _ _ _ (by rfl)
      (.select_obs _ r s "eff" _ _ (by simp) (by simp)
        (.val _ _ _ (.const_bot _ s .unit (by simp))))
      (.select_obs _ r s "ret" _ _ (by simp) (by simp)
        (.val _ _ _ (.const_bot _ s .unit (by simp))))
  exact ⟨_, _, .handle_in [] body H _ _ (by simp) hbody hh⟩

end Early

end Choreff.SlackSoundness

import Choreff.Choreo.Semantics
import Choreff.Choreo.Typing
import Choreff.Choreo.Properties
import Choreff.Network.Semantics
import Choreff.Network.Typing
import Choreff.Network.Properties
import Choreff.Projection.Properties
import Choreff.Prophecy.Defs
import Choreff.Prophecy.Ctx

-- Substitution lemmas for the prophecy relation.
--
-- Corresponds to `lem:prophecy-sub`, `lem:raise-prophecy`,
-- `lem:raise-prophecy-converse` and `lem:sub-prophecy` of the appendix.
--
-- The appendix states all four with named variables, so each proof spends most
-- of its length on "x = the binder / x ≠ the binder" splits.  Under de Bruijn
-- those splits are exactly the index bookkeeping in `DegenerateCtx.depth`
-- (Prophecy/Ctx.lean), so the structure here is instead:
--
--   prophecy_sub   =  DegenerateCtx.subst_fill  +  prophecyRed_subst
--   sub_prophecy   =  induction on P  +  ProphecyProcRed.under  +  shift stability

namespace Choreff

open Choreo (Choreo ChoreoRed ChoreoNormRed pnChoreo pnVal pnTy)
open Network (Proc TypedN pnTy pnProc pnVal pnBranches pnHandler EffSig ProcDef WFProcDefs WFEffSigs)
open Prophecy (DegenerateCtx DegenerateFrame DegenerateHdlCtx ProphecyRed ProphecyProcRed ProphecyProcRedStar)

namespace Network

-- ─── Closedness ──────────────────────────────────────────────────────────────
--
-- The appendix's "closed" side conditions.  Phrased as shift-invariance rather
-- than as a free-variable predicate, which is what the proofs actually consume
-- (and what `lem_typed_shiftfree_proc` already supplies for `WFProcDefs`
-- bodies).

def ClosedVal (v : Val) : Prop := ∀ c n, shiftVal c n v = v

def ClosedProc (P : Proc) : Prop := ∀ c n, shiftProc c n P = P

theorem ClosedProc.of_typed_nil {F : List EffSig} {D : List ProcDef}
    {Θ : PCtx} {P : Proc} {τ : Ty} {ē : List Effect}
    (h : TypedN F D Θ [] P τ ē) : ClosedProc P :=
  fun c n => lem_typed_shiftfree_proc h c n (Nat.zero_le c)

-- ─── `substBrs` is a map ─────────────────────────────────────────────────────

theorem substBrs_eq_map (i : Nat) (v : Val) :
    ∀ brs : List (BrLabel × Proc),
      substBrs i v brs = brs.map (fun b => (b.1, substProc i v b.2))
  | []            => rfl
  | (l, b) :: rest => by simp [substBrs, substBrs_eq_map i v rest]

theorem shiftBrs_eq_map (c d : Nat) :
    ∀ brs : List (BrLabel × Proc),
      shiftBrs c d brs = brs.map (fun b => (b.1, shiftProc c d b.2))
  | []             => rfl
  | (l, b) :: rest => by simp [shiftBrs, shiftBrs_eq_map c d rest]

-- ─── ProcRed is preserved under substProc (silent steps only) ────────────────
--
-- The `substProc` counterpart of `ProcRed_shift` (Network/Properties.lean).
-- Like it, `pDef` needs `WFProcDefs` to know the called body is closed.
theorem ProcRed_subst {F : List EffSig} {D : List ProcDef} (hWFD : WFProcDefs F D)
    (i : Nat) (v : Val) {P Q : Proc}
    (h : ProcRed F D P .silent Q) :
    ProcRed F D (substProc i v P) .silent (substProc i v Q) := by
  sorry

end Network

open Network (substProc substVal ClosedVal ClosedProc)

-- ─── lem:prophecy-sub ────────────────────────────────────────────────────────

-- One prophecy notion of reduction, under a substitution.
--
-- NOTE (`commute` case): the `Commute2` side condition is *not* stable under
-- substitution, so this is currently unprovable as stated.  The condition is
--   ¬(∃ h, ℱ = handle h ∧ h.eff.params ⊆ pn(ℬ))
-- and `pn` can only grow under substitution (a variable has `pn = ∅`, the value
-- put in its place need not).  Concretely, with `h.eff.params = ["a"]` and
-- `ℬ = (λ _:α. •) #0` we have `pn(ℬ) = ∅`, so the step fires; substituting
-- `#0 := send_a` makes `pn(ℬ) = {a} ⊇ ["a"]`, and the substituted step is
-- blocked.  Parked pending a revision of `ProphecyRed.commute`.
theorem prophecyRed_subst {F : List Network.EffSig} {D : List Network.ProcDef}
    (hWFD : WFProcDefs F D) (i : ℕ) (v : Network.Val) {R R' : Proc}
    (hStep : ProphecyRed F D R R') :
    ProphecyRed F D (substProc i v R) (substProc i v R') := by
  cases hStep with
  | compute R R' hRed =>
      exact .compute _ _ (Network.ProcRed_subst hWFD i v hRed)
  | prune q brs brs' hSub =>
      simp only [substProc]
      refine .prune q _ _ ?_
      rw [Network.substBrs_eq_map, Network.substBrs_eq_map]
      exact List.map_subset _ hSub
  | commute Fr B R hNotHandle =>
      sorry
  | bottom R =>
      simp only [substProc, substVal]
      exact .bottom _

lemma prophecy_sub {F : List Network.EffSig} {D : List Network.ProcDef}
    (hWFD : WFProcDefs F D)
    (hRed : ProphecyProcRed F D P P') (v : Network.Val) (i : ℕ) :
    ProphecyProcRed F D (substProc i v P) (substProc i v P') := by
  cases hRed with
  | step R R' O hStep =>
      rw [DegenerateCtx.subst_fill, DegenerateCtx.subst_fill]
      exact .step _ _ (O.subst i v) (prophecyRed_subst hWFD _ v hStep)

-- ─── lem:raise-prophecy ──────────────────────────────────────────────────────

-- Fixed relative to the previous statement: the final clause quantified over a
-- fresh `P'` but filled `ctx` with the unrelated auto-bound `P`.  This is the
-- appendix's `ℰ[y] ⇝* ℰ'[y] for any y ∉ bv(ℰ)`; the `bv` side condition has no
-- de Bruijn counterpart here because every case leaves the hole at the same
-- binder depth in `ℰ` and `ℰ'`.
lemma raise_prophecy {F : List Network.EffSig} {D : List Network.ProcDef}
    (ctx : Network.EvalCtx) (eff : Effect) (v : Network.Val)
    (hNotBound : eff ∉ ctx.boundHandlers)
    (hRed : ProphecyProcRed F D (ctx.fill (Proc.app (Proc.val (.raise eff)) (Proc.val v))) P₁) :
    ∃ (ctx' : Network.EvalCtx) (v' : Network.Val),
      eff ∉ ctx'.boundHandlers ∧
      P₁ = ctx'.fill (Proc.app (Proc.val (.raise eff)) (Proc.val v')) ∧
      ProphecyProcRedStar F D (Proc.val v) (Proc.val v') ∧
      ∀ (P' : Network.Proc), ProphecyProcRedStar F D (ctx.fill P') (ctx'.fill P')
    := by sorry

-- ─── lem:raise-prophecy-converse ─────────────────────────────────────────────

-- Fixed relative to the previous statement, which was a verbatim copy of
-- `raise_prophecy`.  Per the appendix (`lem:raise-prophecy-converse`):
--   * the `raise` shape is on the *target* of the prophecy step, not the source;
--   * the conclusion is a *disjunction* — either the source already takes an
--     ordinary silent step to the target, or it too is a `raise` configuration.
--     The disjunction is what `lem:completeness-step` branches on.
lemma raise_prophecy_converse {F : List Network.EffSig} {D : List Network.ProcDef}
    (ctx : Network.EvalCtx) (eff : Effect) (v : Network.Val)
    (hNotBound : eff ∉ ctx.boundHandlers)
    (hRed : ProphecyProcRed F D P₀
              (ctx.fill (Proc.app (Proc.val (.raise eff)) (Proc.val v)))) :
    Network.ProcStep F D P₀ .silent
        (ctx.fill (Proc.app (Proc.val (.raise eff)) (Proc.val v)))
    ∨ ∃ (ctx' : Network.EvalCtx) (v' : Network.Val),
        eff ∉ ctx'.boundHandlers ∧
        P₀ = ctx'.fill (Proc.app (Proc.val (.raise eff)) (Proc.val v')) ∧
        ProphecyProcRedStar F D (Proc.val v') (Proc.val v) ∧
        ∀ (P' : Network.Proc), ProphecyProcRedStar F D (ctx'.fill P') (ctx.fill P')
    := by sorry

-- ─── lem:prophecy-closed ─────────────────────────────────────────────────────

lemma prophecy_closed {F : List Network.EffSig} {D : List Network.ProcDef}
    (hWFD : WFProcDefs F D) (hClosed : ClosedProc P)
    (hRed : ProphecyProcRed F D P P') : ClosedProc P' := by
  sorry

-- ─── lem:sub-prophecy ────────────────────────────────────────────────────────

-- A prophecy step survives shifting.  This is what removes the appendix's
-- closedness side condition from `sub_prophecy`: `substProc i v P` inserts
-- `shiftVal 0 i v` under the `i` binders it crosses, so the step on `v` has to
-- hold at every shift, not just at the top.
theorem prophecyRed_shift {F : List Network.EffSig} {D : List Network.ProcDef}
    (hWFD : WFProcDefs F D) (c d : ℕ) {R R' : Proc}
    (hStep : ProphecyRed F D R R') :
    ProphecyRed F D (Network.shiftProc c d R) (Network.shiftProc c d R') := by
  cases hStep with
  | compute R R' hRed =>
      exact .compute _ _ (Network.ProcRed_shift hWFD c d hRed)
  | prune q brs brs' hSub =>
      simp only [Network.shiftProc]
      refine .prune q _ _ ?_
      rw [Network.shiftBrs_eq_map, Network.shiftBrs_eq_map]
      exact List.map_subset _ hSub
  | commute Fr B R hNotHandle =>
      -- Shifting distributes over both fills; the frame's own cutoff picks up
      -- ℬ's binders on the way in, which is exactly `shift_comm_frame`.
      set bc := B.binderCount with hbc
      rw [Network.shiftProc_frame_fill, DegenerateFrame.shift_fill,
          DegenerateFrame.shift_fill, Network.shiftProc_frame_fill]
      have hFrame :
          Network.shiftFrame (c + bc) d (Network.shiftFrame 0 bc Fr)
            = Network.shiftFrame 0 (B.shift c d).binderCount (Network.shiftFrame c d Fr) := by
        rw [DegenerateFrame.binderCount_shift]
        have := Network.shift_comm_frame c d bc 0 Fr
        simpa using this.symm
      rw [hFrame]
      refine .commute (Network.shiftFrame c d Fr) (B.shift c d) _ ?_
      -- The side condition is `pn`-based, and neither `pn` nor a handler's
      -- effect is touched by shifting.
      rintro ⟨h, hEq, hSub⟩
      refine hNotHandle ?_
      cases Fr with
      | handle h₀ =>
          refine ⟨h₀, rfl, ?_⟩
          rw [DegenerateFrame.pn_shift] at hSub
          have : h = Network.shiftHandler c d h₀ := by
            simpa [Network.shiftFrame] using hEq.symm
          subst this
          cases h₀ with
          | mk eff tx tk be tr br =>
              simpa [Network.shiftHandler, Network.Handler.eff] using hSub
      | appL _ => simp [Network.shiftFrame] at hEq
      | appR _ => simp [Network.shiftFrame] at hEq
      | ite _ _ => simp [Network.shiftFrame] at hEq
  | bottom R =>
      simp only [Network.shiftProc, Network.shiftVal]
      exact .bottom _

theorem prophecyProcRed_shift {F : List Network.EffSig} {D : List Network.ProcDef}
    (hWFD : WFProcDefs F D) (c d : ℕ) {P P' : Proc}
    (hRed : ProphecyProcRed F D P P') :
    ProphecyProcRed F D (Network.shiftProc c d P) (Network.shiftProc c d P') := by
  cases hRed with
  | step R R' O hStep =>
      rw [DegenerateCtx.shift_fill, DegenerateCtx.shift_fill]
      exact .step _ _ (O.shift c d) (prophecyRed_shift hWFD _ d hStep)

-- The appendix's induction on `P`.  Each case is "rewrite one subterm, then the
-- next", so it is a chain of `ProphecyProcRedStar.under` at the appropriate
-- degenerate context, glued with `.append`.
mutual

theorem sub_prophecy_proc {F : List Network.EffSig} {D : List Network.ProcDef}
    {v v' : Network.Val} (hWFD : WFProcDefs F D)
    (hRed : ProphecyProcRed F D (.val v) (.val v')) :
    ∀ (P : Network.Proc) (i : ℕ),
      ProphecyProcRedStar F D (substProc i v P) (substProc i v' P)
  | .val u, i => sub_prophecy_val hWFD hRed u i
  | .app P1 P2, i => by
      simp only [substProc]
      refine ProphecyProcRedStar.append
        (ProphecyProcRedStar.under (.frame (.appL (substProc i v P2)) .hole)
          (sub_prophecy_proc hWFD hRed P1 i))
        (ProphecyProcRedStar.under (.appR (substProc i v' P1) .hole)
          (sub_prophecy_proc hWFD hRed P2 i))
  | .ite P1 P2 P3, i => by
      simp only [substProc]
      refine ProphecyProcRedStar.append
        (ProphecyProcRedStar.under
          (.frame (.ite (substProc i v P2) (substProc i v P3)) .hole)
          (sub_prophecy_proc hWFD hRed P1 i))
        (ProphecyProcRedStar.append
          (ProphecyProcRedStar.under
            (.ifThen (substProc i v' P1) .hole (substProc i v P3))
            (sub_prophecy_proc hWFD hRed P2 i))
          (ProphecyProcRedStar.under
            (.ifElse (substProc i v' P1) (substProc i v' P2) .hole)
            (sub_prophecy_proc hWFD hRed P3 i)))
  | .select p l body, i => by
      simp only [substProc]
      exact ProphecyProcRedStar.under (.degFrame (.select p l) .hole)
        (sub_prophecy_proc hWFD hRed body i)
  | .offer p brs, i => by
      have h := sub_prophecy_brs hWFD hRed brs p [] i
      simpa [substProc] using h
  | .handle body h, i => by
      simp only [substProc]
      refine ProphecyProcRedStar.append
        (ProphecyProcRedStar.under (.frame (.handle (Network.substHandler i v h)) .hole)
          (sub_prophecy_proc hWFD hRed body i))
        (sub_prophecy_handler hWFD hRed h (substProc i v' body) i)
  | .call f ps, i => by simp only [substProc]; exact .refl _

theorem sub_prophecy_val {F : List Network.EffSig} {D : List Network.ProcDef}
    {v v' : Network.Val} (hWFD : WFProcDefs F D)
    (hRed : ProphecyProcRed F D (.val v) (.val v')) :
    ∀ (u : Network.Val) (i : ℕ),
      ProphecyProcRedStar F D (.val (substVal i v u)) (.val (substVal i v' u))
  | .var j, i => by
      -- The only case that consumes `hRed`: at index `i` the substituted value
      -- lands under `i` binders, so the step is needed at every shift.
      simp only [substVal]
      by_cases hj : j = i
      · subst hj
        simp only [beq_self_eq_true, if_true]
        have := prophecyProcRed_shift hWFD 0 j hRed
        simpa [Network.shiftProc] using ProphecyProcRedStar.single this
      · have hne : ¬((j == i) = true) := by simpa using hj
        rw [if_neg hne, if_neg hne]
        exact .refl _
  | .lam ty body, i => by
      simp only [substVal]
      exact ProphecyProcRedStar.under (.lam ty .hole)
        (sub_prophecy_proc hWFD hRed body (i + 1))
  | .fix t1 t2 body, i => by
      simp only [substVal]
      exact ProphecyProcRedStar.under (.fix t1 t2 .hole)
        (sub_prophecy_proc hWFD hRed body (i + 2))
  | .send _, _ => .refl _
  | .recv _, _ => .refl _
  | .const _, _ => .refl _
  | .bot, _ => .refl _
  | .raise _, _ => .refl _

theorem sub_prophecy_handler {F : List Network.EffSig} {D : List Network.ProcDef}
    {v v' : Network.Val} (hWFD : WFProcDefs F D)
    (hRed : ProphecyProcRed F D (.val v) (.val v')) :
    ∀ (h : Network.Handler) (Q : Network.Proc) (i : ℕ),
      ProphecyProcRedStar F D
        (.handle Q (Network.substHandler i v h)) (.handle Q (Network.substHandler i v' h))
  | .mk eff tx tk be tr br, Q, i => by
      simp only [Network.substHandler]
      refine ProphecyProcRedStar.append
        (ProphecyProcRedStar.under
          (.handle Q (.handler eff tx tk .hole tr (substProc (i + 1) v br)))
          (sub_prophecy_proc hWFD hRed be (i + 2)))
        (ProphecyProcRedStar.under
          (.handle Q (.return_ eff tx tk (substProc (i + 2) v' be) tr .hole))
          (sub_prophecy_proc hWFD hRed br (i + 1)))

-- Walks the branch list left to right: branches before the hole are already
-- rewritten, those after are not — the appendix's `{l_j : P_j[x:=Q']}_{j<i} ∪
-- {l_j : P_j[x:=Q]}_{j>i}`.
theorem sub_prophecy_brs {F : List Network.EffSig} {D : List Network.ProcDef}
    {v v' : Network.Val} (hWFD : WFProcDefs F D)
    (hRed : ProphecyProcRed F D (.val v) (.val v')) :
    ∀ (brs : List (BrLabel × Network.Proc)) (p : PName)
      (before : List (BrLabel × Network.Proc)) (i : ℕ),
      ProphecyProcRedStar F D
        (.offer p (before ++ Network.substBrs i v brs))
        (.offer p (before ++ Network.substBrs i v' brs))
  | [], p, before, i => by simp only [Network.substBrs]; exact .refl _
  | (l, b) :: rest, p, before, i => by
      have head :=
        ProphecyProcRedStar.under
          (.offer p before l .hole (Network.substBrs i v rest))
          (sub_prophecy_proc hWFD hRed b i)
      have tail := sub_prophecy_brs hWFD hRed rest p (before ++ [(l, substProc i v' b)]) i
      simp only [DegenerateCtx.fill, List.append_assoc, List.singleton_append] at head
      simp only [List.append_assoc, List.singleton_append] at tail
      simp only [Network.substBrs]
      exact ProphecyProcRedStar.append head tail

end

lemma sub_prophecy {F : List Network.EffSig} {D : List Network.ProcDef}
    (hWFD : WFProcDefs F D)
    (hRed : ProphecyProcRed F D (.val v) (.val v')) (P : Network.Proc) (i : ℕ) :
    ProphecyProcRedStar F D (substProc i v P) (substProc i v' P) :=
  sub_prophecy_proc hWFD hRed P i

end Choreff

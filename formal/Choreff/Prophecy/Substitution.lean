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

open Choreo (Choreo ChoreoRed ChoreoNormRed pnChoreo)
open Network (Proc Ty TyCtx PCtx TypedN pnProc pnBranches pnHandler EffSig ProcDef WFProcDefs WFEffSigs)
open Prophecy (DegenerateCtx DegenerateFrame DegenerateHdlCtx TypedDegenerateCtx
  ProphecyRed ProphecyProcRed ProphecyProcRedStar)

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

variable {FSig : List Network.EffSig} {D : List Network.ProcDef} {Θ : PCtx}

-- One prophecy notion of reduction, under a substitution.
--
-- The `commute` case is the one the effect-based side condition buys us:
-- `Network.lem_varSub_proc_generalized` preserves the effect row *exactly*, so
-- the witness row `ē'` (and `h.eff ∉ ē'`) carries over untouched.  The old
-- `pn`-based condition could not do this, since `pn` grows when a value
-- replaces a variable.
theorem prophecyRed_subst
    (hWFD : WFProcDefs FSig D)
    {Γ₁ Γ : TyCtx} {v : Network.Val} {τ₂ : Ty} {ē₂ ē : List Effect}
    (hv : Network.TypedN FSig D Θ Γ (.val v) τ₂ ē₂)
    {R R' : Proc}
    (hStep : ProphecyRed FSig D Θ (Γ₁ ++ τ₂ :: Γ) ē R R') :
    ProphecyRed FSig D Θ (Γ₁ ++ Γ) ē
      (substProc Γ₁.length v R) (substProc Γ₁.length v R') := by
  cases hStep with
  | compute R R' hRed =>
      exact .compute _ _ (Network.ProcRed_subst hWFD Γ₁.length v hRed)
  | prune q brs brs' hSub =>
      simp only [substProc]
      refine .prune q _ _ ?_
      rw [Network.substBrs_eq_map, Network.substBrs_eq_map]
      exact List.map_subset _ hSub
  | commute Fr B P hSide =>
      cases B with
      | select p l =>
          -- binderCount = 0, so the frame is unshifted and the side condition
          -- is vacuous (a `select` frame is never a `lamapp`).
          simp only [DegenerateFrame.binderCount, Network.shiftFrame_zero] at *
          rw [Network.substProc_frame_fill, DegenerateFrame.subst_fill,
              DegenerateFrame.subst_fill, Network.substProc_frame_fill]
          have hc := ProphecyRed.commute (FSig := FSig) (D := D) (Θ := Θ)
            (Γ := Γ₁ ++ Γ) (ē := ē)
            (Network.Frame.subst Γ₁.length v Fr) (DegenerateFrame.select p l)
            (substProc Γ₁.length v P)
            (by intro h _ t Q hEq; exact absurd hEq (by simp))
          simpa [DegenerateFrame.binderCount, DegenerateFrame.subst,
            Network.shiftFrame_zero] using hc
      | offer p l =>
          simp only [DegenerateFrame.binderCount, Network.shiftFrame_zero] at *
          rw [Network.substProc_frame_fill, DegenerateFrame.subst_fill,
              DegenerateFrame.subst_fill, Network.substProc_frame_fill]
          have hc := ProphecyRed.commute (FSig := FSig) (D := D) (Θ := Θ)
            (Γ := Γ₁ ++ Γ) (ē := ē)
            (Network.Frame.subst Γ₁.length v Fr) (DegenerateFrame.offer p l)
            (substProc Γ₁.length v P)
            (by intro h _ t Q hEq; exact absurd hEq (by simp))
          simpa [DegenerateFrame.binderCount, DegenerateFrame.subst,
            Network.shiftFrame_zero] using hc
      | lamapp t Q =>
          simp only [DegenerateFrame.binderCount] at *
          rw [Network.substProc_frame_fill, DegenerateFrame.subst_fill,
              DegenerateFrame.subst_fill, Network.substProc_frame_fill]
          simp only [DegenerateFrame.binderCount, DegenerateFrame.subst]
          rw [Network.Frame.subst_shift_comm]
          refine .commute (Network.Frame.subst Γ₁.length v Fr)
            (DegenerateFrame.lamapp t (substProc Γ₁.length v Q)) _ ?_
          rintro h hFr t' Q' hB
          -- `hB` pins down t' = t and Q' = Q[Γ₁.length := v]
          simp only [DegenerateFrame.lamapp.injEq] at hB
          obtain ⟨rfl, rfl⟩ := hB
          cases Fr with
          | handle h₀ =>
              simp only [Network.Frame.subst, Network.Frame.handle.injEq] at hFr
              subst hFr
              obtain ⟨ē', hSubset, hNotIn, hQ⟩ := hSide h₀ rfl t Q rfl
              refine ⟨ē', hSubset, ?_, ?_⟩
              · cases h₀ with
                | mk e tx tk be tr br =>
                    simpa [Network.substHandler, Network.Handler.eff] using hNotIn
              · exact Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ Q v t τ₂ ē' ē₂ hQ hv
          | appL _ => simp [Network.Frame.subst] at hFr
          | appR _ => simp [Network.Frame.subst] at hFr
          | ite _ _ => simp [Network.Frame.subst] at hFr
  | bottom R =>
      simp only [substProc, substVal]
      exact .bottom _

private theorem mem_substBrs {i : ℕ} {v : Network.Val} {brs : List (BrLabel × Proc)}
    {l : BrLabel} {P : Proc} (h : (l, P) ∈ Network.substBrs i v brs) :
    ∃ P0, (l, P0) ∈ brs ∧ P = substProc i v P0 := by
  rw [Network.substBrs_eq_map] at h
  obtain ⟨⟨l0, P0⟩, hmem, heq⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at heq
  exact ⟨P0, heq.1 ▸ hmem, heq.2.symm⟩

-- Substitution preserves context typing.  Mirrors `lem_varSub_proc_generalized`
-- one level up; the `frame` case is `Network.lem_varSub_TypedEC`.
theorem typedDegCtx_subst
    {Γ₁ Γ : TyCtx} {v : Network.Val} {τ₂ : Ty} {ē₂ : List Effect}
    (hv : Network.TypedN FSig D Θ Γ (.val v) τ₂ ē₂)
    {O : DegenerateCtx} {τ₁ τ : Ty} {ē₁ ē : List Effect}
    (hCtx : TypedDegenerateCtx FSig D Θ (Γ₁ ++ τ₂ :: Γ) O τ₁ ē₁ τ ē) :
    TypedDegenerateCtx FSig D Θ (Γ₁ ++ Γ) (O.subst Γ₁.length v) τ₁ ē₁ τ ē := by
  generalize hΓ : Γ₁ ++ τ₂ :: Γ = Γ' at hCtx
  induction hCtx generalizing Γ₁ with
  | hole _ τ ē => exact .hole _ τ ē
  | frame _ Fr C τa τm τb ēa ēm ēb _ hFr ih =>
      subst hΓ
      refine .frame _ (Network.Frame.subst Γ₁.length v Fr) _ τa τm τb ēa ēm ēb (ih rfl) ?_
      simpa [Network.substEvalCtx] using Network.lem_varSub_TypedEC hv hFr
  | dfSelect _ p l C τa τb ēa ēb hp _ ih =>
      subst hΓ
      exact .dfSelect _ p l _ τa τb ēa ēb hp (ih rfl)
  | dfOffer _ p l C τa τb ēa ēb hp _ ih =>
      subst hΓ
      exact .dfOffer _ p l _ τa τb ēa ēb hp (ih rfl)
  | dfLamapp _ t Q C τa τb ēa ē' _ hQ hPn ih =>
      subst hΓ
      exact .dfLamapp _ t _ _ τa τb ēa ē' (ih (Γ₁ := t :: Γ₁) rfl)
        (Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ Q v t τ₂ ē' ē₂ hQ hv) hPn
  | offer _ p bs as l C τa τb ēa ēb hp hBrs _ ih =>
      subst hΓ
      refine .offer _ p _ _ l _ τa τb ēa ēb hp ?_ (ih rfl)
      intro l' P' hmem
      rcases List.mem_append.mp hmem with hm | hm <;>
        obtain ⟨P0, hP0, rfl⟩ := mem_substBrs hm
      · exact Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ P0 v τb τ₂ ēb ē₂
          (hBrs l' P0 (List.mem_append.mpr (Or.inl hP0))) hv
      · exact Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ P0 v τb τ₂ ēb ē₂
          (hBrs l' P0 (List.mem_append.mpr (Or.inr hP0))) hv
  | lam _ t τ' ē' C τa ēa _ hPn ih =>
      subst hΓ
      exact .lam _ t τ' ē' _ τa ēa (ih (Γ₁ := t :: Γ₁) rfl) hPn
  | appR _ P' C τa τm τb ēa ē' hP' _ ih =>
      subst hΓ
      exact .appR _ _ _ τa τm τb ēa ē'
        (Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ P' v (.arrow τm ē' τb) τ₂ ē' ē₂ hP' hv)
        (ih rfl)
  | ifThen _ P' P2 C τa τb ēa ēb hP' hP2 _ ih =>
      subst hΓ
      exact .ifThen _ _ _ _ τa τb ēa ēb
        (Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ P' v (.base "Bool") τ₂ ēb ē₂ hP' hv)
        (Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ P2 v τb τ₂ ēb ē₂ hP2 hv) (ih rfl)
  | ifElse _ P' P1 C τa τb ēa ēb hP' hP1 _ ih =>
      subst hΓ
      exact .ifElse _ _ _ _ τa τb ēa ēb
        (Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ P' v (.base "Bool") τ₂ ēb ē₂ hP' hv)
        (Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ P1 v τb τ₂ ēb ē₂ hP1 hv) (ih rfl)
  | handleEff _ P' eff tx tk tr C P_ret τa τb ēa ēb qs sig
      hSig hName hSigPs hLen hNodup hTx hTk hΘ _ hRet hP'T ih =>
      subst hΓ
      exact .handleEff _ _ eff tx tk tr _ _ τa τb ēa ēb qs sig
        hSig hName hSigPs hLen hNodup hTx hTk hΘ
        (ih (Γ₁ := tk :: tx :: Γ₁) rfl)
        (Network.lem_varSub_proc_generalized FSig D Θ (tr :: Γ₁) Γ P_ret v τb τ₂ ēb ē₂ hRet hv)
        (Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ P' v tr τ₂ (eff :: ēb) ē₂ hP'T hv)
  | handleRet _ P' eff tx tk tr P_eff C τa τb ēa ēb qs sig
      hSig hName hSigPs hLen hNodup hTx hTk hΘ hEff _ hP'T ih =>
      subst hΓ
      exact .handleRet _ _ eff tx tk tr _ _ τa τb ēa ēb qs sig
        hSig hName hSigPs hLen hNodup hTx hTk hΘ
        (Network.lem_varSub_proc_generalized FSig D Θ (tk :: tx :: Γ₁) Γ P_eff v τb τ₂ ēb ē₂
          hEff hv)
        (ih (Γ₁ := tr :: Γ₁) rfl)
        (Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ P' v tr τ₂ (eff :: ēb) ē₂ hP'T hv)
  | fix _ t τ' ē' C τa ēa _ hPn ih =>
      subst hΓ
      exact .fix _ t τ' ē' _ τa ēa (ih (Γ₁ := t :: .arrow t ē' τ' :: Γ₁) rfl) hPn
  | sub _ C τa τb τa' τb' ēa ēb ēa' ēb' hT1 hT2 hE1 hE2 _ ih =>
      exact .sub _ _ τa τb τa' τb' ēa ēb ēa' ēb' hT1 hT2 hE1 hE2 (ih hΓ)

lemma prophecy_sub (hWFD : WFProcDefs FSig D)
    {Γ₁ Γ : TyCtx} {v : Network.Val} {τ₂ : Ty} {ē₂ : List Effect}
    (hv : Network.TypedN FSig D Θ Γ (.val v) τ₂ ē₂)
    {τ : Ty} {ē : List Effect} {P P' : Proc}
    (hRed : ProphecyProcRed FSig D Θ (Γ₁ ++ τ₂ :: Γ) τ ē P P') :
    ProphecyProcRed FSig D Θ (Γ₁ ++ Γ) τ ē
      (substProc Γ₁.length v P) (substProc Γ₁.length v P') := by
  cases hRed with
  | step R R' O τ₁ ē₁ hCtx hR hStep =>
      -- The hole sits at `(O.tyCtx ++ Γ₁) ++ τ₂ :: Γ`, so its substitution index
      -- is `O.tyCtx.length + Γ₁.length` — which is `Γ₁.length + O.depth`, the
      -- index `DegenerateCtx.subst_fill` produces.
      have hIdx : Γ₁.length + O.depth = (O.tyCtx ++ Γ₁).length := by
        rw [O.depth_eq_tyCtx_length, List.length_append]; omega
      rw [DegenerateCtx.subst_fill, DegenerateCtx.subst_fill, hIdx]
      refine .step _ _ (O.subst Γ₁.length v) τ₁ ē₁ (typedDegCtx_subst hv hCtx) ?_ ?_
      · rw [DegenerateCtx.tyCtx_subst, ← List.append_assoc]
        exact Network.lem_varSub_proc_generalized FSig D Θ (O.tyCtx ++ Γ₁) Γ R v τ₁ τ₂ ē₁ ē₂
          (by rw [← List.append_assoc] at hR; exact hR) hv
      · rw [DegenerateCtx.tyCtx_subst, ← List.append_assoc]
        exact prophecyRed_subst hWFD hv (by rw [← List.append_assoc] at hStep; exact hStep)

-- ─── lem:raise-prophecy ──────────────────────────────────────────────────────

-- Fixed relative to the earlier statement in two ways: the last clause filled
-- `ctx` with an unrelated auto-bound `P`, and it quantified over an arbitrary
-- `P'`.  The latter cannot be unrestricted — the clause has to *re-fire*
-- `commute` with `P'` in the argument, so `P'`'s own effects matter.  The
-- appendix's `y` is a fresh variable, i.e. effect-free, which is exactly what
-- `ProcRed.pHandle` plugs in (`.val (.var 0)`).
lemma raise_prophecy
    (ctx : Network.EvalCtx) (eff : Effect) (v : Network.Val)
    {Γ : TyCtx} {τ : Ty} {ē : List Effect} {P₁ : Proc}
    (hNotBound : eff ∉ ctx.boundHandlers)
    (hRed : ProphecyProcRed FSig D Θ Γ τ ē
      (ctx.fill (Proc.app (Proc.val (.raise eff)) (Proc.val v))) P₁) :
    ∃ (ctx' : Network.EvalCtx) (v' : Network.Val),
      eff ∉ ctx'.boundHandlers ∧
      P₁ = ctx'.fill (Proc.app (Proc.val (.raise eff)) (Proc.val v')) ∧
      ProphecyProcRedStar FSig D Θ Γ τ ē (Proc.val v) (Proc.val v') ∧
      ∀ (P' : Proc) (τ' : Ty), Network.TypedN FSig D Θ Γ P' τ' [] →
        ProphecyProcRedStar FSig D Θ Γ τ ē (ctx.fill P') (ctx'.fill P')
    := by sorry

-- ─── lem:raise-prophecy-converse ─────────────────────────────────────────────

-- Per the appendix: the `raise` shape is on the *target*, and the conclusion is
-- a disjunction — either the source already takes an ordinary silent step, or it
-- too is a `raise` configuration.  `lem:completeness-step` branches on that.
lemma raise_prophecy_converse
    (ctx : Network.EvalCtx) (eff : Effect) (v : Network.Val)
    {Γ : TyCtx} {τ : Ty} {ē : List Effect} {P₀ : Proc}
    (hNotBound : eff ∉ ctx.boundHandlers)
    (hRed : ProphecyProcRed FSig D Θ Γ τ ē P₀
      (ctx.fill (Proc.app (Proc.val (.raise eff)) (Proc.val v)))) :
    Network.ProcStep FSig D P₀ .silent
        (ctx.fill (Proc.app (Proc.val (.raise eff)) (Proc.val v)))
    ∨ ∃ (ctx' : Network.EvalCtx) (v' : Network.Val),
        eff ∉ ctx'.boundHandlers ∧
        P₀ = ctx'.fill (Proc.app (Proc.val (.raise eff)) (Proc.val v')) ∧
        ProphecyProcRedStar FSig D Θ Γ τ ē (Proc.val v') (Proc.val v) ∧
        ∀ (P' : Proc) (τ' : Ty), Network.TypedN FSig D Θ Γ P' τ' [] →
          ProphecyProcRedStar FSig D Θ Γ τ ē (ctx'.fill P') (ctx.fill P')
    := by sorry

-- An unhandled `raise` forces its effect into the row.  This is what discharges
-- the "impossible" `commute` case of `raise_prophecy_converse`: with the
-- effect-based side condition, `ℬ`'s argument types without `h.eff`, so it
-- cannot be an unhandled raise of `h.eff`.
lemma raise_in_effRow
    (hWFF : Network.WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : TyCtx} (ctx : Network.EvalCtx) (eff : Effect) (v : Network.Val)
    {τ : Ty} {ē : List Effect}
    (hNotBound : eff ∉ ctx.boundHandlers)
    (hTyped : Network.TypedN FSig D Θ Γ
      (ctx.fill (Proc.app (Proc.val (.raise eff)) (Proc.val v))) τ ē) :
    eff ∈ ē := by
  sorry

-- ─── lem:prophecy-closed ─────────────────────────────────────────────────────

lemma prophecy_closed
    (hWFD : WFProcDefs FSig D) {Γ : TyCtx} {τ : Ty} {ē : List Effect} {P P' : Proc}
    (hClosed : ClosedProc P)
    (hRed : ProphecyProcRed FSig D Θ Γ τ ē P P') : ClosedProc P' := by
  sorry

-- ─── lem:sub-prophecy ────────────────────────────────────────────────────────

-- Weakening for context typing — the `shift` counterpart of
-- `TypedDegenerateCtx.subst`, mirroring `Network.lem_weakening_TypedEC`.
theorem typedDegCtx_weaken
    {Γ₁ Δ Γ : TyCtx} {O : DegenerateCtx} {τ₁ τ : Ty} {ē₁ ē : List Effect}
    (hCtx : TypedDegenerateCtx FSig D Θ (Γ₁ ++ Γ) O τ₁ ē₁ τ ē) :
    TypedDegenerateCtx FSig D Θ (Γ₁ ++ Δ ++ Γ)
      (O.shift Γ₁.length Δ.length) τ₁ ē₁ τ ē := by
  sorry

theorem prophecyRed_shift
    (hWFD : WFProcDefs FSig D) {Γ₁ Δ Γ : TyCtx} {ē : List Effect} {R R' : Proc}
    (hStep : ProphecyRed FSig D Θ (Γ₁ ++ Γ) ē R R') :
    ProphecyRed FSig D Θ (Γ₁ ++ Δ ++ Γ) ē
      (Network.shiftProc Γ₁.length Δ.length R) (Network.shiftProc Γ₁.length Δ.length R') := by
  sorry

theorem prophecyProcRed_shift
    (hWFD : WFProcDefs FSig D) {Γ₁ Δ Γ : TyCtx} {τ : Ty} {ē : List Effect}
    {P P' : Proc}
    (hRed : ProphecyProcRed FSig D Θ (Γ₁ ++ Γ) τ ē P P') :
    ProphecyProcRed FSig D Θ (Γ₁ ++ Δ ++ Γ) τ ē
      (Network.shiftProc Γ₁.length Δ.length P) (Network.shiftProc Γ₁.length Δ.length P') := by
  sorry

lemma sub_prophecy
    (hWFF : Network.WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ₁ Γ : TyCtx} {v v' : Network.Val} {τ₂ : Ty} {ē₂ : List Effect}
    (hv : Network.TypedN FSig D Θ Γ (.val v) τ₂ ē₂)
    (hRed : ProphecyProcRed FSig D Θ Γ τ₂ ē₂ (.val v) (.val v'))
    {P : Proc} {τ : Ty} {ē : List Effect}
    (hP : Network.TypedN FSig D Θ (Γ₁ ++ τ₂ :: Γ) P τ ē) :
    ProphecyProcRedStar FSig D Θ (Γ₁ ++ Γ) τ ē
      (substProc Γ₁.length v P) (substProc Γ₁.length v' P) := by
  sorry

end Choreff

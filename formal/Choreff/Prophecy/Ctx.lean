import Choreff.Network.Subst.Comp
import Choreff.Network.Typing.EvalCtx
import Choreff.Prophecy.Defs

/-!
# Degenerate-context algebra

Composition, depth, substitution and shifting of `DegenerateCtx`, `TypedDegenerateCtx.comp`/`.fill_typed`, and congruence of prophecy reduction under contexts.
-/

namespace Choreff.Prophecy

open Network (Proc Val Ty Frame Handler substProc substVal substHandler substBrs
  shiftProc shiftVal shiftHandler shiftBrs)

-- ─── Composition ─────────────────────────────────────────────────────────────

mutual

def DegenerateCtx.comp : DegenerateCtx → DegenerateCtx → DegenerateCtx
  | .hole,             C2 => C2
  | .frame F C,        C2 => .frame F (C.comp C2)
  | .degFrame df C,    C2 => .degFrame df (C.comp C2)
  | .offer p bs l C as, C2 => .offer p bs l (C.comp C2) as
  | .lam t C,          C2 => .lam t (C.comp C2)
  | .appR P' C,        C2 => .appR P' (C.comp C2)
  | .ifThen P' C P2,   C2 => .ifThen P' (C.comp C2) P2
  | .ifElse P' P1 C,   C2 => .ifElse P' P1 (C.comp C2)
  | .handle P' hc,     C2 => .handle P' (hc.comp C2)
  | .fix tf t C,       C2 => .fix tf t (C.comp C2)
  | .mu t p bs l C as, C2 => .mu t p bs l (C.comp C2) as

def DegenerateHdlCtx.comp : DegenerateHdlCtx → DegenerateCtx → DegenerateHdlCtx
  | .handler e tx tk C tr Pr, C2 => .handler e tx tk (C.comp C2) tr Pr
  | .return_ e tx tk Pe tr C, C2 => .return_ e tx tk Pe tr (C.comp C2)

end

mutual

theorem DegenerateCtx.fill_comp : ∀ (C1 C2 : DegenerateCtx) (P : Proc),
    (C1.comp C2).fill P = C1.fill (C2.fill P)
  | .hole,            C2, P => rfl
  | .frame F C,       C2, P => by
      simp [DegenerateCtx.comp, DegenerateCtx.fill, DegenerateCtx.fill_comp C C2 P]
  | .degFrame df C,   C2, P => by
      simp [DegenerateCtx.comp, DegenerateCtx.fill, DegenerateCtx.fill_comp C C2 P]
  | .offer p bs l C as, C2, P => by
      simp [DegenerateCtx.comp, DegenerateCtx.fill, DegenerateCtx.fill_comp C C2 P]
  | .lam t C,         C2, P => by
      simp [DegenerateCtx.comp, DegenerateCtx.fill, DegenerateCtx.fill_comp C C2 P]
  | .appR P' C,       C2, P => by
      simp [DegenerateCtx.comp, DegenerateCtx.fill, DegenerateCtx.fill_comp C C2 P]
  | .ifThen P' C P2,  C2, P => by
      simp [DegenerateCtx.comp, DegenerateCtx.fill, DegenerateCtx.fill_comp C C2 P]
  | .ifElse P' P1 C,  C2, P => by
      simp [DegenerateCtx.comp, DegenerateCtx.fill, DegenerateCtx.fill_comp C C2 P]
  | .handle P' hc,    C2, P => by
      simp [DegenerateCtx.comp, DegenerateCtx.fill, DegenerateHdlCtx.fill_comp hc C2 P]
  | .fix tf t C,      C2, P => by
      simp [DegenerateCtx.comp, DegenerateCtx.fill, DegenerateCtx.fill_comp C C2 P]
  | .mu t p bs l C as, C2, P => by
      simp [DegenerateCtx.comp, DegenerateCtx.fill, DegenerateCtx.fill_comp C C2 P]

theorem DegenerateHdlCtx.fill_comp : ∀ (H1 : DegenerateHdlCtx) (C2 : DegenerateCtx) (P : Proc),
    (H1.comp C2).fill P = H1.fill (C2.fill P)
  | .handler e tx tk C tr Pr, C2, P => by
      simp [DegenerateHdlCtx.comp, DegenerateHdlCtx.fill, DegenerateCtx.fill_comp C C2 P]
  | .return_ e tx tk Pe tr C, C2, P => by
      simp [DegenerateHdlCtx.comp, DegenerateHdlCtx.fill, DegenerateCtx.fill_comp C C2 P]

end

-- ─── Composition and `tyCtx` ─────────────────────────────────────────────────

mutual

theorem DegenerateCtx.tyCtx_comp : ∀ (C1 C2 : DegenerateCtx),
    (C1.comp C2).tyCtx = C2.tyCtx ++ C1.tyCtx
  | .hole,            C2 => by simp [DegenerateCtx.comp, DegenerateCtx.tyCtx]
  | .frame F C,       C2 => by
      simp [DegenerateCtx.comp, DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_comp C C2]
  | .degFrame df C,   C2 => by
      simp [DegenerateCtx.comp, DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_comp C C2]
  | .offer p bs l C as, C2 => by
      simp [DegenerateCtx.comp, DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_comp C C2]
  | .lam t C,         C2 => by
      simp [DegenerateCtx.comp, DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_comp C C2]
  | .appR P' C,       C2 => by
      simp [DegenerateCtx.comp, DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_comp C C2]
  | .ifThen P' C P2,  C2 => by
      simp [DegenerateCtx.comp, DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_comp C C2]
  | .ifElse P' P1 C,  C2 => by
      simp [DegenerateCtx.comp, DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_comp C C2]
  | .handle P' hc,    C2 => by
      simp [DegenerateCtx.comp, DegenerateCtx.tyCtx, DegenerateHdlCtx.tyCtx_comp hc C2]
  | .fix tf t C,      C2 => by
      simp [DegenerateCtx.comp, DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_comp C C2]
  | .mu t p bs l C as, C2 => by
      simp [DegenerateCtx.comp, DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_comp C C2]

theorem DegenerateHdlCtx.tyCtx_comp : ∀ (H1 : DegenerateHdlCtx) (C2 : DegenerateCtx),
    (H1.comp C2).tyCtx = C2.tyCtx ++ H1.tyCtx
  | .handler e tx tk C tr Pr, C2 => by
      simp [DegenerateHdlCtx.comp, DegenerateHdlCtx.tyCtx, DegenerateCtx.tyCtx_comp C C2]
  | .return_ e tx tk Pe tr C, C2 => by
      simp [DegenerateHdlCtx.comp, DegenerateHdlCtx.tyCtx, DegenerateCtx.tyCtx_comp C C2]

end

-- ─── Congruence and closure properties ───────────────────────────────────────

variable {FSig : List Network.EffSig} {D : List Network.ProcDef} {Θ : Network.PCtx}

-- Composing typed contexts.  The `pn` hypotheses are what the `sub` case needs
-- to reflexively re-type the inner hole; at every call site they come from
-- `Network.TypedN.pn_subset_pctx` applied to the redex's own typing.
theorem TypedDegenerateCtx.comp
    {C2 : DegenerateCtx} {τ₁ : Ty} {ē₁ : List Effect}
    (hPnτ : Network.pnTy τ₁ ⊆ Θ) (hPnē : Network.pnEffRow ē₁ ⊆ Θ)
    {Γ : Network.TyCtx} {C1 : DegenerateCtx} {τm τ₂ : Ty} {ēm ē₂ : List Effect}
    (h1 : TypedDegenerateCtx FSig D Θ Γ C1 τm ēm τ₂ ē₂) :
    TypedDegenerateCtx FSig D Θ (C1.tyCtx ++ Γ) C2 τ₁ ē₁ τm ēm →
    TypedDegenerateCtx FSig D Θ Γ (C1.comp C2) τ₁ ē₁ τ₂ ē₂ := by
  induction h1 with
  | hole Γ τ ē => intro h2; simpa [DegenerateCtx.comp, DegenerateCtx.tyCtx] using h2
  | frame Γ Fr C _ _ _ _ _ _ _ hFr ih =>
      intro h2
      exact .frame Γ Fr _ _ _ _ _ _ _ (ih (by simpa [DegenerateCtx.tyCtx] using h2)) hFr
  | dfSelect Γ p l C _ _ _ _ hp _ ih =>
      intro h2
      exact .dfSelect Γ p l _ _ _ _ _ hp
        (ih (by simpa [DegenerateCtx.tyCtx, DegenerateFrame.tyCtx] using h2))
  | dfOffer Γ p l C _ _ _ _ hp _ ih =>
      intro h2
      exact .dfOffer Γ p l _ _ _ _ _ hp
        (ih (by simpa [DegenerateCtx.tyCtx, DegenerateFrame.tyCtx] using h2))
  | dfLamapp Γ t Q C _ _ _ _ _ hQ hPn ih =>
      intro h2
      exact .dfLamapp Γ t Q _ _ _ _ _
        (ih (by simpa [DegenerateCtx.tyCtx, DegenerateFrame.tyCtx] using h2)) hQ hPn
  | offer Γ p bs as l C _ _ _ _ hp hBrs _ ih =>
      intro h2
      exact .offer Γ p bs as l _ _ _ _ _ hp hBrs
        (ih (by simpa [DegenerateCtx.tyCtx] using h2))
  | lam Γ t τ' ē' C _ _ _ hPn ih =>
      intro h2
      exact .lam Γ t τ' ē' _ _ _ (ih (by simpa [DegenerateCtx.tyCtx] using h2)) hPn
  | appR Γ P' C _ _ _ _ _ hP' _ ih =>
      intro h2
      exact .appR Γ P' _ _ _ _ _ _ hP' (ih (by simpa [DegenerateCtx.tyCtx] using h2))
  | appRBot Γ P' C _ _ _ hP' _ ih =>
      intro h2
      exact .appRBot Γ P' _ _ _ _ hP' (ih (by simpa [DegenerateCtx.tyCtx] using h2))
  | ifThen Γ P' P2 C _ _ _ _ hP' hP2 _ ih =>
      intro h2
      exact .ifThen Γ P' P2 _ _ _ _ _ hP' hP2 (ih (by simpa [DegenerateCtx.tyCtx] using h2))
  | ifElse Γ P' P1 C _ _ _ _ hP' hP1 _ ih =>
      intro h2
      exact .ifElse Γ P' P1 _ _ _ _ _ hP' hP1 (ih (by simpa [DegenerateCtx.tyCtx] using h2))
  | handleEff Γ P' eff tx tk tr C P_ret _ _ _ _ qs sig
      hSig hName hSigPs hLen hNodup hTx hTk hΘ _ hRet hP'T ih =>
      intro h2
      exact .handleEff Γ P' eff tx tk tr _ P_ret _ _ _ _ qs sig
        hSig hName hSigPs hLen hNodup hTx hTk hΘ
        (ih (by simpa [DegenerateCtx.tyCtx, DegenerateHdlCtx.tyCtx] using h2)) hRet hP'T
  | handleRet Γ P' eff tx tk tr P_eff C _ _ _ _ qs sig
      hSig hName hSigPs hLen hNodup hTx hTk hΘ hEff _ hP'T ih =>
      intro h2
      exact .handleRet Γ P' eff tx tk tr P_eff _ _ _ _ _ qs sig
        hSig hName hSigPs hLen hNodup hTx hTk hΘ hEff
        (ih (by simpa [DegenerateCtx.tyCtx, DegenerateHdlCtx.tyCtx] using h2)) hP'T
  | fix Γ t τ' ē' C _ _ _ hPn ih =>
      intro h2
      exact .fix Γ t τ' ē' _ _ _ (ih (by simpa [DegenerateCtx.tyCtx] using h2)) hPn
  | mu Γ t p bs as l C _ _ _ _ ht hPn hp hBrs _ ih =>
      intro h2
      exact .mu Γ t p bs as l _ _ _ _ _ ht hPn hp hBrs
        (ih (by simpa [DegenerateCtx.tyCtx] using h2))
  | sub Γ C τa τb τa' τb' ēa ēb ēa' ēb' hT1 hT2 hE1 hE2 _ ih =>
      -- Re-type the inner context's *output* from (τa', ēa') back down to
      -- (τa, ēa) so the induction hypothesis applies.
      intro h2
      -- The outer `sub` only moves the *result* (τb, ēb) ↦ (τb', ēb'); the hole
      -- stays at (τ₁, ē₁), which is why reflexivity is needed there.
      refine .sub Γ _ τ₁ _ τ₁ _ ē₁ _ ē₁ _
        (Network.TySub.refl Θ τ₁ hPnτ) hT2 ⟨List.Subset.refl _, hPnē⟩ hE2 (ih ?_)
      -- …and `h2` is re-typed from output (τa', ēa') back down to (τa, ēa).
      exact .sub _ _ τ₁ _ τ₁ _ ē₁ _ ē₁ _
        (Network.TySub.refl Θ τ₁ hPnτ) hT1 ⟨List.Subset.refl _, hPnē⟩ hE1 h2

-- A prophecy step stays a prophecy step under any surrounding *well-typed*
-- degenerate context: the appendix's ubiquitous "by taking 𝒞 = …" move.
theorem ProphecyProcRed.under
    (hWFF : Network.WFEffSigs FSig) (hWFD : Network.WFProcDefs FSig D)
    {Γ : Network.TyCtx} (O : DegenerateCtx) {τ τ' : Ty} {ē ē' : List Effect} {P P' : Proc}
    (hCtx : TypedDegenerateCtx FSig D Θ Γ O τ ē τ' ē')
    (h : ProphecyProcRed FSig D Θ (O.tyCtx ++ Γ) τ ē P P') :
    ProphecyProcRed FSig D Θ Γ τ' ē' (O.fill P) (O.fill P') := by
  cases h with
  | step R R' O₂ τ₁ ē₁ hCtx₂ hR hStep =>
      have hPn := Network.TypedN.pn_subset_pctx FSig D hWFF hWFD Θ _ R τ₁ ē₁ hR
      have hAssoc : (O.comp O₂).tyCtx ++ Γ = O₂.tyCtx ++ (O.tyCtx ++ Γ) := by
        rw [DegenerateCtx.tyCtx_comp, List.append_assoc]
      have hstep := ProphecyProcRed.step (FSig := FSig) (D := D) (Θ := Θ) (Γ := Γ)
        (τ := τ') (ē := ē') R R' (O.comp O₂) τ₁ ē₁
        (TypedDegenerateCtx.comp hPn.1 hPn.2 hCtx hCtx₂)
        (by rw [hAssoc]; exact hR)
        (by rw [hAssoc]; exact hStep)
      rwa [DegenerateCtx.fill_comp, DegenerateCtx.fill_comp] at hstep

-- Widening the type/effect index of a step, via `TypedDegenerateCtx.sub`.
theorem ProphecyProcRed.sub
    (hWFF : Network.WFEffSigs FSig) (hWFD : Network.WFProcDefs FSig D)
    {Γ : Network.TyCtx} {τ τ' : Ty} {ē ē' : List Effect} {P P' : Proc}
    (hT : Network.TySub Θ τ τ') (hE : Network.EffRow.Sub Θ ē ē')
    (h : ProphecyProcRed FSig D Θ Γ τ ē P P') :
    ProphecyProcRed FSig D Θ Γ τ' ē' P P' := by
  cases h with
  | step R R' O τ₁ ē₁ hCtx hR hStep =>
      have hPn := Network.TypedN.pn_subset_pctx FSig D hWFF hWFD Θ _ R τ₁ ē₁ hR
      refine .step R R' O τ₁ ē₁ ?_ hR hStep
      exact .sub _ O τ₁ τ τ₁ τ' ē₁ ē ē₁ ē'
        (Network.TySub.refl Θ τ₁ hPn.1) hT ⟨List.Subset.refl _, hPn.2⟩ hE hCtx

theorem ProphecyProcRedStar.sub
    (hWFF : Network.WFEffSigs FSig) (hWFD : Network.WFProcDefs FSig D)
    {Γ : Network.TyCtx} {τ τ' : Ty} {ē ē' : List Effect} {P P' : Proc}
    (hT : Network.TySub Θ τ τ') (hE : Network.EffRow.Sub Θ ē ē')
    (h : ProphecyProcRedStar FSig D Θ Γ τ ē P P') :
    ProphecyProcRedStar FSig D Θ Γ τ' ē' P P' := by
  induction h with
  | refl A => exact .refl _
  | trans A B C hStep _ ih => exact .trans _ _ _ (hStep.sub hWFF hWFD hT hE) ih

-- A `hole` context can only widen its effect row (the `sub` rule), so the row at
-- the hole is contained in the outer one.  Needed to move a `commute` side
-- condition stated at the hole's row up to the ambient row.

-- ─── Inverting a context typing one layer ────────────────────────────────────
--
-- Each of these chases the `sub` wrappers (as `TypedN.inv_*` do for
-- `TypedN`) and returns the constructor's own premises at the *same* outer
-- indices.  Holding the ends fixed while the middle floats is what needs
-- `TySub.refl` on the middle, hence `TypedN.pn_subset_pctx`.

-- `lam`/`fix` contexts produce a *value*, so their core derivation sits at the
-- empty effect row; a `sub` wrapper can only widen it.  Re-deriving at row `[]`
-- is what lets `raise_prophecy` state its `v ⇝* v'` clause there, which is what
-- `sub_prophecy` consumes.

-- `botVar` is the only prophecy rule with a value on the left: `compute` needs a
-- `ProcRed` (and no silent rule reduces a value), `prune` an `offer`, `commute` a
-- frame fill, and `bottom` an application.  It lands on `⊥`.
theorem ProphecyRed.from_val {Γ : Network.TyCtx} {ē : List Effect}
    {w : Network.Val} {X : Proc} (h : ProphecyRed FSig D Θ Γ ē (.val w) X) :
    (∃ i, w = .var i ∧ Γ[i]? = some .bot) ∧ X = .val .bot := by
  generalize hS : (Proc.val w) = S at h
  cases h with
  | compute R R' hRed => subst hS; cases hRed
  | prune q brs brs' _ _ => simp at hS
  | commute Fr B P _ => cases Fr <;> simp [Network.Frame.fill] at hS
  | bottom _ => simp at hS
  | handleRet _ _ _ => simp at hS
  | muUnfold _ _ _ => simp at hS
  | botVar i hΓ => simp only [Proc.val.injEq] at hS; exact ⟨⟨i, hS, hΓ⟩, rfl⟩

-- If a context's fill is a value then the context is `lam`/`fix`, or the redex
-- is a `⊥`-typed variable (`botVar`); either way filling with the contractum is
-- again a value.
theorem DegenerateCtx.fill_val_of_fill_val {Γ : Network.TyCtx} {ē : List Effect}
    {C : DegenerateCtx} {R R' : Proc} {w : Network.Val}
    (hStep : ProphecyRed FSig D Θ Γ ē R R') (hw : C.fill R = .val w) :
    ∃ w' : Network.Val, C.fill R' = .val w' := by
  cases C with
  | hole =>
      simp only [DegenerateCtx.fill] at hw
      subst hw
      exact ⟨.bot, by simp [DegenerateCtx.fill, (ProphecyRed.from_val hStep).2]⟩
  | lam t C' => exact ⟨.lam t (C'.fill R'), rfl⟩
  | fix tf t C' => exact ⟨.fix tf t (C'.fill R'), rfl⟩
  | frame Fr' C'' => cases Fr' <;> simp [DegenerateCtx.fill, Network.Frame.fill] at hw
  | degFrame df' C'' => cases df' <;> simp [DegenerateCtx.fill, DegenerateFrame.fill] at hw
  | _ => simp [DegenerateCtx.fill] at hw

-- The `handle` case splits on which clause holds the hole, so its inversion
-- returns a disjunction.  Unlike the others it cannot hold the *outer* indices
-- fixed: the handler's `contVarTy` is pinned to them by `hTk`, and a `sub`
-- wrapper changes the indices without touching the handler.  So the inner
-- (τb, ēb) are exposed with their subtyping, and the caller widens afterwards
-- with `ProphecyProcRedStar.sub`.

theorem ProphecyProcRedStar.single {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P P' : Proc}
    (h : ProphecyProcRed FSig D Θ Γ τ ē P P') :
    ProphecyProcRedStar FSig D Θ Γ τ ē P P' :=
  .trans P P' P' h (.refl P')

theorem ProphecyProcRedStar.append {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect}
    {P P' P'' : Proc}
    (h1 : ProphecyProcRedStar FSig D Θ Γ τ ē P P')
    (h2 : ProphecyProcRedStar FSig D Θ Γ τ ē P' P'') :
    ProphecyProcRedStar FSig D Θ Γ τ ē P P'' := by
  induction h1 with
  | refl _ => exact h2
  | trans A B C hStep _ ih => exact .trans A B P'' hStep (ih h2)

theorem ProphecyProcRedStar.under
    (hWFF : Network.WFEffSigs FSig) (hWFD : Network.WFProcDefs FSig D)
    {Γ : Network.TyCtx} (O : DegenerateCtx) {τ τ' : Ty} {ē ē' : List Effect} {P P' : Proc}
    (hCtx : TypedDegenerateCtx FSig D Θ Γ O τ ē τ' ē')
    (h : ProphecyProcRedStar FSig D Θ (O.tyCtx ++ Γ) τ ē P P') :
    ProphecyProcRedStar FSig D Θ Γ τ' ē' (O.fill P) (O.fill P') := by
  induction h with
  | refl A => exact .refl _
  | trans A B C hStep _ ih => exact .trans _ _ _ (hStep.under hWFF hWFD O hCtx) ih

-- Plugging a well-typed term into a well-typed context gives a well-typed
-- whole: the `DegenerateCtx` analogue of `Network.TypedEC.fill_typed`.
theorem TypedDegenerateCtx.fill_typed
    (hWFF : Network.WFEffSigs FSig) (hWFD : Network.WFProcDefs FSig D)
    {Γ : Network.TyCtx} {O : DegenerateCtx} {τ₁ τ₂ : Ty} {ē₁ ē₂ : List Effect}
    (hCtx : TypedDegenerateCtx FSig D Θ Γ O τ₁ ē₁ τ₂ ē₂) :
    ∀ X : Proc, Network.TypedN FSig D Θ (O.tyCtx ++ Γ) X τ₁ ē₁ →
      Network.TypedN FSig D Θ Γ (O.fill X) τ₂ ē₂ := by
  induction hCtx with
  | hole Γ τ ē => intro X hX; simpa [DegenerateCtx.fill, DegenerateCtx.tyCtx] using hX
  | frame Γ Fr C _ _ _ _ _ _ _ hFr ih =>
      intro X hX
      simp only [DegenerateCtx.fill]
      have := Network.TypedEC.fill_typed FSig D hWFF hWFD Θ Γ [Fr] _ _ _ _ hFr
        (C.fill X) (ih X (by simpa [DegenerateCtx.tyCtx] using hX))
      simpa [Network.EvalCtx.fill] using this
  | dfSelect Γ p l C _ _ _ _ hp _ ih =>
      intro X hX
      exact .choose Θ Γ p l _ _ _ hp (ih X (by simpa [DegenerateCtx.tyCtx] using hX))
  | dfOffer Γ p l C _ _ _ _ hp _ ih =>
      intro X hX
      refine .offer Θ Γ p _ _ _ hp (by simp) ?_
      intro l' P' hmem
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨_, rfl⟩ := hmem
      exact ih X (by simpa [DegenerateCtx.tyCtx] using hX)
  | dfLamapp Γ t Q C _ τ₂' _ e _ hQ hPn ih =>
      intro X hX
      refine .app Θ Γ _ Q t τ₂' e ?_ hQ
      -- `NTAbs` gives the λ at row `[]`; `NTApp` wants it at the ambient row.
      have hAbs := Network.TypedN.abs (F := FSig) (D := D) Θ Γ t τ₂' e (C.fill X)
        (ih X (by simpa [DegenerateCtx.tyCtx, DegenerateFrame.tyCtx] using hX)) hPn
      have hPnE : Network.pnEffRow e ⊆ Θ := by
        refine subset_trans ?_ hPn
        simp only [Network.pnTy]
        exact Finset.subset_union_right
      exact .sub Θ Γ _ _ _ [] e hAbs (Network.TySub.refl Θ _ hPn)
        ⟨List.nil_subset _, hPnE⟩
  | offer Γ p bs as l C _ _ _ _ hp hBrs _ ih =>
      intro X hX
      refine .offer Θ Γ p _ _ _ hp (by simp) ?_
      intro l' P' hmem
      rw [List.append_assoc, List.mem_append] at hmem
      rcases hmem with hb | hrest
      · exact hBrs l' P' (List.mem_append_left _ hb)
      · rw [List.singleton_append, List.mem_cons] at hrest
        rcases hrest with hh | ha
        · simp only [Prod.mk.injEq] at hh
          obtain ⟨_, rfl⟩ := hh
          exact ih X (by simpa [DegenerateCtx.tyCtx] using hX)
        · exact hBrs l' P' (List.mem_append_right _ ha)
  | lam Γ t τ' ē' C _ _ _ hPn ih =>
      intro X hX
      exact .abs Θ Γ t τ' ē' _ (ih X (by simpa [DegenerateCtx.tyCtx] using hX)) hPn
  | appR Γ P' C _ τm _ _ e hP' _ ih =>
      intro X hX
      exact .app Θ Γ P' _ τm _ e hP' (ih X (by simpa [DegenerateCtx.tyCtx] using hX))
  | appRBot Γ P' C _ _ e hP' _ ih =>
      intro X hX
      exact .appBot Θ Γ P' _ e hP' (ih X (by simpa [DegenerateCtx.tyCtx] using hX))
  | ifThen Γ P' P2 C _ _ _ _ hP' hP2 _ ih =>
      intro X hX
      exact .ite Θ Γ P' _ P2 _ _ hP' (ih X (by simpa [DegenerateCtx.tyCtx] using hX)) hP2
  | ifElse Γ P' P1 C _ _ _ _ hP' hP1 _ ih =>
      intro X hX
      exact .ite Θ Γ P' P1 _ _ _ hP' hP1 (ih X (by simpa [DegenerateCtx.tyCtx] using hX))
  | handleEff Γ P' eff tx tk tr C P_ret _ _ _ _ qs sig
      hSig hName hSigPs hLen hNodup hTx hTk hΘ _ hRet hP'T ih =>
      intro X hX
      refine .handle Θ Γ qs P' (Network.Handler.mk eff tx tk (C.fill X) tr P_ret) _ _ sig
        hSig ?_ hSigPs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [Network.Handler.eff, Network.Handler.effVarTy, Network.Handler.contVarTy,
          Network.Handler.retVarTy, Network.Handler.effBody, Network.Handler.retBody]
      · exact hName
      · exact hLen
      · exact hNodup
      · exact hTx
      · exact hTk
      · exact hΘ
      · exact ih X (by simpa [DegenerateCtx.tyCtx, DegenerateHdlCtx.tyCtx] using hX)
      · exact hRet
      · exact hP'T
  | handleRet Γ P' eff tx tk tr P_eff C _ _ _ _ qs sig
      hSig hName hSigPs hLen hNodup hTx hTk hΘ hEff _ hP'T ih =>
      intro X hX
      refine .handle Θ Γ qs P' (Network.Handler.mk eff tx tk P_eff tr (C.fill X)) _ _ sig
        hSig ?_ hSigPs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [Network.Handler.eff, Network.Handler.effVarTy, Network.Handler.contVarTy,
          Network.Handler.retVarTy, Network.Handler.effBody, Network.Handler.retBody]
      · exact hName
      · exact hLen
      · exact hNodup
      · exact hTx
      · exact hTk
      · exact hΘ
      · exact hEff
      · exact ih X (by simpa [DegenerateCtx.tyCtx, DegenerateHdlCtx.tyCtx] using hX)
      · exact hP'T
  | fix Γ t τ' ē' C _ _ _ hPn ih =>
      intro X hX
      exact .fix Θ Γ t τ' ē' _ (ih X (by simpa [DegenerateCtx.tyCtx] using hX)) hPn
  | mu Γ t p bs as l C _ _ _ _ ht hPn hp hBrs _ ih =>
      intro X hX
      refine .mu Θ Γ t _ _ _ ht hPn (by simp [Network.MuBody])
        (.offer Θ _ p _ _ _ hp (by simp) ?_)
      intro l' P' hmem
      rw [List.append_assoc, List.mem_append] at hmem
      rcases hmem with hb | hrest
      · exact hBrs l' P' (List.mem_append_left _ hb)
      · rw [List.singleton_append, List.mem_cons] at hrest
        rcases hrest with hh | ha
        · simp only [Prod.mk.injEq] at hh
          obtain ⟨_, rfl⟩ := hh
          exact ih X (by simpa [DegenerateCtx.tyCtx] using hX)
        · exact hBrs l' P' (List.mem_append_right _ ha)
  | sub Γ C _ _ _ _ _ _ _ _ hT1 hT2 hE1 hE2 _ ih =>
      intro X hX
      exact .sub Θ Γ _ _ _ _ _ (ih X (.sub Θ _ X _ _ _ _ hX hT1 hE1)) hT2 hE2

-- ─── Binder depth ────────────────────────────────────────────────────────────
--
-- `depth C` = how many binders sit between the root of `C` and its hole.  This
-- is what replaces the appendix's per-binder "x = x₁ / x = k / neither" case
-- splits: a substitution reaching the hole has simply had its index raised by
-- `depth C`.

mutual

def DegenerateCtx.depth : DegenerateCtx → Nat
  | .hole            => 0
  | .frame _ C       => C.depth                       -- no `Frame` binds at its hole
  | .degFrame df C   => df.binderCount + C.depth
  | .offer _ _ _ C _ => C.depth
  | .lam _ C         => 1 + C.depth
  | .appR _ C        => C.depth
  | .ifThen _ C _    => C.depth
  | .ifElse _ _ C    => C.depth
  | .handle _ hc     => hc.depth
  | .fix _ _ C       => 2 + C.depth                   -- μ f. λ x. •
  | .mu _ _ _ _ C _  => 2 + C.depth                   -- μk. (k, x) &{…}

def DegenerateHdlCtx.depth : DegenerateHdlCtx → Nat
  | .handler _ _ _ C _ _ => 2 + C.depth               -- effect clause binds x, k
  | .return_ _ _ _ _ _ C => 1 + C.depth               -- return clause binds x

end

mutual

theorem DegenerateCtx.depth_eq_tyCtx_length : ∀ C : DegenerateCtx, C.depth = C.tyCtx.length
  | .hole            => rfl
  | .frame _ C       => by simp [DegenerateCtx.depth, DegenerateCtx.tyCtx,
                                 DegenerateCtx.depth_eq_tyCtx_length C]
  | .degFrame df C   => by
      cases df <;>
        simp [DegenerateCtx.depth, DegenerateCtx.tyCtx, DegenerateFrame.binderCount,
              DegenerateFrame.tyCtx, DegenerateCtx.depth_eq_tyCtx_length C, Nat.add_comm]
  | .offer _ _ _ C _ => by simp [DegenerateCtx.depth, DegenerateCtx.tyCtx,
                                 DegenerateCtx.depth_eq_tyCtx_length C]
  | .lam _ C         => by simp [DegenerateCtx.depth, DegenerateCtx.tyCtx,
                                 DegenerateCtx.depth_eq_tyCtx_length C, Nat.add_comm]
  | .appR _ C        => by simp [DegenerateCtx.depth, DegenerateCtx.tyCtx,
                                 DegenerateCtx.depth_eq_tyCtx_length C]
  | .ifThen _ C _    => by simp [DegenerateCtx.depth, DegenerateCtx.tyCtx,
                                 DegenerateCtx.depth_eq_tyCtx_length C]
  | .ifElse _ _ C    => by simp [DegenerateCtx.depth, DegenerateCtx.tyCtx,
                                 DegenerateCtx.depth_eq_tyCtx_length C]
  | .handle _ hc     => by simp [DegenerateCtx.depth, DegenerateCtx.tyCtx,
                                 DegenerateHdlCtx.depth_eq_tyCtx_length hc]
  | .fix _ _ C       => by simp [DegenerateCtx.depth, DegenerateCtx.tyCtx,
                                 DegenerateCtx.depth_eq_tyCtx_length C, Nat.add_comm]
  | .mu _ _ _ _ C _  => by simp [DegenerateCtx.depth, DegenerateCtx.tyCtx,
                                 DegenerateCtx.depth_eq_tyCtx_length C, Nat.add_comm]

theorem DegenerateHdlCtx.depth_eq_tyCtx_length : ∀ H : DegenerateHdlCtx, H.depth = H.tyCtx.length
  | .handler _ _ _ C _ _ => by
      simp [DegenerateHdlCtx.depth, DegenerateHdlCtx.tyCtx,
            DegenerateCtx.depth_eq_tyCtx_length C, Nat.add_comm]
  | .return_ _ _ _ _ _ C => by
      simp [DegenerateHdlCtx.depth, DegenerateHdlCtx.tyCtx,
            DegenerateCtx.depth_eq_tyCtx_length C, Nat.add_comm]

end

-- ─── Pushing a substitution through a context ────────────────────────────────

def DegenerateFrame.subst (i : Nat) (v : Val) : DegenerateFrame → DegenerateFrame
  | .select p l  => .select p l
  | .offer p l   => .offer p l
  | .lamapp t P' => .lamapp t (substProc i v P')

mutual

def DegenerateCtx.subst (i : Nat) (v : Val) : DegenerateCtx → DegenerateCtx
  | .hole            => .hole
  | .frame F C       => .frame (F.subst i v) (C.subst i v)
  | .degFrame df C   => .degFrame (df.subst i v) (C.subst (i + df.binderCount) v)
  | .offer p bs l C as => .offer p (substBrs i v bs) l (C.subst i v) (substBrs i v as)
  | .lam t C         => .lam t (C.subst (i + 1) v)
  | .appR P' C       => .appR (substProc i v P') (C.subst i v)
  | .ifThen P' C P2  => .ifThen (substProc i v P') (C.subst i v) (substProc i v P2)
  | .ifElse P' P1 C  => .ifElse (substProc i v P') (substProc i v P1) (C.subst i v)
  | .handle P' hc    => .handle (substProc i v P') (hc.subst i v)
  | .fix tf t C      => .fix tf t (C.subst (i + 2) v)
  | .mu t p bs l C as =>
      .mu t p (substBrs (i + 2) v bs) l (C.subst (i + 2) v) (substBrs (i + 2) v as)

def DegenerateHdlCtx.subst (i : Nat) (v : Val) : DegenerateHdlCtx → DegenerateHdlCtx
  | .handler e tx tk C tr Pr => .handler e tx tk (C.subst (i + 2) v) tr (substProc (i + 1) v Pr)
  | .return_ e tx tk Pe tr C => .return_ e tx tk (substProc (i + 2) v Pe) tr (C.subst (i + 1) v)

end

theorem DegenerateFrame.subst_fill (i : Nat) (v : Val) (df : DegenerateFrame) (P : Proc) :
    substProc i v (df.fill P)
      = (df.subst i v).fill (substProc (i + df.binderCount) v P) := by
  cases df <;>
    simp [DegenerateFrame.fill, DegenerateFrame.subst, DegenerateFrame.binderCount,
          substProc, substVal, substBrs]

mutual

theorem DegenerateCtx.subst_fill : ∀ (i : Nat) (v : Val) (C : DegenerateCtx) (P : Proc),
    substProc i v (C.fill P) = (C.subst i v).fill (substProc (i + C.depth) v P)
  | i, v, .hole, P => by simp [DegenerateCtx.fill, DegenerateCtx.subst, DegenerateCtx.depth]
  | i, v, .frame F C, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.subst, DegenerateCtx.depth]
      rw [Network.substProc_frame_fill, DegenerateCtx.subst_fill i v C P]
  | i, v, .degFrame df C, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.subst, DegenerateCtx.depth, ← Nat.add_assoc]
      rw [DegenerateFrame.subst_fill, DegenerateCtx.subst_fill (i + df.binderCount) v C P]
  | i, v, .offer p bs l C as, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.subst, DegenerateCtx.depth,
        substProc, Network.substBrs_append, substBrs]
      rw [DegenerateCtx.subst_fill i v C P]
  | i, v, .lam t C, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.subst, DegenerateCtx.depth,
        substProc, substVal, ← Nat.add_assoc]
      rw [DegenerateCtx.subst_fill (i + 1) v C P]
  | i, v, .appR P' C, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.subst, DegenerateCtx.depth, substProc]
      rw [DegenerateCtx.subst_fill i v C P]
  | i, v, .ifThen P' C P2, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.subst, DegenerateCtx.depth, substProc]
      rw [DegenerateCtx.subst_fill i v C P]
  | i, v, .ifElse P' P1 C, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.subst, DegenerateCtx.depth, substProc]
      rw [DegenerateCtx.subst_fill i v C P]
  | i, v, .handle P' hc, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.subst, DegenerateCtx.depth, substProc]
      rw [DegenerateHdlCtx.subst_fill i v hc P]
  | i, v, .fix tf t C, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.subst, DegenerateCtx.depth,
        substProc, substVal, ← Nat.add_assoc]
      rw [DegenerateCtx.subst_fill (i + 2) v C P]
  | i, v, .mu t p bs l C as, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.subst, DegenerateCtx.depth,
        substProc, Network.substBrs_append, substBrs, ← Nat.add_assoc]
      rw [DegenerateCtx.subst_fill (i + 2) v C P]

theorem DegenerateHdlCtx.subst_fill : ∀ (i : Nat) (v : Val) (H : DegenerateHdlCtx) (P : Proc),
    Network.substHandler i v (H.fill P) = (H.subst i v).fill (substProc (i + H.depth) v P)
  | i, v, .handler e tx tk C tr Pr, P => by
      simp only [DegenerateHdlCtx.fill, DegenerateHdlCtx.subst, DegenerateHdlCtx.depth,
        substHandler, ← Nat.add_assoc]
      rw [DegenerateCtx.subst_fill (i + 2) v C P]
  | i, v, .return_ e tx tk Pe tr C, P => by
      simp only [DegenerateHdlCtx.fill, DegenerateHdlCtx.subst, DegenerateHdlCtx.depth,
        substHandler, ← Nat.add_assoc]
      rw [DegenerateCtx.subst_fill (i + 1) v C P]

end

-- ─── Pushing a shift through a context ───────────────────────────────────────
--
-- Same shape as `subst`, with `shiftProc`/`shiftFrame` in place of `substProc`.
-- Needed for `sub_prophecy`: `substProc i v P` inserts `shiftVal 0 i v` under
-- the binders it crosses, so a prophecy step on `v` must survive shifting.

def DegenerateFrame.shift (c d : Nat) : DegenerateFrame → DegenerateFrame
  | .select p l  => .select p l
  | .offer p l   => .offer p l
  | .lamapp t P' => .lamapp t (shiftProc c d P')

mutual

def DegenerateCtx.shift (c d : Nat) : DegenerateCtx → DegenerateCtx
  | .hole            => .hole
  | .frame F C       => .frame (Network.shiftFrame c d F) (C.shift c d)
  | .degFrame df C   => .degFrame (df.shift c d) (C.shift (c + df.binderCount) d)
  | .offer p bs l C as => .offer p (shiftBrs c d bs) l (C.shift c d) (shiftBrs c d as)
  | .lam t C         => .lam t (C.shift (c + 1) d)
  | .appR P' C       => .appR (shiftProc c d P') (C.shift c d)
  | .ifThen P' C P2  => .ifThen (shiftProc c d P') (C.shift c d) (shiftProc c d P2)
  | .ifElse P' P1 C  => .ifElse (shiftProc c d P') (shiftProc c d P1) (C.shift c d)
  | .handle P' hc    => .handle (shiftProc c d P') (hc.shift c d)
  | .fix tf t C      => .fix tf t (C.shift (c + 2) d)
  | .mu t p bs l C as =>
      .mu t p (shiftBrs (c + 2) d bs) l (C.shift (c + 2) d) (shiftBrs (c + 2) d as)

def DegenerateHdlCtx.shift (c d : Nat) : DegenerateHdlCtx → DegenerateHdlCtx
  | .handler e tx tk C tr Pr => .handler e tx tk (C.shift (c + 2) d) tr (shiftProc (c + 1) d Pr)
  | .return_ e tx tk Pe tr C => .return_ e tx tk (shiftProc (c + 2) d Pe) tr (C.shift (c + 1) d)

end

theorem DegenerateFrame.shift_fill (c d : Nat) (df : DegenerateFrame) (P : Proc) :
    shiftProc c d (df.fill P)
      = (df.shift c d).fill (shiftProc (c + df.binderCount) d P) := by
  cases df <;>
    simp [DegenerateFrame.fill, DegenerateFrame.shift, DegenerateFrame.binderCount,
          shiftProc, shiftVal, shiftBrs]

mutual

theorem DegenerateCtx.shift_fill : ∀ (c d : Nat) (C : DegenerateCtx) (P : Proc),
    shiftProc c d (C.fill P) = (C.shift c d).fill (shiftProc (c + C.depth) d P)
  | c, d, .hole, P => by simp [DegenerateCtx.fill, DegenerateCtx.shift, DegenerateCtx.depth]
  | c, d, .frame F C, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.shift, DegenerateCtx.depth]
      rw [Network.shiftProc_frame_fill, DegenerateCtx.shift_fill c d C P]
  | c, d, .degFrame df C, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.shift, DegenerateCtx.depth, ← Nat.add_assoc]
      rw [DegenerateFrame.shift_fill, DegenerateCtx.shift_fill (c + df.binderCount) d C P]
  | c, d, .offer p bs l C as, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.shift, DegenerateCtx.depth,
        shiftProc, Network.shiftBrs_append, shiftBrs]
      rw [DegenerateCtx.shift_fill c d C P]
  | c, d, .lam t C, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.shift, DegenerateCtx.depth,
        shiftProc, shiftVal, ← Nat.add_assoc]
      rw [DegenerateCtx.shift_fill (c + 1) d C P]
  | c, d, .appR P' C, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.shift, DegenerateCtx.depth, shiftProc]
      rw [DegenerateCtx.shift_fill c d C P]
  | c, d, .ifThen P' C P2, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.shift, DegenerateCtx.depth, shiftProc]
      rw [DegenerateCtx.shift_fill c d C P]
  | c, d, .ifElse P' P1 C, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.shift, DegenerateCtx.depth, shiftProc]
      rw [DegenerateCtx.shift_fill c d C P]
  | c, d, .handle P' hc, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.shift, DegenerateCtx.depth, shiftProc]
      rw [DegenerateHdlCtx.shift_fill c d hc P]
  | c, d, .fix tf t C, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.shift, DegenerateCtx.depth,
        shiftProc, shiftVal, ← Nat.add_assoc]
      rw [DegenerateCtx.shift_fill (c + 2) d C P]
  | c, d, .mu t p bs l C as, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.shift, DegenerateCtx.depth,
        shiftProc, Network.shiftBrs_append, shiftBrs, ← Nat.add_assoc]
      rw [DegenerateCtx.shift_fill (c + 2) d C P]

theorem DegenerateHdlCtx.shift_fill : ∀ (c d : Nat) (H : DegenerateHdlCtx) (P : Proc),
    shiftHandler c d (H.fill P) = (H.shift c d).fill (shiftProc (c + H.depth) d P)
  | c, d, .handler e tx tk C tr Pr, P => by
      simp only [DegenerateHdlCtx.fill, DegenerateHdlCtx.shift, DegenerateHdlCtx.depth,
        shiftHandler, ← Nat.add_assoc]
      rw [DegenerateCtx.shift_fill (c + 2) d C P]
  | c, d, .return_ e tx tk Pe tr C, P => by
      simp only [DegenerateHdlCtx.fill, DegenerateHdlCtx.shift, DegenerateHdlCtx.depth,
        shiftHandler, ← Nat.add_assoc]
      rw [DegenerateCtx.shift_fill (c + 1) d C P]

end

-- Neither substitution nor shifting touches the types a context binds.
mutual

theorem DegenerateCtx.tyCtx_subst (i : Nat) (v : Val) :
    ∀ C : DegenerateCtx, (C.subst i v).tyCtx = C.tyCtx
  | .hole            => rfl
  | .frame _ C       => by simp [DegenerateCtx.subst, DegenerateCtx.tyCtx,
                                 DegenerateCtx.tyCtx_subst i v C]
  | .degFrame df C   => by
      cases df <;>
        simp [DegenerateCtx.subst, DegenerateCtx.tyCtx, DegenerateFrame.subst,
              DegenerateFrame.tyCtx, DegenerateCtx.tyCtx_subst]
  | .offer _ _ _ C _ => by simp [DegenerateCtx.subst, DegenerateCtx.tyCtx,
                                 DegenerateCtx.tyCtx_subst i v C]
  | .lam _ C         => by simp [DegenerateCtx.subst, DegenerateCtx.tyCtx,
                                 DegenerateCtx.tyCtx_subst (i + 1) v C]
  | .appR _ C        => by simp [DegenerateCtx.subst, DegenerateCtx.tyCtx,
                                 DegenerateCtx.tyCtx_subst i v C]
  | .ifThen _ C _    => by simp [DegenerateCtx.subst, DegenerateCtx.tyCtx,
                                 DegenerateCtx.tyCtx_subst i v C]
  | .ifElse _ _ C    => by simp [DegenerateCtx.subst, DegenerateCtx.tyCtx,
                                 DegenerateCtx.tyCtx_subst i v C]
  | .handle _ hc     => by simp [DegenerateCtx.subst, DegenerateCtx.tyCtx,
                                 DegenerateHdlCtx.tyCtx_subst i v hc]
  | .fix _ _ C       => by simp [DegenerateCtx.subst, DegenerateCtx.tyCtx,
                                 DegenerateCtx.tyCtx_subst (i + 2) v C]
  | .mu _ _ _ _ C _  => by simp [DegenerateCtx.subst, DegenerateCtx.tyCtx,
                                 DegenerateCtx.tyCtx_subst (i + 2) v C]

theorem DegenerateHdlCtx.tyCtx_subst (i : Nat) (v : Val) :
    ∀ H : DegenerateHdlCtx, (H.subst i v).tyCtx = H.tyCtx
  | .handler _ _ _ C _ _ => by
      simp [DegenerateHdlCtx.subst, DegenerateHdlCtx.tyCtx, DegenerateCtx.tyCtx_subst (i + 2) v C]
  | .return_ _ _ _ _ _ C => by
      simp [DegenerateHdlCtx.subst, DegenerateHdlCtx.tyCtx, DegenerateCtx.tyCtx_subst (i + 1) v C]

end

mutual

theorem DegenerateCtx.tyCtx_shift (c d : Nat) :
    ∀ C : DegenerateCtx, (C.shift c d).tyCtx = C.tyCtx
  | .hole            => rfl
  | .frame _ C       => by simp [DegenerateCtx.shift, DegenerateCtx.tyCtx,
                                 DegenerateCtx.tyCtx_shift c d C]
  | .degFrame df C   => by
      cases df <;>
        simp [DegenerateCtx.shift, DegenerateCtx.tyCtx, DegenerateFrame.shift,
              DegenerateFrame.tyCtx, DegenerateCtx.tyCtx_shift]
  | .offer _ _ _ C _ => by simp [DegenerateCtx.shift, DegenerateCtx.tyCtx,
                                 DegenerateCtx.tyCtx_shift c d C]
  | .lam _ C         => by simp [DegenerateCtx.shift, DegenerateCtx.tyCtx,
                                 DegenerateCtx.tyCtx_shift (c + 1) d C]
  | .appR _ C        => by simp [DegenerateCtx.shift, DegenerateCtx.tyCtx,
                                 DegenerateCtx.tyCtx_shift c d C]
  | .ifThen _ C _    => by simp [DegenerateCtx.shift, DegenerateCtx.tyCtx,
                                 DegenerateCtx.tyCtx_shift c d C]
  | .ifElse _ _ C    => by simp [DegenerateCtx.shift, DegenerateCtx.tyCtx,
                                 DegenerateCtx.tyCtx_shift c d C]
  | .handle _ hc     => by simp [DegenerateCtx.shift, DegenerateCtx.tyCtx,
                                 DegenerateHdlCtx.tyCtx_shift c d hc]
  | .fix _ _ C       => by simp [DegenerateCtx.shift, DegenerateCtx.tyCtx,
                                 DegenerateCtx.tyCtx_shift (c + 2) d C]
  | .mu _ _ _ _ C _  => by simp [DegenerateCtx.shift, DegenerateCtx.tyCtx,
                                 DegenerateCtx.tyCtx_shift (c + 2) d C]

theorem DegenerateHdlCtx.tyCtx_shift (c d : Nat) :
    ∀ H : DegenerateHdlCtx, (H.shift c d).tyCtx = H.tyCtx
  | .handler _ _ _ C _ _ => by
      simp [DegenerateHdlCtx.shift, DegenerateHdlCtx.tyCtx, DegenerateCtx.tyCtx_shift (c + 2) d C]
  | .return_ _ _ _ _ _ C => by
      simp [DegenerateHdlCtx.shift, DegenerateHdlCtx.tyCtx, DegenerateCtx.tyCtx_shift (c + 1) d C]

end

theorem DegenerateFrame.binderCount_shift (c d : Nat) (df : DegenerateFrame) :
    (df.shift c d).binderCount = df.binderCount := by
  cases df <;> rfl

-- Shifting touches only de Bruijn indices, never process names, so the
-- `Commute2` side condition is invariant under it.

end Choreff.Prophecy

import Choreff.Network.EvalCtx
import Choreff.Network.Shift
import Choreff.Prophecy.Ctx

/-!
# Steps under substitution

Closed terms, `ProcRed.subst`, and a single prophecy step (`prophecyRed_subst`) or network context typing (`typedDegCtx_subst`) under substitution.
-/

-- Substitution lemmas for the prophecy relation.
--
-- With named variables each proof would spend most of its length on "x = the
-- binder / x ≠ the binder" splits.  Under de Bruijn those splits are exactly the
-- index bookkeeping in `Network.Context.depth` (Prophecy/Ctx.lean), so the
-- structure here is instead:
--
--   prophecy_sub   =  Network.Context.subst_fill  +  prophecyRed_subst
--   sub_prophecy   =  induction on P  +  ProphecyProcRed.under  +  shift stability

namespace Choreff

open Network (Exp Ty TyCtx PCtx TypedN EffSig ProcDef WFProcDefs WFEffSigs)
open Prophecy (ProphecyRed ProphecyProcRed ProphecyProcRedStar)

namespace Network

-- ─── Closedness ──────────────────────────────────────────────────────────────
--
-- Closedness side conditions.  Phrased as shift-invariance rather
-- than as a free-variable predicate, which is what the proofs actually consume
-- (and what `TypedN.shift_eq` already supplies for `WFProcDefs`
-- bodies).

def ClosedExp (P : Exp) : Prop := ∀ c n, shiftExp c n P = P

theorem ClosedExp.of_typed_nil {𝔽 : List EffSig} {𝔻 : List ProcDef}
    {Θ : PCtx} {P : Exp} {τ : Ty} {ē : EffSet}
    (h : TypedN 𝔽 𝔻 Θ [] P τ ē) : ClosedExp P :=
  fun c n => TypedN.shift_eq h c n (Nat.zero_le c)

-- ─── `substBrs` is a map ─────────────────────────────────────────────────────

theorem substBrs_eq_map (i : Nat) (v : Val) :
    ∀ brs : List (BrLabel × Exp),
      substBrs i v brs = brs.map (fun b => (b.1, substExp i v b.2))
  | []            => rfl
  | (l, b) :: rest => by simp [substBrs, substBrs_eq_map i v rest]

theorem shiftBrs_eq_map (c d : Nat) :
    ∀ brs : List (BrLabel × Exp),
      shiftBrs c d brs = brs.map (fun b => (b.1, shiftExp c d b.2))
  | []             => rfl
  | (l, b) :: rest => by simp [shiftBrs, shiftBrs_eq_map c d rest]

-- ─── Unrolling a `fix` commutes with substitution and shifting ──────────────────

theorem substExp_fix_unfold (i : Nat) (v : Val) (X B : Exp) :
    substExp i v (substExp 0 (.lam .bot (shiftExp 0 1 X)) B)
      = substExp 0 (.lam .bot (shiftExp 0 1 (substExp i v X)))
          (substExp (i + 1) v B) := by
  have hOuter := substExp_comp 0 i v (.lam .bot (shiftExp 0 1 X)) B
  simp only [Nat.zero_add] at hOuter
  rw [hOuter]
  simp only [substVal]
  rw [subst_shift_comm 0 i (Nat.zero_le i) v]

theorem shiftExp_fix_unfold (c d : Nat) (X B : Exp) :
    shiftExp c d (substExp 0 (.lam .bot (shiftExp 0 1 X)) B)
      = substExp 0 (.lam .bot (shiftExp 0 1 (shiftExp c d X)))
          (shiftExp (c + 1) d B) := by
  have h1 := subst_shift_comm2_exp 0 c d (.lam .bot (shiftExp 0 1 X)) B
  have h3 := shift_comm_exp c d 1 0 X
  simp only [Nat.add_zero] at h1 h3
  rw [← h1]
  simp only [shiftVal]
  rw [← h3]

theorem substExp_fix (i : Nat) (v : Val) (t : Ty) (q : PName) (brs : List (BrLabel × Exp)) :
    substExp i v (.fix t q brs) = .fix t q (substBrs (i + 1) v brs) := by simp only [substExp]

theorem shiftExp_fix (c d : Nat) (t : Ty) (q : PName) (brs : List (BrLabel × Exp)) :
    shiftExp c d (.fix t q brs) = .fix t q (shiftBrs (c + 1) d brs) := by simp only [shiftExp]

-- ─── ProcRed is preserved under substExp ─────────────────────────────────────
--
-- The `substExp` counterpart of `ProcRed.shift` (`Network/Shift.lean`).
-- Like it, `pDef` needs `WFProcDefs` to know the called body is closed.  Any
-- label: the labelled rules only move subterms around.
theorem ProcRed.subst {𝔽 : List EffSig} {𝔻 : List ProcDef} (hWFD : WFProcDefs 𝔽 𝔻)
    (i : Nat) (v : Val) {P Q : Exp} {a : Action}
    (h : ProcRed 𝔽 𝔻 P a Q) :
    ProcRed 𝔽 𝔻 (substExp i v P) a (substExp i v Q) := by
  cases h with
  | send p c => simp only [substExp, substVal]; exact ProcRed.send p c
  | recv p c => simp only [substExp, substVal]; exact ProcRed.recv p c
  | choice p l body => simp only [substExp]; exact ProcRed.choice p l _
  | offer p l brs body hmem =>
      simp only [substExp]
      refine ProcRed.offer p l _ _ ?_
      rw [substBrs_eq_map]
      exact List.mem_map.mpr ⟨_, hmem, rfl⟩
  | pApp ty body v0 =>
      simp only [substExp, substVal]
      have hc := substExp_comp 0 i v v0 body
      simp only [Nat.zero_add] at hc
      rw [hc]
      exact ProcRed.pApp ty (substExp (i + 1) v body) (substVal i v v0)
  | pIfTrue pt pe => simp only [substExp, substVal]; exact ProcRed.pIfTrue _ _
  | pIfFalse pt pe => simp only [substExp, substVal]; exact ProcRed.pIfFalse _ _
  | pBot => simp only [substExp, substVal]; exact ProcRed.pBot
  | fixOffer t p l brs body hmem =>
      rw [substExp_fix_unfold, substExp_fix]
      refine ProcRed.fixOffer t p l _ _ ?_
      rw [substBrs_eq_map]
      exact List.mem_map.mpr ⟨_, hmem, rfl⟩
  | pReturn H v0 =>
      cases H with
      | mk eff tx tk body_eff tr body_ret =>
        simp only [substExp, substHandler, Handler.retBody] at *
        have hc := substExp_comp 0 i v v0 body_ret
        simp only [Nat.zero_add] at hc
        rw [hc]
        exact ProcRed.pReturn _ (substVal i v v0)
  | pDef f ps qs ty ē body hmem hlen =>
      simp only [substExp]
      -- The called body is closed, hence shift-invariant, hence substitution-invariant.
      have hWF := hWFD.2 _ hmem
      have hShift : shiftExp i 1 (substPNamesExp qs ps body) = substPNamesExp qs ps body := by
        rw [shift_substPNames_comm]
        exact congrArg _ (TypedN.shift_eq hWF.2.1 i 1 (Nat.zero_le i))
      rw [show substExp i v (substPNamesExp qs ps body) = substPNamesExp qs ps body from by
        conv_lhs => rw [← hShift]
        exact subst_shift_cancel i v _]
      exact ProcRed.pDef f ps qs ty ē body hmem hlen
  | pHandle ℰ H v0 sig hbh hsig hname =>
      cases H with
      | mk eff tx tk body_eff tr body_ret =>
        simp only [Handler.eff, Handler.effBody] at hbh hname ⊢
        set K := Val.lam (substPNamesTy sig.params eff.params sig.retType)
              (Exp.handle ((shiftEvalCtx 0 1 ℰ).fill (Exp.val (Val.var 0)))
                           (shiftHandler 0 1 (Handler.mk eff tx tk body_eff tr body_ret)))
          with hKdef
        -- Push the outer substitution through both substitutions of the contractum.
        have hOuter := substExp_comp 0 i v K (substExp 1 v0 body_eff)
        simp only [Nat.zero_add] at hOuter
        have hInner := substExp_comp 1 i v v0 body_eff
        rw [show 1 + i = i + 1 from by omega, show i + 1 + 1 = i + 2 from by omega] at hInner
        rw [hOuter, hInner]
        -- The redex substitutes to a redex: `substEvalCtx` keeps the bound
        -- handlers, and `substHandler` keeps the effect.
        simp only [substExp, substHandler]
        rw [substExp_evalCtx_fill]
        have hbh' : eff ∉ (substEvalCtx i v ℰ).boundHandlers := by
          rw [EvalCtx.boundHandlers_substEvalCtx]; exact hbh
        have hred := ProcRed.pHandle (𝔽 := 𝔽) (𝔻 := 𝔻) (substEvalCtx i v ℰ)
          (Handler.mk eff tx tk (substExp (i + 2) v body_eff) tr (substExp (i + 1) v body_ret))
          (substVal i v v0) sig hbh' hsig hname
        simp only [Handler.eff, Handler.effBody] at hred
        -- …and the continuation value substitutes to the corresponding one.
        have hK : substVal i v K
            = Val.lam (substPNamesTy sig.params eff.params sig.retType)
                (Exp.handle ((shiftEvalCtx 0 1 (substEvalCtx i v ℰ)).fill
                    (Exp.val (Val.var 0)))
                  (shiftHandler 0 1
                    (Handler.mk eff tx tk (substExp (i + 2) v body_eff) tr
                      (substExp (i + 1) v body_ret)))) := by
          rw [hKdef]
          simp only [substVal, substExp]
          rw [substExp_evalCtx_fill]
          have hvar0 : substExp (i + 1) v (Exp.val (Val.var 0)) = Exp.val (Val.var 0) := by
            simp only [substExp, substVal]
            rw [if_neg (by simp), if_pos (by omega)]
          have hEC := substEvalCtx_shift_comm i v ℰ
          have hH := subst_shift_comm_handler 0 i (Nat.zero_le i) v
            (Handler.mk eff tx tk body_eff tr body_ret)
          simp only [shiftHandler, substHandler] at hH ⊢
          rw [hvar0, hEC]
          simpa using hH
        rw [hK]
        exact hred

end Network

open Network (substExp substVal ClosedExp)

-- ─── A prophecy step under substitution ────────────────────────────────────────────────────────

variable {𝔽n : List Network.EffSig} {𝔻 : List Network.ProcDef} {Θ : PCtx}

-- A variable typed at `⊥` is bound at `⊥`: its derivation is `var` followed by
-- `sub`s, and only `⊥` subtypes into `⊥`.
lemma var_bot_lookup {Γ : TyCtx} {i : Nat} {τ : Ty} {ē : EffSet}
    (h : Network.TypedN 𝔽 𝔻 Θ Γ (.val (.var i)) τ ē) (hτ : τ = .bot) :
    Γ[i]? = some .bot := by
  generalize hS : (Exp.val (.var i)) = S at h
  induction h with
  | var Γ' x τ' hx _ =>
      simp only [Exp.val.injEq, Network.Val.var.injEq] at hS
      subst hS hτ; exact hx
  | sub _ _ _ _ _ _ _ hTy _ ih => exact ih (Network.TySub.bot_right hTy hτ) hS
  | _ => simp at hS

-- One prophecy notion of reduction, under a substitution.
--
-- The `commute` case is the one the effect-based side condition buys us:
-- `Network.TypedN.subst_general` preserves the effect set *exactly*, so
-- the witness row `ē'` (and `H.eff ∉ ē'`) carries over untouched.  The old
-- `pn`-based condition could not do this, since `pn` grows when a value
-- replaces a variable.
theorem prophecyRed_subst
    (hWFD : WFProcDefs 𝔽 𝔻)
    {Γ₁ Γ : TyCtx} {v : Network.Val} {τ₂ : Ty} {ē₂ ē : EffSet}
    (hv : Network.TypedN 𝔽 𝔻 Θ Γ (.val v) τ₂ ē₂)
    {R R' : Exp}
    (hStep : ProphecyRed 𝔽 𝔻 Θ (Γ₁ ++ τ₂ :: Γ) ē R R') :
    ProphecyRed 𝔽 𝔻 Θ (Γ₁ ++ Γ) ē
      (substExp Γ₁.length v R) (substExp Γ₁.length v R') ∨
    substExp Γ₁.length v R = substExp Γ₁.length v R' := by
  cases hStep with
  | compute R R' hRed =>
      apply Or.inl
      exact .compute _ _ (Network.ProcRed.subst hWFD Γ₁.length v hRed)
  | prune q brs brs' hSub hNe =>
      apply Or.inl
      simp only [substExp]
      refine .prune q _ _ ?_ ?_
      · rw [Network.substBrs_eq_map, Network.substBrs_eq_map]
        exact hSub.map _
      · cases brs' with
        | nil => exact absurd rfl hNe
        | cons b rest => simp [Network.substBrs]
  | commute ℱ B P hSide =>
      apply Or.inl
      cases B with
      | select p l =>
          -- binderCount = 0, so the frame is unshifted and the side condition
          -- is vacuous (a `select` frame is never a `lamapp`).
          simp only [Network.DegenerateFrame.binderCount, Network.shiftFrame_zero] at *
          rw [Network.substExp_frame_fill, Network.DegenerateFrame.subst_fill,
              Network.DegenerateFrame.subst_fill, Network.substExp_frame_fill]
          have hc := ProphecyRed.commute (𝔽 := 𝔽) (𝔻 := 𝔻) (Θ := Θ)
            (Γ := Γ₁ ++ Γ) (ē := ē)
            (Network.Frame.subst Γ₁.length v ℱ) (Network.DegenerateFrame.select p l)
            (substExp Γ₁.length v P)
            (by intro H _ t Q hEq; exact absurd hEq (by simp))
          simpa [Network.DegenerateFrame.binderCount, Network.DegenerateFrame.subst,
            Network.shiftFrame_zero] using hc
      | offer p l =>
          simp only [Network.DegenerateFrame.binderCount, Network.shiftFrame_zero] at *
          rw [Network.substExp_frame_fill, Network.DegenerateFrame.subst_fill,
              Network.DegenerateFrame.subst_fill, Network.substExp_frame_fill]
          have hc := ProphecyRed.commute (𝔽 := 𝔽) (𝔻 := 𝔻) (Θ := Θ)
            (Γ := Γ₁ ++ Γ) (ē := ē)
            (Network.Frame.subst Γ₁.length v ℱ) (Network.DegenerateFrame.offer p l)
            (substExp Γ₁.length v P)
            (by intro H _ t Q hEq; exact absurd hEq (by simp))
          simpa [Network.DegenerateFrame.binderCount, Network.DegenerateFrame.subst,
            Network.shiftFrame_zero] using hc
      | lamapp t Q =>
          simp only [Network.DegenerateFrame.binderCount] at *
          rw [Network.substExp_frame_fill, Network.DegenerateFrame.subst_fill,
              Network.DegenerateFrame.subst_fill, Network.substExp_frame_fill]
          simp only [Network.DegenerateFrame.binderCount, Network.DegenerateFrame.subst]
          rw [Network.Frame.subst_shift_comm]
          refine .commute (Network.Frame.subst Γ₁.length v ℱ)
            (Network.DegenerateFrame.lamapp t (substExp Γ₁.length v Q)) _ ?_
          rintro H hFr t' Q' hB
          -- `hB` pins down t' = t and Q' = Q[Γ₁.length := v]
          simp only [Network.DegenerateFrame.lamapp.injEq] at hB
          obtain ⟨rfl, rfl⟩ := hB
          cases ℱ with
          | handle H₀ =>
              simp only [Network.Frame.subst, Network.Frame.handle.injEq] at hFr
              subst hFr
              obtain ⟨ē', hSubset, hNotIn, hQ⟩ := hSide H₀ rfl t Q rfl
              refine ⟨ē', hSubset, ?_, ?_⟩
              · cases H₀ with
                | mk e tx tk be tr br =>
                    simpa [Network.substHandler, Network.Handler.eff] using hNotIn
              · exact Network.TypedN.subst_general 𝔽 𝔻 Θ Γ₁ Γ Q v t τ₂ ē' ē₂ hQ hv
          | appL _ => simp [Network.Frame.subst] at hFr
          | appR _ => simp [Network.Frame.subst] at hFr
          | ite _ _ => simp [Network.Frame.subst] at hFr
          | raise _ => simp [Network.Frame.subst] at hFr
  | handleRet P0 hd hSide =>
      apply Or.inl
      obtain ⟨ē', hSubset, hNotIn, hQ⟩ := hSide
      simp only [substExp, substVal]
      have := ProphecyRed.handleRet (𝔽 := 𝔽) (𝔻 := 𝔻) (Θ := Θ) (Γ := Γ₁ ++ Γ) (ē := ē)
        (substExp Γ₁.length v P0) (Network.substHandler Γ₁.length v hd)
        ⟨ē', hSubset, by
            cases hd with
            | mk e tx tk be tr br =>
                simpa [Network.substHandler, Network.Handler.eff] using hNotIn,
          by
            cases hd with
            | mk e tx tk be tr br =>
                simpa [Network.substHandler, Network.Handler.retVarTy] using
                  Network.TypedN.subst_general 𝔽 𝔻 Θ Γ₁ Γ P0 v _ τ₂ ē' ē₂ hQ hv⟩
      cases hd with
      | mk e tx tk be tr br =>
          simpa [Network.substHandler, Network.Handler.retVarTy, Network.Handler.retBody]
            using this
  | bottom R =>
      apply Or.inl
      simp only [substExp, substVal]
      exact .bottom _
  | fixUnfold t q brs =>
      apply Or.inl
      rw [Network.substExp_fix_unfold, Network.substExp_fix]
      exact .fixUnfold _ _ _
  | botVar j hj =>
      -- The substituted variable itself has type `⊥`, so `v` is `⊥` (the step
      -- becomes an identity) or a `⊥`-typed variable (the step survives).
      -- Any other variable keeps its `⊥` lookup across the substitution.
      simp only [substExp, substVal]
      by_cases hji : j = Γ₁.length
      · subst hji
        have hτ : τ₂ = .bot := by
          rw [List.getElem?_append_right (Nat.le_refl _)] at hj; simpa using hj
        subst hτ
        rcases Network.val_bot hv with ⟨k, rfl⟩ | rfl
        · refine .inl ?_
          simp only [beq_self_eq_true, if_true, Network.shiftVal]
          refine .botVar _ ?_
          have hk := var_bot_lookup hv rfl
          simp only [Nat.not_lt_zero, if_false]
          rw [List.getElem?_append_right (by omega)]
          simpa using hk
        · exact .inr (by simp [Network.shiftVal])
      · refine .inl ?_
        have hne : (j == Γ₁.length) = false := by simpa using hji
        simp only [hne, Bool.false_eq_true, if_false]
        by_cases hlt : j < Γ₁.length
        · simp only [hlt, if_true]
          refine .botVar _ ?_
          rw [List.getElem?_append_left hlt]
          rwa [List.getElem?_append_left hlt] at hj
        · simp only [hlt, if_false]
          refine .botVar _ ?_
          rw [List.getElem?_append_right (by omega)]
          rw [List.getElem?_append_right (by omega)] at hj
          obtain ⟨m, hm⟩ : ∃ m, j - Γ₁.length = m + 1 := ⟨j - Γ₁.length - 1, by omega⟩
          rw [hm, List.getElem?_cons_succ] at hj
          rwa [show j - 1 - Γ₁.length = m by omega]

-- Substitution preserves context typing.  Mirrors `TypedN.subst_general`
-- one level up; the `frame` case is `Network.TypedEC.subst`.
theorem typedDegCtx_subst
    {Γ₁ Γ : TyCtx} {v : Network.Val} {τ₂ : Ty} {ē₂ : EffSet}
    (hv : Network.TypedN 𝔽 𝔻 Θ Γ (.val v) τ₂ ē₂)
    {O : Network.Context} {τ₁ τ : Ty} {ē₁ ē : EffSet}
    (hCtx : Network.TypedContext 𝔽 𝔻 Θ (Γ₁ ++ τ₂ :: Γ) O τ₁ ē₁ τ ē) :
    Network.TypedContext 𝔽 𝔻 Θ (Γ₁ ++ Γ) (O.subst Γ₁.length v) τ₁ ē₁ τ ē := by
  generalize hΓ : Γ₁ ++ τ₂ :: Γ = Γ' at hCtx
  induction hCtx generalizing Γ₁ with
  | hole Γ' t r => exact .hole _ t r
  | frame Γ' ℱ C _ _ _ _ _ _ _ hFr ih =>
      subst hΓ
      refine .frame _ (Network.Frame.subst Γ₁.length v ℱ) _ _ _ _ _ _ _ (ih rfl) ?_
      have := Network.TypedEC.subst hv hFr
      simpa [Network.substEvalCtx] using this
  | dfSelect Γ' p l C _ _ _ _ hp _ ih =>
      subst hΓ
      exact .dfSelect _ p l _ _ _ _ _ hp (ih rfl)
  | dfOffer Γ' p l C _ _ _ _ hp _ ih =>
      subst hΓ
      exact .dfOffer _ p l _ _ _ _ _ hp (ih rfl)
  | dfLamapp Γ' t Q C _ _ _ e _ hQ hPn ih =>
      subst hΓ
      refine .dfLamapp _ t (substExp Γ₁.length v Q) _ _ _ _ _ ?_ ?_ hPn
      · exact ih (Γ₁ := t :: Γ₁) rfl
      · exact Network.TypedN.subst_general 𝔽 𝔻 Θ Γ₁ Γ Q v t τ₂ e ē₂ hQ hv
  | offer Γ' p bs as l C _ t' _ e' hp hBrs _ ih =>
      subst hΓ
      refine .offer _ p _ _ l _ _ _ _ _ hp ?_ (ih rfl)
      intro l' P' hmem
      rw [Network.substBrs_eq_map, Network.substBrs_eq_map, ← List.map_append,
        List.mem_map] at hmem
      obtain ⟨b, hb, hEq⟩ := hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hEq
      exact Network.TypedN.subst_general 𝔽 𝔻 Θ Γ₁ Γ b.2 v t' τ₂ e' ē₂
        (hBrs b.1 b.2 hb) hv
  | lam Γ' t τ' ē' C _ _ _ hPn ih =>
      subst hΓ
      exact .lam _ t τ' ē' _ _ _ (ih (Γ₁ := t :: Γ₁) rfl) hPn
  | appR Γ' P' C _ _ _ _ e hP' _ ih =>
      subst hΓ
      refine .appR _ (substExp Γ₁.length v P') _ _ _ _ _ _ ?_ (ih rfl)
      exact Network.TypedN.subst_general 𝔽 𝔻 Θ Γ₁ Γ P' v _ τ₂ e ē₂ hP' hv
  | appRBot Γ' P' C _ _ e hP' _ ih =>
      subst hΓ
      refine .appRBot _ (substExp Γ₁.length v P') _ _ _ _ ?_ (ih rfl)
      exact Network.TypedN.subst_general 𝔽 𝔻 Θ Γ₁ Γ P' v _ τ₂ e ē₂ hP' hv
  | ifThen Γ' P' P2 C _ t' _ e' hP' hP2 _ ih =>
      subst hΓ
      exact .ifThen _ _ _ _ _ _ _ _
        (Network.TypedN.subst_general 𝔽 𝔻 Θ Γ₁ Γ P' v _ τ₂ e' ē₂ hP' hv)
        (Network.TypedN.subst_general 𝔽 𝔻 Θ Γ₁ Γ P2 v t' τ₂ e' ē₂ hP2 hv)
        (ih rfl)
  | ifElse Γ' P' P1 C _ t' _ e' hP' hP1 _ ih =>
      subst hΓ
      exact .ifElse _ _ _ _ _ _ _ _
        (Network.TypedN.subst_general 𝔽 𝔻 Θ Γ₁ Γ P' v _ τ₂ e' ē₂ hP' hv)
        (Network.TypedN.subst_general 𝔽 𝔻 Θ Γ₁ Γ P1 v t' τ₂ e' ē₂ hP1 hv)
        (ih rfl)
  | handleEff Γ' P' eff tx tk tr C P_ret _ t' _ e' sig hSig hName hLen hNodup hTx hTk _ hRet hP'T ih =>
      generalize hSigPs : sig.params = qs at hLen hTx hTk
      subst hΓ
      refine .handleEff_qs _ (substExp Γ₁.length v P') eff tx tk tr _
        (substExp (Γ₁.length + 1) v P_ret) _ _ _ _ qs sig
        hSig hName hSigPs hLen hNodup hTx hTk (ih (Γ₁ := tk :: tx :: Γ₁) rfl) ?_ ?_
      · exact Network.TypedN.subst_general 𝔽 𝔻 Θ (tr :: Γ₁) Γ P_ret v t' τ₂ e' ē₂
          hRet hv
      · exact Network.TypedN.subst_general 𝔽 𝔻 Θ Γ₁ Γ P' v tr τ₂ (insert eff e') ē₂
          hP'T hv
  | handleRet Γ' P' eff tx tk tr P_eff C _ t' _ e' sig hSig hName hLen hNodup hTx hTk hEff _ hP'T ih =>
      generalize hSigPs : sig.params = qs at hLen hTx hTk
      subst hΓ
      refine .handleRet_qs _ (substExp Γ₁.length v P') eff tx tk tr
        (substExp (Γ₁.length + 2) v P_eff) _ _ _ _ _ qs sig
        hSig hName hSigPs hLen hNodup hTx hTk ?_ (ih (Γ₁ := tr :: Γ₁) rfl) ?_
      · exact Network.TypedN.subst_general 𝔽 𝔻 Θ (tk :: tx :: Γ₁) Γ P_eff v t' τ₂ e' ē₂
          hEff hv
      · exact Network.TypedN.subst_general 𝔽 𝔻 Θ Γ₁ Γ P' v tr τ₂ (insert eff e') ē₂
          hP'T hv
  | fix Γ' t p bs as l C _ t' _ e' ht hPn hp hBrs _ ih =>
      subst hΓ
      refine .fix _ t p _ _ l _ _ _ _ _ ht hPn hp ?_ (ih (Γ₁ := t :: Γ₁) rfl)
      intro l' P' hmem
      rw [Network.substBrs_eq_map, Network.substBrs_eq_map, ← List.map_append,
        List.mem_map] at hmem
      obtain ⟨b, hb, hEq⟩ := hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hEq
      simpa using Network.TypedN.subst_general 𝔽 𝔻 Θ (t :: Γ₁) Γ b.2 v t' τ₂
        e' ē₂ (hBrs b.1 b.2 hb) hv
  | sub Γ' C _ _ _ _ _ _ _ _ hT1 hT2 hE1 hE2 _ ih =>
      exact .sub _ _ _ _ _ _ _ _ _ _ hT1 hT2 hE1 hE2 (ih hΓ)

end Choreff

import Choreff.Network.Subst.Shift
import Choreff.Network.Typing

/-!
# Typed terms and reductions under shifting

A typed term is unchanged by shifting past its context (`TypedN.shift_eq`); `ProcRed.shift`, `ProcStep.shift`.
-/

namespace Choreff.Network

-- TypedN.shift_eq: a term typed under Γ has all free variable indices
-- below |Γ|, so shifting from any cutoff ≥ |Γ| is a no-op. (Generalized beyond
-- Choreo's TypedC.shift_eq, which only covers cutoff = |Γ| exactly, since
-- we need arbitrary cutoffs for closed (Γ = []) terms in ProcRed.shift.)
lemma TypedN.shift_eq
    {𝔽 : List EffSig} {𝔻 : List ProcDef}
    {Θ : PCtx} {Γ : TyCtx} {P : Exp} {τ : Ty} {ē : EffSet}
    (h : TypedN 𝔽 𝔻 Θ Γ P τ ē) :
    ∀ c n, Γ.length ≤ c → shiftExp c n P = P := by
  induction h with
  | bot Γ => intro c n _; rfl
  | var Γ x t hLookup _ =>
      intro c n hc
      simp only [shiftExp, shiftVal]
      have hx : x < Γ.length := (List.getElem?_eq_some_iff.mp hLookup).1
      simp only [show x < c from by omega, if_pos]
  | const Γ c' => intro c n _; rfl
  | send Γ p τ _ _ => intro c n _; rfl
  | recv Γ p τ _ _ => intro c n _; rfl
  | abs Γ τ τ' ē body _ _ ihBody =>
      intro c n hc
      simp only [shiftExp, shiftVal]
      simp [ihBody (c + 1) n (by simp only [List.length_cons] at *; omega)]
  | app Γ P1 P2 τ τ' ē _ _ ih1 ih2 =>
      intro c n hc
      simp [shiftExp, ih1 c n hc, ih2 c n hc]
  | appBot Γ P1 P2 ē _ _ ih1 ih2 =>
      intro c n hc
      simp [shiftExp, ih1 c n hc, ih2 c n hc]
  | ite Γ P0 P1 P2 τ ē _ _ _ ih0 ih1 ih2 =>
      intro c n hc
      simp [shiftExp, ih0 c n hc, ih1 c n hc, ih2 c n hc]
  | choose Γ p l P0 τ ē _ _ ih =>
      intro c n hc
      simp [shiftExp, ih c n hc]
  | offer Γ p branches τ ē _ _ hBrs ihBrs =>
      intro c n hc
      simp only [shiftExp]
      exact congrArg (Exp.offer p) (shiftBrs_of_forall c n branches
        (fun l P0 hmem => ihBrs l P0 hmem c n hc))
  | fix Γ τk τ ē q brs _ _ _ ihP =>
      intro c n hc
      have h := ihP (c + 1) n (by simp only [List.length_cons] at *; omega)
      simp only [shiftExp, Exp.offer.injEq] at h
      simp only [shiftExp, h]
  | call Γ f ps qs τ ē body _ _ _ _ => intro c n _; rfl
  | handle Γ P0 H τ ē sig _ _ _ _ _ _ hEffBody hRetBody hP0 ihEffBody ihRetBody ihP0 =>
      intro c n hc
      cases H with
      | mk eff tx tk body_eff tr body_ret =>
        simp only [Handler.contVarTy, Handler.effVarTy, Handler.retVarTy] at ihEffBody ihRetBody
        simp only [shiftExp, shiftHandler, Exp.handle.injEq, Handler.mk.injEq, true_and]
        refine ⟨ihP0 c n hc, ?_, ihRetBody (c + 1) n (by simp only [List.length_cons] at *; omega)⟩
        have := ihEffBody (c + 2) n (by simp only [List.length_cons] at *; omega)
        rwa [show c + 1 + 1 = c + 2 from by omega]
  | raise Γ sig eff P0 _ _ _ _ _ _ _ ihP0 =>
      intro c n hc
      simp only [shiftExp, ihP0 c n hc]
  | sub Γ P0 τ1 τ2 ē1 ē2 _ _ _ ih => intro c n hc; exact ih c n hc

-- ─── ProcRed is preserved under shiftExp (silent steps only) ────────────────
-- Covers every `.ε` ProcRed rule, including pDef (via WFProcDefs: the
-- called body is closed, hence shift-invariant at any cutoff).

theorem ProcRed.shift {𝔽 : List EffSig} {𝔻 : List ProcDef} (hWFD : WFProcDefs 𝔽 𝔻)
    (c d : Nat) {P Q : Exp}
    (h : ProcRed 𝔽 𝔻 P .ε Q) :
    ProcRed 𝔽 𝔻 (shiftExp c d P) .ε (shiftExp c d Q) := by
  cases h with
  | pApp ty body v =>
      simp only [shiftExp, shiftVal]
      rw [← subst_shift_comm2 c d v body]
      exact ProcRed.pApp ty (shiftExp (c + 1) d body) (shiftVal c d v)
  | pIfTrue pt pe =>
      simp only [shiftExp, shiftVal]
      exact ProcRed.pIfTrue _ _
  | pIfFalse pt pe =>
      simp only [shiftExp, shiftVal]
      exact ProcRed.pIfFalse _ _
  | pBot =>
      simp only [shiftExp, shiftVal]
      exact ProcRed.pBot
  | pDef f ps qs ty ē body hmem hlen =>
      simp only [shiftExp]
      have hWF := hWFD.2 _ hmem
      have hClosed : shiftExp c d body = body :=
        TypedN.shift_eq hWF.2.1 c d (Nat.zero_le c)
      rw [shift_substPNames_comm_exp qs ps c d body, hClosed]
      exact ProcRed.pDef f ps qs ty ē body hmem hlen
  | pHandle ℰ H v sig hbh hsig hname =>
      cases H with
      | mk eff tx tk body_eff tr body_ret =>
        simp only [Handler.eff, Handler.effBody] at hbh hname ⊢
        set K := Val.lam (substPNamesTy sig.params eff.params sig.retType)
              (Exp.handle ((shiftEvalCtx 0 1 ℰ).fill (Exp.val (Val.var 0)))
                           (shiftHandler 0 1 (Handler.mk eff tx tk body_eff tr body_ret))) with hKdef
        have step2 := subst_shift_comm2_exp 0 c d K (substExp 1 v body_eff)
        simp only [Nat.add_zero] at step2
        rw [← step2]
        have step1 := subst_shift_comm2_exp 1 c d v body_eff
        have hc2 : c + 1 + 1 = c + 2 := by omega
        rw [hc2] at step1
        rw [← step1]
        simp only [shiftExp, shiftHandler]
        rw [shiftExp_evalCtx_fill]
        have hbh' : eff ∉ (shiftEvalCtx c d ℰ).boundHandlers := by
          rw [EvalCtx.boundHandlers_shiftEvalCtx]; exact hbh
        have hred := ProcRed.pHandle (𝔽 := 𝔽) (𝔻 := 𝔻) (shiftEvalCtx c d ℰ)
          (Handler.mk eff tx tk (shiftExp (c + 2) d body_eff) tr (shiftExp (c + 1) d body_ret))
          (shiftVal c d v) sig hbh' hsig hname
        simp only [Handler.eff, Handler.effBody] at hred
        have hK : shiftVal c d K
          = Val.lam (substPNamesTy sig.params eff.params sig.retType)
              (Exp.handle ((shiftEvalCtx 0 1 (shiftEvalCtx c d ℰ)).fill (Exp.val (Val.var 0)))
                           (shiftHandler 0 1 (shiftHandler c d (Handler.mk eff tx tk body_eff tr body_ret)))) := by
          rw [hKdef]
          simp only [shiftVal, shiftExp]
          rw [shiftExp_evalCtx_fill]
          have hEC : shiftEvalCtx (c + 1) d (shiftEvalCtx 0 1 ℰ) = shiftEvalCtx 0 1 (shiftEvalCtx c d ℰ) := by
            have := shift_comm_evalCtx c d 1 0 ℰ
            simpa using this.symm
          have hH : shiftHandler (c + 1) d (shiftHandler 0 1 (Handler.mk eff tx tk body_eff tr body_ret))
              = shiftHandler 0 1 (shiftHandler c d (Handler.mk eff tx tk body_eff tr body_ret)) := by
            have := shift_comm_handler c d 1 0 (Handler.mk eff tx tk body_eff tr body_ret)
            simpa using this.symm
          have hvar0 : shiftExp (c + 1) d (Exp.val (Val.var 0)) = Exp.val (Val.var 0) := by
            simp only [shiftExp, shiftVal]
            congr 2
          rw [hEC, hvar0, hH]
        rw [hK]
        exact hred
  | pReturn H v =>
      cases H with
      | mk eff tx tk body_eff tr body_ret =>
        simp only [shiftExp, shiftHandler, Handler.retBody]
        rw [← subst_shift_comm2 c d v body_ret]
        exact ProcRed.pReturn _ (shiftVal c d v)

-- ─── ProcStep and ProcEpsStar are preserved under shiftExp ──────────────

theorem ProcStep.shift {𝔽 : List EffSig} {𝔻 : List ProcDef} (hWFD : WFProcDefs 𝔽 𝔻)
    (c d : Nat) {P Q : Exp}
    (h : ProcStep 𝔽 𝔻 P .ε Q) :
    ProcStep 𝔽 𝔻 (shiftExp c d P) .ε (shiftExp c d Q) := by
  cases h with
  | step P0 Q0 ℰ₀ a hRed =>
    rw [shiftExp_evalCtx_fill, shiftExp_evalCtx_fill]
    exact ProcStep.step _ _ (shiftEvalCtx c d ℰ₀) .ε (ProcRed.shift hWFD c d hRed)

theorem ProcEpsStar.shift {𝔽 : List EffSig} {𝔻 : List ProcDef} (hWFD : WFProcDefs 𝔽 𝔻)
    (c d : Nat) {P Q : Exp} (h : ProcEpsStar 𝔽 𝔻 P Q) :
    ProcEpsStar 𝔽 𝔻 (shiftExp c d P) (shiftExp c d Q) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (ProcStep.shift hWFD c d hstep)

-- ─── Evaluation context typing ────────────────────────────────────────────────
--
-- TypedEC 𝔽 𝔻 Θ Γ ℰ τ₁ τ₂ ē₁ ē₂
-- means: in context Θ; Γ, the evaluation context ℰ maps a hole of type τ₁ | ē₁
-- to the result type τ₂ | ē₂.
--
-- Unlike the Choreo version, there is a single Θ throughout: TypedN.handle never
-- rescopes the process context, so no Θ' is needed.  Also, `EvalCtx := List Frame`
-- here has no binder-introducing frame (no let), so Γ never changes either.
--
-- IMPORTANT: `EvalCtx.fill` is `ℰ.foldl (fun inner f => f.fill inner) p`, so for
-- `ℰ = f :: rest`, `ℰ.fill p = rest.fill (f.fill p)` — i.e. `f` (the head) is
-- the frame closest to the hole (innermost) and `rest` is everything further out.
-- This is the opposite convention from Choreo's `.frame f rest` (there, `f` is
-- outermost). Each constructor below reflects that: the *premise* about `f` is a
-- direct typing fact (not a further `TypedEC`), while `rest` carries the recursive
-- `TypedEC` from the intermediate type/effects (after applying `f`) to the result.

theorem shiftVal_eq_bot_iff {c d : Nat} {w : Val} :
    shiftVal c d w = .bot ↔ w = .bot := by
  cases w <;> simp [shiftVal]

theorem shiftExp_eq_bot_iff {c d : Nat} {P : Exp} :
    shiftExp c d P = .val .bot ↔ P = .val .bot := by
  cases P <;> simp [shiftExp, shiftVal_eq_bot_iff]

theorem mem_substBrs_of_mem {i : Nat} {v : Val} {l : BrLabel} {b : Exp} :
    ∀ {brs : List (BrLabel × Exp)}, (l, b) ∈ brs → (l, substExp i v b) ∈ substBrs i v brs
  | [], h => absurd h List.not_mem_nil
  | (l', b') :: rest, h => by
      simp only [substBrs, List.mem_cons] at h ⊢
      rcases h with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact Or.inl rfl
      · exact Or.inr (mem_substBrs_of_mem h)

end Choreff.Network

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
    {F : List EffSig} {D : List ProcDef}
    {Θ : PCtx} {Γ : TyCtx} {P : Proc} {τ : Ty} {ē : List Effect}
    (h : TypedN F D Θ Γ P τ ē) :
    ∀ c n, Γ.length ≤ c → shiftProc c n P = P := by
  induction h with
  | bot Γ => intro c n _; rfl
  | var Γ x t hLookup _ =>
      intro c n hc
      simp only [shiftProc, shiftVal]
      have hx : x < Γ.length := (List.getElem?_eq_some_iff.mp hLookup).1
      simp only [show x < c from by omega, if_pos]
  | const Γ c' => intro c n _; rfl
  | send Γ p τ _ _ => intro c n _; rfl
  | recv Γ p τ _ _ => intro c n _; rfl
  | abs Γ τ τ' ē body _ _ ihBody =>
      intro c n hc
      simp only [shiftProc, shiftVal]
      simp [ihBody (c + 1) n (by simp only [List.length_cons] at *; omega)]
  | app Γ P1 P2 τ τ' ē _ _ ih1 ih2 =>
      intro c n hc
      simp [shiftProc, ih1 c n hc, ih2 c n hc]
  | appBot Γ P1 P2 ē _ _ ih1 ih2 =>
      intro c n hc
      simp [shiftProc, ih1 c n hc, ih2 c n hc]
  | ite Γ P0 P1 P2 τ ē _ _ _ ih0 ih1 ih2 =>
      intro c n hc
      simp [shiftProc, ih0 c n hc, ih1 c n hc, ih2 c n hc]
  | choose Γ p l P0 τ ē _ _ ih =>
      intro c n hc
      simp [shiftProc, ih c n hc]
  | offer Γ p branches τ ē _ _ hBrs ihBrs =>
      intro c n hc
      simp only [shiftProc]
      exact congrArg (Proc.offer p) (shiftBrs_of_forall c n branches
        (fun l P0 hmem => ihBrs l P0 hmem c n hc))
  | fix Γ τ τ' ē body _ _ ihBody =>
      intro c n hc
      simp only [shiftProc, shiftVal]
      simp [ihBody (c + 2) n (by simp only [List.length_cons] at *; omega)]
  | mu Γ τk τ ē P _ _ _ _ ihP =>
      intro c n hc
      simp only [shiftProc]
      simp [ihP (c + 1) n (by simp only [List.length_cons] at *; omega)]
  | call Γ f ps qs τ ē body _ _ _ _ => intro c n _; rfl
  | handle Γ P0 h τ ē sig _ _ _ _ _ _ hEffBody hRetBody hP0 ihEffBody ihRetBody ihP0 =>
      intro c n hc
      cases h with
      | mk eff tx tk body_eff tr body_ret =>
        simp only [Handler.contVarTy, Handler.effVarTy, Handler.retVarTy] at ihEffBody ihRetBody
        simp only [shiftProc, shiftHandler, Proc.handle.injEq, Handler.mk.injEq, true_and]
        refine ⟨ihP0 c n hc, ?_, ihRetBody (c + 1) n (by simp only [List.length_cons] at *; omega)⟩
        have := ihEffBody (c + 2) n (by simp only [List.length_cons] at *; omega)
        rwa [show c + 1 + 1 = c + 2 from by omega]
  | raise Γ sig eff P0 _ _ _ _ _ _ _ ihP0 =>
      intro c n hc
      simp only [shiftProc, ihP0 c n hc]
  | sub Γ P0 τ1 τ2 ē1 ē2 _ _ _ ih => intro c n hc; exact ih c n hc

-- ─── ProcRed is preserved under shiftProc (silent steps only) ────────────────
-- Covers every `.silent` ProcRed rule, including pDef (via WFProcDefs: the
-- called body is closed, hence shift-invariant at any cutoff).

theorem ProcRed.shift {F : List EffSig} {D : List ProcDef} (hWFD : WFProcDefs F D)
    (c d : Nat) {P Q : Proc}
    (h : ProcRed F D P .silent Q) :
    ProcRed F D (shiftProc c d P) .silent (shiftProc c d Q) := by
  cases h with
  | pApp ty body v =>
      simp only [shiftProc, shiftVal]
      rw [← subst_shift_comm2 c d v body]
      exact ProcRed.pApp ty (shiftProc (c + 1) d body) (shiftVal c d v)
  | pIfTrue pt pe =>
      simp only [shiftProc, shiftVal]
      exact ProcRed.pIfTrue _ _
  | pIfFalse pt pe =>
      simp only [shiftProc, shiftVal]
      exact ProcRed.pIfFalse _ _
  | pBot =>
      simp only [shiftProc, shiftVal]
      exact ProcRed.pBot
  | pFix tf ty body v =>
      simp only [shiftProc, shiftVal]
      have step1 := subst_shift_comm2_proc 1 c d (Val.fix tf ty body) body
      have step2 := subst_shift_comm2_proc 0 c d v (substProc 1 (Val.fix tf ty body) body)
      simp only [Nat.add_zero] at step2
      rw [← step2, ← step1]
      exact ProcRed.pFix tf ty (shiftProc (c + 2) d body) (shiftVal c d v)
  | pDef f ps qs ty ē body hmem hlen =>
      simp only [shiftProc]
      have hWF := hWFD.2 _ hmem
      have hClosed : shiftProc c d body = body :=
        TypedN.shift_eq hWF.2.1 c d (Nat.zero_le c)
      rw [shift_substPNames_comm_proc qs ps c d body, hClosed]
      exact ProcRed.pDef f ps qs ty ē body hmem hlen
  | pHandle ctx h v sig hbh hsig hname =>
      cases h with
      | mk eff tx tk body_eff tr body_ret =>
        simp only [Handler.eff, Handler.effBody] at hbh hname ⊢
        set K := Val.lam (substPNamesTy sig.params eff.params sig.retType)
              (Proc.handle ((shiftEvalCtx 0 1 ctx).fill (Proc.val (Val.var 0)))
                           (shiftHandler 0 1 (Handler.mk eff tx tk body_eff tr body_ret))) with hKdef
        have step2 := subst_shift_comm2_proc 0 c d K (substProc 1 v body_eff)
        simp only [Nat.add_zero] at step2
        rw [← step2]
        have step1 := subst_shift_comm2_proc 1 c d v body_eff
        have hc2 : c + 1 + 1 = c + 2 := by omega
        rw [hc2] at step1
        rw [← step1]
        simp only [shiftProc, shiftHandler]
        rw [shiftProc_evalCtx_fill]
        have hbh' : eff ∉ (shiftEvalCtx c d ctx).boundHandlers := by
          rw [EvalCtx.boundHandlers_shiftEvalCtx]; exact hbh
        have hred := ProcRed.pHandle (F := F) (D := D) (shiftEvalCtx c d ctx)
          (Handler.mk eff tx tk (shiftProc (c + 2) d body_eff) tr (shiftProc (c + 1) d body_ret))
          (shiftVal c d v) sig hbh' hsig hname
        simp only [Handler.eff, Handler.effBody] at hred
        have hK : shiftVal c d K
          = Val.lam (substPNamesTy sig.params eff.params sig.retType)
              (Proc.handle ((shiftEvalCtx 0 1 (shiftEvalCtx c d ctx)).fill (Proc.val (Val.var 0)))
                           (shiftHandler 0 1 (shiftHandler c d (Handler.mk eff tx tk body_eff tr body_ret)))) := by
          rw [hKdef]
          simp only [shiftVal, shiftProc]
          rw [shiftProc_evalCtx_fill]
          have hEC : shiftEvalCtx (c + 1) d (shiftEvalCtx 0 1 ctx) = shiftEvalCtx 0 1 (shiftEvalCtx c d ctx) := by
            have := shift_comm_evalCtx c d 1 0 ctx
            simpa using this.symm
          have hH : shiftHandler (c + 1) d (shiftHandler 0 1 (Handler.mk eff tx tk body_eff tr body_ret))
              = shiftHandler 0 1 (shiftHandler c d (Handler.mk eff tx tk body_eff tr body_ret)) := by
            have := shift_comm_handler c d 1 0 (Handler.mk eff tx tk body_eff tr body_ret)
            simpa using this.symm
          have hvar0 : shiftProc (c + 1) d (Proc.val (Val.var 0)) = Proc.val (Val.var 0) := by
            simp only [shiftProc, shiftVal]
            congr 2
          rw [hEC, hvar0, hH]
        rw [hK]
        exact hred
  | pReturn h v =>
      cases h with
      | mk eff tx tk body_eff tr body_ret =>
        simp only [shiftProc, shiftHandler, Handler.retBody]
        rw [← subst_shift_comm2 c d v body_ret]
        exact ProcRed.pReturn _ (shiftVal c d v)

-- ─── ProcStep and ProcSilentSteps are preserved under shiftProc ──────────────

theorem ProcStep.shift {F : List EffSig} {D : List ProcDef} (hWFD : WFProcDefs F D)
    (c d : Nat) {P Q : Proc}
    (h : ProcStep F D P .silent Q) :
    ProcStep F D (shiftProc c d P) .silent (shiftProc c d Q) := by
  cases h with
  | step P0 Q0 ctx0 l hRed =>
    rw [shiftProc_evalCtx_fill, shiftProc_evalCtx_fill]
    exact ProcStep.step _ _ (shiftEvalCtx c d ctx0) .silent (ProcRed.shift hWFD c d hRed)

-- ─── Evaluation context typing ────────────────────────────────────────────────
--
-- TypedEC F D Θ Γ ctx τ₁ τ₂ ē₁ ē₂
-- means: in context Θ; Γ, the evaluation context ctx maps a hole of type τ₁ | ē₁
-- to the result type τ₂ | ē₂.
--
-- Unlike the Choreo version, there is a single Θ throughout: TypedN.handle never
-- rescopes the process context, so no Θ' is needed.  Also, `EvalCtx := List Frame`
-- here has no binder-introducing frame (no let), so Γ never changes either.
--
-- IMPORTANT: `EvalCtx.fill` is `ctx.foldl (fun inner f => f.fill inner) p`, so for
-- `ctx = f :: rest`, `ctx.fill p = rest.fill (f.fill p)` — i.e. `f` (the head) is
-- the frame closest to the hole (innermost) and `rest` is everything further out.
-- This is the opposite convention from Choreo's `.frame f rest` (there, `f` is
-- outermost). Each constructor below reflects that: the *premise* about `f` is a
-- direct typing fact (not a further `TypedEC`), while `rest` carries the recursive
-- `TypedEC` from the intermediate type/effects (after applying `f`) to the result.

theorem shiftVal_eq_bot_iff {c d : Nat} {w : Val} :
    shiftVal c d w = .bot ↔ w = .bot := by
  cases w <;> simp [shiftVal]

theorem substPNamesProc_eq_bot_iff {qs ps : List PName} {P : Proc} :
    substPNamesProc qs ps P = .val .bot ↔ P = .val .bot := by
  cases P with
  | val v => cases v <;> simp [substPNamesProc, substPNamesVal]
  | _ => simp [substPNamesProc]

theorem shiftProc_eq_bot_iff {c d : Nat} {P : Proc} :
    shiftProc c d P = .val .bot ↔ P = .val .bot := by
  cases P <;> simp [shiftProc, shiftVal_eq_bot_iff]

theorem mem_substBrs_of_mem {i : Nat} {v : Val} {l : BrLabel} {b : Proc} :
    ∀ {brs : List (BrLabel × Proc)}, (l, b) ∈ brs → (l, substProc i v b) ∈ substBrs i v brs
  | [], h => absurd h List.not_mem_nil
  | (l', b') :: rest, h => by
      simp only [substBrs, List.mem_cons] at h ⊢
      rcases h with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact Or.inl rfl
      · exact Or.inr (mem_substBrs_of_mem h)

end Choreff.Network

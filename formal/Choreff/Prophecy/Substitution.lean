import Choreff.Choreo.Semantics
import Choreff.Choreo.Typing
import Choreff.Choreo.Properties
import Choreff.Network.Semantics
import Choreff.Network.Typing
import Choreff.Network.Properties
import Choreff.Projection.Properties
import Choreff.Prophecy.Defs
import Choreff.Prophecy.Ctx
import Choreff.Prophecy.Preservation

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

-- ─── Unrolling a `μ` commutes with substitution and shifting ──────────────────

theorem substProc_mu_unfold (i : Nat) (v : Val) (X B : Proc) :
    substProc i v (substProc 0 (.lam .bot (shiftProc 0 1 X)) (substProc 1 .bot B))
      = substProc 0 (.lam .bot (shiftProc 0 1 (substProc i v X)))
          (substProc 1 .bot (substProc (i + 2) v B)) := by
  have hOuter := substProc_comp 0 i v (.lam .bot (shiftProc 0 1 X)) (substProc 1 .bot B)
  simp only [Nat.zero_add] at hOuter
  have hInner := substProc_comp 1 i v .bot B
  rw [show 1 + i = i + 1 from by omega, show i + 1 + 1 = i + 2 from by omega] at hInner
  rw [hOuter, hInner]
  simp only [substVal]
  rw [lem_subst_shift_comm 0 i (Nat.zero_le i) v]

theorem shiftProc_mu_unfold (c d : Nat) (X B : Proc) :
    shiftProc c d (substProc 0 (.lam .bot (shiftProc 0 1 X)) (substProc 1 .bot B))
      = substProc 0 (.lam .bot (shiftProc 0 1 (shiftProc c d X)))
          (substProc 1 .bot (shiftProc (c + 2) d B)) := by
  have h1 := subst_shift_comm2_proc 0 c d (.lam .bot (shiftProc 0 1 X)) (substProc 1 .bot B)
  have h2 := subst_shift_comm2_proc 1 c d .bot B
  have h3 := shift_comm_proc c d 1 0 X
  simp only [Nat.add_zero, Nat.zero_add] at h1 h2 h3
  rw [← h1, ← h2]
  simp only [shiftVal]
  rw [← h3, show c + 1 + 1 = c + 2 from by omega]

theorem substProc_mu (i : Nat) (v : Val) (t : Ty) (P : Proc) :
    substProc i v (.mu t P) = .mu t (substProc (i + 2) v P) := by simp only [substProc]

theorem shiftProc_mu (c d : Nat) (t : Ty) (P : Proc) :
    shiftProc c d (.mu t P) = .mu t (shiftProc (c + 2) d P) := by simp only [shiftProc]

-- ─── ProcRed is preserved under substProc ─────────────────────────────────────
--
-- The `substProc` counterpart of `ProcRed_shift` (Network/Properties.lean).
-- Like it, `pDef` needs `WFProcDefs` to know the called body is closed.  Any
-- label: the labelled rules only move subterms around.
theorem ProcRed_subst {F : List EffSig} {D : List ProcDef} (hWFD : WFProcDefs F D)
    (i : Nat) (v : Val) {P Q : Proc} {lbl : PLabel}
    (h : ProcRed F D P lbl Q) :
    ProcRed F D (substProc i v P) lbl (substProc i v Q) := by
  cases h with
  | send p c => simp only [substProc, substVal]; exact ProcRed.send p c
  | recv p c => simp only [substProc, substVal]; exact ProcRed.recv p c
  | choice p l body => simp only [substProc]; exact ProcRed.choice p l _
  | offer p l brs body hmem =>
      simp only [substProc]
      refine ProcRed.offer p l _ _ ?_
      rw [substBrs_eq_map]
      exact List.mem_map.mpr ⟨_, hmem, rfl⟩
  | pApp ty body v0 =>
      simp only [substProc, substVal]
      have hc := substProc_comp 0 i v v0 body
      simp only [Nat.zero_add] at hc
      rw [hc]
      exact ProcRed.pApp ty (substProc (i + 1) v body) (substVal i v v0)
  | pIfTrue pt pe => simp only [substProc, substVal]; exact ProcRed.pIfTrue _ _
  | pIfFalse pt pe => simp only [substProc, substVal]; exact ProcRed.pIfFalse _ _
  | pBot => simp only [substProc, substVal]; exact ProcRed.pBot
  | muBot t => simp only [substProc, substVal]; exact ProcRed.muBot _
  | muOffer t p l brs body hmem =>
      rw [substProc_mu_unfold, substProc_mu]
      simp only [substProc]
      refine ProcRed.muOffer t p l _ _ ?_
      rw [substBrs_eq_map]
      exact List.mem_map.mpr ⟨_, hmem, rfl⟩
  | pReturn h v0 =>
      cases h with
      | mk eff tx tk body_eff tr body_ret =>
        simp only [substProc, substHandler, Handler.retBody] at *
        have hc := substProc_comp 0 i v v0 body_ret
        simp only [Nat.zero_add] at hc
        rw [hc]
        exact ProcRed.pReturn _ (substVal i v v0)
  | pFix tf ty body v0 =>
      simp only [substProc, substVal]
      have hOuter := substProc_comp 0 i v v0 (substProc 1 (Val.fix tf ty body) body)
      simp only [Nat.zero_add] at hOuter
      have hInner := substProc_comp 1 i v (Val.fix tf ty body) body
      rw [show 1 + i = i + 1 from by omega, show i + 1 + 1 = i + 2 from by omega] at hInner
      rw [hOuter, hInner]
      simp only [substVal]
      exact ProcRed.pFix tf ty (substProc (i + 2) v body) (substVal i v v0)
  | pDef f ps qs ty ē body hmem hlen =>
      simp only [substProc]
      -- The called body is closed, hence shift-invariant, hence substitution-invariant.
      have hWF := hWFD.2 _ hmem
      have hShift : shiftProc i 1 (substPNamesProc qs ps body) = substPNamesProc qs ps body := by
        rw [lem_shift_substPNames_comm]
        exact congrArg _ (lem_typed_shiftfree_proc hWF.2.1 i 1 (Nat.zero_le i))
      rw [show substProc i v (substPNamesProc qs ps body) = substPNamesProc qs ps body from by
        conv_lhs => rw [← hShift]
        exact lem_subst_shift_cancel i v _]
      exact ProcRed.pDef f ps qs ty ē body hmem hlen
  | pHandle ctx h v0 sig hbh hsig hname =>
      cases h with
      | mk eff tx tk body_eff tr body_ret =>
        simp only [Handler.eff, Handler.effBody] at hbh hname ⊢
        set K := Val.lam (substPNamesTy sig.params eff.params sig.retType)
              (Proc.handle ((shiftEvalCtx 0 1 ctx).fill (Proc.val (Val.var 0)))
                           (shiftHandler 0 1 (Handler.mk eff tx tk body_eff tr body_ret)))
          with hKdef
        -- Push the outer substitution through both substitutions of the contractum.
        have hOuter := substProc_comp 0 i v K (substProc 1 v0 body_eff)
        simp only [Nat.zero_add] at hOuter
        have hInner := substProc_comp 1 i v v0 body_eff
        rw [show 1 + i = i + 1 from by omega, show i + 1 + 1 = i + 2 from by omega] at hInner
        rw [hOuter, hInner]
        -- The redex substitutes to a redex: `substEvalCtx` keeps the bound
        -- handlers, and `substHandler` keeps the effect.
        simp only [substProc, substHandler]
        rw [substProc_evalCtx_fill]
        have hbh' : eff ∉ (substEvalCtx i v ctx).boundHandlers := by
          rw [EvalCtx.boundHandlers_substEvalCtx]; exact hbh
        have hred := ProcRed.pHandle (F := F) (D := D) (substEvalCtx i v ctx)
          (Handler.mk eff tx tk (substProc (i + 2) v body_eff) tr (substProc (i + 1) v body_ret))
          (substVal i v v0) sig hbh' hsig hname
        simp only [Handler.eff, Handler.effBody] at hred
        -- …and the continuation value substitutes to the corresponding one.
        have hK : substVal i v K
            = Val.lam (substPNamesTy sig.params eff.params sig.retType)
                (Proc.handle ((shiftEvalCtx 0 1 (substEvalCtx i v ctx)).fill
                    (Proc.val (Val.var 0)))
                  (shiftHandler 0 1
                    (Handler.mk eff tx tk (substProc (i + 2) v body_eff) tr
                      (substProc (i + 1) v body_ret)))) := by
          rw [hKdef]
          simp only [substVal, substProc]
          rw [substProc_evalCtx_fill]
          have hvar0 : substProc (i + 1) v (Proc.val (Val.var 0)) = Proc.val (Val.var 0) := by
            simp only [substProc, substVal]
            rw [if_neg (by simp), if_pos (by omega)]
          have hEC := substEvalCtx_shift_comm i v ctx
          have hH := lem_subst_shift_comm_handler 0 i (Nat.zero_le i) v
            (Handler.mk eff tx tk body_eff tr body_ret)
          simp only [shiftHandler, substHandler] at hH ⊢
          rw [hvar0, hEC]
          simpa using hH
        rw [hK]
        exact hred

end Network

open Network (substProc substVal ClosedVal ClosedProc)

-- ─── lem:prophecy-sub ────────────────────────────────────────────────────────

variable {FSig : List Network.EffSig} {D : List Network.ProcDef} {Θ : PCtx}

-- A variable typed at `⊥` is bound at `⊥`: its derivation is `var` followed by
-- `sub`s, and only `⊥` subtypes into `⊥`.
theorem lem_var_bot_lookup {Γ : TyCtx} {i : Nat} {τ : Ty} {ē : List Effect}
    (h : Network.TypedN FSig D Θ Γ (.val (.var i)) τ ē) (hτ : τ = .bot) :
    Γ[i]? = some .bot := by
  generalize hS : (Proc.val (.var i)) = S at h
  induction h with
  | var Γ' x τ' hx _ =>
      simp only [Proc.val.injEq, Network.Val.var.injEq] at hS
      subst hS hτ; exact hx
  | sub _ _ _ _ _ _ _ hTy _ ih => exact ih (Network.lem_TySub_bot_right hTy hτ) hS
  | _ => simp at hS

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
      (substProc Γ₁.length v R) (substProc Γ₁.length v R') ∨
    substProc Γ₁.length v R = substProc Γ₁.length v R' := by
  cases hStep with
  | compute R R' hRed =>
      apply Or.inl
      exact .compute _ _ (Network.ProcRed_subst hWFD Γ₁.length v hRed)
  | prune q brs brs' hSub hNe =>
      apply Or.inl
      simp only [substProc]
      refine .prune q _ _ ?_ ?_
      · rw [Network.substBrs_eq_map, Network.substBrs_eq_map]
        exact hSub.map _
      · cases brs' with
        | nil => exact absurd rfl hNe
        | cons b rest => simp [Network.substBrs]
  | commute Fr B P hSide =>
      apply Or.inl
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
          | raise _ => simp [Network.Frame.subst] at hFr
  | handleRet P0 hd hSide =>
      apply Or.inl
      obtain ⟨ē', hSubset, hNotIn, hQ⟩ := hSide
      simp only [substProc, substVal]
      have := ProphecyRed.handleRet (FSig := FSig) (D := D) (Θ := Θ) (Γ := Γ₁ ++ Γ) (ē := ē)
        (substProc Γ₁.length v P0) (Network.substHandler Γ₁.length v hd)
        ⟨ē', hSubset, by
            cases hd with
            | mk e tx tk be tr br =>
                simpa [Network.substHandler, Network.Handler.eff] using hNotIn,
          by
            cases hd with
            | mk e tx tk be tr br =>
                simpa [Network.substHandler, Network.Handler.retVarTy] using
                  Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ P0 v _ τ₂ ē' ē₂ hQ hv⟩
      cases hd with
      | mk e tx tk be tr br =>
          simpa [Network.substHandler, Network.Handler.retVarTy, Network.Handler.retBody]
            using this
  | narrow τ₀ τ' B Q hs hp hQ =>
      apply Or.inl
      obtain ⟨ē', hSubset, hQ'⟩ := hQ
      simp only [substProc, substVal]
      exact .narrow _ _ _ _ hs hp ⟨ē', hSubset,
        Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ Q v τ' τ₂ ē' ē₂ hQ' hv⟩
  | bottom R =>
      apply Or.inl
      simp only [substProc, substVal]
      exact .bottom _
  | muUnfold t q brs =>
      apply Or.inl
      rw [Network.substProc_mu_unfold, Network.substProc_mu]
      exact .muUnfold _ _ _
  | botLam =>
      apply Or.inl
      simp only [substProc, substVal]
      exact .botLam
  | botVar j hj =>
      -- The substituted variable itself has type `⊥`, so `v` is `⊥` (the step
      -- becomes an identity) or a `⊥`-typed variable (the step survives).
      -- Any other variable keeps its `⊥` lookup across the substitution.
      simp only [substProc, substVal]
      by_cases hji : j = Γ₁.length
      · subst hji
        have hτ : τ₂ = .bot := by
          rw [List.getElem?_append_right (Nat.le_refl _)] at hj; simpa using hj
        subst hτ
        rcases Network.lem_val_bot hv with ⟨k, rfl⟩ | rfl
        · refine .inl ?_
          simp only [beq_self_eq_true, if_true, Network.shiftVal]
          refine .botVar _ ?_
          have hk := lem_var_bot_lookup hv rfl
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
  | hole Γ' t r => exact .hole _ t r
  | frame Γ' Fr C _ _ _ _ _ _ _ hFr ih =>
      subst hΓ
      refine .frame _ (Network.Frame.subst Γ₁.length v Fr) _ _ _ _ _ _ _ (ih rfl) ?_
      have := Network.lem_varSub_TypedEC hv hFr
      simpa [Network.substEvalCtx] using this
  | dfSelect Γ' p l C _ _ _ _ hp _ ih =>
      subst hΓ
      exact .dfSelect _ p l _ _ _ _ _ hp (ih rfl)
  | dfOffer Γ' p l C _ _ _ _ hp _ ih =>
      subst hΓ
      exact .dfOffer _ p l _ _ _ _ _ hp (ih rfl)
  | dfLamapp Γ' t Q C _ _ _ e _ hQ hPn ih =>
      subst hΓ
      refine .dfLamapp _ t (substProc Γ₁.length v Q) _ _ _ _ _ ?_ ?_ hPn
      · exact ih (Γ₁ := t :: Γ₁) rfl
      · exact Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ Q v t τ₂ e ē₂ hQ hv
  | offer Γ' p bs as l C _ t' _ e' hp hBrs _ ih =>
      subst hΓ
      refine .offer _ p _ _ l _ _ _ _ _ hp ?_ (ih rfl)
      intro l' P' hmem
      rw [Network.substBrs_eq_map, Network.substBrs_eq_map, ← List.map_append,
        List.mem_map] at hmem
      obtain ⟨b, hb, hEq⟩ := hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hEq
      exact Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ b.2 v t' τ₂ e' ē₂
        (hBrs b.1 b.2 hb) hv
  | lam Γ' t τ' ē' C _ _ _ hPn ih =>
      subst hΓ
      exact .lam _ t τ' ē' _ _ _ (ih (Γ₁ := t :: Γ₁) rfl) hPn
  | appR Γ' P' C _ _ _ _ e hP' _ ih =>
      subst hΓ
      refine .appR _ (substProc Γ₁.length v P') _ _ _ _ _ _ ?_ (ih rfl)
      exact Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ P' v _ τ₂ e ē₂ hP' hv
  | ifThen Γ' P' P2 C _ t' _ e' hP' hP2 _ ih =>
      subst hΓ
      exact .ifThen _ _ _ _ _ _ _ _
        (Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ P' v _ τ₂ e' ē₂ hP' hv)
        (Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ P2 v t' τ₂ e' ē₂ hP2 hv)
        (ih rfl)
  | ifElse Γ' P' P1 C _ t' _ e' hP' hP1 _ ih =>
      subst hΓ
      exact .ifElse _ _ _ _ _ _ _ _
        (Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ P' v _ τ₂ e' ē₂ hP' hv)
        (Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ P1 v t' τ₂ e' ē₂ hP1 hv)
        (ih rfl)
  | handleEff Γ' P' eff tx tk tr C P_ret _ t' _ e' qs sig
      hSig hName hSigPs hLen hNodup hTx hTk hΘ _ hRet hP'T ih =>
      subst hΓ
      refine .handleEff _ (substProc Γ₁.length v P') eff tx tk tr _
        (substProc (Γ₁.length + 1) v P_ret) _ _ _ _ qs sig
        hSig hName hSigPs hLen hNodup hTx hTk hΘ (ih (Γ₁ := tk :: tx :: Γ₁) rfl) ?_ ?_
      · exact Network.lem_varSub_proc_generalized FSig D Θ (tr :: Γ₁) Γ P_ret v t' τ₂ e' ē₂
          hRet hv
      · exact Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ P' v tr τ₂ (eff :: e') ē₂
          hP'T hv
  | handleRet Γ' P' eff tx tk tr P_eff C _ t' _ e' qs sig
      hSig hName hSigPs hLen hNodup hTx hTk hΘ hEff _ hP'T ih =>
      subst hΓ
      refine .handleRet _ (substProc Γ₁.length v P') eff tx tk tr
        (substProc (Γ₁.length + 2) v P_eff) _ _ _ _ _ qs sig
        hSig hName hSigPs hLen hNodup hTx hTk hΘ ?_ (ih (Γ₁ := tr :: Γ₁) rfl) ?_
      · exact Network.lem_varSub_proc_generalized FSig D Θ (tk :: tx :: Γ₁) Γ P_eff v t' τ₂ e' ē₂
          hEff hv
      · exact Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ P' v tr τ₂ (eff :: e') ē₂
          hP'T hv
  | fix Γ' t τ' ē' C _ _ _ hPn ih =>
      subst hΓ
      exact .fix _ t τ' ē' _ _ _ (ih (Γ₁ := t :: .arrow t ē' τ' :: Γ₁) rfl) hPn
  | mu Γ' t p bs as l C _ t' _ e' ht hPn hp hBrs _ ih =>
      subst hΓ
      refine .mu _ t p _ _ l _ _ _ _ _ ht hPn hp ?_ (ih (Γ₁ := t :: .bot :: Γ₁) rfl)
      intro l' P' hmem
      rw [Network.substBrs_eq_map, Network.substBrs_eq_map, ← List.map_append,
        List.mem_map] at hmem
      obtain ⟨b, hb, hEq⟩ := hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hEq
      simpa using Network.lem_varSub_proc_generalized FSig D Θ (t :: .bot :: Γ₁) Γ b.2 v t' τ₂
        e' ē₂ (hBrs b.1 b.2 hb) hv
  | sub Γ' C _ _ _ _ _ _ _ _ hT1 hT2 hE1 hE2 _ ih =>
      exact .sub _ _ _ _ _ _ _ _ _ _ hT1 hT2 hE1 hE2 (ih hΓ)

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
      -- index `DegenerateCtx.subst_fill` produces.
      have hIdx : Γ₁.length + O.depth = (O.tyCtx ++ Γ₁).length := by
        rw [O.depth_eq_tyCtx_length, List.length_append]; omega
      rw [DegenerateCtx.subst_fill, DegenerateCtx.subst_fill, hIdx]
      have hS := prophecyRed_subst hWFD hv (by rw [← List.append_assoc] at hStep; exact hStep)
      rcases hS with hS | hEq
      · refine .inl (.step _ _ (O.subst Γ₁.length v) τ₁ ē₁ (typedDegCtx_subst hv hCtx) ?_
          (by rw [DegenerateCtx.tyCtx_subst, ← List.append_assoc]; exact hS))
        rw [DegenerateCtx.tyCtx_subst, ← List.append_assoc]
        exact Network.lem_varSub_proc_generalized FSig D Θ (O.tyCtx ++ Γ₁) Γ R v τ₁ τ₂ ē₁ ē₂
          (by rw [← List.append_assoc] at hR; exact hR) hv
      · exact .inr (by rw [hEq])
  | retype _ _ hP hP' hE =>
      exact .inl (.retype _ _
        (Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ _ v τ τ₂ ē ē₂ hP hv)
        (Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ _ v τ τ₂ ē ē₂ hP' hv)
        (Network.eraseProc_subst_congr rfl hE))

-- Weakening for context typing — the `shift` counterpart of
-- `TypedDegenerateCtx.subst`, mirroring `Network.lem_weakening_TypedEC`.
theorem typedDegCtx_weaken
    {Γ₁ Δ Γ : TyCtx} {O : DegenerateCtx} {τ₁ τ : Ty} {ē₁ ē : List Effect}
    (hCtx : TypedDegenerateCtx FSig D Θ (Γ₁ ++ Γ) O τ₁ ē₁ τ ē) :
    TypedDegenerateCtx FSig D Θ (Γ₁ ++ Δ ++ Γ)
      (O.shift Γ₁.length Δ.length) τ₁ ē₁ τ ē := by
  generalize hΓ : Γ₁ ++ Γ = Γ' at hCtx
  induction hCtx generalizing Γ₁ with
  | hole Γ' t r => exact .hole _ t r
  | frame Γ' Fr C _ _ _ _ _ _ _ hFr ih =>
      subst hΓ
      refine .frame _ (Network.shiftFrame Γ₁.length Δ.length Fr) _ _ _ _ _ _ _
        (ih rfl) ?_
      have := Network.lem_weakening_TypedEC_general Γ₁ Δ Γ hFr
      simpa [Network.shiftEvalCtx] using this
  | dfSelect Γ' p l C _ _ _ _ hp _ ih =>
      subst hΓ; exact .dfSelect _ p l _ _ _ _ _ hp (ih rfl)
  | dfOffer Γ' p l C _ _ _ _ hp _ ih =>
      subst hΓ; exact .dfOffer _ p l _ _ _ _ _ hp (ih rfl)
  | dfLamapp Γ' t Q C _ _ _ e _ hQ hPn ih =>
      subst hΓ
      exact .dfLamapp _ t _ _ _ _ _ _ (ih (Γ₁ := t :: Γ₁) rfl)
        (Network.lem_weakening_general FSig D Θ Γ Δ Γ₁ Q t e hQ) hPn
  | offer Γ' p bs as l C _ t' _ e' hp hBrs _ ih =>
      subst hΓ
      refine .offer _ p _ _ l _ _ _ _ _ hp ?_ (ih rfl)
      intro l' P' hmem
      rw [Network.shiftBrs_eq_map, Network.shiftBrs_eq_map, ← List.map_append,
        List.mem_map] at hmem
      obtain ⟨b, hb, hEq⟩ := hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hEq
      exact Network.lem_weakening_general FSig D Θ Γ Δ Γ₁ b.2 t' e' (hBrs b.1 b.2 hb)
  | lam Γ' t τ' ē' C _ _ _ hPn ih =>
      subst hΓ; exact .lam _ t τ' ē' _ _ _ (ih (Γ₁ := t :: Γ₁) rfl) hPn
  | appR Γ' P' C _ _ _ _ e hP' _ ih =>
      subst hΓ
      exact .appR _ _ _ _ _ _ _ _
        (Network.lem_weakening_general FSig D Θ Γ Δ Γ₁ P' _ e hP') (ih rfl)
  | ifThen Γ' P' P2 C _ t' _ e' hP' hP2 _ ih =>
      subst hΓ
      exact .ifThen _ _ _ _ _ _ _ _
        (Network.lem_weakening_general FSig D Θ Γ Δ Γ₁ P' _ e' hP')
        (Network.lem_weakening_general FSig D Θ Γ Δ Γ₁ P2 t' e' hP2) (ih rfl)
  | ifElse Γ' P' P1 C _ t' _ e' hP' hP1 _ ih =>
      subst hΓ
      exact .ifElse _ _ _ _ _ _ _ _
        (Network.lem_weakening_general FSig D Θ Γ Δ Γ₁ P' _ e' hP')
        (Network.lem_weakening_general FSig D Θ Γ Δ Γ₁ P1 t' e' hP1) (ih rfl)
  | handleEff Γ' P' eff tx tk tr C P_ret _ t' _ e' qs sig
      hSig hName hSigPs hLen hNodup hTx hTk hΘ _ hRet hP'T ih =>
      subst hΓ
      refine .handleEff _ _ eff tx tk tr _ _ _ _ _ _ qs sig
        hSig hName hSigPs hLen hNodup hTx hTk hΘ (ih (Γ₁ := tk :: tx :: Γ₁) rfl) ?_ ?_
      · exact Network.lem_weakening_general FSig D Θ Γ Δ (tr :: Γ₁) P_ret t' e' hRet
      · exact Network.lem_weakening_general FSig D Θ Γ Δ Γ₁ P' tr (eff :: e') hP'T
  | handleRet Γ' P' eff tx tk tr P_eff C _ t' _ e' qs sig
      hSig hName hSigPs hLen hNodup hTx hTk hΘ hEff _ hP'T ih =>
      subst hΓ
      refine .handleRet _ _ eff tx tk tr _ _ _ _ _ _ qs sig
        hSig hName hSigPs hLen hNodup hTx hTk hΘ ?_ (ih (Γ₁ := tr :: Γ₁) rfl) ?_
      · exact Network.lem_weakening_general FSig D Θ Γ Δ (tk :: tx :: Γ₁) P_eff t' e' hEff
      · exact Network.lem_weakening_general FSig D Θ Γ Δ Γ₁ P' tr (eff :: e') hP'T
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
      simpa using Network.lem_weakening_general FSig D Θ Γ Δ (t :: .bot :: Γ₁) b.2 t' e'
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
      exact .compute _ _ (Network.ProcRed_shift hWFD Γ₁.length Δ.length hRed)
  | prune q brs brs' hSub hNe =>
      simp only [Network.shiftProc]
      refine .prune q _ _ ?_ ?_
      · rw [Network.shiftBrs_eq_map, Network.shiftBrs_eq_map]
        exact hSub.map _
      · cases brs' with
        | nil => exact absurd rfl hNe
        | cons b rest => simp [Network.shiftBrs]
  | commute Fr B P hSide =>
      rw [Network.shiftProc_frame_fill, DegenerateFrame.shift_fill,
          DegenerateFrame.shift_fill, Network.shiftProc_frame_fill]
      have hFrame :
          Network.shiftFrame (Γ₁.length + B.binderCount) Δ.length
              (Network.shiftFrame 0 B.binderCount Fr)
            = Network.shiftFrame 0 (B.shift Γ₁.length Δ.length).binderCount
                (Network.shiftFrame Γ₁.length Δ.length Fr) := by
        rw [DegenerateFrame.binderCount_shift]
        have := Network.shift_comm_frame Γ₁.length Δ.length B.binderCount 0 Fr
        simpa using this.symm
      rw [hFrame]
      refine .commute (Network.shiftFrame Γ₁.length Δ.length Fr)
        (B.shift Γ₁.length Δ.length) _ ?_
      -- Shifting keeps a handler's effect, and weakening keeps the witness row.
      rintro h hFr t Q hB
      cases B with
      | select p l => exact absurd hB (by simp [DegenerateFrame.shift])
      | offer p l => exact absurd hB (by simp [DegenerateFrame.shift])
      | lamapp t0 Q0 =>
          simp only [DegenerateFrame.shift, DegenerateFrame.lamapp.injEq] at hB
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
              · exact Network.lem_weakening_general FSig D Θ Γ Δ Γ₁ Q0 t0 ē' hQ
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
                  Network.lem_weakening_general FSig D Θ Γ Δ Γ₁ P0 _ ē' hQ⟩
      cases hd with
      | mk e tx tk be tr br =>
          simpa [Network.shiftHandler, Network.Handler.retVarTy, Network.Handler.retBody]
            using this
  | narrow τ₀ τ' B Q hs hp hQ =>
      obtain ⟨ē', hSubset, hQ'⟩ := hQ
      simp only [Network.shiftProc, Network.shiftVal]
      exact .narrow _ _ _ _ hs hp ⟨ē', hSubset,
        Network.lem_weakening_general FSig D Θ Γ Δ Γ₁ Q τ' ē' hQ'⟩
  | bottom R =>
      simp only [Network.shiftProc, Network.shiftVal]
      exact .bottom _
  | muUnfold t q brs =>
      rw [Network.shiftProc_mu_unfold, Network.shiftProc_mu]
      exact .muUnfold _ _ _
  | botLam =>
      simp only [Network.shiftProc, Network.shiftVal]
      exact .botLam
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
      rw [DegenerateCtx.shift_fill, DegenerateCtx.shift_fill, hIdx]
      refine .step _ _ (O.shift Γ₁.length Δ.length) τ₁ ē₁ (typedDegCtx_weaken hCtx) ?_ ?_
      · rw [DegenerateCtx.tyCtx_shift, ← List.append_assoc, ← List.append_assoc]
        exact Network.lem_weakening_general FSig D Θ Γ Δ (O.tyCtx ++ Γ₁) R τ₁ ē₁
          (by rw [← List.append_assoc] at hR; exact hR)
      · rw [DegenerateCtx.tyCtx_shift, ← List.append_assoc, ← List.append_assoc]
        exact prophecyRed_shift hWFD (by rw [← List.append_assoc] at hStep; exact hStep)
  | retype _ _ hP hP' hE =>
      exact .retype _ _ (Network.lem_weakening_general FSig D Θ Γ Δ Γ₁ _ τ ē hP)
        (Network.lem_weakening_general FSig D Θ Γ Δ Γ₁ _ τ ē hP')
        (Network.eraseProc_shift_congr hE)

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
      (ctx.fill (Proc.raise eff (Proc.val v))) τ ē) :
    eff ∈ ē := by
  obtain ⟨τ', ē', hEC, hInner⟩ :=
    Network.lem_effectsToContexts FSig D hWFF hWFD Θ Γ ctx τ ē _ hTyped
  obtain ⟨sig, -, -, -, -, -, hMem, -, -⟩ :=
    Network.lem_inv_raise FSig D hWFF Θ Γ eff (Proc.val v) τ' ē' hInner
  rcases Network.lem_TypedEC_effRow hEC eff hMem with h1 | h2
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
-- `lem_inv_raise` (every typing of an applied raise has codomain above the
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
    Network.lem_effectsToContexts FSig D hWFF hWFD Θ Γ ctx τ ē _ hWhole
  have hPn := Network.lem_pn_in_pctx FSig D hWFF hWFD Θ Γ _ τh ēh hA
  have hVar := hFill τh ēh hA
  have hEC' := Network.lem_weakening_TypedEC FSig D Θ Γ [τret] ctx τh τ ēh ē hEC
  simp only [List.length_cons, List.length_nil, List.singleton_append] at hEC'
  exact Network.lem_contextSub FSig D hWFF hWFD Θ (τret :: Γ)
    (Network.shiftEvalCtx 0 1 ctx) τh τ ēh ē hEC' _
    (.sub Θ _ _ τh τh [] ēh hVar (Network.TySub.refl Θ τh hPn.1)
      ⟨List.nil_subset _, hPn.2⟩)

/-- Two raises of the same effect, each under an evaluation context of a typed term: both
values type at the effect's (unique) argument type, and either raise types wherever the
other does.  Used by the `retype` cases of `raise_prophecy{,_converse}`. -/
theorem raise_retype_typed
    (hWFF : Network.WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : TyCtx} {ctx ctx' : Network.EvalCtx} {eff : Effect} {v v' : Network.Val}
    {τ : Ty} {ē : List Effect}
    (hS : Network.TypedN FSig D Θ Γ (ctx.fill (Proc.raise eff (Proc.val v))) τ ē)
    (hS' : Network.TypedN FSig D Θ Γ (ctx'.fill (Proc.raise eff (Proc.val v'))) τ ē) :
    ∃ τarg, Network.TypedN FSig D Θ Γ (Proc.val v) τarg [] ∧
      Network.TypedN FSig D Θ Γ (Proc.val v') τarg [] ∧
      (∀ (τh : Ty) (ēh : List Effect),
        Network.TypedN FSig D Θ Γ (Proc.raise eff (Proc.val v')) τh ēh →
        Network.TypedN FSig D Θ Γ (Proc.raise eff (Proc.val v)) τh ēh) ∧
      (∀ (τh : Ty) (ēh : List Effect),
        Network.TypedN FSig D Θ Γ (Proc.raise eff (Proc.val v)) τh ēh →
        Network.TypedN FSig D Θ Γ (Proc.raise eff (Proc.val v')) τh ēh) := by
  obtain ⟨τh, ēh, -, hA⟩ := Network.lem_effectsToContexts FSig D hWFF hWFD Θ Γ ctx τ ē _ hS
  obtain ⟨τh', ēh', -, hA'⟩ := Network.lem_effectsToContexts FSig D hWFF hWFD Θ Γ ctx' τ ē _ hS'
  obtain ⟨sig, hSig, hName, hLen, hNodup, hPs, -, hv, -⟩ :=
    Network.lem_inv_raise FSig D hWFF Θ Γ eff _ τh ēh hA
  obtain ⟨sig', hSig', hName', -, -, -, -, hv', -⟩ :=
    Network.lem_inv_raise FSig D hWFF Θ Γ eff _ τh' ēh' hA'
  have huniq : ∀ s ∈ FSig, s.name = eff.name → s = sig := fun s hs hn =>
    List.inj_on_of_nodup_map hWFF.1 hs hSig (hn.trans hName.symm)
  obtain rfl := huniq sig' hSig' hName'
  -- retyping one raise as the other: invert, then rebuild with the other value
  have conv : ∀ {w w' : Network.Val},
      Network.TypedN FSig D Θ Γ (Proc.val w)
        (Network.substPNamesTy sig'.params eff.params sig'.argType) [] →
      ∀ (τh : Ty) (ēh : List Effect),
        Network.TypedN FSig D Θ Γ (Proc.raise eff (Proc.val w')) τh ēh →
        Network.TypedN FSig D Θ Γ (Proc.raise eff (Proc.val w)) τh ēh := by
    intro w w' hw τh ēh hR
    obtain ⟨s, hs, hn, -, -, -, hIn, -, hSub⟩ :=
      Network.lem_inv_raise FSig D hWFF Θ Γ eff _ τh ēh hR
    obtain rfl := huniq s hs hn
    have hPn := Network.lem_pn_in_pctx FSig D hWFF hWFD Θ Γ _ τh ēh hR
    exact .sub _ _ _ _ _ _ _ (.raise _ _ s eff _ hs hn hLen hNodup hPs hw) hSub
      ⟨fun x hx => by simp at hx; exact hx ▸ hIn, hPn.2⟩
  exact ⟨_, hv, hv', conv hv, conv hv'⟩

-- The shape of `raise_prophecy`'s induction, isolated so that `O` can be the
-- recursion target.  `hEq` is the only interesting hypothesis: it says the
-- degenerate context `O` and the evaluation context `ctx` decompose the *same*
-- term, and the whole proof is the case analysis of how they can overlap.
--
-- `EvalCtx.fill` folds from the left, so `ctx` is taken apart with
-- `EvalCtx.eq_nil_or_snoc` / `EvalCtx.fill_snoc` (outermost frame last), which
-- is the order `DegenerateCtx.frame` presents its own frame in.
--
-- Written as structural recursion on `O` rather than with `induction`, since
-- `DegenerateCtx` is mutually inductive with `DegenerateHdlCtx`.  No case
-- recurses into a `DegenerateHdlCtx`: when `O = handle P' hc` the raise sits in
-- the scrutinee `P'` and the step is inside the handler, so the two never
-- interleave.
/-- At the hole, the inner row is below the outer one (only `hole` and `sub`
build a `TypedDegenerateCtx` for `.hole`). -/
theorem TypedDegenerateCtx.hole_effRow_sub {Γ : TyCtx} {τ₁ τ : Ty} {ē₁ ē : List Effect}
    (h : TypedDegenerateCtx FSig D Θ Γ .hole τ₁ ē₁ τ ē) : ē₁ ⊆ ē := by
  generalize hO : (DegenerateCtx.hole) = O at h
  induction h with
  | hole => exact fun x hx => hx
  | sub _ _ _ _ _ _ _ _ _ _ _ _ hE1 hE2 _ ih => exact fun x hx => hE2.1 (ih hO (hE1.1 hx))
  | _ => exact absurd hO (by simp)

theorem raise_prophecy_aux
    (hWFF : Network.WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    (eff : Effect) :
    ∀ (O : DegenerateCtx) (ctx : Network.EvalCtx) (v : Network.Val) (R R' : Proc)
      (Γ : TyCtx) (τ τ₁ : Ty) (ē ē₁ : List Effect),
      eff ∉ ctx.boundHandlers →
      TypedDegenerateCtx FSig D Θ Γ O τ₁ ē₁ τ ē →
      Network.TypedN FSig D Θ (O.tyCtx ++ Γ) R τ₁ ē₁ →
      ProphecyRed FSig D Θ (O.tyCtx ++ Γ) ē₁ R R' →
      ctx.fill (Proc.raise eff (Proc.val v)) = O.fill R →
      ∃ (ctx' : Network.EvalCtx) (v' : Network.Val) (τarg : Ty),
        eff ∉ ctx'.boundHandlers ∧
        O.fill R' = ctx'.fill (Proc.raise eff (Proc.val v')) ∧
        ProphecyProcRedStar FSig D Θ Γ τarg [] (Proc.val v) (Proc.val v') ∧
        ∀ (τret : Ty),
          (∀ (τh : Ty) (ēh : List Effect),
            Network.TypedN FSig D Θ Γ
              (Proc.raise eff (Proc.val v)) τh ēh →
            Network.TypedN FSig D Θ (τret :: Γ) (Proc.val (Network.Val.var 0)) τh []) →
          ProphecyProcRedStar FSig D Θ (τret :: Γ) τ ē
            ((Network.shiftEvalCtx 0 1 ctx).fill (Proc.val (Network.Val.var 0)))
            ((Network.shiftEvalCtx 0 1 ctx').fill (Proc.val (Network.Val.var 0)))
  -- `R` is the whole term; case on which prophecy rule fired.
  | .hole => by
      intro ctx v R R' Γ τ τ₁ ē ē₁ hNB hCtx hR hStep hEq
      simp only [DegenerateCtx.fill] at hEq ⊢
      cases hStep with
      | compute R0 R0' hProcRed =>
          -- `ℰ[raise_eff v]` is stuck (this is where `eff ∉ bh(ℰ)` is used)
          subst hEq
          exact absurd hProcRed (Network.raise_not_redex hNB)
      | prune q brs brs' hSub hNe =>
          -- an `&_q {…}` is never an evaluation-context fill of an applied raise
          exact absurd hEq Network.EvalCtx.fill_raise_ne_offer
      | muUnfold _ _ _ =>
          exact absurd hEq Network.EvalCtx.fill_raise_ne_mu
      | botLam =>
          -- `λ x:⊥. ⊥` is a value, never an evaluation-context fill of a raise
          exact absurd hEq (Network.EvalCtx.fill_raise_ne_val ctx _ _ _)
      | botVar _ _ =>
          exact absurd hEq (Network.EvalCtx.fill_raise_ne_val ctx _ _ _)
      | bottom P0 =>
          -- `⊥ P₀`: the raise must sit in `P₀`, and the step replaces `⊥` by
          -- `λ x:⊥. ⊥` in the frame (the appendix's Bottom2 case).
          obtain ⟨ctx₀, rfl, hP0⟩ := Network.EvalCtx.fill_raise_appR_shape hEq
          · refine ⟨ctx₀ ++ [.appR (.lam .bot (.val .bot))], v, τ, ?_, ?_, .refl _, ?_⟩
            · intro hMem
              exact hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr
                (Or.inl (((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hMem).elim id
                  (by simp [Network.EvalCtx.boundHandlers]))))
            · rw [Network.EvalCtx.fill_snoc, ← hP0]; rfl
            · intro τret hFill
              have hWhole : Network.TypedN FSig D Θ Γ
                  ((ctx₀ ++ [Network.Frame.appR .bot]).fill
                    (Proc.raise eff (Proc.val v))) τ ē := by
                rw [hEq]
                exact Prophecy.TypedDegenerateCtx.fill_typed hWFF hWFD hCtx _
                  (by simpa [DegenerateCtx.tyCtx] using hR)
              have hT := raise_fill_typed hWFF hWFD hWhole hFill
              rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
                Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc] at *
              simp only [Network.shiftFrame, Network.shiftVal, Network.Frame.fill] at hT ⊢
              exact ProphecyProcRedStar.single
                (.step _ _ .hole τ ē (.hole _ τ ē) (by simpa [DegenerateCtx.tyCtx] using hT)
                  (.bottom _))
      | narrow τ₀ τ' B Q hs hp hQ =>
          -- `(λ x:τ₀. B) Q` with the raise inside `Q`: only the λ's annotation changes
          have hē₁ : ē₁ ⊆ ē := TypedDegenerateCtx.hole_effRow_sub hCtx
          obtain ⟨ctx₀, rfl, hP0⟩ := Network.EvalCtx.fill_raise_appR_shape hEq
          simp only [DegenerateCtx.tyCtx, List.nil_append] at hR hQ
          obtain ⟨ē', hSubset, hQ'⟩ := hQ
          refine ⟨ctx₀ ++ [.appR (.lam τ' B)], v, τ, ?_, ?_, .refl _, ?_⟩
          · intro hMem
            refine hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl ?_))
            exact ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hMem).elim id
              (by simp [Network.EvalCtx.boundHandlers])
          · rw [Network.EvalCtx.fill_snoc, ← hP0]; rfl
          · intro τret hFill
            have hTside : Network.TypedN FSig D Θ (τret :: Γ)
                ((Network.shiftEvalCtx 0 1 ctx₀).fill (Proc.val (Network.Val.var 0))) τ' ē' :=
              raise_fill_typed hWFF hWFD (by rw [← hP0]; exact hQ') hFill
            have hWhole : Network.TypedN FSig D Θ Γ
                ((ctx₀ ++ [Network.Frame.appR (.lam τ₀ B)]).fill
                  (Proc.raise eff (Proc.val v))) τ ē := by
              rw [hEq]
              exact Prophecy.TypedDegenerateCtx.fill_typed hWFF hWFD hCtx _
                (by simpa [DegenerateCtx.tyCtx] using hR)
            have hT := raise_fill_typed hWFF hWFD hWhole hFill
            rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
              Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc] at *
            simp only [Network.shiftFrame, Network.shiftVal, Network.Frame.fill] at hT ⊢
            exact ProphecyProcRedStar.single
              (.step _ _ .hole τ ē (.hole _ τ ē) (by simpa [DegenerateCtx.tyCtx] using hT)
                (.narrow _ _ _ _ hs hp ⟨ē', fun x hx => hē₁ (hSubset hx), hTside⟩))
      | handleRet P0 hd hSide =>
          -- `handle P₀ hd` with the raise inside `P₀`: the handler frame becomes
          -- the `(λ x:τ_r. P_ret) •` frame, and the raise is untouched
          have hē₁ : ē₁ ⊆ ē := TypedDegenerateCtx.hole_effRow_sub hCtx
          obtain ⟨ctx₀, rfl, hP0⟩ := Network.EvalCtx.fill_raise_handle_shape hEq
          simp only [DegenerateCtx.tyCtx, List.nil_append] at hR hSide
          obtain ⟨ē', hSubset, hNotIn, hQ⟩ := hSide
          refine ⟨ctx₀ ++ [.appR (.lam hd.retVarTy hd.retBody)], v, τ, ?_, ?_, .refl _, ?_⟩
          · intro hMem
            refine hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl ?_))
            exact ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hMem).elim id
              (by simp [Network.EvalCtx.boundHandlers])
          · rw [Network.EvalCtx.fill_snoc, ← hP0]; rfl
          · intro τret hFill
            -- the continuation body: the same step, with `#0` in place of the raise
            have hTside : Network.TypedN FSig D Θ (τret :: Γ)
                ((Network.shiftEvalCtx 0 1 ctx₀).fill (Proc.val (Network.Val.var 0)))
                hd.retVarTy ē' :=
              raise_fill_typed hWFF hWFD (by rw [← hP0]; exact hQ) hFill
            have hWhole : Network.TypedN FSig D Θ Γ
                ((ctx₀ ++ [Network.Frame.handle hd]).fill (Proc.raise eff (Proc.val v))) τ ē := by
              rw [hEq]
              exact Prophecy.TypedDegenerateCtx.fill_typed hWFF hWFD hCtx _
                (by simpa [DegenerateCtx.tyCtx] using hR)
            have hT := raise_fill_typed hWFF hWFD hWhole hFill
            rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
              Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc] at *
            simp only [Network.shiftFrame, Network.Frame.fill] at hT ⊢
            refine ProphecyProcRedStar.single
              (.step _ _ .hole τ ē (.hole _ τ ē) (by simpa [DegenerateCtx.tyCtx] using hT) ?_)
            have := ProphecyRed.handleRet (FSig := FSig) (D := D) (Θ := Θ) (Γ := τret :: Γ)
              (ē := ē) ((Network.shiftEvalCtx 0 1 ctx₀).fill (Proc.val (Network.Val.var 0)))
              (Network.shiftHandler 0 1 hd)
              ⟨ē', fun x hx => hē₁ (hSubset hx), by
                  cases hd with
                  | mk e tx tk be tr br =>
                      simpa [Network.shiftHandler, Network.Handler.eff] using hNotIn,
                by
                  cases hd with
                  | mk e tx tk be tr br =>
                      simpa [Network.shiftHandler, Network.Handler.retVarTy] using hTside⟩
            cases hd with
            | mk e tx tk be tr br =>
                simpa [Network.shiftHandler, Network.Handler.retVarTy, Network.Handler.retBody]
                  using this
      | commute Fr B P hSide =>
          simp only [DegenerateCtx.tyCtx, List.nil_append] at hR hSide
          -- `ℬ[P]` is never a value, so `ℱ` must be `ctx`'s outermost frame.
          obtain ⟨ctx₀, rfl, hB⟩ := Network.EvalCtx.fill_raise_frame_shape
            (X := B.fill P) (by cases B <;> simp [DegenerateFrame.fill]) hEq
          cases B with
          | select p l =>
              exact absurd hB.symm Network.EvalCtx.fill_raise_ne_select
          | offer p l =>
              exact absurd hB.symm Network.EvalCtx.fill_raise_ne_offer
          | lamapp t Q =>
              -- ℬ = (λ x:t. •) Q, and the raise must sit in `Q`, so
              -- `ctx = ctx₁ ++ [appR (λ t. P), ℱ]`.
              simp only [DegenerateFrame.fill] at hB
              obtain ⟨ctx₁, rfl, hQ⟩ := Network.EvalCtx.fill_raise_appR_shape hB.symm
              · refine ⟨ctx₁ ++ [.appR (.lam t ((Network.shiftFrame 0 1 Fr).fill P))], v, τ,
                  ?_, ?_, .refl _, ?_⟩
                · -- an `appR` frame binds no handlers, so this is `hNB` on `ctx₁`
                  intro hMem
                  refine hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr
                    (Or.inl ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl ?_))))
                  exact ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hMem).elim id
                    (by simp [Network.EvalCtx.boundHandlers])
                · simp only [DegenerateFrame.fill, DegenerateFrame.binderCount]
                  rw [Network.EvalCtx.fill_snoc, ← hQ]
                  rfl
                · intro τret hFill
                  -- the whole term stays well typed with `#0` in the hole
                  have hWhole : Network.TypedN FSig D Θ Γ
                      ((ctx₁ ++ [Network.Frame.appR (.lam t P)] ++ [Fr]).fill
                        (Proc.raise eff (Proc.val v))) τ ē := by
                    rw [hEq]
                    exact Prophecy.TypedDegenerateCtx.fill_typed hWFF hWFD hCtx _
                      (by simpa [DegenerateCtx.tyCtx] using hR)
                  have hT := raise_fill_typed hWFF hWFD hWhole hFill
                  -- both sides, with the shifts pushed in
                  have hLHS : (Network.shiftEvalCtx 0 1
                        (ctx₁ ++ [Network.Frame.appR (.lam t P)] ++ [Fr])).fill
                        (Proc.val (Network.Val.var 0))
                      = (Network.shiftFrame 0 1 Fr).fill
                          (Proc.app (Proc.val (.lam t (Network.shiftProc 1 1 P)))
                            ((Network.shiftEvalCtx 0 1 ctx₁).fill
                              (Proc.val (Network.Val.var 0)))) := by
                    rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
                      Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
                    rfl
                  have hRHS : (Network.shiftEvalCtx 0 1
                        (ctx₁ ++ [Network.Frame.appR
                          (.lam t ((Network.shiftFrame 0 1 Fr).fill P))])).fill
                        (Proc.val (Network.Val.var 0))
                      = Proc.app (Proc.val (.lam t
                          (Network.shiftProc 1 1 ((Network.shiftFrame 0 1 Fr).fill P))))
                          ((Network.shiftEvalCtx 0 1 ctx₁).fill
                            (Proc.val (Network.Val.var 0))) := by
                    rw [Network.shiftEvalCtx_snoc, Network.EvalCtx.fill_snoc]
                    rfl
                  -- the frame's two shifts commute (`shift_comm_frame 0 1 1 0`)
                  have hSC : Network.shiftProc 1 1 ((Network.shiftFrame 0 1 Fr).fill P)
                      = (Network.shiftFrame 0 1 (Network.shiftFrame 0 1 Fr)).fill
                          (Network.shiftProc 1 1 P) := by
                    rw [Network.shiftProc_frame_fill]
                    have hC := Network.shift_comm_frame 0 1 1 0 Fr
                    simp only [Nat.zero_add, Nat.add_zero] at hC
                    rw [hC]
                  have hT2 : Network.TypedN FSig D Θ (τret :: Γ)
                      ((Network.shiftFrame 0 1 Fr).fill
                        (Proc.app (Proc.val (.lam t (Network.shiftProc 1 1 P)))
                          ((Network.shiftEvalCtx 0 1 ctx₁).fill
                            (Proc.val (Network.Val.var 0))))) τ ē := by
                    rw [← hLHS]; exact hT
                  rw [hLHS, hRHS, hSC]
                  refine ProphecyProcRedStar.single
                    (.step _ _ .hole τ ē (.hole _ τ ē) hT2 ?_)
                  simp only [DegenerateCtx.tyCtx, List.nil_append]
                  -- the same `commute`, one binder deeper
                  refine ProphecyRed.commute (Network.shiftFrame 0 1 Fr)
                    (DegenerateFrame.lamapp t
                      ((Network.shiftEvalCtx 0 1 ctx₁).fill (Proc.val (Network.Val.var 0))))
                    (Network.shiftProc 1 1 P) ?_
                  -- side condition: `ℰ₁[#0]` still types without `h.eff`
                  rintro h hFrEq t' Q' hBEq
                  simp only [DegenerateFrame.lamapp.injEq] at hBEq
                  obtain ⟨rfl, rfl⟩ := hBEq
                  cases Fr with
                  | handle h₀ =>
                      simp only [Network.shiftFrame, Network.Frame.handle.injEq] at hFrEq
                      subst hFrEq
                      obtain ⟨ē', hSub', hNotIn, hQty⟩ := hSide h₀ rfl t Q rfl
                      refine ⟨ē', fun x hx =>
                        Prophecy.TypedDegenerateCtx.hole_effRow_sub hCtx (hSub' hx), ?_, ?_⟩
                      · cases h₀ with
                        | mk e tx tk be tr br =>
                            simpa [Network.shiftHandler, Network.Handler.eff] using hNotIn
                      · exact raise_fill_typed hWFF hWFD (by rw [hQ] at hQty; exact hQty) hFill
                    | appL _ => simp [Network.shiftFrame] at hFrEq
                    | appR _ => simp [Network.shiftFrame] at hFrEq
                    | ite _ _ => simp [Network.shiftFrame] at hFrEq
                    | raise _ => simp [Network.shiftFrame] at hFrEq
  -- Three sub-shapes, on whether `C.fill R` is a value:
  --   * not a value ⇒ `Fr` is `ctx`'s outermost frame and `C.fill R = ctx₀.fill A`,
  --     so RECURSE on `C` with `ctx₀`; lift the result through `Fr`.
  --   * a value, `Fr = appL P2` ⇒ the raise is in `P2` and the step is in the
  --     function position (side branch).
  --   * a value, `Fr = appR w` ⇒ `ctx = []`, `C.fill R = .val v`: this is THE
  --     case that produces `v ⇝ v'`, and `ctx' = ctx`, so the continuation
  --     clause is `refl`.
  --   * `Fr = ite`/`handle` with a value inner: impossible.
  | .frame Fr C => by
      intro ctx v R R' Γ τ τ₁ ē ē₁ hNB hCtx hR hStep hEq
      simp only [DegenerateCtx.fill, DegenerateCtx.tyCtx] at hEq hR hStep ⊢
      obtain ⟨τm, ēm, hC, hEC⟩ := Prophecy.TypedDegenerateCtx.inv_frame hWFF hWFD hCtx
      by_cases hV : ∃ w : Network.Val, C.fill R = Proc.val w
      · obtain ⟨w, hw⟩ := hV
        -- `C` produces a value, so it is a `lam` or `fix` context (`hole` would
        -- make `R` itself a value, and values do not step)
        cases Fr with
        | ite _ _ =>
            exact absurd (hw ▸ hEq) Network.EvalCtx.fill_raise_ne_ite
        | handle hd =>
            obtain ⟨ctx₀, rfl, hX⟩ :=
              Network.EvalCtx.fill_raise_handle_shape (hw ▸ hEq)
            exact absurd hX.symm (Network.EvalCtx.fill_raise_ne_val ctx₀ _ _ _)
        | appR w' =>
            -- `ctx.fill (raise eff (val v))` is never `.app (.val w') (.val w)`.
            exact absurd (by simpa [Network.Frame.fill, hw] using hEq)
              Network.EvalCtx.fill_raise_ne_app_val
        | raise e =>
            -- v-STEP: `ctx = []`, the step is inside the raise's argument
            rcases Network.EvalCtx.fill_raise_raise_shape
              (by simpa [Network.Frame.fill, hw] using hEq) with
              ⟨rfl, rfl, hvv⟩ | ⟨ctx₀, rfl, hbad⟩
            · simp only [Proc.val.injEq] at hvv
              subst hvv
              cases C with
              | hole =>
                  -- v-STEP with the redex being the raised value itself: the only
                  -- prophecy rule that reduces a value is `botLam`, which turns
                  -- `λ x:⊥. ⊥` into `⊥`.
                  simp only [DegenerateCtx.fill] at hw
                  subst hw
                  obtain ⟨hw' | ⟨i, rfl, hi⟩, rfl⟩ := Prophecy.ProphecyRed.from_val hStep
                  swap
                  · -- `botVar`: a `⊥`-typed variable is raised, and becomes `⊥`
                    refine ⟨[], .bot, .bot, hNB, ?_, ?_, ?_⟩
                    · rw [Network.EvalCtx.fill_nil]
                      simp [Network.Frame.fill, DegenerateCtx.fill]
                    · refine ProphecyProcRedStar.single ?_
                      exact ProphecyProcRed.step (FSig := FSig) (D := D) (Θ := Θ) (Γ := Γ)
                        (τ := .bot) (ē := []) _ _ .hole .bot [] (.hole _ _ _)
                        (by simpa [DegenerateCtx.tyCtx] using
                          (Network.TypedN.var Θ Γ i .bot hi (by simp [Network.pnTy])))
                        (by simpa [DegenerateCtx.tyCtx] using
                          (Prophecy.ProphecyRed.botVar (FSig := FSig) (D := D) (Θ := Θ)
                            (ē := []) i hi))
                    · intro τret _; exact .refl _
                  subst hw'
                  refine ⟨[], .bot, .arrow .bot [] .bot, hNB, ?_, ?_, ?_⟩
                  · rw [Network.EvalCtx.fill_nil]
                    simp [Network.Frame.fill, DegenerateCtx.fill]
                  · refine ProphecyProcRedStar.single ?_
                    exact ProphecyProcRed.step (FSig := FSig) (D := D) (Θ := Θ) (Γ := Γ)
                      (τ := .arrow .bot [] .bot) (ē := []) _ _ .hole (.arrow .bot [] .bot) []
                      (.hole _ _ _)
                      (by
                        simpa [DegenerateCtx.tyCtx] using
                          (Network.TypedN.abs Θ Γ .bot .bot [] _ (.bot Θ _)
                            (by simp [Network.pnTy, Network.pnEffRow])))
                      (by simpa [DegenerateCtx.tyCtx] using Prophecy.ProphecyRed.botLam)
                  · intro τret _; exact .refl _
              | lam t C' =>
                  simp only [DegenerateCtx.fill, Proc.val.injEq] at hw
                  subst hw
                  obtain ⟨τ', ē', hPn, hCore⟩ := Prophecy.TypedDegenerateCtx.inv_lam hC
                  refine ⟨[], .lam t (C'.fill R'), .arrow t ē' τ', hNB, ?_, ?_, ?_⟩
                  · rw [Network.EvalCtx.fill_nil]; simp [Network.Frame.fill, DegenerateCtx.fill]
                  · refine ProphecyProcRedStar.single ?_
                    exact ProphecyProcRed.step (FSig := FSig) (D := D) (Θ := Θ) (Γ := Γ)
                      (τ := .arrow t ē' τ') (ē := []) R R' (.lam t C') τ₁ ē₁ hCore
                      (by simpa [DegenerateCtx.tyCtx] using hR)
                      (by simpa [DegenerateCtx.tyCtx] using hStep)
                  · intro τret _; exact .refl _
              | fix tf t C' =>
                  simp only [DegenerateCtx.fill, Proc.val.injEq] at hw
                  subst hw
                  obtain ⟨τ', ē', rfl, hPn, hCore⟩ := Prophecy.TypedDegenerateCtx.inv_fix hC
                  refine ⟨[], .fix (.arrow t ē' τ') t (C'.fill R'), .arrow t ē' τ', hNB, ?_,
                    ?_, ?_⟩
                  · rw [Network.EvalCtx.fill_nil]; simp [Network.Frame.fill, DegenerateCtx.fill]
                  · refine ProphecyProcRedStar.single ?_
                    exact ProphecyProcRed.step (FSig := FSig) (D := D) (Θ := Θ) (Γ := Γ)
                      (τ := .arrow t ē' τ') (ē := []) R R' (.fix (.arrow t ē' τ') t C')
                      τ₁ ē₁ hCore
                      (by simpa [DegenerateCtx.tyCtx] using hR)
                      (by simpa [DegenerateCtx.tyCtx] using hStep)
                  · intro τret _; exact .refl _
              | frame Fr'' C'' =>
                  cases Fr'' <;> simp [DegenerateCtx.fill, Network.Frame.fill] at hw
              | degFrame df'' C'' =>
                  cases df'' <;> simp [DegenerateCtx.fill, DegenerateFrame.fill] at hw
              | _ => simp [DegenerateCtx.fill] at hw
            · exact absurd hbad.symm (Network.EvalCtx.fill_raise_ne_val ctx₀ _ _ _)
        | appL P2 =>
            -- SIDE BRANCH: the raise is in the argument, the step in the
            -- function, which is a value
            obtain ⟨ctx₀, rfl, hP2⟩ :=
              Network.EvalCtx.fill_raise_appR_shape (by simpa [Network.Frame.fill, hw] using hEq)
            · obtain ⟨w', hw'⟩ :=
                Prophecy.DegenerateCtx.fill_val_of_fill_val hStep hw
              refine ⟨ctx₀ ++ [.appR w'], v, τ, ?_, ?_, .refl _, ?_⟩
              · intro hMem
                exact hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr
                  (Or.inl (((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hMem).elim id
                    (by simp [Network.EvalCtx.boundHandlers]))))
              · rw [Network.EvalCtx.fill_snoc, ← hP2]
                simp [Network.Frame.fill, hw']
              · intro τret hFill
                have hCW := typedDegCtx_weaken (Γ₁ := []) (Δ := [τret]) hC
                simp only [List.nil_append, List.length_nil, List.singleton_append] at hCW
                have hECX := Network.lem_TypedEC_appL_swap (Δ := [τret]) hEC
                  (fun t e hP2ty => raise_fill_typed hWFF hWFD (hP2 ▸ hP2ty) hFill)
                simp only [List.singleton_append] at hECX
                rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
                  Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
                simp only [Network.shiftFrame, Network.Frame.fill]
                -- put both function positions back into `C`-fill form
                rw [show Proc.val (Network.shiftVal 0 1 w)
                      = Network.shiftProc 0 1 (C.fill R) from by rw [hw]; rfl,
                  show Proc.val (Network.shiftVal 0 1 w')
                      = Network.shiftProc 0 1 (C.fill R') from by rw [hw']; rfl,
                  DegenerateCtx.shift_fill, DegenerateCtx.shift_fill]
                refine ProphecyProcRedStar.single
                  (.step _ _ (.frame (.appL _) (C.shift 0 1)) τ₁ ē₁
                    (.frame (τret :: Γ) _ _ τ₁ τm τ ē₁ ēm ē hCW hECX) ?_ ?_)
                · simp only [DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_shift,
                    DegenerateCtx.depth_eq_tyCtx_length, Nat.zero_add]
                  simpa using
                    Network.lem_weakening_general FSig D Θ Γ [τret] C.tyCtx R τ₁ ē₁ hR
                · simp only [DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_shift,
                    DegenerateCtx.depth_eq_tyCtx_length, Nat.zero_add]
                  simpa using prophecyRed_shift (Γ₁ := C.tyCtx) (Δ := [τret]) hWFD hStep
      · simp only [not_exists] at hV
        -- RECURSE: `Fr` is `ctx`'s outermost frame
        obtain ⟨ctx₀, rfl, hInner⟩ := Network.EvalCtx.fill_raise_frame_shape hV hEq
        have hNB₀ : eff ∉ ctx₀.boundHandlers := fun hm =>
          hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
        obtain ⟨ctx'', v', τarg, hNB'', hShape, hVal, hCont⟩ :=
          raise_prophecy_aux hWFF hWFD eff C ctx₀ v R R' Γ τm τ₁ ēm ē₁
            hNB₀ hC hR hStep hInner.symm
        refine ⟨ctx'' ++ [Fr], v', τarg, ?_, ?_, hVal, ?_⟩
        · intro hMem
          rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hMem with h1 | h2
          · exact hNB'' h1
          · exact hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inr h2))
        · rw [Network.EvalCtx.fill_snoc, ← hShape]
        · intro τret hFill
          have hECW := Network.lem_weakening_TypedEC FSig D Θ Γ [τret] [Fr] τm τ ēm ē hEC
          simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil,
            List.singleton_append] at hECW
          rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
            Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
          exact ProphecyProcRedStar.under hWFF hWFD
            (O := .frame (Network.shiftFrame 0 1 Fr) .hole)
            (.frame (τret :: Γ) _ .hole τm τm τ ēm ēm ē (.hole _ τm ēm) hECW)
            (by simpa [DegenerateCtx.tyCtx] using hCont τret hFill)
  -- `select`/`offer` degenerate frames cannot match an evaluation context;
  -- `lamapp` can, but only against an `appR` frame (the raise is then in the
  -- λ's *argument*, and the step happens under the λ).
  | .degFrame df C => by
      intro ctx v R R' Γ τ τ₁ ē ē₁ hNB hCtx hR hStep hEq
      simp only [DegenerateCtx.fill, DegenerateCtx.tyCtx] at hEq hR hStep ⊢
      cases df with
      | select p l =>
          exact absurd hEq (by simpa [DegenerateFrame.fill] using
            Network.EvalCtx.fill_raise_ne_select)
      | offer p l =>
          exact absurd hEq (by simpa [DegenerateFrame.fill] using
            Network.EvalCtx.fill_raise_ne_offer)
      | lamapp t Q =>
          simp only [DegenerateFrame.fill, DegenerateFrame.tyCtx] at hEq hR hStep ⊢
          obtain ⟨ctx₀, rfl, hQ⟩ := Network.EvalCtx.fill_raise_appR_shape hEq
          · obtain ⟨hC, hQty, hPn⟩ :=
              Prophecy.TypedDegenerateCtx.inv_dfLamapp hWFF hWFD hCtx
            refine ⟨ctx₀ ++ [.appR (.lam t (C.fill R'))], v, τ, ?_, ?_, .refl _, ?_⟩
            · intro hMem
              exact hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr
                (Or.inl (((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hMem).elim id
                  (by simp [Network.EvalCtx.boundHandlers]))))
            · rw [Network.EvalCtx.fill_snoc, ← hQ]; rfl
            · intro τret hFill
              have hXty := raise_fill_typed hWFF hWFD (by rw [hQ] at hQty; exact hQty) hFill
              have hCW := typedDegCtx_weaken (Γ₁ := [t]) (Δ := [τret]) hC
              simp only [List.length_cons, List.length_nil, List.cons_append,
                List.nil_append] at hCW
              rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
                Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
              simp only [Network.shiftFrame, Network.shiftVal, Network.Frame.fill]
              rw [DegenerateCtx.shift_fill, DegenerateCtx.shift_fill]
              refine ProphecyProcRedStar.single
                (.step _ _ (.degFrame (.lamapp t _) (C.shift 1 1)) τ₁ ē₁
                  (.dfLamapp (τret :: Γ) t _ _ τ₁ τ ē₁ ē hCW hXty hPn) ?_ ?_)
              · simp only [DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_shift,
                  DegenerateFrame.tyCtx, DegenerateCtx.depth_eq_tyCtx_length]
                have := Network.lem_weakening_general FSig D Θ Γ [τret] (C.tyCtx ++ [t])
                  R τ₁ ē₁ (by simpa using hR)
                simpa [Nat.add_comm] using this
              · simp only [DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_shift,
                  DegenerateFrame.tyCtx, DegenerateCtx.depth_eq_tyCtx_length]
                have := prophecyRed_shift (Γ₁ := C.tyCtx ++ [t]) (Δ := [τret]) hWFD
                  (by simpa using hStep)
                simpa [Nat.add_comm] using this
  -- `&_p {…}` is never an evaluation-context fill of an applied raise.
  | .offer p bs l C as => by
      intro ctx v R R' Γ τ τ₁ ē ē₁ hNB hCtx hR hStep hEq
      exfalso
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
      · simp [Network.EvalCtx.fill, DegenerateCtx.fill] at hEq
      · rw [Network.EvalCtx.fill_snoc] at hEq
        cases g <;> simp [Network.Frame.fill, DegenerateCtx.fill] at hEq
  -- a `λ` value is never an evaluation-context fill of an applied raise.
  | .lam t C => by
      intro ctx v R R' Γ τ τ₁ ē ē₁ hNB hCtx hR hStep hEq
      exfalso
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
      · simp [Network.EvalCtx.fill, DegenerateCtx.fill] at hEq
      · rw [Network.EvalCtx.fill_snoc] at hEq
        cases g <;> simp [Network.Frame.fill, DegenerateCtx.fill] at hEq
  -- `ctx = []` ⇒ the `v ⇝ v'` case again; `ctx₀ ++ [appL P2]` ⇒ side branch
  -- (raise in the function, step in the argument); `ctx₀ ++ [appR w]` ⇒ RECURSE.
  | .appR P' C => by
      intro ctx v R R' Γ τ τ₁ ē ē₁ hNB hCtx hR hStep hEq
      simp only [DegenerateCtx.fill, DegenerateCtx.tyCtx] at hEq hR hStep ⊢
      obtain ⟨τm, hP'ty, hC⟩ := Prophecy.TypedDegenerateCtx.inv_appR hWFF hWFD hCtx
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
      · -- `raise eff v` is not an application, so the empty context is impossible.
        rw [Network.EvalCtx.fill_nil] at hEq
        simp at hEq
      · rw [Network.EvalCtx.fill_snoc] at hEq
        cases g with
        | raise _ => simp [Network.Frame.fill] at hEq
        | ite _ _ => simp [Network.Frame.fill] at hEq
        | handle _ => simp [Network.Frame.fill] at hEq
        | appL P2 =>
            -- SIDE BRANCH: the raise is in the function, the step in the argument
            simp only [Network.Frame.fill, Proc.app.injEq] at hEq
            obtain ⟨hP'eq, rfl⟩ := hEq
            subst hP'eq
            refine ⟨ctx₀ ++ [.appL (C.fill R')], v, τ, ?_, ?_, .refl _, ?_⟩
            · intro hMem
              exact hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr
                (Or.inl (((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hMem).elim id
                  (by simp [Network.EvalCtx.boundHandlers]))))
            · rw [Network.EvalCtx.fill_snoc]; rfl
            · intro τret hFill
              have hXty := raise_fill_typed hWFF hWFD hP'ty hFill
              have hCW := typedDegCtx_weaken (Γ₁ := []) (Δ := [τret]) hC
              simp only [List.nil_append, List.length_nil, List.singleton_append] at hCW
              rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
                Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
              simp only [Network.shiftFrame, Network.Frame.fill]
              rw [DegenerateCtx.shift_fill, DegenerateCtx.shift_fill]
              refine ProphecyProcRedStar.single
                (.step _ _ (.appR _ (C.shift 0 1)) τ₁ ē₁
                  (.appR (τret :: Γ) _ _ τ₁ τm τ ē₁ ē hXty hCW) ?_ ?_)
              · simp only [DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_shift,
                  DegenerateCtx.depth_eq_tyCtx_length, Nat.zero_add]
                simpa using
                  Network.lem_weakening_general FSig D Θ Γ [τret] C.tyCtx R τ₁ ē₁ hR
              · simp only [DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_shift,
                  DegenerateCtx.depth_eq_tyCtx_length, Nat.zero_add]
                simpa using prophecyRed_shift (Γ₁ := C.tyCtx) (Δ := [τret]) hWFD hStep
        | appR w =>
            -- RECURSE: `ctx` and `O` agree on the outermost layer
            simp only [Network.Frame.fill, Proc.app.injEq] at hEq
            obtain ⟨rfl, hInner⟩ := hEq
            have hNB₀ : eff ∉ ctx₀.boundHandlers := fun hm =>
              hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
            obtain ⟨ctx'', v', τarg, hNB'', hShape, hVal, hCont⟩ :=
              raise_prophecy_aux hWFF hWFD eff C ctx₀ v R R' Γ τm τ₁ ē ē₁
                hNB₀ hC hR hStep hInner
            refine ⟨ctx'' ++ [.appR w], v', τarg, ?_, ?_, hVal, ?_⟩
            · intro hMem
              exact hNB'' (((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hMem).elim id
                (by simp [Network.EvalCtx.boundHandlers]))
            · rw [Network.EvalCtx.fill_snoc, ← hShape]; rfl
            · intro τret hFill
              have hWty := Network.lem_weakening_general FSig D Θ Γ [τret] []
                (.val w) (.arrow τm ē τ) ē (by simpa using hP'ty)
              simp only [List.nil_append, List.length_nil, List.singleton_append,
                Network.shiftProc] at hWty
              rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
                Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
              simp only [Network.shiftFrame, Network.Frame.fill]
              exact ProphecyProcRedStar.under hWFF hWFD
                (O := .appR (Proc.val (Network.shiftVal 0 1 w)) .hole)
                (.appR (τret :: Γ) _ .hole τm τm τ ē ē hWty (.hole _ τm ē))
                (by simpa [DegenerateCtx.tyCtx] using hCont τret hFill)
  -- Side branch: `ctx` must end in an `ite` frame (whose hole is the *condition*),
  -- so the raise is in `P'` and the step is in the then-branch.
  | .ifThen P' C P2 => by
      intro ctx v R R' Γ τ τ₁ ē ē₁ hNB hCtx hR hStep hEq
      simp only [DegenerateCtx.fill, DegenerateCtx.tyCtx] at hEq hR hStep ⊢
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hEq; simp at hEq
      · rw [Network.EvalCtx.fill_snoc] at hEq
        cases g with
        | raise _ => simp [Network.Frame.fill] at hEq
        | appL _ => simp [Network.Frame.fill] at hEq
        | appR _ => simp [Network.Frame.fill] at hEq
        | handle _ => simp [Network.Frame.fill] at hEq
        | ite pt pe =>
            simp only [Network.Frame.fill, Proc.ite.injEq] at hEq
            obtain ⟨hP', rfl, rfl⟩ := hEq
            subst hP'
            obtain ⟨hCond, hElse, hC⟩ :=
              Prophecy.TypedDegenerateCtx.inv_ifThen hWFF hWFD hCtx
            refine ⟨ctx₀ ++ [.ite (C.fill R') pe], v, τ, ?_, ?_, .refl _, ?_⟩
            · intro hMem
              exact hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr
                (Or.inl (((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hMem).elim id
                  (by simp [Network.EvalCtx.boundHandlers]))))
            · rw [Network.EvalCtx.fill_snoc]; rfl
            · intro τret hFill
              -- the condition, with `#0` in place of the raise
              have hCondFill := raise_fill_typed hWFF hWFD hCond hFill
              have hElseW := Network.lem_weakening_general FSig D Θ Γ [τret] [] pe τ ē
                (by simpa using hElse)
              have hCW := typedDegCtx_weaken (Γ₁ := []) (Δ := [τret]) hC
              simp only [List.nil_append, List.length_nil, List.singleton_append] at hElseW hCW
              rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
                Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
              simp only [Network.shiftFrame, Network.Frame.fill]
              rw [DegenerateCtx.shift_fill, DegenerateCtx.shift_fill]
              refine ProphecyProcRedStar.single
                (.step _ _ (.ifThen _ (C.shift 0 1) (Network.shiftProc 0 1 pe)) τ₁ ē₁
                  (.ifThen (τret :: Γ) _ _ _ τ₁ τ ē₁ ē hCondFill hElseW hCW) ?_ ?_)
              · simp only [DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_shift,
                  DegenerateCtx.depth_eq_tyCtx_length, Nat.zero_add]
                simpa using
                  Network.lem_weakening_general FSig D Θ Γ [τret] C.tyCtx R τ₁ ē₁ hR
              · simp only [DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_shift,
                  DegenerateCtx.depth_eq_tyCtx_length, Nat.zero_add]
                simpa using prophecyRed_shift (Γ₁ := C.tyCtx) (Δ := [τret]) hWFD hStep
  -- Side branch, symmetric to `ifThen`.
  | .ifElse P' P1 C => by
      intro ctx v R R' Γ τ τ₁ ē ē₁ hNB hCtx hR hStep hEq
      simp only [DegenerateCtx.fill, DegenerateCtx.tyCtx] at hEq hR hStep ⊢
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hEq; simp at hEq
      · rw [Network.EvalCtx.fill_snoc] at hEq
        cases g with
        | raise _ => simp [Network.Frame.fill] at hEq
        | appL _ => simp [Network.Frame.fill] at hEq
        | appR _ => simp [Network.Frame.fill] at hEq
        | handle _ => simp [Network.Frame.fill] at hEq
        | ite pt pe =>
            simp only [Network.Frame.fill, Proc.ite.injEq] at hEq
            obtain ⟨hP', rfl, rfl⟩ := hEq
            subst hP'
            obtain ⟨hCond, hThen, hC⟩ :=
              Prophecy.TypedDegenerateCtx.inv_ifElse hWFF hWFD hCtx
            refine ⟨ctx₀ ++ [.ite pt (C.fill R')], v, τ, ?_, ?_, .refl _, ?_⟩
            · intro hMem
              exact hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr
                (Or.inl (((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hMem).elim id
                  (by simp [Network.EvalCtx.boundHandlers]))))
            · rw [Network.EvalCtx.fill_snoc]; rfl
            · intro τret hFill
              have hCondFill := raise_fill_typed hWFF hWFD hCond hFill
              have hThenW := Network.lem_weakening_general FSig D Θ Γ [τret] [] pt τ ē
                (by simpa using hThen)
              have hCW := typedDegCtx_weaken (Γ₁ := []) (Δ := [τret]) hC
              simp only [List.nil_append, List.length_nil, List.singleton_append] at hThenW hCW
              rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
                Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
              simp only [Network.shiftFrame, Network.Frame.fill]
              rw [DegenerateCtx.shift_fill, DegenerateCtx.shift_fill]
              refine ProphecyProcRedStar.single
                (.step _ _ (.ifElse _ (Network.shiftProc 0 1 pt) (C.shift 0 1)) τ₁ ē₁
                  (.ifElse (τret :: Γ) _ _ _ τ₁ τ ē₁ ē hCondFill hThenW hCW) ?_ ?_)
              · simp only [DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_shift,
                  DegenerateCtx.depth_eq_tyCtx_length, Nat.zero_add]
                simpa using
                  Network.lem_weakening_general FSig D Θ Γ [τret] C.tyCtx R τ₁ ē₁ hR
              · simp only [DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_shift,
                  DegenerateCtx.depth_eq_tyCtx_length, Nat.zero_add]
                simpa using prophecyRed_shift (Γ₁ := C.tyCtx) (Δ := [τret]) hWFD hStep
  -- Side branch: `ctx` must end in a `handle` frame, so the raise is in the
  -- scrutinee `P'` and the step is inside one of the handler's clauses.  The
  -- handler's effect is unchanged by filling, so `eff ∉ ctx'.boundHandlers`
  -- still holds.
  | .handle P' hc => by
      intro ctx v R R' Γ τ τ₁ ē ē₁ hNB hCtx hR hStep hEq
      simp only [DegenerateCtx.fill, DegenerateCtx.tyCtx] at hEq hR hStep ⊢
      obtain ⟨ctx₀, rfl, hP'⟩ := Network.EvalCtx.fill_raise_handle_shape hEq
      obtain ⟨τb, ēb, e0, tx, tk, tr, qs, sig, hSubτ, hSubē, hSig, hName, hSigPs, hLen,
        hNodup, hTx, hTk, hΘ, hP'ty, hAlt⟩ :=
        Prophecy.TypedDegenerateCtx.inv_handle hWFF hWFD hCtx
      -- filling a handler context never changes the handler's effect
      have hEffEq : ∀ X Y : Proc, (hc.fill X).eff = (hc.fill Y).eff := by
        intro X Y; cases hc <;> rfl
      refine ⟨ctx₀ ++ [.handle (hc.fill R')], v, τ, ?_, ?_, .refl _, ?_⟩
      · intro hMem
        refine hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr ?_)
        rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hMem with h1 | h2
        · exact Or.inl h1
        · refine Or.inr ?_
          simpa [Network.EvalCtx.boundHandlers, hEffEq R' R] using h2
      · rw [Network.EvalCtx.fill_snoc, ← hP']; rfl
      · intro τret hFill
        have hXty := raise_fill_typed hWFF hWFD (by rw [← hP']; exact hP'ty) hFill
        rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
          Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
        simp only [Network.shiftFrame, Network.Frame.fill]
        rw [DegenerateHdlCtx.shift_fill, DegenerateHdlCtx.shift_fill]
        -- the step, one binder deeper
        have hRW : Network.TypedN FSig D Θ (hc.tyCtx ++ τret :: Γ)
            (Network.shiftProc (0 + hc.depth) 1 R) τ₁ ē₁ := by
          simp only [DegenerateHdlCtx.depth_eq_tyCtx_length, Nat.zero_add]
          simpa using Network.lem_weakening_general FSig D Θ Γ [τret] hc.tyCtx R τ₁ ē₁ hR
        have hStepW : ProphecyRed FSig D Θ (hc.tyCtx ++ τret :: Γ) ē₁
            (Network.shiftProc (0 + hc.depth) 1 R)
            (Network.shiftProc (0 + hc.depth) 1 R') := by
          simp only [DegenerateHdlCtx.depth_eq_tyCtx_length, Nat.zero_add]
          simpa using prophecyRed_shift (Γ₁ := hc.tyCtx) (Δ := [τret]) hWFD hStep
        refine ProphecyProcRedStar.sub hWFF hWFD hSubτ hSubē
          (ProphecyProcRedStar.single (.step _ _ (.handle _ (hc.shift 0 1)) τ₁ ē₁ ?_ ?_ ?_))
        · rcases hAlt with ⟨C, P_ret, rfl, hC, hRet⟩ | ⟨P_eff, C, rfl, hEff, hC⟩
          · refine .handleEff (τret :: Γ) _ e0 tx tk tr _ _ τ₁ τb ē₁ ēb qs sig
              hSig hName hSigPs hLen hNodup hTx hTk hΘ ?_ ?_ hXty
            · have := typedDegCtx_weaken (Γ₁ := [tk, tx]) (Δ := [τret]) hC
              simpa [DegenerateHdlCtx.shift] using this
            · have := Network.lem_weakening_general FSig D Θ Γ [τret] [tr] P_ret τb ēb
                (by simpa using hRet)
              simpa using this
          · refine .handleRet (τret :: Γ) _ e0 tx tk tr _ _ τ₁ τb ē₁ ēb qs sig
              hSig hName hSigPs hLen hNodup hTx hTk hΘ ?_ ?_ hXty
            · have := Network.lem_weakening_general FSig D Θ Γ [τret] [tk, tx] P_eff τb ēb
                (by simpa using hEff)
              simpa using this
            · have := typedDegCtx_weaken (Γ₁ := [tr]) (Δ := [τret]) hC
              simpa [DegenerateHdlCtx.shift] using this
        · simpa [DegenerateCtx.tyCtx, DegenerateHdlCtx.tyCtx_shift] using hRW
        · simpa [DegenerateCtx.tyCtx, DegenerateHdlCtx.tyCtx_shift] using hStepW
  -- a `μ` value is never an evaluation-context fill of an applied raise.
  | .fix tf t C => by
      intro ctx v R R' Γ τ τ₁ ē ē₁ hNB hCtx hR hStep hEq
      exfalso
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
      · simp [Network.EvalCtx.fill, DegenerateCtx.fill] at hEq
      · rw [Network.EvalCtx.fill_snoc] at hEq
        cases g <;> simp [Network.Frame.fill, DegenerateCtx.fill] at hEq
  | .mu t p bs l C as => by
      intro ctx v R R' Γ τ τ₁ ē ē₁ hNB hCtx hR hStep hEq
      exfalso
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
      · simp [Network.EvalCtx.fill, DegenerateCtx.fill] at hEq
      · rw [Network.EvalCtx.fill_snoc] at hEq
        cases g <;> simp [Network.Frame.fill, DegenerateCtx.fill] at hEq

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
lemma raise_prophecy
    (hWFF : Network.WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    (ctx : Network.EvalCtx) (eff : Effect) (v : Network.Val)
    {Γ : TyCtx} {τ : Ty} {ē : List Effect} {P₁ : Proc}
    (hNotBound : eff ∉ ctx.boundHandlers)
    (hRed : ProphecyProcRed FSig D Θ Γ τ ē
      (ctx.fill (Proc.raise eff (Proc.val v))) P₁) :
    ∃ (ctx' : Network.EvalCtx) (v' : Network.Val) (τarg : Ty),
      eff ∉ ctx'.boundHandlers ∧
      P₁ = ctx'.fill (Proc.raise eff (Proc.val v')) ∧
      ProphecyProcRedStar FSig D Θ Γ τarg [] (Proc.val v) (Proc.val v') ∧
      ∀ (τret : Ty),
        (∀ (τh : Ty) (ēh : List Effect),
          Network.TypedN FSig D Θ Γ
            (Proc.raise eff (Proc.val v)) τh ēh →
          Network.TypedN FSig D Θ (τret :: Γ) (Proc.val (Network.Val.var 0)) τh []) →
        ProphecyProcRedStar FSig D Θ (τret :: Γ) τ ē
          ((Network.shiftEvalCtx 0 1 ctx).fill (Proc.val (Network.Val.var 0)))
          ((Network.shiftEvalCtx 0 1 ctx').fill (Proc.val (Network.Val.var 0)))
    := by
  generalize hS : ctx.fill (Proc.raise eff (Proc.val v)) = S at hRed
  cases hRed with
  | step R R' O τ₁ ē₁ hCtx hP hStep =>
      exact raise_prophecy_aux hWFF hWFD eff O ctx v R R' Γ τ τ₁ ē ē₁
        hNotBound hCtx hP hStep hS
  | retype _ _ hP hP' hE =>
      -- only annotations change: take the raise apart on the other side by erasure
      subst hS
      rw [Network.eraseProc_ctx_fill] at hE
      obtain ⟨ctx', R', rfl, hctx, hR'⟩ := Network.eraseProc_eq_ctx_fill ctx hE.symm
      simp only [Network.eraseProc] at hR'
      obtain ⟨B, rfl, hB⟩ := Network.eraseProc_eq_raise hR'
      obtain ⟨u, rfl, hu⟩ := Network.eraseProc_eq_val hB
      obtain ⟨τarg, hv, hu', hconv, -⟩ := raise_retype_typed hWFF hWFD hP hP'
      refine ⟨ctx', u, τarg, by rw [Network.boundHandlers_of_eraseCtx hctx]; exact hNotBound,
        rfl, .single (.retype _ _ hv hu' (by simp [Network.eraseProc, hu])), ?_⟩
      intro τret hFill
      exact .single (.retype _ _ (raise_fill_typed hWFF hWFD hP hFill)
        (raise_fill_typed hWFF hWFD hP' fun τh ēh h => hFill τh ēh (hconv τh ēh h))
        (by rw [Network.eraseProc_ctx_fill, Network.eraseProc_ctx_fill, Network.eraseCtx_shift,
              Network.eraseCtx_shift, hctx]))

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
theorem raise_prophecy_converse_aux
    (hWFF : Network.WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    (eff : Effect) :
    ∀ (O : DegenerateCtx) (ctx : Network.EvalCtx) (v : Network.Val) (R R' : Proc)
      (Γ : TyCtx) (τ τ₁ : Ty) (ē ē₁ : List Effect),
      eff ∉ ctx.boundHandlers →
      TypedDegenerateCtx FSig D Θ Γ O τ₁ ē₁ τ ē →
      Network.TypedN FSig D Θ (O.tyCtx ++ Γ) R τ₁ ē₁ →
      ProphecyRed FSig D Θ (O.tyCtx ++ Γ) ē₁ R R' →
      ctx.fill (Proc.raise eff (Proc.val v)) = O.fill R' →
      Network.ProcStep FSig D (O.fill R) .silent
          (ctx.fill (Proc.raise eff (Proc.val v)))
      ∨ ∃ (ctx' : Network.EvalCtx) (v' : Network.Val) (τarg : Ty),
          eff ∉ ctx'.boundHandlers ∧
          O.fill R = ctx'.fill (Proc.raise eff (Proc.val v')) ∧
          ProphecyProcRedStar FSig D Θ Γ τarg [] (Proc.val v') (Proc.val v) ∧
          ∀ (τret : Ty),
            (∀ (τh : Ty) (ēh : List Effect),
              Network.TypedN FSig D Θ Γ
                (Proc.raise eff (Proc.val v')) τh ēh →
              Network.TypedN FSig D Θ (τret :: Γ) (Proc.val (Network.Val.var 0)) τh []) →
            ProphecyProcRedStar FSig D Θ (τret :: Γ) τ ē
              ((Network.shiftEvalCtx 0 1 ctx').fill (Proc.val (Network.Val.var 0)))
              ((Network.shiftEvalCtx 0 1 ctx).fill (Proc.val (Network.Val.var 0)))
  | .hole => by
      intro ctx v R R' Γ τ τ₁ ē ē₁ hNB hCtx hR hStep hEq
      simp only [DegenerateCtx.fill, DegenerateCtx.tyCtx, List.nil_append] at hEq hR hStep ⊢
      cases hStep with
      | compute R0 R0' hProcRed =>
          -- `O` is (trivially) an evaluation context, so this is an ordinary step
          subst hEq
          exact Or.inl (.step _ _ [] .silent hProcRed)
      | prune q brs brs' hSub hNe =>
          exact absurd hEq Network.EvalCtx.fill_raise_ne_offer
      | muUnfold _ _ _ =>
          simp only [Network.substProc] at hEq
          exact absurd hEq Network.EvalCtx.fill_raise_ne_offer
      | botLam =>
          -- `⊥` is a value, never an evaluation-context fill of a raise
          exact absurd hEq (Network.EvalCtx.fill_raise_ne_val ctx _ _ _)
      | botVar _ _ =>
          exact absurd hEq (Network.EvalCtx.fill_raise_ne_val ctx _ _ _)
      | narrow τ₀ τ' B Q hs hp hQ =>
          -- the contractum is `(λ x:τ'. B) Q`, so the raise sits in `Q`; the source
          -- differs only in the λ's annotation
          obtain ⟨ē', hSubset, hQ'⟩ := hQ
          obtain ⟨ctx₀, rfl, hP0⟩ := Network.EvalCtx.fill_raise_appR_shape hEq
          have hē₁ : ē₁ ⊆ ē := TypedDegenerateCtx.hole_effRow_sub hCtx
          refine Or.inr ⟨ctx₀ ++ [.appR (.lam τ₀ B)], v, τ, ?_, ?_, .refl _, ?_⟩
          · intro hMem
            refine hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl ?_))
            exact ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hMem).elim id
              (by simp [Network.EvalCtx.boundHandlers])
          · rw [Network.EvalCtx.fill_snoc, ← hP0]; rfl
          · intro τret hFill
            have hTside : Network.TypedN FSig D Θ (τret :: Γ)
                ((Network.shiftEvalCtx 0 1 ctx₀).fill (Proc.val (Network.Val.var 0))) τ' ē' :=
              raise_fill_typed hWFF hWFD (by rw [← hP0]; exact hQ') hFill
            have hWhole : Network.TypedN FSig D Θ Γ
                ((ctx₀ ++ [Network.Frame.appR (.lam τ₀ B)]).fill
                  (Proc.raise eff (Proc.val v))) τ ē := by
              rw [Network.EvalCtx.fill_snoc, ← hP0]
              exact Prophecy.TypedDegenerateCtx.fill_typed hWFF hWFD hCtx _
                (by simpa [DegenerateCtx.tyCtx] using hR)
            have hT := raise_fill_typed hWFF hWFD hWhole hFill
            rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
              Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc] at *
            simp only [Network.shiftFrame, Network.shiftVal, Network.Frame.fill] at hT ⊢
            exact ProphecyProcRedStar.single
              (.step _ _ .hole τ ē (.hole _ τ ē) (by simpa [DegenerateCtx.tyCtx] using hT)
                (.narrow _ _ _ _ hs hp ⟨ē', fun x hx => hē₁ (hSubset hx), hTside⟩))
      | handleRet P0 hd hSide =>
          -- the contractum is `(λ x:τ_r. P_ret) P₀`, so the raise sits in `P₀`;
          -- the source is the `handle` frame around the same raise
          obtain ⟨ē', hSubset, hNotIn, hQ⟩ := hSide
          obtain ⟨ctx₀, rfl, hP0⟩ := Network.EvalCtx.fill_raise_appR_shape hEq
          have hē₁ : ē₁ ⊆ ē := TypedDegenerateCtx.hole_effRow_sub hCtx
          have hNB₀ : eff ∉ ctx₀.boundHandlers := fun hMem =>
            hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hMem))
          have hEffNe : eff ≠ hd.eff := by
            intro hEq'
            exact hNotIn (hEq' ▸ raise_in_effRow hWFF hWFD ctx₀ eff v hNB₀ (by rw [← hP0]; exact hQ))
          refine Or.inr ⟨ctx₀ ++ [.handle hd], v, τ, ?_, ?_, .refl _, ?_⟩
          · intro hMem
            rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hMem with h1 | h2
            · exact hNB₀ h1
            · simp only [Network.EvalCtx.boundHandlers, List.mem_singleton] at h2
              exact hEffNe h2
          · rw [Network.EvalCtx.fill_snoc, ← hP0]; rfl
          · intro τret hFill
            have hTside : Network.TypedN FSig D Θ (τret :: Γ)
                ((Network.shiftEvalCtx 0 1 ctx₀).fill (Proc.val (Network.Val.var 0)))
                hd.retVarTy ē' :=
              raise_fill_typed hWFF hWFD (by rw [← hP0]; exact hQ) hFill
            have hWhole : Network.TypedN FSig D Θ Γ
                ((ctx₀ ++ [Network.Frame.handle hd]).fill (Proc.raise eff (Proc.val v))) τ ē := by
              rw [Network.EvalCtx.fill_snoc, ← hP0]
              exact Prophecy.TypedDegenerateCtx.fill_typed hWFF hWFD hCtx _
                (by simpa [DegenerateCtx.tyCtx] using hR)
            have hT := raise_fill_typed hWFF hWFD hWhole hFill
            rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
              Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc] at *
            simp only [Network.shiftFrame, Network.shiftVal, Network.Frame.fill] at hT ⊢
            refine ProphecyProcRedStar.single
              (.step _ _ .hole τ ē (.hole _ τ ē) (by simpa [DegenerateCtx.tyCtx] using hT) ?_)
            have := ProphecyRed.handleRet (FSig := FSig) (D := D) (Θ := Θ) (Γ := τret :: Γ)
              (ē := ē) ((Network.shiftEvalCtx 0 1 ctx₀).fill (Proc.val (Network.Val.var 0)))
              (Network.shiftHandler 0 1 hd)
              ⟨ē', fun x hx => hē₁ (hSubset hx), by
                  cases hd with
                  | mk e tx tk be tr br =>
                      simpa [Network.shiftHandler, Network.Handler.eff] using hNotIn,
                by
                  cases hd with
                  | mk e tx tk be tr br =>
                      simpa [Network.shiftHandler, Network.Handler.retVarTy] using hTside⟩
            cases hd with
            | mk e tx tk be tr br =>
                simpa [Network.shiftHandler, Network.Handler.retVarTy, Network.Handler.retBody]
                  using this
      | bottom P0 =>
          obtain ⟨ctx₀, rfl, hP0⟩ := Network.EvalCtx.fill_raise_appR_shape hEq
          · refine Or.inr ⟨ctx₀ ++ [.appR .bot], v, τ, ?_, ?_, .refl _, ?_⟩
            · intro hMem
              exact hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr
                (Or.inl (((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hMem).elim id
                  (by simp [Network.EvalCtx.boundHandlers]))))
            · rw [Network.EvalCtx.fill_snoc, ← hP0]; rfl
            · intro τret hFill
              have hWhole : Network.TypedN FSig D Θ Γ
                  ((ctx₀ ++ [Network.Frame.appR .bot]).fill
                    (Proc.raise eff (Proc.val v))) τ ē := by
                rw [Network.EvalCtx.fill_snoc, ← hP0]
                exact Prophecy.TypedDegenerateCtx.fill_typed hWFF hWFD hCtx _
                  (by simpa [DegenerateCtx.tyCtx] using hR)
              have hT := raise_fill_typed hWFF hWFD hWhole hFill
              rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
                Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc] at *
              simp only [Network.shiftFrame, Network.shiftVal, Network.Frame.fill] at hT ⊢
              exact ProphecyProcRedStar.single
                (.step _ _ .hole τ ē (.hole _ τ ē) (by simpa [DegenerateCtx.tyCtx] using hT)
                  (.bottom _))
      | commute Fr B P hSide =>
          cases B with
          | select p l =>
              exact absurd hEq (by simpa [DegenerateFrame.fill] using
                Network.EvalCtx.fill_raise_ne_select)
          | offer p l =>
              exact absurd hEq (by simpa [DegenerateFrame.fill] using
                Network.EvalCtx.fill_raise_ne_offer)
          | lamapp t Q =>
              simp only [DegenerateFrame.fill, DegenerateFrame.binderCount] at hEq
              obtain ⟨ctx₁, rfl, hQ⟩ := Network.EvalCtx.fill_raise_appR_shape hEq
              · refine Or.inr ⟨ctx₁ ++ [.appR (.lam t P)] ++ [Fr], v, τ, ?_, ?_, .refl _, ?_⟩
                · have hNB₁ : eff ∉ ctx₁.boundHandlers := fun hm =>
                    hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
                  intro hMem
                  rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hMem with h1 | h2
                  · exact hNB₁ (((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp h1).elim id
                      (by simp [Network.EvalCtx.boundHandlers]))
                  · -- `ℱ` is the frame the commute moved past.  If it were a handler
                    -- for `eff` itself, the side condition would type `ℰ₁[raise_eff …]`
                    -- at a row omitting `eff` — impossible by `raise_in_effRow`.
                    cases Fr with
                    | handle h =>
                        obtain ⟨ē', hSub', hNotIn, hQty⟩ := hSide h rfl t Q rfl
                        have hIn : eff ∈ ē' :=
                          raise_in_effRow hWFF hWFD ctx₁ eff v hNB₁
                            (by rw [hQ] at hQty; exact hQty)
                        simp only [Network.EvalCtx.boundHandlers, List.mem_singleton] at h2
                        exact hNotIn (h2 ▸ hIn)
                    | appL _ => simp [Network.EvalCtx.boundHandlers] at h2
                    | appR _ => simp [Network.EvalCtx.boundHandlers] at h2
                    | ite _ _ => simp [Network.EvalCtx.boundHandlers] at h2
                    | raise _ => simp [Network.EvalCtx.boundHandlers] at h2
                · rw [Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc, ← hQ]
                  simp only [Network.Frame.fill, DegenerateFrame.fill]
                · intro τret hFill
                  have hWhole : Network.TypedN FSig D Θ Γ
                      ((ctx₁ ++ [Network.Frame.appR (.lam t P)] ++ [Fr]).fill
                        (Proc.raise eff (Proc.val v))) τ ē := by
                    rw [Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc, ← hQ]
                    exact Prophecy.TypedDegenerateCtx.fill_typed hWFF hWFD hCtx _
                      (by simpa [DegenerateCtx.tyCtx] using hR)
                  have hT := raise_fill_typed hWFF hWFD hWhole hFill
                  have hLHS : (Network.shiftEvalCtx 0 1
                        (ctx₁ ++ [Network.Frame.appR (.lam t P)] ++ [Fr])).fill
                        (Proc.val (Network.Val.var 0))
                      = (Network.shiftFrame 0 1 Fr).fill
                          (Proc.app (Proc.val (.lam t (Network.shiftProc 1 1 P)))
                            ((Network.shiftEvalCtx 0 1 ctx₁).fill
                              (Proc.val (Network.Val.var 0)))) := by
                    rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
                      Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
                    rfl
                  have hRHS : (Network.shiftEvalCtx 0 1
                        (ctx₁ ++ [Network.Frame.appR
                          (.lam t ((Network.shiftFrame 0 1 Fr).fill P))])).fill
                        (Proc.val (Network.Val.var 0))
                      = Proc.app (Proc.val (.lam t
                          (Network.shiftProc 1 1 ((Network.shiftFrame 0 1 Fr).fill P))))
                          ((Network.shiftEvalCtx 0 1 ctx₁).fill
                            (Proc.val (Network.Val.var 0))) := by
                    rw [Network.shiftEvalCtx_snoc, Network.EvalCtx.fill_snoc]
                    rfl
                  have hSC : Network.shiftProc 1 1 ((Network.shiftFrame 0 1 Fr).fill P)
                      = (Network.shiftFrame 0 1 (Network.shiftFrame 0 1 Fr)).fill
                          (Network.shiftProc 1 1 P) := by
                    rw [Network.shiftProc_frame_fill]
                    have hC := Network.shift_comm_frame 0 1 1 0 Fr
                    simp only [Nat.zero_add, Nat.add_zero] at hC
                    rw [hC]
                  have hT2 : Network.TypedN FSig D Θ (τret :: Γ)
                      ((Network.shiftFrame 0 1 Fr).fill
                        (Proc.app (Proc.val (.lam t (Network.shiftProc 1 1 P)))
                          ((Network.shiftEvalCtx 0 1 ctx₁).fill
                            (Proc.val (Network.Val.var 0))))) τ ē := by
                    rw [← hLHS]; exact hT
                  rw [hLHS, hRHS, hSC]
                  refine ProphecyProcRedStar.single
                    (.step _ _ .hole τ ē (.hole _ τ ē) hT2 ?_)
                  simp only [DegenerateCtx.tyCtx, List.nil_append]
                  refine ProphecyRed.commute (Network.shiftFrame 0 1 Fr)
                    (DegenerateFrame.lamapp t
                      ((Network.shiftEvalCtx 0 1 ctx₁).fill (Proc.val (Network.Val.var 0))))
                    (Network.shiftProc 1 1 P) ?_
                  rintro h hFrEq t' Q' hBEq
                  simp only [DegenerateFrame.lamapp.injEq] at hBEq
                  obtain ⟨rfl, rfl⟩ := hBEq
                  cases Fr with
                  | handle h₀ =>
                      simp only [Network.shiftFrame, Network.Frame.handle.injEq] at hFrEq
                      subst hFrEq
                      obtain ⟨ē', hSub', hNotIn, hQty⟩ := hSide h₀ rfl t Q rfl
                      refine ⟨ē', fun x hx =>
                        Prophecy.TypedDegenerateCtx.hole_effRow_sub hCtx (hSub' hx), ?_, ?_⟩
                      · cases h₀ with
                        | mk e tx tk be tr br =>
                            simpa [Network.shiftHandler, Network.Handler.eff] using hNotIn
                      · exact raise_fill_typed hWFF hWFD (by rw [hQ] at hQty; exact hQty) hFill
                  | appL _ => simp [Network.shiftFrame] at hFrEq
                  | appR _ => simp [Network.shiftFrame] at hFrEq
                  | ite _ _ => simp [Network.shiftFrame] at hFrEq
                  | raise _ => simp [Network.shiftFrame] at hFrEq
  | .frame Fr C => by
      intro ctx v R R' Γ τ τ₁ ē ē₁ hNB hCtx hR hStep hEq
      simp only [DegenerateCtx.fill, DegenerateCtx.tyCtx] at hEq hR hStep ⊢
      obtain ⟨τm, ēm, hC, hEC⟩ := Prophecy.TypedDegenerateCtx.inv_frame hWFF hWFD hCtx
      by_cases hV : ∃ w : Network.Val, C.fill R' = Proc.val w
      · obtain ⟨w, hw⟩ := hV
        cases Fr with
        | ite _ _ => exact absurd (hw ▸ hEq) Network.EvalCtx.fill_raise_ne_ite
        | handle hd =>
            obtain ⟨ctx₀, rfl, hX⟩ := Network.EvalCtx.fill_raise_handle_shape (hw ▸ hEq)
            exact absurd hX.symm (Network.EvalCtx.fill_raise_ne_val ctx₀ _ _ _)
        | appR w' =>
            -- `ctx.fill (raise eff (val v))` is never `.app (.val w') (.val w)`.
            exact absurd (by simpa [Network.Frame.fill, hw] using hEq)
              Network.EvalCtx.fill_raise_ne_app_val
        | raise e =>
            rcases Network.EvalCtx.fill_raise_raise_shape
              (by simpa [Network.Frame.fill, hw] using hEq) with
              ⟨rfl, rfl, hvv⟩ | ⟨ctx₀, rfl, hbad⟩
            · simp only [Proc.val.injEq] at hvv
              subst hvv
              by_cases hCh : C = .hole
              · subst hCh
                simp only [DegenerateCtx.fill] at hw
                subst hw
                generalize hT : (Proc.val w) = T at hStep
                cases hStep with
                | compute R0 R0' hProcRed =>
                    subst hT
                    exact Or.inl (Network.ProcStep.under_frame (.raise e)
                      (.step _ _ [] .silent hProcRed))
                | prune _ _ _ _ _ => simp at hT
                | handleRet _ _ _ => simp at hT
                | narrow _ _ _ _ _ _ _ => simp at hT
                | muUnfold _ _ _ => cases hT
                | bottom _ => simp at hT
                | botLam =>
                    -- the raised value itself folds: `λ x:⊥. ⊥ ⇝ ⊥`.  That is a
                    -- prophecy-only step, so this is the right disjunct with the
                    -- evaluation context unchanged.
                    simp only [Proc.val.injEq] at hT
                    subst hT
                    refine Or.inr ⟨[], .lam .bot (.val .bot), .arrow .bot [] .bot,
                      hNB, ?_, ?_, ?_⟩
                    · rw [Network.EvalCtx.fill_nil]
                      simp [Network.Frame.fill, DegenerateCtx.fill]
                    · refine ProphecyProcRedStar.single ?_
                      exact ProphecyProcRed.step (FSig := FSig) (D := D) (Θ := Θ) (Γ := Γ)
                        (τ := .arrow .bot [] .bot) (ē := []) _ _ .hole
                        (.arrow .bot [] .bot) [] (.hole _ _ _)
                        (by
                          simpa [DegenerateCtx.tyCtx] using
                            (Network.TypedN.abs Θ Γ .bot .bot [] _ (.bot Θ _)
                              (by simp [Network.pnTy, Network.pnEffRow])))
                        (by simpa [DegenerateCtx.tyCtx] using Prophecy.ProphecyRed.botLam)
                    · intro τret _; exact .refl _
                | botVar i hi =>
                    -- a raised `⊥`-typed variable becomes `⊥`: prophecy-only too
                    simp only [Proc.val.injEq] at hT
                    subst hT
                    refine Or.inr ⟨[], .var i, .bot, hNB, ?_, ?_, ?_⟩
                    · rw [Network.EvalCtx.fill_nil]
                      simp [Network.Frame.fill, DegenerateCtx.fill]
                    · refine ProphecyProcRedStar.single ?_
                      exact ProphecyProcRed.step (FSig := FSig) (D := D) (Θ := Θ) (Γ := Γ)
                        (τ := .bot) (ē := []) _ _ .hole .bot [] (.hole _ _ _)
                        (by simpa [DegenerateCtx.tyCtx] using
                          (Network.TypedN.var Θ Γ i .bot hi (by simp [Network.pnTy])))
                        (by simpa [DegenerateCtx.tyCtx] using
                          (Prophecy.ProphecyRed.botVar (FSig := FSig) (D := D) (Θ := Θ)
                            (ē := []) i hi))
                    · intro τret _; exact .refl _
                | commute Fr' B P _ => cases B <;> simp [DegenerateFrame.fill] at hT
              · cases C with
                | hole => exact absurd rfl hCh
                | lam t C' =>
                    simp only [DegenerateCtx.fill, Proc.val.injEq] at hw
                    subst hw
                    obtain ⟨τ', ē', hPn, hCore⟩ := Prophecy.TypedDegenerateCtx.inv_lam hC
                    refine Or.inr ⟨[], .lam t (C'.fill R), .arrow t ē' τ', hNB, ?_, ?_, ?_⟩
                    · rw [Network.EvalCtx.fill_nil]
                      simp [Network.Frame.fill, DegenerateCtx.fill]
                    · exact ProphecyProcRedStar.single
                        (ProphecyProcRed.step (FSig := FSig) (D := D) (Θ := Θ) (Γ := Γ)
                          (τ := .arrow t ē' τ') (ē := []) R R' (.lam t C') τ₁ ē₁ hCore
                          (by simpa [DegenerateCtx.tyCtx] using hR)
                          (by simpa [DegenerateCtx.tyCtx] using hStep))
                    · intro τret _; exact .refl _
                | fix tf t C' =>
                    simp only [DegenerateCtx.fill, Proc.val.injEq] at hw
                    subst hw
                    obtain ⟨τ', ē', rfl, hPn, hCore⟩ := Prophecy.TypedDegenerateCtx.inv_fix hC
                    refine Or.inr ⟨[], .fix (.arrow t ē' τ') t (C'.fill R), .arrow t ē' τ',
                      hNB, ?_, ?_, ?_⟩
                    · rw [Network.EvalCtx.fill_nil]
                      simp [Network.Frame.fill, DegenerateCtx.fill]
                    · exact ProphecyProcRedStar.single
                        (ProphecyProcRed.step (FSig := FSig) (D := D) (Θ := Θ) (Γ := Γ)
                          (τ := .arrow t ē' τ') (ē := []) R R' (.fix (.arrow t ē' τ') t C')
                          τ₁ ē₁ hCore
                          (by simpa [DegenerateCtx.tyCtx] using hR)
                          (by simpa [DegenerateCtx.tyCtx] using hStep))
                    · intro τret _; exact .refl _
                | frame Fr'' C'' =>
                    cases Fr'' <;> simp [DegenerateCtx.fill, Network.Frame.fill] at hw
                | degFrame df'' C'' =>
                    cases df'' <;> simp [DegenerateCtx.fill, DegenerateFrame.fill] at hw
                | _ => simp [DegenerateCtx.fill] at hw
            · exact absurd hbad.symm (Network.EvalCtx.fill_raise_ne_val ctx₀ _ _ _)
        | appL P2 =>
            obtain ⟨ctx₀, rfl, hP2⟩ :=
              Network.EvalCtx.fill_raise_appR_shape (by simpa [Network.Frame.fill, hw] using hEq)
            · subst hP2
              -- SIDE BRANCH: the raise is in the argument.  Split on whether the
              -- *redex* is already a value — with `botLam` in the relation that no
              -- longer follows from `C` being a `lam`/`fix` context, since
              -- `C = •` can now hold a value redex too.
              by_cases hV' : ∃ w' : Network.Val, C.fill R = Proc.val w'
              · obtain ⟨w', hw'⟩ := hV'
                refine Or.inr ⟨ctx₀ ++ [.appR w'], v, τ, ?_, ?_, .refl _, ?_⟩
                · intro hMem
                  exact hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr
                    (Or.inl (((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hMem).elim id
                      (by simp [Network.EvalCtx.boundHandlers]))))
                · rw [Network.EvalCtx.fill_snoc]
                  simp [Network.Frame.fill, hw']
                · intro τret hFill
                  have hCW := typedDegCtx_weaken (Γ₁ := []) (Δ := [τret]) hC
                  simp only [List.nil_append, List.length_nil, List.singleton_append] at hCW
                  have hECX := Network.lem_TypedEC_appL_swap (Δ := [τret]) hEC
                    (fun t e hP2ty => raise_fill_typed hWFF hWFD hP2ty hFill)
                  simp only [List.singleton_append] at hECX
                  rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
                    Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
                  simp only [Network.shiftFrame, Network.Frame.fill]
                  rw [show Proc.val (Network.shiftVal 0 1 w')
                        = Network.shiftProc 0 1 (C.fill R) from by rw [hw']; rfl,
                    show Proc.val (Network.shiftVal 0 1 w)
                        = Network.shiftProc 0 1 (C.fill R') from by rw [hw]; rfl,
                    DegenerateCtx.shift_fill, DegenerateCtx.shift_fill]
                  refine ProphecyProcRedStar.single
                    (.step _ _ (.frame (.appL _) (C.shift 0 1)) τ₁ ē₁
                      (.frame (τret :: Γ) _ _ τ₁ τm τ ē₁ ēm ē hCW hECX) ?_ ?_)
                  · simp only [DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_shift,
                      DegenerateCtx.depth_eq_tyCtx_length, Nat.zero_add]
                    simpa using
                      Network.lem_weakening_general FSig D Θ Γ [τret] C.tyCtx R τ₁ ē₁ hR
                  · simp only [DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_shift,
                      DegenerateCtx.depth_eq_tyCtx_length, Nat.zero_add]
                    simpa using prophecyRed_shift (Γ₁ := C.tyCtx) (Δ := [τret]) hWFD hStep
              · -- the redex is not a value, so `C = •` (a `lam`/`fix` context
                -- produces a value, and so does `botLam`'s redex) and the step is
                -- an ordinary silent one
                obtain rfl : C = .hole := by
                  cases C with
                  | hole => rfl
                  | lam t C' => exact absurd ⟨_, rfl⟩ hV'
                  | fix tf t C' => exact absurd ⟨_, rfl⟩ hV'
                  | frame Fr'' C'' =>
                      cases Fr'' <;> simp [DegenerateCtx.fill, Network.Frame.fill] at hw
                  | degFrame df'' C'' =>
                      cases df'' <;> simp [DegenerateCtx.fill, DegenerateFrame.fill] at hw
                  | _ => simp [DegenerateCtx.fill] at hw
                simp only [DegenerateCtx.fill, not_exists] at hw hV'
                subst hw
                generalize hT : (Proc.val w) = T at hStep
                cases hStep with
                | compute R0 R0' hProcRed =>
                    subst hT
                    refine Or.inl ?_
                    rw [Network.EvalCtx.fill_snoc]
                    simpa [Network.Frame.fill] using
                      Network.ProcStep.under_frame
                        (.appL (ctx₀.fill (Proc.raise eff (Proc.val v))))
                        (.step _ _ [] .silent hProcRed)
                | prune _ _ _ _ _ => simp at hT
                | handleRet _ _ _ => simp at hT
                | narrow _ _ _ _ _ _ _ => simp at hT
                | muUnfold _ _ _ => cases hT
                | bottom _ => simp at hT
                | botLam => exact absurd rfl (hV' _)
                | botVar _ _ => exact absurd rfl (hV' _)
                | commute Fr' B P _ => cases B <;> simp [DegenerateFrame.fill] at hT
      · simp only [not_exists] at hV
        obtain ⟨ctx₀, rfl, hInner⟩ := Network.EvalCtx.fill_raise_frame_shape hV hEq
        have hNB₀ : eff ∉ ctx₀.boundHandlers := fun hm =>
          hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
        rcases raise_prophecy_converse_aux hWFF hWFD eff C ctx₀ v R R' Γ τm τ₁ ēm ē₁
            hNB₀ hC hR hStep hInner.symm with
            hLeft | ⟨ctx'', v', τarg, hNB'', hShape, hVal, hCont⟩
        · refine Or.inl ?_
          rw [Network.EvalCtx.fill_snoc]
          exact Network.ProcStep.under_frame Fr hLeft
        · refine Or.inr ⟨ctx'' ++ [Fr], v', τarg, ?_, ?_, hVal, ?_⟩
          · intro hMem
            rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hMem with h1 | h2
            · exact hNB'' h1
            · exact hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inr h2))
          · rw [Network.EvalCtx.fill_snoc, ← hShape]
          · intro τret hFill
            have hECW := Network.lem_weakening_TypedEC FSig D Θ Γ [τret] [Fr] τm τ ēm ē hEC
            simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil,
              List.singleton_append] at hECW
            rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
              Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
            exact ProphecyProcRedStar.under hWFF hWFD
              (O := .frame (Network.shiftFrame 0 1 Fr) .hole)
              (.frame (τret :: Γ) _ .hole τm τm τ ēm ēm ē (.hole _ τm ēm) hECW)
              (by simpa [DegenerateCtx.tyCtx] using hCont τret hFill)
  | .degFrame df C => by
      intro ctx v R R' Γ τ τ₁ ē ē₁ hNB hCtx hR hStep hEq
      simp only [DegenerateCtx.fill, DegenerateCtx.tyCtx] at hEq hR hStep ⊢
      cases df with
      | select p l =>
          exact absurd hEq (by simpa [DegenerateFrame.fill] using
            Network.EvalCtx.fill_raise_ne_select)
      | offer p l =>
          exact absurd hEq (by simpa [DegenerateFrame.fill] using
            Network.EvalCtx.fill_raise_ne_offer)
      | lamapp t Q =>
          simp only [DegenerateFrame.fill, DegenerateFrame.tyCtx] at hEq hR hStep ⊢
          obtain ⟨ctx₀, rfl, hQ⟩ := Network.EvalCtx.fill_raise_appR_shape hEq
          · obtain ⟨hC, hQty, hPn⟩ :=
              Prophecy.TypedDegenerateCtx.inv_dfLamapp hWFF hWFD hCtx
            refine Or.inr ⟨ctx₀ ++ [.appR (.lam t (C.fill R))], v, τ, ?_, ?_, .refl _, ?_⟩
            · intro hMem
              exact hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr
                (Or.inl (((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hMem).elim id
                  (by simp [Network.EvalCtx.boundHandlers]))))
            · rw [Network.EvalCtx.fill_snoc, ← hQ]; rfl
            · intro τret hFill
              have hXty := raise_fill_typed hWFF hWFD (by rw [hQ] at hQty; exact hQty) hFill
              have hCW := typedDegCtx_weaken (Γ₁ := [t]) (Δ := [τret]) hC
              simp only [List.length_cons, List.length_nil, List.cons_append,
                List.nil_append] at hCW
              rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
                Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
              simp only [Network.shiftFrame, Network.shiftVal, Network.Frame.fill]
              rw [DegenerateCtx.shift_fill, DegenerateCtx.shift_fill]
              refine ProphecyProcRedStar.single
                (.step _ _ (.degFrame (.lamapp t _) (C.shift 1 1)) τ₁ ē₁
                  (.dfLamapp (τret :: Γ) t _ _ τ₁ τ ē₁ ē hCW hXty hPn) ?_ ?_)
              · simp only [DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_shift,
                  DegenerateFrame.tyCtx, DegenerateCtx.depth_eq_tyCtx_length]
                have := Network.lem_weakening_general FSig D Θ Γ [τret] (C.tyCtx ++ [t])
                  R τ₁ ē₁ (by simpa using hR)
                simpa [Nat.add_comm] using this
              · simp only [DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_shift,
                  DegenerateFrame.tyCtx, DegenerateCtx.depth_eq_tyCtx_length]
                have := prophecyRed_shift (Γ₁ := C.tyCtx ++ [t]) (Δ := [τret]) hWFD
                  (by simpa using hStep)
                simpa [Nat.add_comm] using this
  | .offer p bs l C as => by
      intro ctx v R R' Γ τ τ₁ ē ē₁ hNB hCtx hR hStep hEq
      exfalso
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
      · simp [Network.EvalCtx.fill, DegenerateCtx.fill] at hEq
      · rw [Network.EvalCtx.fill_snoc] at hEq
        cases g <;> simp [Network.Frame.fill, DegenerateCtx.fill] at hEq
  | .lam t C => by
      intro ctx v R R' Γ τ τ₁ ē ē₁ hNB hCtx hR hStep hEq
      exfalso
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
      · simp [Network.EvalCtx.fill, DegenerateCtx.fill] at hEq
      · rw [Network.EvalCtx.fill_snoc] at hEq
        cases g <;> simp [Network.Frame.fill, DegenerateCtx.fill] at hEq
  | .appR P' C => by
      intro ctx v R R' Γ τ τ₁ ē ē₁ hNB hCtx hR hStep hEq
      simp only [DegenerateCtx.fill, DegenerateCtx.tyCtx] at hEq hR hStep ⊢
      obtain ⟨τm, hP'ty, hC⟩ := Prophecy.TypedDegenerateCtx.inv_appR hWFF hWFD hCtx
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
      · -- `raise eff v` is not an application, so the empty context is impossible.
        rw [Network.EvalCtx.fill_nil] at hEq
        simp at hEq
      · rw [Network.EvalCtx.fill_snoc] at hEq
        cases g with
        | raise _ => simp [Network.Frame.fill] at hEq
        | ite _ _ => simp [Network.Frame.fill] at hEq
        | handle _ => simp [Network.Frame.fill] at hEq
        | appL P2 =>
            simp only [Network.Frame.fill, Proc.app.injEq] at hEq
            obtain ⟨hP'eq, rfl⟩ := hEq
            subst hP'eq
            refine Or.inr ⟨ctx₀ ++ [.appL (C.fill R)], v, τ, ?_, ?_, .refl _, ?_⟩
            · intro hMem
              exact hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr
                (Or.inl (((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hMem).elim id
                  (by simp [Network.EvalCtx.boundHandlers]))))
            · rw [Network.EvalCtx.fill_snoc]; rfl
            · intro τret hFill
              have hXty := raise_fill_typed hWFF hWFD hP'ty hFill
              have hCW := typedDegCtx_weaken (Γ₁ := []) (Δ := [τret]) hC
              simp only [List.nil_append, List.length_nil, List.singleton_append] at hCW
              rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
                Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
              simp only [Network.shiftFrame, Network.Frame.fill]
              rw [DegenerateCtx.shift_fill, DegenerateCtx.shift_fill]
              refine ProphecyProcRedStar.single
                (.step _ _ (.appR _ (C.shift 0 1)) τ₁ ē₁
                  (.appR (τret :: Γ) _ _ τ₁ τm τ ē₁ ē hXty hCW) ?_ ?_)
              · simp only [DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_shift,
                  DegenerateCtx.depth_eq_tyCtx_length, Nat.zero_add]
                simpa using
                  Network.lem_weakening_general FSig D Θ Γ [τret] C.tyCtx R τ₁ ē₁ hR
              · simp only [DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_shift,
                  DegenerateCtx.depth_eq_tyCtx_length, Nat.zero_add]
                simpa using prophecyRed_shift (Γ₁ := C.tyCtx) (Δ := [τret]) hWFD hStep
        | appR w =>
            simp only [Network.Frame.fill, Proc.app.injEq] at hEq
            obtain ⟨rfl, hInner⟩ := hEq
            have hNB₀ : eff ∉ ctx₀.boundHandlers := fun hm =>
              hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr (Or.inl hm))
            rcases raise_prophecy_converse_aux hWFF hWFD eff C ctx₀ v R R' Γ τm τ₁ ē ē₁
                hNB₀ hC hR hStep hInner with hLeft | ⟨ctx'', v', τarg, hNB'', hShape, hVal, hCont⟩
            · refine Or.inl ?_
              rw [Network.EvalCtx.fill_snoc]
              simpa [Network.Frame.fill] using Network.ProcStep.under_frame (.appR w) hLeft
            · refine Or.inr ⟨ctx'' ++ [.appR w], v', τarg, ?_, ?_, hVal, ?_⟩
              · intro hMem
                exact hNB'' (((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hMem).elim id
                  (by simp [Network.EvalCtx.boundHandlers]))
              · rw [Network.EvalCtx.fill_snoc, ← hShape]; rfl
              · intro τret hFill
                have hWty := Network.lem_weakening_general FSig D Θ Γ [τret] []
                  (.val w) (.arrow τm ē τ) ē (by simpa using hP'ty)
                simp only [List.nil_append, List.length_nil, List.singleton_append,
                  Network.shiftProc] at hWty
                rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
                  Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
                simp only [Network.shiftFrame, Network.Frame.fill]
                exact ProphecyProcRedStar.under hWFF hWFD
                  (O := .appR (Proc.val (Network.shiftVal 0 1 w)) .hole)
                  (.appR (τret :: Γ) _ .hole τm τm τ ē ē hWty (.hole _ τm ē))
                  (by simpa [DegenerateCtx.tyCtx] using hCont τret hFill)
  | .ifThen P' C P2 => by
      intro ctx v R R' Γ τ τ₁ ē ē₁ hNB hCtx hR hStep hEq
      simp only [DegenerateCtx.fill, DegenerateCtx.tyCtx] at hEq hR hStep ⊢
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hEq; simp at hEq
      · rw [Network.EvalCtx.fill_snoc] at hEq
        cases g with
        | raise _ => simp [Network.Frame.fill] at hEq
        | appL _ => simp [Network.Frame.fill] at hEq
        | appR _ => simp [Network.Frame.fill] at hEq
        | handle _ => simp [Network.Frame.fill] at hEq
        | ite pt pe =>
            simp only [Network.Frame.fill, Proc.ite.injEq] at hEq
            obtain ⟨hP', rfl, rfl⟩ := hEq
            subst hP'
            obtain ⟨hCond, hElse, hC⟩ :=
              Prophecy.TypedDegenerateCtx.inv_ifThen hWFF hWFD hCtx
            refine Or.inr ⟨ctx₀ ++ [.ite (C.fill R) pe], v, τ, ?_, ?_, .refl _, ?_⟩
            · intro hMem
              exact hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr
                (Or.inl (((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hMem).elim id
                  (by simp [Network.EvalCtx.boundHandlers]))))
            · rw [Network.EvalCtx.fill_snoc]; rfl
            · intro τret hFill
              have hCondFill := raise_fill_typed hWFF hWFD hCond hFill
              have hElseW := Network.lem_weakening_general FSig D Θ Γ [τret] [] pe τ ē
                (by simpa using hElse)
              have hCW := typedDegCtx_weaken (Γ₁ := []) (Δ := [τret]) hC
              simp only [List.nil_append, List.length_nil, List.singleton_append] at hElseW hCW
              rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
                Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
              simp only [Network.shiftFrame, Network.Frame.fill]
              rw [DegenerateCtx.shift_fill, DegenerateCtx.shift_fill]
              refine ProphecyProcRedStar.single
                (.step _ _ (.ifThen _ (C.shift 0 1) (Network.shiftProc 0 1 pe)) τ₁ ē₁
                  (.ifThen (τret :: Γ) _ _ _ τ₁ τ ē₁ ē hCondFill hElseW hCW) ?_ ?_)
              · simp only [DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_shift,
                  DegenerateCtx.depth_eq_tyCtx_length, Nat.zero_add]
                simpa using
                  Network.lem_weakening_general FSig D Θ Γ [τret] C.tyCtx R τ₁ ē₁ hR
              · simp only [DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_shift,
                  DegenerateCtx.depth_eq_tyCtx_length, Nat.zero_add]
                simpa using prophecyRed_shift (Γ₁ := C.tyCtx) (Δ := [τret]) hWFD hStep
  | .ifElse P' P1 C => by
      intro ctx v R R' Γ τ τ₁ ē ē₁ hNB hCtx hR hStep hEq
      simp only [DegenerateCtx.fill, DegenerateCtx.tyCtx] at hEq hR hStep ⊢
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hEq; simp at hEq
      · rw [Network.EvalCtx.fill_snoc] at hEq
        cases g with
        | raise _ => simp [Network.Frame.fill] at hEq
        | appL _ => simp [Network.Frame.fill] at hEq
        | appR _ => simp [Network.Frame.fill] at hEq
        | handle _ => simp [Network.Frame.fill] at hEq
        | ite pt pe =>
            simp only [Network.Frame.fill, Proc.ite.injEq] at hEq
            obtain ⟨hP', rfl, rfl⟩ := hEq
            subst hP'
            obtain ⟨hCond, hThen, hC⟩ :=
              Prophecy.TypedDegenerateCtx.inv_ifElse hWFF hWFD hCtx
            refine Or.inr ⟨ctx₀ ++ [.ite pt (C.fill R)], v, τ, ?_, ?_, .refl _, ?_⟩
            · intro hMem
              exact hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr
                (Or.inl (((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hMem).elim id
                  (by simp [Network.EvalCtx.boundHandlers]))))
            · rw [Network.EvalCtx.fill_snoc]; rfl
            · intro τret hFill
              have hCondFill := raise_fill_typed hWFF hWFD hCond hFill
              have hThenW := Network.lem_weakening_general FSig D Θ Γ [τret] [] pt τ ē
                (by simpa using hThen)
              have hCW := typedDegCtx_weaken (Γ₁ := []) (Δ := [τret]) hC
              simp only [List.nil_append, List.length_nil, List.singleton_append] at hThenW hCW
              rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
                Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
              simp only [Network.shiftFrame, Network.Frame.fill]
              rw [DegenerateCtx.shift_fill, DegenerateCtx.shift_fill]
              refine ProphecyProcRedStar.single
                (.step _ _ (.ifElse _ (Network.shiftProc 0 1 pt) (C.shift 0 1)) τ₁ ē₁
                  (.ifElse (τret :: Γ) _ _ _ τ₁ τ ē₁ ē hCondFill hThenW hCW) ?_ ?_)
              · simp only [DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_shift,
                  DegenerateCtx.depth_eq_tyCtx_length, Nat.zero_add]
                simpa using
                  Network.lem_weakening_general FSig D Θ Γ [τret] C.tyCtx R τ₁ ē₁ hR
              · simp only [DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_shift,
                  DegenerateCtx.depth_eq_tyCtx_length, Nat.zero_add]
                simpa using prophecyRed_shift (Γ₁ := C.tyCtx) (Δ := [τret]) hWFD hStep
  | .handle P' hc => by
      intro ctx v R R' Γ τ τ₁ ē ē₁ hNB hCtx hR hStep hEq
      simp only [DegenerateCtx.fill, DegenerateCtx.tyCtx] at hEq hR hStep ⊢
      obtain ⟨ctx₀, rfl, hP'⟩ := Network.EvalCtx.fill_raise_handle_shape hEq
      obtain ⟨τb, ēb, e0, tx, tk, tr, qs, sig, hSubτ, hSubē, hSig, hName, hSigPs, hLen,
        hNodup, hTx, hTk, hΘ, hP'ty, hAlt⟩ :=
        Prophecy.TypedDegenerateCtx.inv_handle hWFF hWFD hCtx
      have hEffEq : ∀ X Y : Proc, (hc.fill X).eff = (hc.fill Y).eff := by
        intro X Y; cases hc <;> rfl
      refine Or.inr ⟨ctx₀ ++ [.handle (hc.fill R)], v, τ, ?_, ?_, .refl _, ?_⟩
      · intro hMem
        refine hNB ((Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mpr ?_)
        rcases (Network.EvalCtx.mem_boundHandlers_snoc _ _ _).mp hMem with h1 | h2
        · exact Or.inl h1
        · refine Or.inr ?_
          simpa [Network.EvalCtx.boundHandlers, hEffEq R R'] using h2
      · rw [Network.EvalCtx.fill_snoc, ← hP']; rfl
      · intro τret hFill
        have hXty := raise_fill_typed hWFF hWFD (by rw [← hP']; exact hP'ty) hFill
        rw [Network.shiftEvalCtx_snoc, Network.shiftEvalCtx_snoc,
          Network.EvalCtx.fill_snoc, Network.EvalCtx.fill_snoc]
        simp only [Network.shiftFrame, Network.Frame.fill]
        rw [DegenerateHdlCtx.shift_fill, DegenerateHdlCtx.shift_fill]
        have hRW : Network.TypedN FSig D Θ (hc.tyCtx ++ τret :: Γ)
            (Network.shiftProc (0 + hc.depth) 1 R) τ₁ ē₁ := by
          simp only [DegenerateHdlCtx.depth_eq_tyCtx_length, Nat.zero_add]
          simpa using Network.lem_weakening_general FSig D Θ Γ [τret] hc.tyCtx R τ₁ ē₁ hR
        have hStepW : ProphecyRed FSig D Θ (hc.tyCtx ++ τret :: Γ) ē₁
            (Network.shiftProc (0 + hc.depth) 1 R)
            (Network.shiftProc (0 + hc.depth) 1 R') := by
          simp only [DegenerateHdlCtx.depth_eq_tyCtx_length, Nat.zero_add]
          simpa using prophecyRed_shift (Γ₁ := hc.tyCtx) (Δ := [τret]) hWFD hStep
        refine ProphecyProcRedStar.sub hWFF hWFD hSubτ hSubē
          (ProphecyProcRedStar.single (.step _ _ (.handle _ (hc.shift 0 1)) τ₁ ē₁ ?_ ?_ ?_))
        · rcases hAlt with ⟨C, P_ret, rfl, hC, hRet⟩ | ⟨P_eff, C, rfl, hEff, hC⟩
          · refine .handleEff (τret :: Γ) _ e0 tx tk tr _ _ τ₁ τb ē₁ ēb qs sig
              hSig hName hSigPs hLen hNodup hTx hTk hΘ ?_ ?_ hXty
            · have := typedDegCtx_weaken (Γ₁ := [tk, tx]) (Δ := [τret]) hC
              simpa [DegenerateHdlCtx.shift] using this
            · have := Network.lem_weakening_general FSig D Θ Γ [τret] [tr] P_ret τb ēb
                (by simpa using hRet)
              simpa using this
          · refine .handleRet (τret :: Γ) _ e0 tx tk tr _ _ τ₁ τb ē₁ ēb qs sig
              hSig hName hSigPs hLen hNodup hTx hTk hΘ ?_ ?_ hXty
            · have := Network.lem_weakening_general FSig D Θ Γ [τret] [tk, tx] P_eff τb ēb
                (by simpa using hEff)
              simpa using this
            · have := typedDegCtx_weaken (Γ₁ := [tr]) (Δ := [τret]) hC
              simpa [DegenerateHdlCtx.shift] using this
        · simpa [DegenerateCtx.tyCtx, DegenerateHdlCtx.tyCtx_shift] using hRW
        · simpa [DegenerateCtx.tyCtx, DegenerateHdlCtx.tyCtx_shift] using hStepW
  | .fix tf t C => by
      intro ctx v R R' Γ τ τ₁ ē ē₁ hNB hCtx hR hStep hEq
      exfalso
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
      · simp [Network.EvalCtx.fill, DegenerateCtx.fill] at hEq
      · rw [Network.EvalCtx.fill_snoc] at hEq
        cases g <;> simp [Network.Frame.fill, DegenerateCtx.fill] at hEq
  | .mu t p bs l C as => by
      intro ctx v R R' Γ τ τ₁ ē ē₁ hNB hCtx hR hStep hEq
      exfalso
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
      · simp [Network.EvalCtx.fill, DegenerateCtx.fill] at hEq
      · rw [Network.EvalCtx.fill_snoc] at hEq
        cases g <;> simp [Network.Frame.fill, DegenerateCtx.fill] at hEq

-- ─── lem:raise-prophecy-converse ─────────────────────────────────────────────

-- Per the appendix: the `raise` shape is on the *target*, and the conclusion is
-- a disjunction — either the source already takes an ordinary silent step, or it
-- too is a `raise` configuration.  `lem:completeness-step` branches on that.
lemma raise_prophecy_converse
    (hWFF : Network.WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    (ctx : Network.EvalCtx) (eff : Effect) (v : Network.Val)
    {Γ : TyCtx} {τ : Ty} {ē : List Effect} {P₀ : Proc}
    (hNotBound : eff ∉ ctx.boundHandlers)
    (hRed : ProphecyProcRed FSig D Θ Γ τ ē P₀
      (ctx.fill (Proc.raise eff (Proc.val v)))) :
    Network.ProcStep FSig D P₀ .silent
        (ctx.fill (Proc.raise eff (Proc.val v)))
    ∨ ∃ (ctx' : Network.EvalCtx) (v' : Network.Val) (τarg : Ty),
        eff ∉ ctx'.boundHandlers ∧
        P₀ = ctx'.fill (Proc.raise eff (Proc.val v')) ∧
        ProphecyProcRedStar FSig D Θ Γ τarg [] (Proc.val v') (Proc.val v) ∧
        ∀ (τret : Ty),
          (∀ (τh : Ty) (ēh : List Effect),
            Network.TypedN FSig D Θ Γ
              (Proc.raise eff (Proc.val v')) τh ēh →
            Network.TypedN FSig D Θ (τret :: Γ) (Proc.val (Network.Val.var 0)) τh []) →
          ProphecyProcRedStar FSig D Θ (τret :: Γ) τ ē
            ((Network.shiftEvalCtx 0 1 ctx').fill (Proc.val (Network.Val.var 0)))
            ((Network.shiftEvalCtx 0 1 ctx).fill (Proc.val (Network.Val.var 0)))
    := by
  generalize hS : ctx.fill (Proc.raise eff (Proc.val v)) = S at hRed
  cases hRed with
  | step R R' O τ₁ ē₁ hCtx hP hStep =>
      rw [← hS]
      exact raise_prophecy_converse_aux hWFF hWFD eff O ctx v R R' Γ τ τ₁ ē ē₁
        hNotBound hCtx hP hStep hS
  | retype _ _ hP hP' hE =>
      subst hS
      rw [Network.eraseProc_ctx_fill] at hE
      obtain ⟨ctx', R', rfl, hctx, hR'⟩ := Network.eraseProc_eq_ctx_fill ctx hE
      simp only [Network.eraseProc] at hR'
      obtain ⟨B, rfl, hB⟩ := Network.eraseProc_eq_raise hR'
      obtain ⟨u, rfl, hu⟩ := Network.eraseProc_eq_val hB
      obtain ⟨τarg, hv, hu', -, hconv⟩ := raise_retype_typed hWFF hWFD hP' hP
      refine .inr ⟨ctx', u, τarg, by rw [Network.boundHandlers_of_eraseCtx hctx]; exact hNotBound,
        rfl, .single (.retype _ _ hu' hv (by simp [Network.eraseProc, hu])), ?_⟩
      intro τret hFill
      exact .single (.retype _ _ (raise_fill_typed hWFF hWFD hP hFill)
        (raise_fill_typed hWFF hWFD hP' fun τh ēh h => hFill τh ēh (hconv τh ēh h))
        (by rw [Network.eraseProc_ctx_fill, Network.eraseProc_ctx_fill, Network.eraseCtx_shift,
              Network.eraseCtx_shift, hctx]))

-- ─── lem:prophecy-closed ─────────────────────────────────────────────────────

-- With the typed relation this is a corollary of preservation rather than a
-- separate induction: a step at the empty term context lands at the empty term
-- context, and `lem_typed_shiftfree_proc` turns that into shift-invariance.
lemma prophecy_closed
    (hWFF : Network.WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {τ : Ty} {ē : List Effect} {P P' : Proc}
    (hRed : ProphecyProcRed FSig D Θ [] τ ē P P') : ClosedProc P' :=
  Network.ClosedProc.of_typed_nil (preservation_prophecy P P' hWFF hWFD hRed)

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
        exact Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ c.2 w τ τ₂ ē []
          (hBrs c.1 c.2 (List.mem_cons_of_mem _ hc)) hw
      have hHead' : Network.TypedN FSig D Θ (Γ₁ ++ Γ) (substProc Γ₁.length v' b) τ ē :=
        Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ b v' τ τ₂ ē []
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
      simp only [DegenerateCtx.fill, List.append_assoc, List.singleton_append] at head tail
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
        simpa using Network.lem_varSub_proc_generalized FSig D Θ (tk :: .bot :: Γ₁) Γ c.2 w
          τ τ₂ ē [] (hBrs c.1 c.2 (List.mem_cons_of_mem _ hc)) hw
      have hHead' : Network.TypedN FSig D Θ (tk :: .bot :: Γ₁ ++ Γ)
          (substProc (Γ₁.length + 2) v' b) τ ē := by
        simpa using Network.lem_varSub_proc_generalized FSig D Θ (tk :: .bot :: Γ₁) Γ b v'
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
        (by simpa [DegenerateCtx.tyCtx] using hIH l b (by simp))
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
      simp only [DegenerateCtx.fill, List.append_assoc, List.singleton_append] at head tail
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
        (Network.lem_procsub_in_ty sig.params eff.params sig.retType hLen.symm
          hWFsig.2.2).trans hPs
      have hPnEff : Network.pnEffRow [eff] ⊆ Θ := by
        simpa [Network.pnEffRow, Network.pnEff] using hPs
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
      have hP2v := Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ P2 v ta τ₂ ēa [] h2 hv
      have hP1v' := Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ P1 v'
        (.arrow ta ēa ta') τ₂ ēa [] h1 hv'
      have hPnArr := Network.lem_pn_in_pctx FSig D hWFF hWFD Θ _ _ _ _ h1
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
  | ite Γ' P0 P1 P2 ta ēa h0 h1 h2 ih0 ih1 ih2 =>
      refine ⟨?_, fun _ _ hEqO => by cases hEqO⟩
      subst hΓ
      simp only [substProc]
      have hP0v' := Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ P0 v'
        (.base "Bool") τ₂ ēa [] h0 hv'
      have hP1v := Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ P1 v ta τ₂ ēa [] h1 hv
      have hP1v' := Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ P1 v' ta τ₂ ēa [] h1 hv'
      have hP2v := Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ P2 v ta τ₂ ēa [] h2 hv
      have hPnIte := Network.lem_pn_in_pctx FSig D hWFF hWFD Θ _ _ _ _ h1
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
  | handle Γ' qs P0 hd ta ēa sig hSig hName hSigPs hLen hNodup hTx hTk hΘ
      hEffBody hRetBody hP0 ihEff ihRet ih0 =>
      refine ⟨?_, fun _ _ hEqO => by cases hEqO⟩
      subst hΓ
      cases hd with
      | mk eff tx tk be tr br =>
        simp only [Network.Handler.eff, Network.Handler.effVarTy, Network.Handler.contVarTy,
          Network.Handler.retVarTy, Network.Handler.effBody, Network.Handler.retBody] at *
        simp only [substProc, Network.substHandler]
        have hP0v' := Network.lem_varSub_proc_generalized FSig D Θ Γ₁ Γ P0 v' tr τ₂
          (eff :: ēa) [] hP0 hv'
        have hEffv := Network.lem_varSub_proc_generalized FSig D Θ (tk :: tx :: Γ₁) Γ be v
          ta τ₂ ēa [] (by simpa using hEffBody) hv
        have hEffv' := Network.lem_varSub_proc_generalized FSig D Θ (tk :: tx :: Γ₁) Γ be v'
          ta τ₂ ēa [] (by simpa using hEffBody) hv'
        have hRetv := Network.lem_varSub_proc_generalized FSig D Θ (tr :: Γ₁) Γ br v
          ta τ₂ ēa [] (by simpa using hRetBody) hv
        simp only [List.length_cons] at hEffv hEffv' hRetv
        have hPnH := Network.lem_pn_in_pctx FSig D hWFF hWFD Θ _ _ _ _ hRetv
        have hPnTr := (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ _ _ _ _ hP0).1
        refine ProphecyProcRedStar.append
          (ProphecyProcRedStar.under hWFF hWFD
            (O := .frame (.handle (Network.Handler.mk eff tx tk
              (substProc (Γ₁.length + 2) v be) tr (substProc (Γ₁.length + 1) v br))) .hole)
            (.frame (Γ₁ ++ Γ) _ .hole _ _ _ _ _ _ (.hole _ tr (eff :: ēa))
              (.handle [] _ ta ta ēa ēa qs sig hSig (by simpa) hSigPs (by simpa) (by simpa)
                (by simpa using hTx) (by simpa using hTk) (by simpa)
                (by simpa [Network.Handler.retVarTy] using hPnTr) (by simpa using hEffv)
                (by simpa using hRetv) (.empty ta ēa hPnH.1 hPnH.2)))
            (ih0 rfl).1)
          (ProphecyProcRedStar.append
            (ProphecyProcRedStar.under hWFF hWFD
              (O := .handle (substProc Γ₁.length v' P0)
                (.handler eff tx tk .hole tr (substProc (Γ₁.length + 1) v br)))
              (.handleEff (Γ₁ ++ Γ) _ eff tx tk tr .hole _ ta ta ēa ēa qs sig
                hSig (by simpa) hSigPs (by simpa) (by simpa) (by simpa using hTx)
                (by simpa using hTk) (by simpa) (.hole _ ta ēa) (by simpa using hRetv)
                (by simpa using hP0v'))
              (ihEff (Γ₁ := tk :: tx :: Γ₁) rfl).1)
            (ProphecyProcRedStar.under hWFF hWFD
              (O := .handle (substProc Γ₁.length v' P0)
                (.return_ eff tx tk (substProc (Γ₁.length + 2) v' be) tr .hole))
              (.handleRet (Γ₁ ++ Γ) _ eff tx tk tr _ .hole ta ta ēa ēa qs sig
                hSig (by simpa) hSigPs (by simpa) (by simpa) (by simpa using hTx)
                (by simpa using hTk) (by simpa) (by simpa using hEffv') (.hole _ ta ēa)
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
      · obtain ⟨hq, -, hBrs⟩ := Network.lem_inv_offer FSig D Θ _ q brs ta ēa hBody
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

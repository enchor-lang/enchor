import Choreff.Network.EvalCtx
import Choreff.Network.Shift
import Choreff.Prophecy.Ctx

/-!
# Steps under substitution

Closed terms, `ProcRed.subst`, and a single prophecy step (`prophecyRed_subst`) or network context typing (`typedDegCtx_subst`) under substitution.
-/

-- Substitution lemmas for the prophecy relation.
--
-- Corresponds to `lem:prophecy-sub`, `lem:raise-prophecy`,
-- `lem:raise-prophecy-converse` and `lem:sub-prophecy` of the appendix.
--
-- The appendix states all four with named variables, so each proof spends most
-- of its length on "x = the binder / x ≠ the binder" splits.  Under de Bruijn
-- those splits are exactly the index bookkeeping in `Network.Context.depth`
-- (Prophecy/Ctx.lean), so the structure here is instead:
--
--   prophecy_sub   =  Network.Context.subst_fill  +  prophecyRed_subst
--   sub_prophecy   =  induction on P  +  ProphecyProcRed.under  +  shift stability

namespace Choreff

open Network (Proc Ty TyCtx PCtx TypedN EffSig ProcDef WFProcDefs WFEffSigs)
open Prophecy (ProphecyRed ProphecyProcRed ProphecyProcRedStar)

namespace Network

-- ─── Closedness ──────────────────────────────────────────────────────────────
--
-- The appendix's "closed" side conditions.  Phrased as shift-invariance rather
-- than as a free-variable predicate, which is what the proofs actually consume
-- (and what `TypedN.shift_eq` already supplies for `WFProcDefs`
-- bodies).

def ClosedProc (P : Proc) : Prop := ∀ c n, shiftProc c n P = P

theorem ClosedProc.of_typed_nil {F : List EffSig} {D : List ProcDef}
    {Θ : PCtx} {P : Proc} {τ : Ty} {ē : List Effect}
    (h : TypedN F D Θ [] P τ ē) : ClosedProc P :=
  fun c n => TypedN.shift_eq h c n (Nat.zero_le c)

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
  rw [subst_shift_comm 0 i (Nat.zero_le i) v]

theorem shiftProc_mu_unfold (c d : Nat) (X B : Proc) :
    shiftProc c d (substProc 0 (.lam .bot (shiftProc 0 1 X)) (substProc 1 .bot B))
      = substProc 0 (.lam .bot (shiftProc 0 1 (shiftProc c d X)))
          (substProc 1 .bot (shiftProc (c + 2) d B)) := by
  have h1 := subst_shift_comm2_proc 0 c d (.lam .bot (shiftProc 0 1 X)) (substProc 1 .bot B)
  have h2 := subst_shift_comm2_proc 1 c d .bot B
  have h3 := shift_comm_proc c d 1 0 X
  simp only [Nat.add_zero] at h1 h2 h3
  rw [← h1, ← h2]
  simp only [shiftVal]
  rw [← h3, show c + 1 + 1 = c + 2 from by omega]

theorem substProc_mu (i : Nat) (v : Val) (t : Ty) (P : Proc) :
    substProc i v (.mu t P) = .mu t (substProc (i + 2) v P) := by simp only [substProc]

theorem shiftProc_mu (c d : Nat) (t : Ty) (P : Proc) :
    shiftProc c d (.mu t P) = .mu t (shiftProc (c + 2) d P) := by simp only [shiftProc]

-- ─── ProcRed is preserved under substProc ─────────────────────────────────────
--
-- The `substProc` counterpart of `ProcRed.shift` (`Network/Shift.lean`).
-- Like it, `pDef` needs `WFProcDefs` to know the called body is closed.  Any
-- label: the labelled rules only move subterms around.
theorem ProcRed.subst {F : List EffSig} {D : List ProcDef} (hWFD : WFProcDefs F D)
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
        rw [shift_substPNames_comm]
        exact congrArg _ (TypedN.shift_eq hWF.2.1 i 1 (Nat.zero_le i))
      rw [show substProc i v (substPNamesProc qs ps body) = substPNamesProc qs ps body from by
        conv_lhs => rw [← hShift]
        exact subst_shift_cancel i v _]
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
          have hH := subst_shift_comm_handler 0 i (Nat.zero_le i) v
            (Handler.mk eff tx tk body_eff tr body_ret)
          simp only [shiftHandler, substHandler] at hH ⊢
          rw [hvar0, hEC]
          simpa using hH
        rw [hK]
        exact hred

end Network

open Network (substProc substVal ClosedProc)

-- ─── lem:prophecy-sub ────────────────────────────────────────────────────────

variable {FSig : List Network.EffSig} {D : List Network.ProcDef} {Θ : PCtx}

-- A variable typed at `⊥` is bound at `⊥`: its derivation is `var` followed by
-- `sub`s, and only `⊥` subtypes into `⊥`.
lemma var_bot_lookup {Γ : TyCtx} {i : Nat} {τ : Ty} {ē : List Effect}
    (h : Network.TypedN FSig D Θ Γ (.val (.var i)) τ ē) (hτ : τ = .bot) :
    Γ[i]? = some .bot := by
  generalize hS : (Proc.val (.var i)) = S at h
  induction h with
  | var Γ' x τ' hx _ =>
      simp only [Proc.val.injEq, Network.Val.var.injEq] at hS
      subst hS hτ; exact hx
  | sub _ _ _ _ _ _ _ hTy _ ih => exact ih (Network.TySub.bot_right hTy hτ) hS
  | _ => simp at hS

-- One prophecy notion of reduction, under a substitution.
--
-- The `commute` case is the one the effect-based side condition buys us:
-- `Network.TypedN.subst_general` preserves the effect set *exactly*, so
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
      exact .compute _ _ (Network.ProcRed.subst hWFD Γ₁.length v hRed)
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
          simp only [Network.DegenerateFrame.binderCount, Network.shiftFrame_zero] at *
          rw [Network.substProc_frame_fill, Network.DegenerateFrame.subst_fill,
              Network.DegenerateFrame.subst_fill, Network.substProc_frame_fill]
          have hc := ProphecyRed.commute (FSig := FSig) (D := D) (Θ := Θ)
            (Γ := Γ₁ ++ Γ) (ē := ē)
            (Network.Frame.subst Γ₁.length v Fr) (Network.DegenerateFrame.select p l)
            (substProc Γ₁.length v P)
            (by intro h _ t Q hEq; exact absurd hEq (by simp))
          simpa [Network.DegenerateFrame.binderCount, Network.DegenerateFrame.subst,
            Network.shiftFrame_zero] using hc
      | offer p l =>
          simp only [Network.DegenerateFrame.binderCount, Network.shiftFrame_zero] at *
          rw [Network.substProc_frame_fill, Network.DegenerateFrame.subst_fill,
              Network.DegenerateFrame.subst_fill, Network.substProc_frame_fill]
          have hc := ProphecyRed.commute (FSig := FSig) (D := D) (Θ := Θ)
            (Γ := Γ₁ ++ Γ) (ē := ē)
            (Network.Frame.subst Γ₁.length v Fr) (Network.DegenerateFrame.offer p l)
            (substProc Γ₁.length v P)
            (by intro h _ t Q hEq; exact absurd hEq (by simp))
          simpa [Network.DegenerateFrame.binderCount, Network.DegenerateFrame.subst,
            Network.shiftFrame_zero] using hc
      | lamapp t Q =>
          simp only [Network.DegenerateFrame.binderCount] at *
          rw [Network.substProc_frame_fill, Network.DegenerateFrame.subst_fill,
              Network.DegenerateFrame.subst_fill, Network.substProc_frame_fill]
          simp only [Network.DegenerateFrame.binderCount, Network.DegenerateFrame.subst]
          rw [Network.Frame.subst_shift_comm]
          refine .commute (Network.Frame.subst Γ₁.length v Fr)
            (Network.DegenerateFrame.lamapp t (substProc Γ₁.length v Q)) _ ?_
          rintro h hFr t' Q' hB
          -- `hB` pins down t' = t and Q' = Q[Γ₁.length := v]
          simp only [Network.DegenerateFrame.lamapp.injEq] at hB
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
              · exact Network.TypedN.subst_general FSig D Θ Γ₁ Γ Q v t τ₂ ē' ē₂ hQ hv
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
                  Network.TypedN.subst_general FSig D Θ Γ₁ Γ P0 v _ τ₂ ē' ē₂ hQ hv⟩
      cases hd with
      | mk e tx tk be tr br =>
          simpa [Network.substHandler, Network.Handler.retVarTy, Network.Handler.retBody]
            using this
  | bottom R =>
      apply Or.inl
      simp only [substProc, substVal]
      exact .bottom _
  | muUnfold t q brs =>
      apply Or.inl
      rw [Network.substProc_mu_unfold, Network.substProc_mu]
      exact .muUnfold _ _ _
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
    {Γ₁ Γ : TyCtx} {v : Network.Val} {τ₂ : Ty} {ē₂ : List Effect}
    (hv : Network.TypedN FSig D Θ Γ (.val v) τ₂ ē₂)
    {O : Network.Context} {τ₁ τ : Ty} {ē₁ ē : List Effect}
    (hCtx : Network.TypedContext FSig D Θ (Γ₁ ++ τ₂ :: Γ) O τ₁ ē₁ τ ē) :
    Network.TypedContext FSig D Θ (Γ₁ ++ Γ) (O.subst Γ₁.length v) τ₁ ē₁ τ ē := by
  generalize hΓ : Γ₁ ++ τ₂ :: Γ = Γ' at hCtx
  induction hCtx generalizing Γ₁ with
  | hole Γ' t r => exact .hole _ t r
  | frame Γ' Fr C _ _ _ _ _ _ _ hFr ih =>
      subst hΓ
      refine .frame _ (Network.Frame.subst Γ₁.length v Fr) _ _ _ _ _ _ _ (ih rfl) ?_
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
      refine .dfLamapp _ t (substProc Γ₁.length v Q) _ _ _ _ _ ?_ ?_ hPn
      · exact ih (Γ₁ := t :: Γ₁) rfl
      · exact Network.TypedN.subst_general FSig D Θ Γ₁ Γ Q v t τ₂ e ē₂ hQ hv
  | offer Γ' p bs as l C _ t' _ e' hp hBrs _ ih =>
      subst hΓ
      refine .offer _ p _ _ l _ _ _ _ _ hp ?_ (ih rfl)
      intro l' P' hmem
      rw [Network.substBrs_eq_map, Network.substBrs_eq_map, ← List.map_append,
        List.mem_map] at hmem
      obtain ⟨b, hb, hEq⟩ := hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hEq
      exact Network.TypedN.subst_general FSig D Θ Γ₁ Γ b.2 v t' τ₂ e' ē₂
        (hBrs b.1 b.2 hb) hv
  | lam Γ' t τ' ē' C _ _ _ hPn ih =>
      subst hΓ
      exact .lam _ t τ' ē' _ _ _ (ih (Γ₁ := t :: Γ₁) rfl) hPn
  | appR Γ' P' C _ _ _ _ e hP' _ ih =>
      subst hΓ
      refine .appR _ (substProc Γ₁.length v P') _ _ _ _ _ _ ?_ (ih rfl)
      exact Network.TypedN.subst_general FSig D Θ Γ₁ Γ P' v _ τ₂ e ē₂ hP' hv
  | appRBot Γ' P' C _ _ e hP' _ ih =>
      subst hΓ
      refine .appRBot _ (substProc Γ₁.length v P') _ _ _ _ ?_ (ih rfl)
      exact Network.TypedN.subst_general FSig D Θ Γ₁ Γ P' v _ τ₂ e ē₂ hP' hv
  | ifThen Γ' P' P2 C _ t' _ e' hP' hP2 _ ih =>
      subst hΓ
      exact .ifThen _ _ _ _ _ _ _ _
        (Network.TypedN.subst_general FSig D Θ Γ₁ Γ P' v _ τ₂ e' ē₂ hP' hv)
        (Network.TypedN.subst_general FSig D Θ Γ₁ Γ P2 v t' τ₂ e' ē₂ hP2 hv)
        (ih rfl)
  | ifElse Γ' P' P1 C _ t' _ e' hP' hP1 _ ih =>
      subst hΓ
      exact .ifElse _ _ _ _ _ _ _ _
        (Network.TypedN.subst_general FSig D Θ Γ₁ Γ P' v _ τ₂ e' ē₂ hP' hv)
        (Network.TypedN.subst_general FSig D Θ Γ₁ Γ P1 v t' τ₂ e' ē₂ hP1 hv)
        (ih rfl)
  | handleEff Γ' P' eff tx tk tr C P_ret _ t' _ e' sig hSig hName hLen hNodup hTx hTk _ hRet hP'T ih =>
      generalize hSigPs : sig.params = qs at hLen hTx hTk
      subst hΓ
      refine .handleEff_qs _ (substProc Γ₁.length v P') eff tx tk tr _
        (substProc (Γ₁.length + 1) v P_ret) _ _ _ _ qs sig
        hSig hName hSigPs hLen hNodup hTx hTk (ih (Γ₁ := tk :: tx :: Γ₁) rfl) ?_ ?_
      · exact Network.TypedN.subst_general FSig D Θ (tr :: Γ₁) Γ P_ret v t' τ₂ e' ē₂
          hRet hv
      · exact Network.TypedN.subst_general FSig D Θ Γ₁ Γ P' v tr τ₂ (eff :: e') ē₂
          hP'T hv
  | handleRet Γ' P' eff tx tk tr P_eff C _ t' _ e' sig hSig hName hLen hNodup hTx hTk hEff _ hP'T ih =>
      generalize hSigPs : sig.params = qs at hLen hTx hTk
      subst hΓ
      refine .handleRet_qs _ (substProc Γ₁.length v P') eff tx tk tr
        (substProc (Γ₁.length + 2) v P_eff) _ _ _ _ _ qs sig
        hSig hName hSigPs hLen hNodup hTx hTk ?_ (ih (Γ₁ := tr :: Γ₁) rfl) ?_
      · exact Network.TypedN.subst_general FSig D Θ (tk :: tx :: Γ₁) Γ P_eff v t' τ₂ e' ē₂
          hEff hv
      · exact Network.TypedN.subst_general FSig D Θ Γ₁ Γ P' v tr τ₂ (eff :: e') ē₂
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
      simpa using Network.TypedN.subst_general FSig D Θ (t :: .bot :: Γ₁) Γ b.2 v t' τ₂
        e' ē₂ (hBrs b.1 b.2 hb) hv
  | sub Γ' C _ _ _ _ _ _ _ _ hT1 hT2 hE1 hE2 _ ih =>
      exact .sub _ _ _ _ _ _ _ _ _ _ hT1 hT2 hE1 hE2 (ih hΓ)

end Choreff

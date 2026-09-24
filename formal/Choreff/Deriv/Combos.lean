import Choreff.Deriv.ProjT
import Choreff.Deriv.Obstruction
import Choreff.Deriv.SlackResolved
import Choreff.DF.Determinism
import Choreff.DF.Nodup

/-!
# One derivation, `let` *in* on `pn(t₁) ∪ part(M₁)`: both semantics fail

`Obstruction.lean` refutes one global derivation when an observer
(`p ∉ part(M₁)`) must avoid `x` (`p ∉ pn(t₁)`).  The `pn(t₁) ∪ part(M₁)` reading
(`Der.projT`) removes that requirement: a process in `pn(t₁) \ part(M₁)` binds
`x` and projects the `let` to `(λ x:⟦t₁⟧_p. P₂) ⊥`.  The derivation never has to
lose `p`.  This file shows the reading still fails, whichever way the
choreography treats the `let`:

* **S-M** (`let` blocks `part(M₁)`, `Semantics.lean`): the choreography lets `p`
  act in the body.  The network has to β-reduce `(λ x:⟦t₁⟧_p. P₂) ⊥` first, and
  the matching projection keeps the λ — unless the derivation drops `p` from
  `t₁`, which moves `q`'s annotation (`no_follow`).  Completeness fails.
* **S-TM** (`let` blocks `pn(t₁) ∪ part(M₁)`): every derivation `q`'s network can
  follow keeps `p ∈ pn(t₁)` (`q_forces`), so the choreography blocks `p`, while
  `p`'s network is free to run ahead (`p_ready`).  Soundness fails
  (`SlackSoundness`'s first counterexample, now with the slack *forced*).

The program, open in `f : Bool@q →^{E(p,q)} Bool@q`:

    M    = let x = M₁ in com_{p,s} true@p
    M₁   = if_p false@p then select_{p,q} L (λy:Bool@q. f y)
                        else select_{p,q} R Rq
    Rq   = if_q (com_{r,q} true@r) then λy:Bool@q. y else λy:Bool@q. y

    M →τ M' →sel_{p,q,R} M'' = let x = Rq in com_{p,s} true@p
         →com_{p,s} M''' = let x = Rq in true@s               (S-M only)

`q`'s part of `M₁` outlives `p`'s, and is *visible* (`com_{r,q}`), so the
choreography cannot absorb it into τ-steps.
-/

namespace Choreff.Deriv.Combos

open Choreo (Ty pnTy PCtx TyCtx TySub)
open Network (Proc)
open Annot (OkP OkV Move)
open Obstruction (p q E Bq Tf T₁ Γ₀ V₁ V₂ body₁ condF RowHasE OE OE_bot Eq₁ CleanT CleanV
  clean_proj OE_proj_of_rowHasE not_OE lam_dom selL_row LetAvoids hp₁ merge_ok)

abbrev r : PName := "r"
abbrev s : PName := "s"

abbrev cond : Tm := .app (.com r q) (.val (.const (.bool true) r))
abbrev Rq : Tm := .ite q cond (.val V₂) (.val V₂)
abbrev M₁ : Tm := .ite p condF (.select p q "L" (.val V₁)) (.select p q "R" Rq)
abbrev M₂ : Tm := .app (.com p s) (.val (.const (.bool true) p))
abbrev M : Tm := .letIn M₁ M₂
abbrev M' : Tm := .letIn (.select p q "R" Rq) M₂
abbrev M'' : Tm := .letIn Rq M₂
abbrev M''' : Tm := .letIn Rq (.val (.const (.bool true) s))

abbrev Φ₀ : Footprint := [pnTy Tf]

@[local simp] theorem ne_qp : (q : PName) ≠ p := by decide
@[local simp] theorem ne_pq : (p : PName) ≠ q := by decide
@[local simp] theorem ne_pr : (p : PName) ≠ r := by decide
@[local simp] theorem ne_ps : (p : PName) ≠ s := by decide
@[local simp] theorem ne_qr : (q : PName) ≠ r := by decide
@[local simp] theorem ne_qs : (q : PName) ≠ s := by decide
@[local simp] theorem ne_rs : (r : PName) ≠ s := by decide
@[local simp] theorem ne_rp : (r : PName) ≠ p := by decide
@[local simp] theorem ne_rq : (r : PName) ≠ q := by decide
@[local simp] theorem ne_sp : (s : PName) ≠ p := by decide
@[local simp] theorem ne_sq : (s : PName) ≠ q := by decide
@[local simp] theorem ne_sr : (s : PName) ≠ r := by decide

-- ═══ 0. The choreography's run (S-M) ═════════════════════════════════════════

theorem step₁ : Step Φ₀ M .tau M' :=
  .tau p {p} (.frame (.letL M₂) .nil) _ _ (.ifFalse p _ _) (by simp)
    (.frame _ _ _ _ (.hole _ _))

theorem step₂ : Step Φ₀ M' (.sel p q "R") M'' :=
  .sel p q "R" (.frame (.letL M₂) .nil) _ _ (.select p q "R" _)
    (.frame _ _ _ _ (.hole _ _)) (.frame _ _ _ _ (.hole _ _))

/-- Under S-M, `p` and `s` act in the body while `q` and `r` are still in `Rq`. -/
theorem step₃ : Step Φ₀ M'' (.com p s) M''' := by
  have hp : p ∉ AnsCtx.pn Φ₀ (.letA Rq) := by
    simp [AnsCtx.pn, pnTm, pnVal, pnTy]
  have hs : s ∉ AnsCtx.pn Φ₀ (.letA Rq) := by
    simp [AnsCtx.pn, pnTm, pnVal, pnTy]
  exact .com p s (.ans (.letA Rq) .nil) _ _ (.com p s _)
    (.ans _ _ _ _ hp (.hole _ _)) (.ans _ _ _ _ hs (.hole _ _))

-- ═══ 1. `q`'s side: every derivation of `M` puts `E(p,q)` in `x`'s type ═══════

theorem forced {Θ : PCtx} {T : Ty} {ē : List Effect} (d : Der Θ Γ₀ M₁ T ē) : RowHasE T := by
  generalize hm : M₁ = m at d
  generalize hG : Γ₀ = G at d
  induction d with
  | ite _ _ _ _ _ _ _ _ _ _ d1 _ _ _ _ => cases hm; subst hG; exact selL_row d1
  | sub _ _ _ _ _ _ _ _ hs _ ih => exact (ih hm hG).sub hs
  | _ => cases hm

theorem lf_M₁ : LetFreeT M₁ := by simp [LetFreeT, LetFreeV]
theorem lf_M₂ : LetFreeT M₂ := by simp [LetFreeT, LetFreeV]
theorem lf_Rq : LetFreeT Rq := by simp [LetFreeT, LetFreeV]

theorem clean_M₁ : CleanT q OE M₁ := by simp [CleanT, CleanV, OE, projTy]
theorem clean_M₂ : CleanT q OE M₂ := by simp [CleanT, CleanV]

/-- Every projection at `q` of every derivation of `M` has only `OE` annotations. -/
theorem M_ok {Θ : PCtx} {T : Ty} {ē : List Effect} (d : Der Θ Γ₀ M T ē) :
    ∀ X, d.projT q = some X → OkP OE X := by
  generalize hm : M = m at d
  generalize hG : Γ₀ = G at d
  induction d with
  | letIn _ _ t1 _ _ _ _ _ d1 d2 _ _ =>
      cases hm; subst hG
      intro X h
      simp only [Der.projT] at h
      rw [(d1.projT_eq_proj lf_M₁).2, (d2.projT_eq_proj lf_M₂).2] at h
      cases hP1 : d1.proj q with
      | none => simp [hP1] at h
      | some P1 =>
        cases hP2 : d2.proj q with
        | none => simp [hP1, hP2] at h
        | some P2 =>
          rw [hP1, hP2] at h
          dsimp only [bind, Option.bind] at h
          have ok1 := clean_proj OE_bot q d1 clean_M₁ P1 hP1
          have ok2 := clean_proj OE_bot q d2 clean_M₂ P2 hP2
          split at h
          · cases h; exact ⟨⟨OE_proj_of_rowHasE (forced d1), ok2⟩, ok1⟩
          · cases h; exact Annot.OkP_subst OE 0 _ _ trivial ok2
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hm hG
  | _ => cases hm

theorem Rq_type {Θ : PCtx} {Γ : TyCtx} {T : Ty} {ē : List Effect} (d : Der Θ Γ Rq T ē) :
    ∃ ps e b, T = .arrow Bq ps e b := by
  generalize hm : Rq = m at d
  induction d with
  | ite _ _ _ _ _ _ _ _ _ _ d1 _ _ _ _ => cases hm; exact lam_dom d1
  | sub _ _ _ _ _ _ _ _ hs _ ih =>
      obtain ⟨ps, e, b', rfl⟩ := ih hm
      cases hs with
      | arrow _ _ _ _ _ _ _ _ hd _ _ _ _ => cases hd; exact ⟨_, _, _, rfl⟩
  | _ => cases hm

theorem Rq_part {Θ : PCtx} {Γ : TyCtx} {T : Ty} {ē : List Effect} (d : Der Θ Γ Rq T ē) :
    q ∈ d.part := by
  generalize hm : Rq = m at d
  induction d with
  | ite => cases hm; simp [Der.part]
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hm
  | _ => cases hm

/-- A `p`-avoiding derivation of `let x = Rq in B` projects at `q` without `E₁(p)`. -/
theorem letRq_not_ok {Θ : PCtx} {T : Ty} {ē : List Effect} {B : Tm}
    (d : Der Θ Γ₀ (.letIn Rq B) T ē) (hav : LetAvoids p d) :
    ∀ Y, d.projT q = some Y → ¬ OkP OE Y := by
  generalize hm : Tm.letIn Rq B = m at d
  generalize hG : Γ₀ = G at d
  induction d with
  | letIn _ _ t1 _ _ _ _ _ d1 d2 _ _ =>
      cases hm; subst hG
      intro Y h hok
      simp only [LetAvoids] at hav
      obtain ⟨ps, e, b, rfl⟩ := Rq_type d1
      have hin : q ∈ pnTy (.arrow Bq ps e b) ∪ d1.partT :=
        Finset.mem_union_right _ (by rw [(d1.projT_eq_proj lf_Rq).1]; exact Rq_part d1)
      simp only [Der.projT] at h
      cases hP1 : d1.projT q with
      | none => simp [hP1] at h
      | some P1 =>
        cases hP2 : d2.projT q with
        | none => simp [hP1, hP2] at h
        | some P2 =>
          rw [hP1, hP2] at h
          dsimp only [bind, Option.bind] at h
          rw [if_pos hin] at h
          cases h
          exact not_OE hav hok.1.1
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hm hG (by simpa only [LetAvoids] using hav)
  | _ => cases hm

/-- **`q` forces `p ∈ pn(t₁)`.**  If `q`'s network can move from its projection of
(any derivation of) `M` to its projection of a derivation of `let x = Rq in B`, that
derivation keeps `p` in `x`'s type. -/
theorem q_forces {Θ Θ' : PCtx} {T T' : Ty} {ē ē' : List Effect} {B : Tm}
    (d : Der Θ Γ₀ M T ē) (d' : Der Θ' Γ₀ (.letIn Rq B) T' ē')
    {X Y : Proc} (hX : d.projT q = some X) (hY : d'.projT q = some Y)
    (hXY : Relation.ReflTransGen Move X Y) : ¬ LetAvoids p d' := fun hav =>
  letRq_not_ok d' hav Y hY (Annot.OkP_evolve OE OE_bot hXY (M_ok d X hX))

-- ═══ 2. `p`'s side: every derivation projects `M` at `p` the same way ═══════════

abbrev S : Proc := .app (.val (.send s)) (.val (.const (.bool true)))
abbrev W₁ : Network.Val := .lam .bot (.app (.val (.var 1)) (.val .bot))
abbrev A : Proc :=
  .ite (.val (.const (.bool false))) (.select q "L" (.val W₁)) (.select q "R" (.val .bot))
abbrev S0 (τ : Network.Ty) : Proc := .app (.val (.lam τ S)) A
abbrev S1 (τ : Network.Ty) : Proc := .app (.val (.lam τ S)) (.select q "R" (.val .bot))
abbrev S2 (τ : Network.Ty) : Proc := .app (.val (.lam τ S)) (.val .bot)

theorem var_proj_bot {Θ : PCtx} {Γ : TyCtx} {x : Nat} {T Tx : Ty} {ē : List Effect} {a : PName}
    (d : Der Θ Γ (.val (.var x)) T ē) (hx : Γ[x]? = some Tx) (ha : a ∉ pnTy Tx) :
    d.proj a = some (.val .bot) := by
  generalize hm : Tm.val (.var x) = m at d
  induction d with
  | var _ _ x' t hl _ => cases hm; rw [hx] at hl; cases hl; simp [Der.proj, ha]
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hx hm
  | _ => cases hm

theorem const_proj_self {Θ : PCtx} {Γ : TyCtx} {c : Const} {a : PName} {T : Ty}
    {ē : List Effect} (d : Der Θ Γ (.val (.const c a)) T ē) :
    d.proj a = some (.val (.const c)) := by
  generalize hm : Tm.val (.const c a) = m at d
  induction d with
  | const => cases hm; simp [Der.proj]
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hm
  | _ => cases hm

theorem body₁_proj {Θ : PCtx} {T : Ty} {ē : List Effect} (d : Der Θ (Bq :: Γ₀) body₁ T ē) :
    d.proj p = some (.app (.val (.var 1)) (.val .bot)) ∧ p ∈ d.part := by
  generalize hm : body₁ = m at d
  generalize hG : Bq :: Γ₀ = G at d
  induction d with
  | app _ _ _ _ _ _ _ _ dv dm _ _ =>
      cases hm; subst hG
      obtain ⟨hv, hin⟩ := Obstruction.var_proj dv (Tx := Tf) rfl hp₁
      have hb := var_proj_bot dm (Tx := Bq) rfl (a := p) (by simp [pnTy])
      refine ⟨?_, Finset.mem_union_left _ hin⟩
      simp only [Der.proj]
      rw [hv, hb]
      dsimp only [bind, Option.bind]
      rw [if_pos (Finset.mem_union_left _ hin)]
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hm hG
  | _ => cases hm

theorem V₁_proj {Θ : PCtx} {T : Ty} {ē : List Effect} (d : Der Θ Γ₀ (.val V₁) T ē) :
    d.proj p = some (.val W₁) := by
  generalize hm : Tm.val V₁ = m at d
  generalize hG : Γ₀ = G at d
  induction d with
  | abs _ _ t _ _ _ _ db _ _ _ =>
      cases hm; subst hG
      obtain ⟨hb, hin⟩ := body₁_proj db
      simp only [Der.proj]
      rw [hb]
      dsimp only [bind, Option.bind]
      rw [if_pos (Finset.mem_union_right _ hin)]
      simp [projTy]
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hm hG
  | _ => cases hm

theorem V₂_part {Θ : PCtx} {Γ : TyCtx} {T : Ty} {ē : List Effect} (d : Der Θ Γ (.val V₂) T ē) :
    d.part = {q} := by
  generalize hm : Tm.val V₂ = m at d
  induction d with
  | abs _ _ _ _ _ _ _ db _ _ _ =>
      cases hm
      have h0 := SlackResolved.var_part db (Tx := Bq) rfl
      show pnTy Bq ∪ db.part = {q}
      rw [h0]; simp [pnTy]
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hm
  | _ => cases hm

theorem cond_part {Θ : PCtx} {Γ : TyCtx} {T : Ty} {ē : List Effect} (d : Der Θ Γ cond T ē) :
    d.part = {r, q} := by
  generalize hm : cond = m at d
  induction d with
  | app _ _ _ _ _ _ _ _ dv dm _ _ =>
      cases hm; rw [Der.part, SlackResolved.com_part dv, SlackResolved.const_part dm]; decide
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hm
  | _ => cases hm

/-- `p` has no part in `Rq`, whatever the derivation. -/
theorem Rq_nop {Θ : PCtx} {Γ : TyCtx} {T : Ty} {ē : List Effect} (d : Der Θ Γ Rq T ē) :
    p ∉ d.part := by
  generalize hm : Rq = m at d
  induction d with
  | ite _ _ _ _ _ _ _ _ _ dc d1 d2 _ _ _ =>
      cases hm
      simp only [Der.part, cond_part dc, V₂_part d1, V₂_part d2]
      decide
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hm
  | _ => cases hm

theorem selL_proj {Θ : PCtx} {T : Ty} {ē : List Effect}
    (d : Der Θ Γ₀ (.select p q "L" (.val V₁)) T ē) :
    d.proj p = some (.select q "L" (.val W₁)) := by
  generalize hm : Tm.select p q "L" (.val V₁) = m at d
  generalize hG : Γ₀ = G at d
  induction d with
  | sel _ _ _ _ _ _ _ _ _ _ d _ =>
      cases hm; subst hG
      simp only [Der.proj]
      rw [V₁_proj d]
      simp
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hm hG
  | _ => cases hm

theorem selR_proj {Θ : PCtx} {Γ : TyCtx} {T : Ty} {ē : List Effect}
    (d : Der Θ Γ (.select p q "R" Rq) T ē) :
    d.proj p = some (.select q "R" (.val .bot)) := by
  generalize hm : Tm.select p q "R" Rq = m at d
  induction d with
  | sel _ _ _ _ _ _ _ _ _ _ d _ =>
      cases hm
      simp only [Der.proj]
      rw [Der.proj_bot d (Rq_nop d)]
      simp
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hm
  | _ => cases hm

theorem M₁_proj {Θ : PCtx} {T : Ty} {ē : List Effect} (d : Der Θ Γ₀ M₁ T ē) :
    d.proj p = some A ∧ p ∈ d.part := by
  generalize hm : M₁ = m at d
  generalize hG : Γ₀ = G at d
  induction d with
  | ite _ _ _ _ _ _ _ _ _ dc d1 d2 _ _ _ =>
      cases hm; subst hG
      refine ⟨?_, by simp [Der.part]⟩
      simp only [Der.proj]
      rw [const_proj_self dc, selL_proj d1, selR_proj d2]
      simp
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hm hG
  | _ => cases hm

/-- **Every** derivation projects `M` at `p` to `(λ x:τ. send_s true) A`, only the
annotation `τ = ⟦t₁⟧_p` depending on the derivation. -/
theorem M_proj_p {Θ : PCtx} {T : Ty} {ē : List Effect} (d : Der Θ Γ₀ M T ē) :
    ∀ X, d.projT p = some X → ∃ τ, X = S0 τ := by
  generalize hm : M = m at d
  generalize hG : Γ₀ = G at d
  induction d with
  | letIn _ _ t1 _ _ _ _ _ d1 d2 _ _ =>
      cases hm; subst hG
      intro X h
      have hin : p ∈ pnTy t1 ∪ d1.partT :=
        Finset.mem_union_right _ (by rw [(d1.projT_eq_proj lf_M₁).1]; exact (M₁_proj d1).2)
      simp only [Der.projT] at h
      rw [(d1.projT_eq_proj lf_M₁).2, (d2.projT_eq_proj lf_M₂).2, (M₁_proj d1).1,
        SlackResolved.proj_Mb d2] at h
      dsimp only [bind, Option.bind] at h
      rw [if_pos hin] at h
      cases h
      exact ⟨_, rfl⟩
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hm hG
  | _ => cases hm

-- ═══ 3. `p`'s network: the send comes only after the β ═══════════════════════════

/-- A run of real steps of one process, recording the labels. -/
inductive Run : Proc → List Network.PLabel → Proc → Prop where
  | refl (P : Proc) : Run P [] P
  | tail {P Q R : Proc} {ls : List Network.PLabel} {l : Network.PLabel} :
      Run P ls Q → Network.ProcStep [] [] Q l R → Run P (ls ++ [l]) R

def IsSend : Network.PLabel → Prop
  | .sendL _ _ => True
  | _          => False

theorem wfF : Network.WFEffSigs [] := by simp [Network.WFEffSigs]
theorem wfD : Network.WFProcDefs [] [] := by simp [Network.WFProcDefs]

theorem e0 (τ : Network.Ty) : Network.ProcStep [] [] (S0 τ) .silent (S1 τ) :=
  .step _ _ [.appR (.lam τ S)] _ (.pIfFalse _ _)

theorem e1 (τ : Network.Ty) : Network.ProcStep [] [] (S1 τ) (.selectL q "R") (S2 τ) :=
  .step _ _ [.appR (.lam τ S)] _ (.choice q "R" _)

theorem e2 (τ : Network.Ty) : Network.ProcStep [] [] (S2 τ) .silent S := by
  have := Network.ProcStep.step (F := []) (D := []) _ _ [] _ (Network.ProcRed.pApp τ S .bot)
  simpa [Network.EvalCtx.fill, Network.substProc, Network.substVal] using this

theorem e3 : Network.ProcStep [] [] S (.sendL s (.bool true)) (.val .bot) :=
  .step _ _ [] _ (.send s (.bool true))

/-- `p`'s network is deterministic along this run: `S0 → S1 → S2 → S → ⊥`, and only
the last step is a send. -/
theorem run_inv {τ : Network.Ty} {ls : List Network.PLabel} {Z : Proc}
    (h : Run (S0 τ) ls Z) :
    ((Z = S0 τ ∨ Z = S1 τ ∨ Z = S2 τ ∨ Z = S) ∧ ∀ l ∈ ls, ¬ IsSend l) ∨ Z = .val .bot := by
  induction h with
  | refl => exact .inl ⟨.inl rfl, by simp⟩
  | @tail Q R ls l _ hs ih =>
      rcases ih with ⟨hZ, hns⟩ | rfl
      · have keep : l = .silent ∨ l = .selectL q "R" → ∀ l' ∈ ls ++ [l], ¬ IsSend l' := by
          intro hl l' hl'
          rcases List.mem_append.mp hl' with h' | h'
          · exact hns l' h'
          · simp at h'; subst h'; rcases hl with rfl | rfl <;> simp [IsSend]
        rcases hZ with rfl | rfl | rfl | rfl
        · obtain ⟨ha, he⟩ := DF.ProcStep.det wfF wfD (e0 τ) hs
            (DF.NdP.offerNodup (by simp [DF.NdP, DF.NdV]))
          cases l <;> simp [DF.SameAct] at ha
          exact .inl ⟨.inr (.inl (he rfl)), keep (.inl rfl)⟩
        · obtain ⟨ha, he⟩ := DF.ProcStep.det wfF wfD (e1 τ) hs
            (DF.NdP.offerNodup (by simp [DF.NdP, DF.NdV]))
          cases l <;> simp [DF.SameAct] at ha
          obtain ⟨rfl, rfl⟩ := ha
          exact .inl ⟨.inr (.inr (.inl (he rfl))), keep (.inr rfl)⟩
        · obtain ⟨ha, he⟩ := DF.ProcStep.det wfF wfD (e2 τ) hs
            (DF.NdP.offerNodup (by simp [DF.NdP, DF.NdV]))
          cases l <;> simp [DF.SameAct] at ha
          exact .inl ⟨.inr (.inr (.inr (he rfl))), keep (.inl rfl)⟩
        · obtain ⟨ha, he⟩ := DF.ProcStep.det wfF wfD e3 hs
            (DF.NdP.offerNodup (by simp [DF.NdP, DF.NdV]))
          cases l <;> simp [DF.SameAct] at ha
          obtain ⟨rfl, rfl⟩ := ha
          exact .inr (he rfl)
      · exact absurd trivial (Prophecy.ProcStep.source_not_isVal hs)

/-- Once `p` has sent, its network is the value `⊥`. -/
theorem run_send {τ : Network.Ty} {ls : List Network.PLabel} {Z : Proc}
    (h : Run (S0 τ) ls Z) (hs : ∃ l ∈ ls, IsSend l) : Z = .val .bot := by
  rcases run_inv h with ⟨_, hns⟩ | h
  · obtain ⟨l, hl, hsl⟩ := hs; exact absurd hsl (hns l hl)
  · exact h

/-- Neither a real step nor a prophecy step leaves the values. -/
theorem move_star_val {w : Network.Val} {Y : Proc}
    (h : Relation.ReflTransGen Move (.val w) Y) : ∃ w', Y = .val w' := by
  induction h with
  | refl => exact ⟨w, rfl⟩
  | tail _ hm ih =>
      obtain ⟨w', hw'⟩ := ih
      rcases hm with ⟨l, hs⟩ | ⟨Θ, Γ, τ, ē, hs⟩
      · rw [hw'] at hs; exact absurd trivial (Prophecy.ProcStep.source_not_isVal hs)
      · cases hs with
        | step X X' C _ _ _ _ hRed => exact Prophecy.DegenerateCtx.fill_val_of_fill_val hRed hw'

/-- A derivation of `let x = Rq in B` keeping `p` in `x`'s type projects at `p` to an
application — the `let`'s `(λ x:⟦t₁⟧_p. ⟦B⟧_p) ⊥`. -/
theorem keep_proj_p {Θ : PCtx} {Γ : TyCtx} {T : Ty} {ē : List Effect} {B : Tm}
    (d : Der Θ Γ (.letIn Rq B) T ē) (hk : ¬ LetAvoids p d) :
    ∀ Y, d.projT p = some Y → ∃ a b, Y = .app a b := by
  generalize hm : Tm.letIn Rq B = m at d
  induction d with
  | letIn _ _ t1 _ _ _ _ _ d1 d2 _ _ =>
      cases hm
      intro Y h
      simp only [LetAvoids, not_not] at hk
      simp only [Der.projT] at h
      cases hP1 : d1.projT p with
      | none => simp [hP1] at h
      | some P1 =>
        cases hP2 : d2.projT p with
        | none => simp [hP1, hP2] at h
        | some P2 =>
          rw [hP1, hP2] at h
          dsimp only [bind, Option.bind] at h
          rw [if_pos (Finset.mem_union_left _ hk)] at h
          cases h
          exact ⟨_, _, rfl⟩
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hm (by simpa only [LetAvoids] using hk)
  | _ => cases hm

-- ═══ 4. The obstruction for S-M ══════════════════════════════════════════════

/-- **Completeness fails for `P-TM` + S-M with one derivation.**  The choreography
takes `M →τ M' →sel M'' →com_{p,s} M'''` (`step₁`–`step₃`).  Take any derivation `d`
of `M` and any derivation `d'''` of `M'''`.  It is impossible that both
* `q`'s network moves (real and prophecy steps) from `⟦d⟧_q` to `⟦d'''⟧_q`, and
* `p`'s network, having run from `⟦d⟧_p` through its send to `s`, prophecy-reaches
  `⟦d'''⟧_p`.

If `d'''` keeps `p ∈ pn(t₁)`, `⟦d'''⟧_p` still holds the `let`'s λ, which `p`'s
network consumed to reach its send.  If it drops `p`, `q`'s annotation lost `E₁(p)`. -/
theorem no_follow {Θ Θ' : PCtx} {T T' : Ty} {ē ē' : List Effect}
    (d : Der Θ Γ₀ M T ē) (d''' : Der Θ' Γ₀ M''' T' ē')
    {Xq Yq : Proc} (hXq : d.projT q = some Xq) (hYq : d'''.projT q = some Yq)
    (hq : Relation.ReflTransGen Move Xq Yq)
    {Xp Zp Yp : Proc} {ls : List Network.PLabel} (hXp : d.projT p = some Xp)
    (hrun : Run Xp ls Zp) (hsend : ∃ l ∈ ls, IsSend l)
    (hYp : d'''.projT p = some Yp) (hp : Relation.ReflTransGen Move Zp Yp) : False := by
  have hk := q_forces d d''' hXq hYq hq
  obtain ⟨a, b, rfl⟩ := keep_proj_p d''' hk Yp hYp
  obtain ⟨τ, rfl⟩ := M_proj_p d Xp hXp
  rw [run_send hrun hsend] at hp
  obtain ⟨w, hw⟩ := move_star_val hp
  cases hw

-- ═══ 5. Non-vacuity: each half of `no_follow` holds on its own ═══════════════════

abbrev Θ₁ : PCtx := {p, q, r, s}
abbrev Bs : Ty := .baseat "Bool" s
abbrev T₂ : Ty := .arrow Bq [] [] Bq          -- `V₂`'s tight type: no `p`

theorem sub₁ : pnTy T₁ ⊆ Θ₁ := by
  rw [Obstruction.pnT₁]; intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp

abbrev hE₁ : Choreo.EffRow.sub Θ₁ [] [E] := Obstruction.hE_of (by simp) (by simp)

def dV₁ : Der Θ₁ Γ₀ (.val V₁) T₁ [] :=
  .abs _ _ Bq Bq [] [E] body₁
    (.app _ _ (.var 1) (.val (.var 0)) Bq Bq [] [E]
      (.sub _ _ _ Tf Tf [] [E] (.var _ _ 1 Tf rfl (fun _ h => h))
        (Obstruction.sub_of hp₁ Obstruction.hq₁ Tf (by rw [Obstruction.pnT₁])
          Obstruction.nodupT₁) (Obstruction.hE_of hp₁ Obstruction.hq₁))
      (.sub _ _ _ Bq Bq [] [E]
        (.var _ _ 0 Bq rfl (fun x hx => by
          simp [pnTy] at hx; subst hx; exact Obstruction.hq₁))
        (.baseat _ _ Obstruction.hq₁) (Obstruction.hE_of hp₁ Obstruction.hq₁)))
    (by simp [Choreo.TyEffNodup]) sub₁

def dV₂T : Der Θ₁ Γ₀ (.val V₂) T₂ [] :=
  .abs _ _ Bq Bq [] [] _ (.var _ _ 0 Bq rfl (by simp [pnTy]))
    (by simp [Choreo.TyEffNodup]) (by simp [pnTy, Choreo.pnEffRow])

def dV₂ : Der Θ₁ Γ₀ (.val V₂) T₁ [] :=
  .sub _ _ _ T₂ T₁ [] [] dV₂T
    (.arrow _ _ _ _ _ _ _ _ (.baseat _ _ (by simp)) (.baseat _ _ (by simp))
      (by simp [pnTy, Choreo.pnEffRow, Choreo.pnEff])
      sub₁ hE₁)
    ⟨by simp [Choreo.pnEffRow], by simp, by simp [Choreo.EffRowNodup]⟩

def dcond : Der Θ₁ Γ₀ cond Bq [] :=
  .app _ _ (.com r q) _ (.baseat "Bool" r) Bq [] []
    (.com _ _ r q "Bool" (by simp) (by simp)) (.const _ _ (.bool true) r (by simp))

def dRq : Der Θ₁ Γ₀ Rq T₁ [] := .ite _ _ q cond _ _ T₁ [] (by simp) dcond dV₂ dV₂
def dRqT : Der Θ₁ Γ₀ Rq T₂ [] := .ite _ _ q cond _ _ T₂ [] (by simp) dcond dV₂T dV₂T

def dM₁ : Der Θ₁ Γ₀ M₁ T₁ [] :=
  .ite _ _ p condF _ _ T₁ [] (by simp) (.const _ _ (.bool false) p (by simp))
    (.sel _ _ p q "L" _ T₁ [] (by simp) (by simp) dV₁)
    (.sel _ _ p q "R" _ T₁ [] (by simp) (by simp) dRq)

def dM₂ : Der Θ₁ (T₁ :: Γ₀) M₂ Bs [] :=
  .app _ _ (.com p s) _ (.baseat "Bool" p) Bs [] []
    (.com _ _ p s "Bool" (by simp) (by simp)) (.const _ _ (.bool true) p (by simp))

/-- `M` is well typed. -/
def dM : Der Θ₁ Γ₀ M Bs [] := .letIn _ _ T₁ Bs M₁ M₂ [] sub₁ dM₁ dM₂

/-- `M'''`, keeping `x : T₁` (the preservation image). -/
def dKeep : Der Θ₁ Γ₀ M''' Bs [] :=
  .letIn _ _ T₁ Bs Rq _ [] sub₁ dRq (.const _ _ (.bool true) s (by simp))

/-- `M'''`, retightened: `x : T₂`, without `p`. -/
def dTight : Der Θ₁ Γ₀ M''' Bs [] :=
  .letIn _ _ T₂ Bs Rq _ [] (by simp [pnTy, Choreo.pnEffRow]) dRqT
    (.const _ _ (.bool true) s (by simp))

abbrev W₁q : Network.Val := .lam (.base "Bool") (.app (.val (.var 1)) (.val (.var 0)))
abbrev lamRq : Network.Val := .lam (.base "Bool") (.val (.var 0))
abbrev Qr : Proc := .ite (.app (.val (.recv r)) (.val .bot)) (.val lamRq) (.val lamRq)

theorem proj_dM_q : dM.projT q = some
    (.app (.val (.lam (projTy T₁ q) (.val .bot))) (.offer p [("L", .val W₁q), ("R", Qr)])) := by
  simp [Der.projT, Der.partT, dM, dM₁, dM₂, dV₁, dV₂, dV₂T, dRq, dcond, pnTy, Choreo.pnEffRow,
    Choreo.pnEff, merge, labelsDisjoint, projTy]

theorem proj_dKeep_q : dKeep.projT q = some (.app (.val (.lam (projTy T₁ q) (.val .bot))) Qr) := by
  simp [Der.projT, Der.partT, dKeep, dV₂, dV₂T, dRq, dcond, pnTy, Choreo.pnEffRow,
    Choreo.pnEff, merge, projTy]

theorem proj_dTight_p : dTight.projT p = some (.val .bot) := by
  simp [Der.projT, Der.partT, dTight, dV₂T, dRqT, dcond, pnTy, Choreo.pnEffRow,
    merge, Network.substProc, Network.substVal]

theorem proj_dM_p : dM.projT p = some (S0 (projTy T₁ p)) := by
  have hin : p ∈ pnTy T₁ ∪ dM₁.partT :=
    Finset.mem_union_right _ (by rw [(dM₁.projT_eq_proj lf_M₁).1]; exact (M₁_proj dM₁).2)
  have h1 := (dM₁.projT_eq_proj lf_M₁).2 p
  have h2 := (dM₂.projT_eq_proj lf_M₂).2 p
  rw [(M₁_proj dM₁).1] at h1
  rw [SlackResolved.proj_Mb dM₂] at h2
  unfold dM
  rw [Der.projT, h1, h2]
  dsimp only [bind, Option.bind]
  rw [if_pos hin]

/-- **Each half is satisfiable.**  Keeping `x : T₁`, `q`'s network reaches the
projection (one `offer`); retightening to `x : T₂`, `p`'s network does (its run ends
at `⊥` after the send).  `no_follow` says no single `d'''` serves both. -/
theorem halves :
    (∃ X Y, dM.projT q = some X ∧ dKeep.projT q = some Y ∧ Relation.ReflTransGen Move X Y) ∧
    (∃ X Z Y ls, dM.projT p = some X ∧ Run X ls Z ∧ (∃ l ∈ ls, IsSend l) ∧
      dTight.projT p = some Y ∧ Relation.ReflTransGen Move Z Y) := by
  refine ⟨⟨_, _, proj_dM_q, proj_dKeep_q, .single (Or.inl ⟨.offerL p "R", ?_⟩)⟩,
    ⟨_, _, _, [] ++ [.silent] ++ [.selectL q "R"] ++ [.silent] ++ [.sendL s (.bool true)],
      proj_dM_p, ?_, ⟨.sendL s (.bool true), by simp, trivial⟩, proj_dTight_p, .refl⟩⟩
  · exact .step (.offer p [("L", .val W₁q), ("R", Qr)]) Qr
      [.appR (.lam (projTy T₁ q) (.val .bot))] _ (.offer p "R" _ _ (by simp))
  · exact (((((Run.refl _).tail (e0 _)).tail (e1 _)).tail (e2 _)).tail e3)

-- ═══ 6. S-TM: the choreography blocks `p`, the network does not ══════════════════
--
-- Under S-TM, `let x = M₁ in •` blocks `pn(t₁) ∪ part(M₁)`, `t₁` read off the
-- derivation.  By `q_forces`, every derivation of `M''` that `q`'s network can follow
-- keeps `p ∈ pn(t₁)`.  So S-TM blocks `p` at the `let` of `M''`.  Below: the only
-- `com_{p,s}` redex of `M''` sits under exactly that `let` (`M''_redexes`), `M''` has
-- no τ-step to catch up with (`M''_no_tau`), and `p`'s network reaches its send
-- anyway (`p_ready`).  So the network's `com_{p,s}` has no weak match: soundness fails.

theorem fill_val {c : EvalCtx} {m : Tm} {v : Val} (h : c.fill m = .val v) :
    c = .nil ∧ m = .val v := by
  cases c with
  | nil => exact ⟨rfl, h⟩
  | frame f c => cases f <;> simp [EvalCtx.fill, Frame.fill] at h
  | ans a c => cases a <;> simp [EvalCtx.fill, AnsCtx.fill] at h

theorem red_val {Φ : Footprint} {v : Val} {c : CLabel} {m' : Tm} (h : Red Φ (.val v) c m') :
    False := by
  generalize hX : Tm.val v = X at h
  cases h with
  | commute f a m => cases f <;> simp [Frame.fill] at hX
  | _ => simp at hX

theorem red_cond {Φ : Footprint} {c : CLabel} {m' : Tm} (h : Red Φ cond c m') :
    c = .com r q := by
  generalize hX : cond = X at h
  cases h with
  | com => simp at hX; obtain ⟨⟨rfl, rfl⟩, _⟩ := hX; rfl
  | commute f a m =>
      cases f with
      | appR v => cases a <;> simp [Frame.fill, AnsCtx.fill] at hX
      | _ => simp [Frame.fill] at hX
  | _ => simp at hX

theorem red_Rq {Φ : Footprint} {c : CLabel} {m' : Tm} (h : Red Φ Rq c m') : False := by
  generalize hX : Rq = X at h
  cases h with
  | commute f a m =>
      cases f with
      | ite => cases a <;> simp [Frame.fill, AnsCtx.fill] at hX
      | _ => simp [Frame.fill] at hX
  | _ => simp at hX

theorem red_M'' {Φ : Footprint} {c : CLabel} {m' : Tm} (h : Red Φ M'' c m') : False := by
  generalize hX : M'' = X at h
  cases h with
  | commute f a m =>
      cases f with
      | letL => cases a <;> simp [Frame.fill, AnsCtx.fill] at hX
      | _ => simp [Frame.fill] at hX
  | _ => simp at hX

theorem red_M₂ {Φ : Footprint} {c : CLabel} {m' : Tm} (h : Red Φ M₂ c m') : c = .com p s := by
  generalize hX : M₂ = X at h
  cases h with
  | com => simp at hX; obtain ⟨⟨rfl, rfl⟩, _⟩ := hX; rfl
  | commute f a m =>
      cases f with
      | appR v => cases a <;> simp [Frame.fill, AnsCtx.fill] at hX
      | _ => simp [Frame.fill] at hX
  | _ => simp at hX

/-- The redexes of `M''`: `com_{r,q}` inside `Rq`, and `com_{p,s}` under
`let x = Rq in •`. -/
theorem M''_redexes {Φ : Footprint} {c : EvalCtx} {m m' : Tm} {lbl : CLabel}
    (h : c.fill m = M'') (hr : Red Φ m lbl m') :
    lbl = .com r q ∨ (lbl = .com p s ∧ c = .ans (.letA Rq) .nil) := by
  cases c with
  | nil => simp only [EvalCtx.fill] at h; subst h; exact (red_M'' hr).elim
  | frame f c =>
      cases f <;> simp only [EvalCtx.fill, Frame.fill, Tm.letIn.injEq, reduceCtorEq,
        false_and] at h
      obtain ⟨h, -⟩ := h
      cases c with
      | nil => simp only [EvalCtx.fill] at h; subst h; exact (red_Rq hr).elim
      | frame f c =>
          cases f <;> simp only [EvalCtx.fill, Frame.fill, Tm.ite.injEq, reduceCtorEq,
            false_and, and_false] at h
          obtain ⟨-, h, -⟩ := h
          cases c with
          | nil => simp only [EvalCtx.fill] at h; subst h; exact .inl (red_cond hr)
          | frame f c =>
              cases f <;> simp only [EvalCtx.fill, Frame.fill, Tm.app.injEq, reduceCtorEq,
                false_and] at h
              obtain ⟨-, h⟩ := h
              obtain ⟨-, rfl⟩ := fill_val h
              exact (red_val hr).elim
          | ans a c => cases a <;> simp [EvalCtx.fill, AnsCtx.fill] at h
      | ans a c => cases a <;> simp [EvalCtx.fill, AnsCtx.fill] at h
  | ans a c =>
      cases a <;> simp only [EvalCtx.fill, AnsCtx.fill, Tm.letIn.injEq, reduceCtorEq] at h
      obtain ⟨rfl, h⟩ := h
      cases c with
      | nil => simp only [EvalCtx.fill] at h; subst h; exact .inr ⟨red_M₂ hr, rfl⟩
      | frame f c =>
          cases f <;> simp only [EvalCtx.fill, Frame.fill, Tm.app.injEq, reduceCtorEq,
            false_and] at h
          obtain ⟨-, h⟩ := h
          obtain ⟨-, rfl⟩ := fill_val h
          exact (red_val hr).elim
      | ans a c => cases a <;> simp [EvalCtx.fill, AnsCtx.fill] at h

/-- `M''` has no τ-step (under S-M, hence under the more blocking S-TM). -/
theorem M''_no_tau {Φ : Footprint} {X : Tm} : ¬ Step Φ M'' .tau X := by
  intro h
  generalize hX : M'' = X0 at h
  cases h with
  | tau _ _ ctx m m' hr _ _ =>
      rcases M''_redexes hX.symm hr with h | ⟨h, _⟩ <;> cases h
  | tau_norm ctx m m' hr =>
      rcases M''_redexes hX.symm hr with h | ⟨h, _⟩ <;> cases h

/-- `M''`'s only `com_{p,s}` redex is under `let x = Rq in •`, so S-TM, which blocks
`p ∈ pn(t₁)` there, rules it out. -/
theorem M''_com_ps {Φ : Footprint} {c : EvalCtx} {m m' : Tm}
    (h : c.fill m = M'') (hr : Red Φ m (.com p s) m') : c = .ans (.letA Rq) .nil := by
  rcases M''_redexes h hr with h | ⟨_, h⟩
  · simp at h
  · exact h

/-- …while `p`'s network, from its projection of any derivation of `M`, reaches its
send after `τ`, `⊕_q R`, `τ` — the steps matching `M →τ M' →sel M''`, plus the β
of the `let` that S-TM forbids. -/
theorem p_ready {Θ : PCtx} {T : Ty} {ē : List Effect} (d : Der Θ Γ₀ M T ē) {X : Proc}
    (hX : d.projT p = some X) :
    Run X ([] ++ [.silent] ++ [.selectL q "R"] ++ [.silent]) S ∧
      Network.ProcStep [] [] S (.sendL s (.bool true)) (.val .bot) := by
  obtain ⟨τ, rfl⟩ := M_proj_p d X hX
  exact ⟨((((Run.refl _).tail (e0 τ)).tail (e1 τ)).tail (e2 τ)), e3⟩

/-- **Soundness fails for `P-TM` + S-TM with one derivation**, in one statement: if
`q`'s network follows (any derivation of) `M` to (a derivation `d''` of) `M''`, then
`d''` keeps `p` in `x`'s type — so S-TM blocks `p` at the only `com_{p,s}` redex and
`M''` has no τ-step — yet `p`'s network is ready to send. -/
theorem stm_unsound {Θ Θ' : PCtx} {T T' : Ty} {ē ē' : List Effect}
    (d : Der Θ Γ₀ M T ē) (d'' : Der Θ' Γ₀ M'' T' ē')
    {Xq Yq : Proc} (hXq : d.projT q = some Xq) (hYq : d''.projT q = some Yq)
    (hq : Relation.ReflTransGen Move Xq Yq) {Xp : Proc} (hXp : d.projT p = some Xp) :
    ¬ LetAvoids p d'' ∧
    (∀ (Φ : Footprint) (c : EvalCtx) (m m' : Tm),
      c.fill m = M'' → Red Φ m (.com p s) m' → c = .ans (.letA Rq) .nil) ∧
    (∀ (Φ : Footprint) (X : Tm), ¬ Step Φ M'' .tau X) ∧
    ∃ ls, Run Xp ls S ∧ Network.ProcStep [] [] S (.sendL s (.bool true)) (.val .bot) :=
  ⟨q_forces d d'' hXq hYq hq, fun _ _ _ _ h hr => M''_com_ps h hr, fun _ _ => M''_no_tau,
    _, p_ready d hXp⟩

-- ═══ 7. Ghosting: one derivation is enough ═════════════════════════════════════
--
-- `Der.proj` (`P-M`, observer = `substProc 0 ⊥`) *is* ghosting when `p ∈ pn(t₁)`.
-- On `Obstruction`'s program, the preservation image `dM''E` (which keeps `x : T₁`)
-- is followed by *both* processes — the single-derivation obstruction `no_move` needs
-- `p ∉ pn(t₁)`, which ghosting never asks for.

theorem ghost_proj_p : Obstruction.dM''E.proj p = some (.app (.val .bot) (.val .bot)) := by
  simp [Der.proj, Der.part, Obstruction.dM''E, Obstruction.dM₂, Obstruction.dV₂, pnTy,
    Choreo.pnEffRow, Choreo.pnEff, Network.substProc, Network.substVal, Network.shiftVal]

/-- **Ghosting + one derivation follows the obstruction's run** (`p` and `q`). -/
theorem ghost_single :
    (Relation.ReflTransGen Move
      (.app (.val (.lam (projTy T₁ q) Obstruction.P2q))
        (.offer p [("L", .val Obstruction.lamL), ("R", .val Obstruction.lamR)]))
      (.app (.val (.lam (projTy T₁ q) Obstruction.P2q)) (.val Obstruction.lamR))) ∧
    Relation.ReflTransGen Move
      (.app (.val (.lam (projTy T₁ p) Obstruction.P2p))
        (.ite (.val (.const (.bool false))) Obstruction.selL_p (.select q "R" (.val .bot))))
      (.app (.val .bot) (.val .bot)) := by
  refine ⟨Obstruction.per_process.1, ?_⟩
  have m1 : Move
      (.app (.val (.lam (projTy T₁ p) Obstruction.P2p))
        (.ite (.val (.const (.bool false))) Obstruction.selL_p (.select q "R" (.val .bot))))
      (.app (.val (.lam (projTy T₁ p) Obstruction.P2p)) (.select q "R" (.val .bot))) :=
    Or.inl ⟨_, .step _ _ [.appR (.lam (projTy T₁ p) Obstruction.P2p)] _ (.pIfFalse _ _)⟩
  have m2 : Move (.app (.val (.lam (projTy T₁ p) Obstruction.P2p)) (.select q "R" (.val .bot)))
      (.app (.val (.lam (projTy T₁ p) Obstruction.P2p)) (.val .bot)) :=
    Or.inl ⟨_, .step _ _ [.appR (.lam (projTy T₁ p) Obstruction.P2p)] _ (.choice q "R" _)⟩
  have m3 : Move (.app (.val (.lam (projTy T₁ p) Obstruction.P2p)) (.val .bot))
      (.app (.val .bot) (.val .bot)) := by
    refine Or.inl ⟨.silent, ?_⟩
    have := Network.ProcStep.step (F := []) (D := []) _ _ [] _
      (Network.ProcRed.pApp (projTy T₁ p) Obstruction.P2p .bot)
    simpa [Network.EvalCtx.fill, Network.substProc, Network.substVal, Network.shiftVal]
      using this
  exact .tail (.tail (.single m1) m2) m3

/-- The two endpoints of `ghost_single` are the projections of `dM` and of the
*single* derivation `dM''E`. -/
theorem ghost_endpoints :
    Obstruction.dM.proj q = some (.app (.val (.lam (projTy T₁ q) Obstruction.P2q))
        (.offer p [("L", .val Obstruction.lamL), ("R", .val Obstruction.lamR)])) ∧
    Obstruction.dM''E.proj q =
      some (.app (.val (.lam (projTy T₁ q) Obstruction.P2q)) (.val Obstruction.lamR)) ∧
    Obstruction.dM.proj p = some (.app (.val (.lam (projTy T₁ p) Obstruction.P2p))
        (.ite (.val (.const (.bool false))) Obstruction.selL_p (.select q "R" (.val .bot)))) ∧
    Obstruction.dM''E.proj p = some (.app (.val .bot) (.val .bot)) :=
  ⟨Obstruction.proj_dM_q, Obstruction.proj_dM''E_q, Obstruction.proj_dM_p, ghost_proj_p⟩

end Choreff.Deriv.Combos

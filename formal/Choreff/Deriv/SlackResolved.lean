import Choreff.Deriv.Projection
import Choreff.Deriv.Semantics

/-!
# `SlackSoundness`'s first counterexample, without the annotation

    M = let x = if_r (com_{q,r} true@q) then λy:Bool@r. y else λy:Bool@r. y
        in com_{p,s} true@p

In the annotated language `x : Bool@r →_{[p]} Bool@r` blocked `p` in the
choreography while `⟦M⟧_p` ran ahead.  Here there is no annotation:

* the choreography lets `com_{p,s}` fire first (`com_first`), since `let` blocks
  only `pn(M₁) = {q, r}`;
* **every** derivation projects `p` to the bare `send_s true` (`proj_p`), even one
  that types `M₁` with the slack `Bool@r →_{[p]} Bool@r`: `part` ignores types.

So the fix is the annotation-free side condition (in `Step` and in `let`'s in/obs
split), not the derivation — the same repair works for the annotated language.
-/

namespace Choreff.Deriv.SlackResolved

open Choreo (Ty pnTy PCtx TyCtx TySub)

abbrev p : PName := "p"
abbrev q : PName := "q"
abbrev r : PName := "r"
abbrev s : PName := "s"

abbrev Br : Ty := .baseat "Bool" r
abbrev lamR : Val := .lam Br (.val (.var 0))
abbrev cond : Tm := .app (.com q r) (.val (.const (.bool true) q))
abbrev M₁ : Tm := .ite r cond (.val lamR) (.val lamR)
abbrev Mb : Tm := .app (.com p s) (.val (.const (.bool true) p))
abbrev M : Tm := .letIn M₁ Mb

theorem com_first :
    Step [] M (.com p s) (.letIn M₁ (.val (.const (.bool true) s))) := by
  have hp : p ∉ AnsCtx.pn [] (.letA M₁) := by
    simp [AnsCtx.pn, pnTm, pnVal, pnTy]; decide
  have hs : s ∉ AnsCtx.pn [] (.letA M₁) := by
    simp [AnsCtx.pn, pnTm, pnVal, pnTy]; decide
  exact .com p s (.ans (.letA M₁) .nil) _ _ (.com p s _)
    (.ans _ _ _ _ hp (.hole _ _)) (.ans _ _ _ _ hs (.hole _ _))

-- ─── every derivation projects `p` the same way ──────────────────────────────

theorem var_part {Θ : PCtx} {Γ : TyCtx} {x : Nat} {T Tx : Ty} {ē : List Effect}
    (d : Der Θ Γ (.val (.var x)) T ē) (hx : Γ[x]? = some Tx) : d.part = pnTy Tx := by
  generalize hm : Tm.val (.var x) = m at d
  induction d with
  | var _ _ _ t hl _ => cases hm; rw [hx] at hl; cases hl; rfl
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hx hm
  | _ => cases hm

theorem lamR_part {Θ : PCtx} {Γ : TyCtx} {T : Ty} {ē : List Effect}
    (d : Der Θ Γ (.val lamR) T ē) : d.part = {r} := by
  generalize hm : Tm.val lamR = m at d
  induction d with
  | abs _ _ _ _ _ _ _ db _ _ _ =>
      cases hm
      have h0 := var_part db (Tx := Br) rfl
      show pnTy Br ∪ db.part = {r}
      rw [h0]; simp [pnTy]
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hm
  | _ => cases hm

theorem com_part {Θ : PCtx} {Γ : TyCtx} {a b : PName} {T : Ty} {ē : List Effect}
    (d : Der Θ Γ (.val (.com a b)) T ē) : d.part = {a, b} := by
  generalize hm : Tm.val (.com a b) = m at d
  induction d with
  | com => cases hm; rfl
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hm
  | _ => cases hm

theorem const_part {Θ : PCtx} {Γ : TyCtx} {c : Const} {a : PName} {T : Ty} {ē : List Effect}
    (d : Der Θ Γ (.val (.const c a)) T ē) : d.part = {a} := by
  generalize hm : Tm.val (.const c a) = m at d
  induction d with
  | const => cases hm; rfl
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hm
  | _ => cases hm

theorem cond_part {Θ : PCtx} {Γ : TyCtx} {T : Ty} {ē : List Effect}
    (d : Der Θ Γ cond T ē) : d.part = {q, r} := by
  generalize hm : cond = m at d
  induction d with
  | app _ _ _ _ _ _ _ _ dv dm _ _ =>
      cases hm; rw [Der.part, com_part dv, const_part dm]; decide
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hm
  | _ => cases hm

/-- Whatever type the derivation gives `x`, `p` has no part in `M₁`. -/
theorem M₁_part {Θ : PCtx} {Γ : TyCtx} {T : Ty} {ē : List Effect}
    (d : Der Θ Γ M₁ T ē) : p ∉ d.part := by
  generalize hm : M₁ = m at d
  induction d with
  | ite _ _ _ _ _ _ _ _ _ dc d1 d2 _ _ _ =>
      cases hm
      simp only [Der.part, cond_part dc, lamR_part d1, lamR_part d2]
      decide
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hm
  | _ => cases hm

theorem proj_com {Θ : PCtx} {Γ : TyCtx} {T : Ty} {ē : List Effect}
    (d : Der Θ Γ (.val (.com p s)) T ē) : d.proj p = some (.val (.send s)) := by
  generalize hm : Tm.val (.com p s) = m at d
  induction d with
  | com => cases hm; simp [Der.proj]
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hm
  | _ => cases hm

theorem proj_const {Θ : PCtx} {Γ : TyCtx} {T : Ty} {ē : List Effect}
    (d : Der Θ Γ (.val (.const (.bool true) p)) T ē) :
    d.proj p = some (.val (.const (.bool true))) := by
  generalize hm : Tm.val (.const (.bool true) p) = m at d
  induction d with
  | const => cases hm; simp [Der.proj]
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hm
  | _ => cases hm

abbrev sendP : Network.Proc := .app (.val (.send s)) (.val (.const (.bool true)))

theorem proj_Mb {Θ : PCtx} {Γ : TyCtx} {T : Ty} {ē : List Effect}
    (d : Der Θ Γ Mb T ē) : d.proj p = some sendP := by
  generalize hm : Mb = m at d
  induction d with
  | app _ _ _ _ _ _ _ _ dv dm _ _ =>
      cases hm
      simp only [Der.proj]
      rw [proj_com dv, proj_const dm]
      dsimp only [bind, Option.bind]
      rw [if_pos (show p ∈ dv.part ∪ dm.part by rw [com_part dv]; simp)]
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hm
  | _ => cases hm

/-- **Every** derivation of `M` projects `p` to `send_s true`: no β to run ahead of. -/
theorem proj_p {Θ : PCtx} {Γ : TyCtx} {T : Ty} {ē : List Effect} (d : Der Θ Γ M T ē) :
    d.proj p = some sendP := by
  generalize hm : M = m at d
  induction d with
  | letIn _ _ _ _ _ _ _ _ d1 d2 _ _ =>
      cases hm
      simp only [Der.proj]
      rw [Der.proj_bot d1 (M₁_part d1), proj_Mb d2]
      dsimp only [bind, Option.bind]
      rw [if_neg (M₁_part d1)]
      simp [Network.substProc, Network.substVal]
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hm
  | _ => cases hm

end Choreff.Deriv.SlackResolved

import Choreff.Deriv.Typing
import Choreff.Projection.Defs

/-!
# Experiment: EPP by structural recursion on the typing derivation

`Der.proj d p` projects the derivation `d` (not the term) at `p`.  It is a
function — the only partiality is `merge` — and, since `Der` lives in `Type`,
different derivations of one term may project differently.

Choices, each the natural derivation-directed reading of the current `ProjChoreo`:

* a variable projects by the type the derivation's context gives it
  (`var` if `p ∈ pn(Γ[x])`, else `⊥`);
* every "is `p` involved" test uses `Der.part` (types of `let`-bound variables
  read off the derivation);
* `let x = M₁ in M₂` is *in* at `p` iff `p ∈ part(M₁)` — annotation-free, to match
  the semantics (`Semantics.lean`).  In the *observer* case the body's projection is
  taken under the extended context and its (unused) index 0 dropped with
  `substProc 0 ⊥` — only de Bruijn bookkeeping **provided** `p ∉ pn(t₁)`: otherwise
  the body's projection mentions `x` (`Obstruction.obs_needs_x`) and the `substProc`
  is a real substitution, i.e. ghosting by another name;
* `sub` is transparent.
-/

namespace Choreff.Deriv

open Choreo (Ty pnTy PCtx TyCtx)

/-- `MergeProc` as a partial function. -/
def merge : Network.Proc → Network.Proc → Option Network.Proc
  | .val .bot, .val .bot => some (.val .bot)
  | .offer p bs1, .offer p' bs2 =>
      if p = p' ∧ bs1 ≠ [] ∧ bs2 ≠ [] ∧ labelsDisjoint bs1 bs2 = true
      then some (.offer p (bs1 ++ bs2)) else none
  | _, _ => none

def Der.proj : {Θ : PCtx} → {Γ : TyCtx} → {m : Tm} → {t : Ty} → {ē : List Effect} →
    Der Θ Γ m t ē → PName → Option Network.Proc
  | _, _, _, _, _, .var _ _ x t _ _, p =>
      some (if p ∈ pnTy t then .val (.var x) else .val .bot)
  | _, _, _, _, _, .const _ _ c q _, p =>
      some (if p = q then .val (.const c) else .val .bot)
  | _, _, _, _, _, .com _ _ q r _ _ _, p =>
      some (if p = q then .val (.send r) else if p = r then .val (.recv q) else .val .bot)
  | _, _, _, _, _, .abs _ _ t _ _ _ _ d _ _, p => do
      let B ← d.proj p
      if p ∈ pnTy t ∪ d.part then some (.val (.lam (projTy t p) B)) else some (.val .bot)
  | _, _, _, _, _, .app _ _ _ _ _ _ _ _ dv dm, p => do
      let V ← dv.proj p
      let P ← dm.proj p
      if p ∈ dv.part ∪ dm.part then some (.app V P) else some (.val .bot)
  | _, _, _, _, _, .ite _ _ q _ _ _ _ _ _ d d1 d2, p => do
      let P ← d.proj p
      let P1 ← d1.proj p
      let P2 ← d2.proj p
      if p = q then some (.ite P P1 P2)
      else do
        let Pm ← merge P1 P2
        if p ∈ d.part then some (.app (.val (.lam .bot (Network.shiftProc 0 1 Pm))) P)
        else some Pm
  | _, _, _, _, _, .sel _ _ q r l _ _ _ _ _ d, p => do
      let P ← d.proj p
      if p = q then some (.select r l P)
      else if p = r then some (.offer q [(l, P)])
      else some P
  | _, _, _, _, _, .letIn _ _ t1 _ _ _ _ _ d1 d2, p => do
      let P1 ← d1.proj p
      let P2 ← d2.proj p
      if p ∈ d1.part then some (.app (.val (.lam (projTy t1 p) P2)) P1)
      else some (Network.substProc 0 .bot P2)
  | _, _, _, _, _, .sub _ _ _ _ _ _ _ d _ _, p => d.proj p

end Choreff.Deriv

namespace Choreff.Deriv

open Choreo (Ty pnTy PCtx TyCtx)

/-- A process outside a derivation's participants projects it to `⊥`
(one direction of `lem_proj_bot`). -/
theorem Der.proj_bot {r : PName} : ∀ {Θ : PCtx} {Γ : TyCtx} {m : Tm} {t : Ty} {ē : List Effect}
    (d : Der Θ Γ m t ē), r ∉ d.part → d.proj r = some (.val .bot) := by
  intro Θ Γ m t ē d
  induction d with
  | var _ _ _ t _ _ => intro h; simp [Der.part] at h; simp [Der.proj, h]
  | const _ _ _ q _ => intro h; simp [Der.part] at h; simp [Der.proj, h]
  | com _ _ q q' _ _ _ =>
      intro h; simp [Der.part] at h; simp [Der.proj, h.1, h.2]
  | abs _ _ t _ _ _ _ d _ _ ih =>
      intro h
      simp only [Der.proj]
      rw [ih (fun h' => h (by simp [Der.part, h']))]
      dsimp only [bind, Option.bind]
      rw [if_neg (by simpa [Der.part] using h)]
  | app _ _ _ _ _ _ _ _ dv dm ihv ihm =>
      intro h
      simp only [Der.part, Finset.mem_union, not_or] at h
      simp only [Der.proj]
      rw [ihv h.1, ihm h.2]
      dsimp only [bind, Option.bind]
      rw [if_neg (by simp [h.1, h.2])]
  | ite _ _ q _ _ _ _ _ _ d d1 d2 ih ih1 ih2 =>
      intro h
      simp only [Der.part, Finset.mem_union, Finset.mem_singleton, not_or] at h
      obtain ⟨⟨⟨hq, hd⟩, h1⟩, h2⟩ := h
      simp only [Der.proj]
      rw [ih hd, ih1 h1, ih2 h2]
      dsimp only [bind, Option.bind]
      rw [if_neg hq]
      simp [merge, hd]
  | sel _ _ q q' _ _ _ _ _ _ d ih =>
      intro h
      simp only [Der.part, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        not_or] at h
      obtain ⟨⟨hq, hq'⟩, hd⟩ := h
      simp only [Der.proj]
      rw [ih hd]
      dsimp only [bind, Option.bind]
      rw [if_neg hq, if_neg hq']
  | letIn _ _ _ _ _ _ _ _ d1 d2 ih1 ih2 =>
      intro h
      simp only [Der.part, Finset.mem_union, not_or] at h
      simp only [Der.proj]
      rw [ih1 h.1, ih2 h.2]
      dsimp only [bind, Option.bind]
      rw [if_neg h.1]
      simp [Network.substProc, Network.substVal]
  | sub _ _ _ _ _ _ _ d _ _ ih => exact ih

end Choreff.Deriv

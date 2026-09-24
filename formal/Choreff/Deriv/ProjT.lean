import Choreff.Deriv.Projection

/-!
# The `pn(T) ∪ pn(M₁)` reading of derivation-directed EPP

`Der.proj` (`Projection.lean`) puts `let x = M₁ in M₂` *in* at `p` iff
`p ∈ part(M₁)`.  `Der.projT` is the other natural reading: *in* iff
`p ∈ pn(t₁) ∪ part(M₁)`, where `t₁` is the type the derivation gives `M₁` — the
existing `ProjChoreo.letIn_in` rule with the annotation replaced by the
derivation's type.

With this reading an observer (`p ∉ pn(t₁) ∪ part(M₁)`) never sees `x`: every
occurrence of `x` projects to `⊥` at `p`, so the `substProc 0 ⊥` of the observer
case is de Bruijn bookkeeping, never ghosting.  A process with
`p ∈ pn(t₁) \ part(M₁)` projects the `let` to `(λ x:⟦t₁⟧_p. P₂) ⊥`.

`Der.partT` counts `pn(t₁)` at every `let`, so that "is `p` involved" tests of
the enclosing constructs agree with the `let`'s own test.  On `let`-free terms both
coincide with the `P-M` reading (`Der.projT_eq_proj`).
-/

namespace Choreff.Deriv

open Choreo (Ty pnTy PCtx TyCtx)

/-- Participants according to a derivation, counting each `let`'s type. -/
def Der.partT : {Θ : PCtx} → {Γ : TyCtx} → {m : Tm} → {t : Ty} → {ē : List Effect} →
    Der Θ Γ m t ē → Finset PName
  | _, _, _, _, _, .var _ _ _ t _ _             => pnTy t
  | _, _, _, _, _, .const _ _ _ p _             => {p}
  | _, _, _, _, _, .com _ _ p q _ _ _           => {p, q}
  | _, _, _, _, _, .abs _ _ t _ _ _ _ d _ _     => pnTy t ∪ d.partT
  | _, _, _, _, _, .app _ _ _ _ _ _ _ _ dv dm   => dv.partT ∪ dm.partT
  | _, _, _, _, _, .ite _ _ p _ _ _ _ _ _ d d1 d2 => {p} ∪ d.partT ∪ d1.partT ∪ d2.partT
  | _, _, _, _, _, .sel _ _ p q _ _ _ _ _ _ d   => {p, q} ∪ d.partT
  | _, _, _, _, _, .letIn _ _ t1 _ _ _ _ _ d1 d2 => pnTy t1 ∪ d1.partT ∪ d2.partT
  | _, _, _, _, _, .sub _ _ _ _ _ _ _ d _ _     => d.partT

/-- EPP on a derivation, `let` *in* iff `p ∈ pn(t₁) ∪ part(M₁)`. -/
def Der.projT : {Θ : PCtx} → {Γ : TyCtx} → {m : Tm} → {t : Ty} → {ē : List Effect} →
    Der Θ Γ m t ē → PName → Option Network.Proc
  | _, _, _, _, _, .var _ _ x t _ _, p =>
      some (if p ∈ pnTy t then .val (.var x) else .val .bot)
  | _, _, _, _, _, .const _ _ c q _, p =>
      some (if p = q then .val (.const c) else .val .bot)
  | _, _, _, _, _, .com _ _ q r _ _ _, p =>
      some (if p = q then .val (.send r) else if p = r then .val (.recv q) else .val .bot)
  | _, _, _, _, _, .abs _ _ t _ _ _ _ d _ _, p => do
      let B ← d.projT p
      if p ∈ pnTy t ∪ d.partT then some (.val (.lam (projTy t p) B)) else some (.val .bot)
  | _, _, _, _, _, .app _ _ _ _ _ _ _ _ dv dm, p => do
      let V ← dv.projT p
      let P ← dm.projT p
      if p ∈ dv.partT ∪ dm.partT then some (.app V P) else some (.val .bot)
  | _, _, _, _, _, .ite _ _ q _ _ _ _ _ _ d d1 d2, p => do
      let P ← d.projT p
      let P1 ← d1.projT p
      let P2 ← d2.projT p
      if p = q then some (.ite P P1 P2)
      else do
        let Pm ← merge P1 P2
        if p ∈ d.partT then some (.app (.val (.lam .bot (Network.shiftProc 0 1 Pm))) P)
        else some Pm
  | _, _, _, _, _, .sel _ _ q r l _ _ _ _ _ d, p => do
      let P ← d.projT p
      if p = q then some (.select r l P)
      else if p = r then some (.offer q [(l, P)])
      else some P
  | _, _, _, _, _, .letIn _ _ t1 _ _ _ _ _ d1 d2, p => do
      let P1 ← d1.projT p
      let P2 ← d2.projT p
      if p ∈ pnTy t1 ∪ d1.partT then some (.app (.val (.lam (projTy t1 p) P2)) P1)
      else some (Network.substProc 0 .bot P2)
  | _, _, _, _, _, .sub _ _ _ _ _ _ _ d _ _, p => d.projT p

-- ─── `let`-free terms: both readings agree ──────────────────────────────────

mutual
  def LetFreeV : Val → Prop
    | .lam _ b => LetFreeT b
    | _        => True

  def LetFreeT : Tm → Prop
    | .val v          => LetFreeV v
    | .app v m        => LetFreeV v ∧ LetFreeT m
    | .letIn _ _      => False
    | .ite _ a b c    => LetFreeT a ∧ LetFreeT b ∧ LetFreeT c
    | .select _ _ _ m => LetFreeT m
end

theorem Der.projT_eq_proj : ∀ {Θ : PCtx} {Γ : TyCtx} {m : Tm} {t : Ty} {ē : List Effect}
    (d : Der Θ Γ m t ē), LetFreeT m → d.partT = d.part ∧ ∀ r, d.projT r = d.proj r := by
  intro Θ Γ m t ē d
  induction d with
  | var => intro _; exact ⟨rfl, fun _ => rfl⟩
  | const => intro _; exact ⟨rfl, fun _ => rfl⟩
  | com => intro _; exact ⟨rfl, fun _ => rfl⟩
  | abs _ _ t _ _ _ _ d _ _ ih =>
      intro h
      obtain ⟨h1, h2⟩ := ih (by simpa [LetFreeT, LetFreeV] using h)
      refine ⟨by simp only [Der.partT, Der.part, h1], fun r => ?_⟩
      simp only [Der.projT, Der.proj, h1, h2]
  | app _ _ _ _ _ _ _ _ dv dm ihv ihm =>
      intro h
      simp only [LetFreeT] at h
      obtain ⟨hv1, hv2⟩ := ihv (by simpa [LetFreeT] using h.1)
      obtain ⟨hm1, hm2⟩ := ihm h.2
      refine ⟨by simp only [Der.partT, Der.part, hv1, hm1], fun r => ?_⟩
      simp only [Der.projT, Der.proj, hv1, hv2, hm1, hm2]
  | ite _ _ q _ _ _ _ _ _ d d1 d2 ih ih1 ih2 =>
      intro h
      simp only [LetFreeT] at h
      obtain ⟨a1, a2⟩ := ih h.1
      obtain ⟨b1, b2⟩ := ih1 h.2.1
      obtain ⟨c1, c2⟩ := ih2 h.2.2
      refine ⟨by simp only [Der.partT, Der.part, a1, b1, c1], fun r => ?_⟩
      simp only [Der.projT, Der.proj, a1, a2, b2, c2]
  | sel _ _ _ _ _ _ _ _ _ _ d ih =>
      intro h
      obtain ⟨a1, a2⟩ := ih (by simpa [LetFreeT] using h)
      refine ⟨by simp only [Der.partT, Der.part, a1], fun r => ?_⟩
      simp only [Der.projT, Der.proj, a2]
  | letIn => intro h; simp [LetFreeT] at h
  | sub _ _ _ _ _ _ _ d _ _ ih => exact ih

/-- A process outside `partT` projects to `⊥`. -/
theorem Der.projT_bot {r : PName} : ∀ {Θ : PCtx} {Γ : TyCtx} {m : Tm} {t : Ty} {ē : List Effect}
    (d : Der Θ Γ m t ē), r ∉ d.partT → d.projT r = some (.val .bot) := by
  intro Θ Γ m t ē d
  induction d with
  | var _ _ _ t _ _ => intro h; simp [Der.partT] at h; simp [Der.projT, h]
  | const _ _ _ q _ => intro h; simp [Der.partT] at h; simp [Der.projT, h]
  | com _ _ q q' _ _ _ =>
      intro h; simp [Der.partT] at h; simp [Der.projT, h.1, h.2]
  | abs _ _ t _ _ _ _ d _ _ ih =>
      intro h
      simp only [Der.projT]
      rw [ih (fun h' => h (by simp [Der.partT, h']))]
      dsimp only [bind, Option.bind]
      rw [if_neg (by simpa [Der.partT] using h)]
  | app _ _ _ _ _ _ _ _ dv dm ihv ihm =>
      intro h
      simp only [Der.partT, Finset.mem_union, not_or] at h
      simp only [Der.projT]
      rw [ihv h.1, ihm h.2]
      dsimp only [bind, Option.bind]
      rw [if_neg (by simp [h.1, h.2])]
  | ite _ _ q _ _ _ _ _ _ d d1 d2 ih ih1 ih2 =>
      intro h
      simp only [Der.partT, Finset.mem_union, Finset.mem_singleton, not_or] at h
      obtain ⟨⟨⟨hq, hd⟩, h1⟩, h2⟩ := h
      simp only [Der.projT]
      rw [ih hd, ih1 h1, ih2 h2]
      dsimp only [bind, Option.bind]
      rw [if_neg hq]
      simp [merge, hd]
  | sel _ _ q q' _ _ _ _ _ _ d ih =>
      intro h
      simp only [Der.partT, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        not_or] at h
      obtain ⟨⟨hq, hq'⟩, hd⟩ := h
      simp only [Der.projT]
      rw [ih hd]
      dsimp only [bind, Option.bind]
      rw [if_neg hq, if_neg hq']
  | letIn _ _ t1 _ _ _ _ _ d1 d2 ih1 ih2 =>
      intro h
      simp only [Der.partT, Finset.mem_union, not_or] at h
      simp only [Der.projT]
      rw [ih1 h.1.2, ih2 h.2]
      dsimp only [bind, Option.bind]
      rw [if_neg (by simp [h.1.1, h.1.2])]
      simp [Network.substProc, Network.substVal]
  | sub _ _ _ _ _ _ _ d _ _ ih => exact ih

end Choreff.Deriv

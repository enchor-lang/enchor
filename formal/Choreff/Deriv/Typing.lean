import Choreff.Deriv.Syntax

/-!
# Experiment: typing derivations as data

`Der Θ Γ M T ē` is `TypedC` restricted to the fragment, but living in `Type`, so
that a function (EPP) can recurse on it.  The only real change is `letIn`: the
bound variable's type `t₁` is whatever the derivation of `M₁` produced — the term
records nothing.  Hence the same term can have derivations with different `t₁`
(`sub` can widen the effect row or participant list of `M₁`'s type), which is
exactly the non-uniqueness of projection the proposal has to live with.
-/

namespace Choreff.Deriv

open Choreo (Ty pnTy PCtx TyCtx TySub TyEffNodup)

inductive Der : PCtx → TyCtx → Tm → Ty → List Effect → Type where
  | var (Θ : PCtx) (Γ : TyCtx) (x : Nat) (t : Ty) :
      Γ[x]? = some t → pnTy t ⊆ Θ →
      Der Θ Γ (.val (.var x)) t []
  | const (Θ : PCtx) (Γ : TyCtx) (c : Const) (p : PName) :
      p ∈ Θ →
      Der Θ Γ (.val (.const c p)) (.baseat (constTy c) p) []
  | com (Θ : PCtx) (Γ : TyCtx) (p q : PName) (α : BaseTy) :
      p ∈ Θ → q ∈ Θ →
      Der Θ Γ (.val (.com p q)) (.arrow (.baseat α p) [] [] (.baseat α q)) []
  | abs (Θ : PCtx) (Γ : TyCtx) (t t' : Ty) (ps : List PName) (ē : List Effect) (body : Tm) :
      Der (pnTy (.arrow t ps ē t')) (t :: Γ) body t' ē →
      TyEffNodup t →
      pnTy (.arrow t ps ē t') ⊆ Θ →
      Der Θ Γ (.val (.lam t body)) (.arrow t ps ē t') []
  | app (Θ : PCtx) (Γ : TyCtx) (v : Val) (m : Tm) (t t' : Ty) (ps : List PName) (ē : List Effect) :
      Der Θ Γ (.val v) (.arrow t ps ē t') ē →
      Der Θ Γ m t ē →
      Der Θ Γ (.app v m) t' ē
  | ite (Θ : PCtx) (Γ : TyCtx) (p : PName) (m m1 m2 : Tm) (t : Ty) (ē : List Effect) :
      p ∈ Θ →
      Der Θ Γ m (.baseat "Bool" p) ē →
      Der Θ Γ m1 t ē →
      Der Θ Γ m2 t ē →
      Der Θ Γ (.ite p m m1 m2) t ē
  | sel (Θ : PCtx) (Γ : TyCtx) (p q : PName) (l : BrLabel) (m : Tm) (t : Ty) (ē : List Effect) :
      p ∈ Θ → q ∈ Θ →
      Der Θ Γ m t ē →
      Der Θ Γ (.select p q l m) t ē
  -- [TLet], annotation-free: `t₁` comes from `M₁`'s derivation.
  | letIn (Θ : PCtx) (Γ : TyCtx) (t1 t2 : Ty) (m1 m2 : Tm) (ē : List Effect) :
      pnTy t1 ⊆ Θ →
      Der Θ Γ m1 t1 ē →
      Der Θ (t1 :: Γ) m2 t2 ē →
      Der Θ Γ (.letIn m1 m2) t2 ē
  | sub (Θ : PCtx) (Γ : TyCtx) (m : Tm) (t t' : Ty) (ē1 ē2 : List Effect) :
      Der Θ Γ m t ē1 →
      TySub Θ t t' →
      Choreo.EffRow.sub Θ ē1 ē2 →
      Der Θ Γ m t' ē2

/-- Participants according to a derivation: `pnChoreo` with the types of
`let`-bound variables read off the derivation instead of an annotation.  A `let`
contributes `part(M₁) ∪ part(M₂)` — **not** `pn(t₁)`: that is the whole point of
dropping the annotation. -/
def Der.part : {Θ : PCtx} → {Γ : TyCtx} → {m : Tm} → {t : Ty} → {ē : List Effect} →
    Der Θ Γ m t ē → Finset PName
  | _, _, _, _, _, .var _ _ _ t _ _             => pnTy t
  | _, _, _, _, _, .const _ _ _ p _             => {p}
  | _, _, _, _, _, .com _ _ p q _ _ _           => {p, q}
  | _, _, _, _, _, .abs _ _ t _ _ _ _ d _ _     => pnTy t ∪ d.part
  | _, _, _, _, _, .app _ _ _ _ _ _ _ _ dv dm   => dv.part ∪ dm.part
  | _, _, _, _, _, .ite _ _ p _ _ _ _ _ _ d d1 d2 => {p} ∪ d.part ∪ d1.part ∪ d2.part
  | _, _, _, _, _, .sel _ _ p q _ _ _ _ _ _ d   => {p, q} ∪ d.part
  | _, _, _, _, _, .letIn _ _ _ _ _ _ _ _ d1 d2 => d1.part ∪ d2.part
  | _, _, _, _, _, .sub _ _ _ _ _ _ _ d _ _     => d.part

end Choreff.Deriv

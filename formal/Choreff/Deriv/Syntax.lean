import Choreff.Choreo.Typing

/-!
# Experiment: EPP by induction on typing derivations — syntax

A fragment of Choreo in which `let` carries **no type annotation**:

    Tm  M ::= V | V M | let x = M in M | if_p M then M else M | select_{p,q} l M
    Val V ::= #i | λ x:T. M | com_{p,q} | c@p

Types (`Choreo.Ty`) are unchanged, effect rows included: rows are what makes
`EraseSlack` bite, and they occur here through λ-bound variables even though the
fragment has no `raise`/`handle`/`call`.

`λ` keeps its domain annotation (the user's proposal only drops the `let` one).
-/

namespace Choreff.Deriv

open Choreo (Ty pnTy)

mutual
  inductive Val : Type where
    | var   : Nat → Val
    | lam   : Ty → Tm → Val          -- binds index 0 in the body
    | com   : PName → PName → Val
    | const : Const → PName → Val

  inductive Tm : Type where
    | val    : Val → Tm
    | app    : Val → Tm → Tm
    | letIn  : Tm → Tm → Tm            -- let x = M₁ in M₂; binds index 0 in M₂
    | ite    : PName → Tm → Tm → Tm → Tm
    | select : PName → PName → BrLabel → Tm → Tm
end

-- ─── de Bruijn shifting / substitution (same conventions as `Choreo/Subst`) ──

mutual
  def shiftVal (c d : Nat) : Val → Val
    | .var i     => .var (if i < c then i else i + d)
    | .lam t b   => .lam t (shiftTm (c + 1) d b)
    | .com p q   => .com p q
    | .const k p => .const k p

  def shiftTm (c d : Nat) : Tm → Tm
    | .val v           => .val (shiftVal c d v)
    | .app v m         => .app (shiftVal c d v) (shiftTm c d m)
    | .letIn m1 m2     => .letIn (shiftTm c d m1) (shiftTm (c + 1) d m2)
    | .ite p m m1 m2   => .ite p (shiftTm c d m) (shiftTm c d m1) (shiftTm c d m2)
    | .select p q l m  => .select p q l (shiftTm c d m)
end

mutual
  /-- Replace index `i` by `v` (given at depth 0); indices above `i` shift down. -/
  def substVal (i : Nat) (v : Val) : Val → Val
    | .var j     => if j = i then shiftVal 0 i v else if j > i then .var (j - 1) else .var j
    | .lam t b   => .lam t (substTm (i + 1) v b)
    | .com p q   => .com p q
    | .const k p => .const k p

  def substTm (i : Nat) (v : Val) : Tm → Tm
    | .val w           => .val (substVal i v w)
    | .app w m         => .app (substVal i v w) (substTm i v m)
    | .letIn m1 m2     => .letIn (substTm i v m1) (substTm (i + 1) v m2)
    | .ite p m m1 m2   => .ite p (substTm i v m) (substTm i v m1) (substTm i v m2)
    | .select p q l m  => .select p q l (substTm i v m)
end

-- ─── Process names, annotation-free ─────────────────────────────────────────
--
-- The semantics cannot consult a type for a `let`-bound variable any more (there
-- is none), so a variable is given a *footprint* instead: `Φ : List (Finset PName)`.
-- A λ-bound variable's footprint is `pn` of the λ's domain annotation; a
-- `let`-bound one's is `pn(M₁)`: its value is `M₁`'s, and reduction never adds
-- names (`pn(V) ⊆ pn(T)` for `V : T`, and `pn(T) ⊆ pn(M₁)` for the tight types a
-- derivation-based EPP must use — see `Obstruction.lean`).

abbrev Footprint := List (Finset PName)

mutual
  def pnVal (Φ : Footprint) : Val → Finset PName
    | .var i     => (Φ[i]?).getD ∅
    | .lam t b   => pnTy t ∪ pnTm (pnTy t :: Φ) b
    | .com p q   => {p, q}
    | .const _ p => {p}

  def pnTm (Φ : Footprint) : Tm → Finset PName
    | .val v          => pnVal Φ v
    | .app v m        => pnVal Φ v ∪ pnTm Φ m
    | .letIn m1 m2    => pnTm Φ m1 ∪ pnTm (pnTm Φ m1 :: Φ) m2
    | .ite p m m1 m2  => {p} ∪ pnTm Φ m ∪ pnTm Φ m1 ∪ pnTm Φ m2
    | .select p q _ m => {p, q} ∪ pnTm Φ m
end

end Choreff.Deriv

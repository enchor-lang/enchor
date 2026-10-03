import Choreff.Deriv.Syntax

/-!
# Experiment: annotation-free choreography semantics

Mirrors `Choreo/Semantics.lean` on the fragment, with the one change the
proposal forces: `let x = M₁ in •` blocks exactly `pn(M₁)` — there is no
annotation left to block on.  (This is also the "annotation-free side
conditions" fix agreed on for the annotated language.)
-/

namespace Choreff.Deriv

open Choreo (Ty pnTy)

inductive Frame : Type where
  | appR : Val → Frame                      -- V •
  | ite  : PName → Tm → Tm → Frame          -- if_p • then M else M
  | letL : Tm → Frame                       -- let x = • in M

def Frame.fill : Frame → Tm → Tm
  | .appR v,     h => .app v h
  | .ite p a b,  h => .ite p h a b
  | .letL m,     h => .letIn h m

inductive AnsCtx : Type where
  | letA : Tm → AnsCtx                      -- let x = M in •
  | selA : PName → PName → BrLabel → AnsCtx -- select_{p,q} l •

def AnsCtx.fill : AnsCtx → Tm → Tm
  | .letA m,     h => .letIn m h
  | .selA p q l, h => .select p q l h

/-- Who is blocked by an answering context: `pn(M₁)` only. -/
def AnsCtx.pn (Φ : Footprint) : AnsCtx → Finset PName
  | .letA m     => pnTm Φ m
  | .selA p q _ => {p, q}

def AnsCtx.binders (Φ : Footprint) : AnsCtx → Footprint
  | .letA m     => [pnTm Φ m]
  | .selA _ _ _ => []

def AnsCtx.binderCount : AnsCtx → Nat
  | .letA _     => 1
  | .selA _ _ _ => 0

def shiftFrame (c d : Nat) : Frame → Frame
  | .appR v    => .appR (shiftVal c d v)
  | .ite p a b => .ite p (shiftTm c d a) (shiftTm c d b)
  | .letL m    => .letL (shiftTm (c + 1) d m)

inductive EvalCtx : Type where
  | nil   : EvalCtx
  | frame : Frame → EvalCtx → EvalCtx
  | ans   : AnsCtx → EvalCtx → EvalCtx

def EvalCtx.fill : EvalCtx → Tm → Tm
  | .nil,          m => m
  | .frame f rest, m => f.fill (rest.fill m)
  | .ans a rest,   m => a.fill (rest.fill m)

/-- Footprints in scope at the hole. -/
def EvalCtx.inner : Footprint → EvalCtx → Footprint
  | Φ, .nil          => Φ
  | Φ, .frame _ rest => EvalCtx.inner Φ rest
  | Φ, .ans a rest   => EvalCtx.inner (a.binders Φ ++ Φ) rest

inductive Steppable : PName → Footprint → EvalCtx → Prop where
  | hole  (p : PName) (Φ : Footprint) : Steppable p Φ .nil
  | frame (p : PName) (Φ : Footprint) (f : Frame) (rest : EvalCtx) :
      Steppable p Φ rest → Steppable p Φ (.frame f rest)
  | ans   (p : PName) (Φ : Footprint) (a : AnsCtx) (rest : EvalCtx) :
      p ∉ a.pn Φ → Steppable p (a.binders Φ ++ Φ) rest → Steppable p Φ (.ans a rest)

inductive CLabel : Type where
  | norm  : CLabel
  | parts : Finset PName → CLabel
  | com   : PName → PName → CLabel
  | sel   : PName → PName → BrLabel → CLabel

inductive EvalLabel : Type where
  | tau : EvalLabel
  | com : PName → PName → EvalLabel
  | sel : PName → PName → BrLabel → EvalLabel

inductive Red (Φ : Footprint) : Tm → CLabel → Tm → Prop where
  | com (p q : PName) (c : Const) :
      Red Φ (.app (.com p q) (.val (.const c p))) (.com p q) (.val (.const c q))
  | select (p q : PName) (l : BrLabel) (m : Tm) :
      Red Φ (.select p q l m) (.sel p q l) m
  | app (t : Ty) (body m : Tm) :
      Red Φ (.app (.lam t body) m) .norm (.letIn m body)
  -- the label no longer mentions a type: `pn(V)` only
  | letVal (v : Val) (m : Tm) :
      Red Φ (.letIn (.val v) m) (.parts (pnVal Φ v)) (substTm 0 v m)
  | ifTrue (p : PName) (a b : Tm) :
      Red Φ (.ite p (.val (.const (.bool true) p)) a b) (.parts {p}) a
  | ifFalse (p : PName) (a b : Tm) :
      Red Φ (.ite p (.val (.const (.bool false) p)) a b) (.parts {p}) b
  | commute (f : Frame) (a : AnsCtx) (m : Tm) :
      Red Φ (f.fill (a.fill m)) .norm (a.fill ((shiftFrame 0 a.binderCount f).fill m))

inductive Step (Φ : Footprint) : Tm → EvalLabel → Tm → Prop where
  | tau (p : PName) (ps : Finset PName) (ctx : EvalCtx) (m m' : Tm) :
      Red (ctx.inner Φ) m (.parts ps) m' → p ∈ ps → Steppable p Φ ctx →
      Step Φ (ctx.fill m) .tau (ctx.fill m')
  | tau_norm (ctx : EvalCtx) (m m' : Tm) :
      Red (ctx.inner Φ) m .norm m' →
      Step Φ (ctx.fill m) .tau (ctx.fill m')
  | com (p q : PName) (ctx : EvalCtx) (m m' : Tm) :
      Red (ctx.inner Φ) m (.com p q) m' → Steppable p Φ ctx → Steppable q Φ ctx →
      Step Φ (ctx.fill m) (.com p q) (ctx.fill m')
  | sel (p q : PName) (l : BrLabel) (ctx : EvalCtx) (m m' : Tm) :
      Red (ctx.inner Φ) m (.sel p q l) m' → Steppable p Φ ctx → Steppable q Φ ctx →
      Step Φ (ctx.fill m) (.sel p q l) (ctx.fill m')

end Choreff.Deriv

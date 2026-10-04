import Mathlib.Data.Finmap
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.TakeWhile

-- Shared primitive sorts for both the network and choreography languages.
-- Term variables are represented by de Bruijn indices (Nat), so there is
-- no named-variable sort here.  Process names, labels, and procedure/effect
-- names remain as strings because they have no binding structure.
namespace Choreff

abbrev PName    := String   -- process names:  p, q, r, ...
abbrev BrLabel  := String   -- branch labels:   l, l₁, l₂, ...
abbrev ProcName := String   -- procedure names: f, g, ...
abbrev EffName  := String   -- effect names:    F, G, ...
abbrev BaseTy   := String   -- base types:      α, β, Bool, ...

inductive Const where
  | bool : Bool → Const
  | unit : Const
  deriving Repr, DecidableEq

-- An effect instantiation F(p̄): effect name applied to concrete process names.
structure Effect where
  name   : EffName
  params : List PName
  deriving Repr, DecidableEq

def constTy : Const → BaseTy
  | .bool _ => "Bool"
  | .unit   => "Unit"

end Choreff

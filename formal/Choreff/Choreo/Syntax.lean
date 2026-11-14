import Choreff.Common

-- Choreography language syntax (de Bruijn indices for term variables).
--
--   Choreo  M ::= V | M M | let T = M in M | if M then M else M
--               | select_{p,q} l M | f(p̄)
--               | handle_p̄ M with H
--   Value   V ::= #i | λ T. M | com_{p,q} | c@p | raise_{F(p̄)}
--   Handler H ::= { F(p̄) ↦ λ(T_x, T_k). M_eff, return ↦ λ T_r. M_ret }
--                 M_eff under 2 binders: idx 0 = k, idx 1 = x
--                 M_ret under 1 binder:  idx 0 = x
--   Type    T ::= T →_p̄^ē T | α@p

namespace Choreff.Choreo

-- ─── Types ────────────────────────────────────────────────────────────────────

inductive Ty : Type where
  | arrow  : Ty → Finset PName → EffSet → Ty → Ty  -- T →_p̄^ē T (participants p̄ a set)
  | baseat : BaseTy → PName → Ty                       -- α@p

-- ─── Terms (mutually recursive) ──────────────────────────────────────────────

-- `Choreo.Choreo`: the term type is named after its language.
set_option linter.dupNamespace false in
mutual
  inductive Val : Type where
    | var   : Nat → Val                    -- de Bruijn index #i
    | lam   : Ty → Choreo → Val            -- λ T. M  (binds index 0)
    | com   : PName → PName → Val          -- com_{p,q}
    | const : Const → PName → Val          -- c@p
    -- | raise : Effect → Val                 -- raise_{F(p̄)}

  @[nolint dupNamespace] inductive Choreo : Type where
    | val    : Val → Choreo
    | app    : Val → Choreo → Choreo
    | letIn  : Ty → Choreo → Choreo → Choreo   -- let T = M in M  (binds index 0 in second M)
    | ite    : PName → Choreo → Choreo → Choreo → Choreo -- if p.M then M else M
    | select : PName → PName → BrLabel → Choreo → Choreo
    | handle : Choreo → CHandler → Choreo
    | raise  : Effect → Val → Choreo
    | call   : ProcName → List PName → Choreo

  -- H = { F(p̄) ↦ λ(T_x, T_k). M_eff, return ↦ λ T_r. M_ret }
  -- In M_eff: index 0 = k (continuation), index 1 = x (effect arg)
  -- In M_ret: index 0 = x (return value)
  inductive CHandler : Type where
    | mk : Effect   -- F(p̄)
         → Ty       -- T_x: type of effect argument x
         → Ty       -- T_k: type of continuation k
         → Choreo   -- M_eff: effect branch (under 2 binders)
         → Ty       -- T_r: type of return value
         → Choreo   -- M_ret: return branch (under 1 binder)
         → CHandler
end

namespace CHandler
  def eff       : CHandler → Effect  | mk e _ _ _ _ _ => e
  def effVarTy  : CHandler → Ty      | mk _ t _ _ _ _ => t
  def contVarTy : CHandler → Ty      | mk _ _ t _ _ _ => t
  def effBody   : CHandler → Choreo  | mk _ _ _ b _ _ => b
  def retVarTy  : CHandler → Ty      | mk _ _ _ _ t _ => t
  def retBody   : CHandler → Choreo  | mk _ _ _ _ _ b => b
end CHandler

-- ─── Global environments ─────────────────────────────────────────────────────

-- Procedure definition: f(q̄) : T | ē = M
structure CProcDef where
  name   : ProcName
  params : List PName
  ty     : Ty
  effs   : EffSet
  body   : Choreo

-- Effect signature entry: F(q̄) : T₁ → T₂
structure CEffSig where
  name     : EffName
  params   : List PName
  argType  : Ty
  retType  : Ty

end Choreff.Choreo

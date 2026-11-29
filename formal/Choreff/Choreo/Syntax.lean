import Choreff.Common

-- Choreography language syntax (Figure 4).  Term variables are de Bruijn indices, so a
-- binder carries only its type: the paper's `λx:τ. M` is `λ τ. M`, with `x` index 0.
--
--   Expression             M ::= V | V M | let τ = M in M | if M then M else M
--                              | select_{p,q} l M | f(p̄) | handle M with H | raise_e V
--   Value                  V ::= #i | λ τ. M | com_{p,q} | c@p
--   Constant               c ::= true | false
--   Handler                H ::= { e ↦ λ(τ, τ). M, return ↦ λ τ. M }
--   Type                   τ ::= τ →_p̄^ē τ | Bool@p
--   Effect                 e ::= F(p̄)
--   Procedure definitions  𝔻 ::= { f_i(p̄) : τ_i | ē_i = M_i }
--   Effect signatures      𝔽 ::= { F_i(p̄) : τ_i → τ_i' }
--
-- Unlike the paper, `if` carries the process that owns its condition (`ite p`).

namespace Choreff.Choreo

-- ─── Types ────────────────────────────────────────────────────────────────────

inductive Ty : Type where
  | arrow  : Ty → Finset PName → EffSet → Ty → Ty  -- τ →_p̄^ē τ (participants p̄ a set)
  | boolAt : PName → Ty                                -- Bool@p

-- ─── Terms (mutually recursive) ──────────────────────────────────────────────

mutual
  inductive Val : Type where
    | var   : Nat → Val                    -- de Bruijn index #i
    | lam   : Ty → CExp → Val              -- λ τ. M  (binds index 0)
    | com   : PName → PName → Val          -- com_{p,q}
    | const : Bool → PName → Val           -- c@p

  /-- A choreographic expression `M`. -/
  inductive CExp : Type where
    | val    : Val → CExp
    | app    : Val → CExp → CExp
    | letIn  : Ty → CExp → CExp → CExp   -- let τ = M in M  (binds index 0 in second M)
    | ite    : PName → CExp → CExp → CExp → CExp -- if p.M then M else M
    | select : PName → PName → BrLabel → CExp → CExp
    | handle : CExp → CHandler → CExp
    | raise  : Effect → Val → CExp
    | call   : ProcName → List PName → CExp

  -- H = { e ↦ λ(τ_x, τ_k). M_eff, return ↦ λ τ_r. M_ret }
  -- In M_eff: index 0 = k (continuation), index 1 = x (effect arg)
  -- In M_ret: index 0 = x (return value)
  inductive CHandler : Type where
    | mk : Effect   -- e
         → Ty       -- τ_x: type of effect argument x
         → Ty       -- τ_k: type of continuation k
         → CExp     -- M_eff: effect branch (under 2 binders)
         → Ty       -- τ_r: type of return value
         → CExp     -- M_ret: return branch (under 1 binder)
         → CHandler
end

namespace CHandler
  def eff       : CHandler → Effect  | mk e _ _ _ _ _ => e
  def effVarTy  : CHandler → Ty      | mk _ τ _ _ _ _ => τ
  def contVarTy : CHandler → Ty      | mk _ _ τ _ _ _ => τ
  def effBody   : CHandler → CExp    | mk _ _ _ b _ _ => b
  def retVarTy  : CHandler → Ty      | mk _ _ _ _ τ _ => τ
  def retBody   : CHandler → CExp  | mk _ _ _ _ _ b => b
end CHandler

-- ─── Global environments ─────────────────────────────────────────────────────

-- Procedure definition: f(q̄) : τ | ē = M
structure CProcDef where
  name   : ProcName
  params : List PName
  ty     : Ty
  effs   : EffSet
  body   : CExp

-- Effect signature: F(q̄) : τ₁ → τ₂
structure CEffSig where
  name     : EffName
  params   : List PName
  argType  : Ty
  retType  : Ty

end Choreff.Choreo

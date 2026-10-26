import Choreff.Common

-- Network language syntax (de Bruijn indices for term variables).
--
-- Term variables are represented as de Bruijn indices (Nat).
-- Binders (lam, fix, handle) do NOT store variable names.
-- Process names remain as strings (no binding structure).
--
--   Process  P ::= v | P P | if P then P else P
--                | ⊕_p l P | &_p {l:P,...}
--                | handle_p̄ P with h
--                | f(p̄)
--   Value    v ::= #i | λ x:τ. P | μ f. λ x:τ. P | send_p | recv_p | c | ⊥ | raise_{F(p̄)}
--   (fix)    μ f. λ x:τ. P  — in P: idx 0 = x (arg), idx 1 = f (self)
--   Handler  h ::= { F(p̄) ↦ λ(τ_x, τ_k). P_eff, return ↦ λ τ_r. P_ret }
--                  P_eff under 2 binders: idx 0 = k, idx 1 = x
--                  P_ret under 1 binder:  idx 0 = x
--   Type     τ ::= τ →^ē τ | α | ⊥

namespace Choreff.Network

-- ─── Types ───────────────────────────────────────────────────────────────────

inductive Ty : Type where
  | arrow : Ty → List Effect → Ty → Ty   -- τ →^ē τ'
  | base  : BaseTy → Ty                  -- α
  | bot   : Ty                           -- ⊥
  deriving Repr

-- ─── Terms (mutually recursive) ──────────────────────────────────────────────

mutual
  inductive Val : Type where
    | var   : Nat    → Val              -- de Bruijn index #i
    | lam   : Ty     → Proc → Val      -- λ x:τ. P  (binds index 0)
    | fix   : Ty     → Ty     → Proc → Val      -- μ fτ. λ x:τ. P; in P: idx 0 = x, idx 1 = f
    | send  : PName  → Val             -- send_p
    | recv  : PName  → Val             -- recv_p
    | const : Const  → Val             -- c
    | bot   : Val                      -- ⊥
    -- | raise : Effect → Val             -- raise_{F(p̄)}

  inductive Proc : Type where
    | val    : Val → Proc
    | app    : Proc → Proc → Proc
    | ite    : Proc → Proc → Proc → Proc
    | select : PName → BrLabel → Proc → Proc            -- ⊕_p l P
    | offer  : PName → List (BrLabel × Proc) → Proc     -- &_p {l:P,...}
    | handle : Proc → Handler → Proc                    -- handle P with h
    | raise  : Effect → Proc → Proc                     -- raise e P
    | call   : ProcName → List PName → Proc             -- f(p̄)
    -- μk:τk. P — a recursive *offer* (branch `handler-muoffer`): an outside observer's
    -- handler loop.  Binds idx 0 = k (continuation, τk); the effect's argument, `⊥` at an
    -- outside observer, is substituted at projection time.  It moves only together with
    -- an offer in `P`, unfolding `k := λ_:⊥. μk:τk. P`.
    | mu     : Ty → Proc → Proc

  -- h = { F(p̄) ↦ λ(τ_x, τ_k). P_eff,  return ↦ λ τ_r. P_ret }
  -- In P_eff: index 0 = k (continuation), index 1 = x (effect arg)
  -- In P_ret: index 0 = x (return value)
  inductive Handler : Type where
    | mk : Effect   -- F(p̄)
         → Ty       -- τ_x: type of effect argument x
         → Ty       -- τ_k: type of continuation k
         → Proc     -- P_eff: effect branch (under 2 binders)
         → Ty       -- τ_r: type of return value
         → Proc     -- P_ret: return branch (under 1 binder)
         → Handler
end

namespace Handler
  def eff       : Handler → Effect  | mk e _ _ _ _ _ => e
  def effVarTy  : Handler → Ty      | mk _ t _ _ _ _ => t
  def contVarTy : Handler → Ty      | mk _ _ t _ _ _ => t
  def effBody   : Handler → Proc    | mk _ _ _ b _ _ => b
  def retVarTy  : Handler → Ty      | mk _ _ _ _ t _ => t
  def retBody   : Handler → Proc    | mk _ _ _ _ _ b => b
end Handler

-- ─── Network ─────────────────────────────────────────────────────────────────
--
-- A network assigns a process to every process name: `𝒩(p)`.  A process that takes no
-- part is `⊥` (a value that never steps), so a network written `p₁[M₁] | … | pₙ[Mₙ]`
-- stands for the one that is `⊥` everywhere else.  Two networks are equal iff they
-- assign the same process to every name, so parallel composition is unordered.

set_option linter.dupNamespace false in
@[nolint dupNamespace] abbrev Network := PName → Proc

-- ─── Global environments ─────────────────────────────────────────────────────

structure ProcDef where
  name   : ProcName
  params : List PName
  ty     : Ty
  effs   : List Effect
  body   : Proc

structure EffSig where
  name     : EffName
  params   : List PName
  argType  : Ty
  retType  : Ty

end Choreff.Network

import Choreff.Common

-- Network language syntax (Figure 8).  Term variables are de Bruijn indices, so binders
-- (`λ`, handler clauses, `fix`) carry only their type; process names are strings.  The
-- paper writes network expressions `M`, as for choreographies; here they are `P`.
--
--   Expression  P ::= V | P P | if P then P else P | ⊕_p l P | &_p {l₁:P₁, …, lₙ:Pₙ}
--                   | f(p̄) | handle P with H | raise_e P | fix f:τ. &_p {l₁:P₁, …, lₙ:Pₙ}
--   Value       V ::= #i | λ τ. P | send_p | recv_p | c | ⊥
--   Constant    c ::= true | false
--   Handler     H ::= { e ↦ λ(τ, τ). P, return ↦ λ τ. P }
--   Type        τ ::= τ →^ē τ | Bool | ⊥
--   Network     𝒩 ::= p[P] | (𝒩 | 𝒩)     (here a total function, below)
--
-- Effects e, procedure definitions 𝔻 and effect signatures 𝔽 are as for choreographies.

namespace Choreff.Network

-- ─── Types ───────────────────────────────────────────────────────────────────

inductive Ty : Type where
  | arrow : Ty → EffSet → Ty → Ty   -- τ →^ē τ'
  | bool  : Ty                           -- Bool
  | bot   : Ty                           -- ⊥

-- ─── Terms (mutually recursive) ──────────────────────────────────────────────

mutual
  inductive Val : Type where
    | var   : Nat    → Val              -- de Bruijn index #i
    | lam   : Ty     → Exp → Val      -- λ τ. P  (binds index 0)
    | send  : PName  → Val             -- send_p
    | recv  : PName  → Val             -- recv_p
    | const : Bool  → Val             -- c
    | bot   : Val                      -- ⊥

  /-- A network expression `P`: the program of one process. -/
  inductive Exp : Type where
    | val    : Val → Exp
    | app    : Exp → Exp → Exp
    | ite    : Exp → Exp → Exp → Exp
    | select : PName → BrLabel → Exp → Exp            -- ⊕_p l P
    | offer  : PName → List (BrLabel × Exp) → Exp     -- &_p {l:P,...}
    | handle : Exp → Handler → Exp                    -- handle P with H
    | raise  : Effect → Exp → Exp                     -- raise e P
    | call   : ProcName → List PName → Exp             -- f(p̄)
    -- fix f:τ. &_p {l₁:P₁, …} — a recursive offer (the paper's fixpoint operator), an
    -- outside observer's handler loop.  Binds index 0 = f (at type τ) in every branch;
    -- in a projected handler f is the continuation k.  The effect's argument, `⊥` at an
    -- outside observer, is substituted at projection time.  It never unrolls on its own:
    -- (fix-offer) unrolls it together with the offer, `f := λ_:⊥. fix f:τ. &_p {…}`.
    | fix    : Ty → PName → List (BrLabel × Exp) → Exp

  -- H = { e ↦ λ(τ_x, τ_k). P_eff,  return ↦ λ τ_r. P_ret }
  -- In P_eff: index 0 = k (continuation), index 1 = x (effect arg)
  -- In P_ret: index 0 = x (return value)
  inductive Handler : Type where
    | mk : Effect   -- e
         → Ty       -- τ_x: type of effect argument x
         → Ty       -- τ_k: type of continuation k
         → Exp      -- P_eff: effect branch (under 2 binders)
         → Ty       -- τ_r: type of return value
         → Exp      -- P_ret: return branch (under 1 binder)
         → Handler
end

namespace Handler
  def eff       : Handler → Effect  | mk e _ _ _ _ _ => e
  def effVarTy  : Handler → Ty      | mk _ t _ _ _ _ => t
  def contVarTy : Handler → Ty      | mk _ _ t _ _ _ => t
  def effBody   : Handler → Exp    | mk _ _ _ b _ _ => b
  def retVarTy  : Handler → Ty      | mk _ _ _ _ t _ => t
  def retBody   : Handler → Exp    | mk _ _ _ _ _ b => b
end Handler

-- ─── Network ─────────────────────────────────────────────────────────────────
--
-- A network assigns a process to every process name: `𝒩(p)`.  A process that takes no
-- part is `⊥` (a value that never steps), so a network written `p₁[M₁] | … | pₙ[Mₙ]`
-- stands for the one that is `⊥` everywhere else.  Two networks are equal iff they
-- assign the same process to every name, so parallel composition is unordered.

set_option linter.dupNamespace false in
@[nolint dupNamespace] abbrev Network := PName → Exp

-- ─── Global environments ─────────────────────────────────────────────────────

structure ProcDef where
  name   : ProcName
  params : List PName
  ty     : Ty
  effs   : EffSet
  body   : Exp

structure EffSig where
  name     : EffName
  params   : List PName
  argType  : Ty
  retType  : Ty

end Choreff.Network

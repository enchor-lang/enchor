import Choreff.Network.Subst

-- Network language operational semantics (Figure 9).
--
--   Frame               ℱ ::= • P | V • | if • then P else P | handle • with H | raise_e •
--   Evaluation context  ℰ ::= • | ℱ[ℰ]
--   Action              a ::= ε | send_p c | recv_p c | ⊕_p l | &_p l
--   Observable          μ ::= τ | com_{p,q} | select_{p,q} l
--
-- Notion of reduction  P →^a P'  (`ProcRed`, and `ProcStep` under an ℰ) and evaluation
-- strategy  𝒩 →^μ 𝒩'  (`NetStep`).

namespace Choreff.Network

-- ─── Evaluation contexts ─────────────────────────────────────────────────────

inductive Frame : Type where
  | appL   : Exp → Frame                       -- (•) P
  | appR   : Val  → Frame                      -- V (•)
  | ite    : Exp → Exp → Frame                 -- if (•) then P else P
  | handle : Handler → Frame                   -- handle (•) with H
  | raise  : Effect → Frame                    -- raise e (•)

def Frame.fill : Frame → Exp → Exp
  | .appL p2,     hole => .app hole p2
  | .appR v,      hole => .app (.val v) hole
  | .ite pt pe,   hole => .ite hole pt pe
  | .handle H,    hole => .handle hole H
  | .raise e,     hole => .raise e hole

abbrev EvalCtx := List Frame

def EvalCtx.fill (ℰ : EvalCtx) (p : Exp) : Exp :=
  ℰ.foldl (fun inner ℱ => ℱ.fill inner) p

def EvalCtx.boundHandlers : EvalCtx → EffSet
  | []                     => ∅
  | .handle H :: rest      => insert H.eff (EvalCtx.boundHandlers rest)
  | _ :: rest              => EvalCtx.boundHandlers rest

-- ─── Shifting for evaluation contexts ────────────────────────────────────────
-- Used when building the delimited continuation in (p-handle):
-- the frame contents must be lifted by 1 to account for the continuation λ.

def shiftFrame (c d : Nat) : Frame → Frame
  | .appL p2      => .appL (shiftExp c d p2)
  | .appR v       => .appR (shiftVal  c d v)
  | .ite pt pe    => .ite  (shiftExp c d pt) (shiftExp c d pe)
  | .handle H     => .handle (shiftHandler c d H)
  | .raise e      => .raise e

def shiftEvalCtx (c d : Nat) (ℰ : EvalCtx) : EvalCtx :=
  ℰ.map (shiftFrame c d)

-- ─── Actions ──────────────────────────────────────────────────────────────────

/-- A network action `a` (the paper's §4.1): what a single process does in one reduction.
One-sided: `send_p c` alone is not yet a communication; `NetStep` pairs actions into an
`Observable`. -/
inductive Action : Type where
  | send   : PName → Bool → Action       -- send_p c
  | recv   : PName → Bool → Action       -- recv_p c
  | select : PName → BrLabel → Action    -- ⊕_p l
  | offer  : PName → BrLabel → Action    -- &_p l
  | ε    : Action                      -- ε, a local step

-- ─── Single-process reduction ─────────────────────────────────────────────────
--
-- Takes 𝔽 (effect signatures) as well as 𝔻: the (p-handle) rule needs to look
-- up the raised effect's signature in 𝔽 to compute the continuation's
-- parameter type, mirroring Choreff.Choreo.ChoreoRed's analogous `handle` rule.

inductive ProcRed (𝔽 : List EffSig) (𝔻 : List ProcDef) : Exp → Action → Exp → Prop where

  -- (send)   send_p c  →^{send_p c}  ⊥
  | send (p : PName) (c : Bool) :
      ProcRed 𝔽 𝔻
        (.app (.val (.send p)) (.val (.const c)))
        (.send p c)
        (.val .bot)

  -- (receive)   recv_p ⊥  →^{recv_p c}  c
  | recv (p : PName) (c : Bool) :
      ProcRed 𝔽 𝔻
        (.app (.val (.recv p)) (.val .bot))
        (.recv p c)
        (.val (.const c))

  -- (choice)   ⊕_p l P  →^{⊕_p l}  P
  | choice (p : PName) (l : BrLabel) (body : Exp) :
      ProcRed 𝔽 𝔻 (.select p l body) (.select p l) body

  -- (offer)   &_p {l₁:P₁, …, lₙ:Pₙ}  →^{&_p lᵢ}  Pᵢ
  | offer (p : PName) (l : BrLabel) (branches : List (BrLabel × Exp)) (body : Exp) :
      (l, body) ∈ branches →
      ProcRed 𝔽 𝔻 (.offer p branches) (.offer p l) body

  -- (fix-offer)   fix f:τ. &_p {l₁:P₁, …, lₙ:Pₙ}  →^{&_p lᵢ}  Pᵢ[f := λ_:⊥. fix f:τ. &_p {…}]
  --   The recursive offer unfolds only together with the offer.
  | fixOffer (t : Ty) (p : PName) (l : BrLabel) (branches : List (BrLabel × Exp)) (body : Exp) :
      (l, body) ∈ branches →
      ProcRed 𝔽 𝔻 (.fix t p branches) (.offer p l)
        (substExp 0 (.lam .bot (shiftExp 0 1 (.fix t p branches))) body)

  -- (p-app)   (λ τ. P) v  →^ε  P[0 := v]
  | pApp (ty : Ty) (body : Exp) (v : Val) :
      ProcRed 𝔽 𝔻
        (.app (.val (.lam ty body)) (.val v))
        .ε
        (substExp 0 v body)

  -- (p-if)   if c then P_true else P_false  →^ε  P_c
  | pIfTrue (pt pe : Exp) :
      ProcRed 𝔽 𝔻 (.ite (.val (.const true))  pt pe) .ε pt

  | pIfFalse (pt pe : Exp) :
      ProcRed 𝔽 𝔻 (.ite (.val (.const false)) pt pe) .ε pe

  -- (bottom)   ⊥ ⊥  →^ε  ⊥
  | pBot :
      ProcRed 𝔽 𝔻 (.app (.val .bot) (.val .bot)) .ε (.val .bot)

  -- (p-def)   (f(q̄) : τ | ē = P) ∈ 𝔻  ⟹  f(p̄)  →^ε  P[q̄ := p̄]
  | pDef (f : ProcName) (ps qs : List PName) (ty : Ty) (ē : EffSet) (body : Exp) :
      ⟨f, qs, ty, ē, body⟩ ∈ 𝔻 →
      ps.length = qs.length →
      ProcRed 𝔽 𝔻 (.call f ps) .ε (substPNamesExp qs ps body)

  -- (p-handle)   (F(q̄) : τ₁ → τ₂) ∈ 𝔽   F(p̄) ∉ bh(ℰ)   (F(p̄) ↦ λ(x:τ, k:τ_k). P₁) ∈ H_{F(p̄)}
  --              ⟹  handle ℰ[raise_{F(p̄)} v] with H_{F(p̄)}
  --                   →^ε  P₁[x := v, k := λz:τ₂[q̄ := p̄]. handle ℰ[z] with H_{F(p̄)}]
  --
  --   As in `Choreo.ChoreoRed.handle`, but with no steppability condition.  In P₁ index 0
  --   is k and 1 is x; x is substituted first, so the continuation lives in the ambient
  --   context and ℰ and H are shifted by one, past the continuation's own parameter z.
  --   The parameter's type is the effect's return type τ₂[q̄ := p̄], not h's τ_k (the
  --   continuation's whole arrow type).
  | pHandle (ℰ : EvalCtx) (H : Handler) (v : Val) (sig : EffSig) :
      H.eff ∉ ℰ.boundHandlers →
      sig ∈ 𝔽 →
      sig.name = H.eff.name →
      ProcRed 𝔽 𝔻
        (.handle (ℰ.fill (.raise H.eff (.val v))) H)
        .ε
        (substExp 0
          (Val.lam (substPNamesTy sig.params H.eff.params sig.retType)
            (.handle ((shiftEvalCtx 0 1 ℰ).fill (.val (.var 0))) (shiftHandler 0 1 H)))
          (substExp 1 v H.effBody))

  -- (p-return)   (return ↦ λy:τ'. P₂) ∈ H_{F(p̄)}  ⟹  handle v with H_{F(p̄)}  →^ε  P₂[y := v]
  | pReturn (H : Handler) (v : Val) :
      ProcRed 𝔽 𝔻 (.handle (.val v) H) .ε (substExp 0 v H.retBody)

inductive ProcStep (𝔽 : List EffSig) (𝔻: List ProcDef) : Exp → Action →  Exp → Prop where
  | step (P P' : Exp) (ℰ : EvalCtx) (a : Action) (hRed : ProcRed 𝔽 𝔻 P a P') :
      ProcStep 𝔽 𝔻 (ℰ.fill P) a (ℰ.fill P')

-- ─── Evaluation strategy ─────────────────────────────────────────────────────

/-- A silent process step: one step with the empty action `ε`. -/
abbrev ProcEpsStep (𝔽 : List EffSig) (𝔻 : List ProcDef) (P P' : Exp) : Prop :=
  ProcStep 𝔽 𝔻 P .ε P'

/-- Zero or more silent process steps. -/
abbrev ProcEpsStar (𝔽 : List EffSig) (𝔻 : List ProcDef) : Exp → Exp → Prop :=
  Relation.ReflTransGen (ProcEpsStep 𝔽 𝔻)

inductive NetStep (𝔽 : List EffSig) (𝔻 : List ProcDef) : Network → Observable → Network → Prop where

  -- [p-tau]   P →^ε P'  ⟹  p[ℰ[P]] | 𝒩  →^τ  p[ℰ[P']] | 𝒩
  | tau (p : PName) (ℰ : EvalCtx) (P P' : Exp) (𝒩 : Network) :
      𝒩 p = ℰ.fill P →
      ProcRed 𝔽 𝔻 P .ε P' →
      NetStep 𝔽 𝔻 𝒩 .tau (Function.update 𝒩 p (ℰ.fill P'))

  -- [p-com]   P₁ →^{send_q c} P₁'   P₂ →^{recv_p c} P₂'
  --           ⟹  p[ℰ[P₁]] | q[ℰ'[P₂]] | 𝒩  →^{com_{p,q}}  p[ℰ[P₁']] | q[ℰ'[P₂']] | 𝒩
  | com (p q : PName) (ℰ₁ ℰ₂ : EvalCtx) (P1 P1' P2 P2' : Exp) (𝒩 : Network) (c : Bool) :
      𝒩 p = ℰ₁.fill P1 →
      𝒩 q = ℰ₂.fill P2 →
      ProcRed 𝔽 𝔻 P1 (.send q c) P1' →
      ProcRed 𝔽 𝔻 P2 (.recv p c) P2' →
      NetStep 𝔽 𝔻 𝒩 (.com p q)
        (Function.update (Function.update 𝒩 p (ℰ₁.fill P1')) q (ℰ₂.fill P2'))

  -- [p-select]   P₁ →^{⊕_q l} P₁'   P₂ →^{&_p l} P₂'
  --              ⟹  p[ℰ[P₁]] | q[ℰ'[P₂]] | 𝒩  →^{select_{p,q} l}  p[ℰ[P₁']] | q[ℰ'[P₂']] | 𝒩
  | select (p q : PName) (ℰ₁ ℰ₂ : EvalCtx) (P1 P1' P2 P2' : Exp) (𝒩 : Network) (l : BrLabel) :
      𝒩 p = ℰ₁.fill P1 →
      𝒩 q = ℰ₂.fill P2 →
      ProcRed 𝔽 𝔻 P1 (.select q l) P1' →
      ProcRed 𝔽 𝔻 P2 (.offer  p l) P2' →
      NetStep 𝔽 𝔻 𝒩 (.select p q l)
        (Function.update (Function.update 𝒩 p (ℰ₁.fill P1')) q (ℰ₂.fill P2'))

/-- A silent network step. -/
abbrev NetTauStep (𝔽 : List EffSig) (𝔻 : List ProcDef) (𝒩 𝒩' : Network) : Prop :=
  NetStep 𝔽 𝔻 𝒩 .tau 𝒩'

/-- Zero or more silent network steps. -/
abbrev NetTauStar (𝔽 : List EffSig) (𝔻 : List ProcDef) : Network → Network → Prop :=
  Relation.ReflTransGen (NetTauStep 𝔽 𝔻)

end Choreff.Network

import Choreff.Network.Subst

-- Network language operational semantics.
--
-- Frames        ℱ ::= • P | v • | if • then P else P | handle_p̄ • with h | raise e •
-- Eval contexts ℰ ::= • | ℱ[ℰ]
-- Labels        l ::= send_p c | recv_p c | ⊕_p l | &_p l | τ
--
-- Single-process notions of reduction:  P --l--> P'
-- Network evaluation:                   𝒩 --L--> 𝒩'

namespace Choreff.Network

-- ─── Evaluation contexts ─────────────────────────────────────────────────────

inductive Frame : Type where
  | appL   : Proc → Frame                      -- (•) P
  | appR   : Val  → Frame                      -- v (•)
  | ite    : Proc → Proc → Frame               -- if (•) then P else P
  | handle : Handler → Frame                   -- handle_p̄ (•) with h
  | raise  : Effect → Frame                    -- raise e (•)

def Frame.fill : Frame → Proc → Proc
  | .appL p2,     hole => .app hole p2
  | .appR v,      hole => .app (.val v) hole
  | .ite pt pe,   hole => .ite hole pt pe
  | .handle h,    hole => .handle hole h
  | .raise e,     hole => .raise e hole

abbrev EvalCtx := List Frame

def EvalCtx.fill (ctx : EvalCtx) (p : Proc) : Proc :=
  ctx.foldl (fun inner f => f.fill inner) p

def EvalCtx.boundHandlers : EvalCtx → List Effect
  | []                     => []
  | .handle h :: rest      => h.eff :: EvalCtx.boundHandlers rest
  | _ :: rest              => EvalCtx.boundHandlers rest

-- ─── Shifting for evaluation contexts ────────────────────────────────────────
-- Used when building the delimited continuation in (p-handle):
-- the frame contents must be lifted by 1 to account for the continuation λ.

def shiftFrame (c d : Nat) : Frame → Frame
  | .appL p2      => .appL (shiftProc c d p2)
  | .appR v       => .appR (shiftVal  c d v)
  | .ite pt pe    => .ite  (shiftProc c d pt) (shiftProc c d pe)
  | .handle h     => .handle (shiftHandler c d h)
  | .raise e      => .raise e

def shiftEvalCtx (c d : Nat) (ctx : EvalCtx) : EvalCtx :=
  ctx.map (shiftFrame c d)

-- ─── Labels ──────────────────────────────────────────────────────────────────

inductive PLabel : Type where
  | sendL   : PName → Const   → PLabel
  | recvL   : PName → Const   → PLabel
  | selectL : PName → BrLabel → PLabel
  | offerL  : PName → BrLabel → PLabel
  | silent  : PLabel

-- ─── Single-process reduction ─────────────────────────────────────────────────
--
-- Takes F (effect signatures) as well as D: the (p-handle) rule needs to look
-- up the raised effect's signature in F to compute the continuation's
-- parameter type, mirroring Choreff.Choreo.ChoreoRed's analogous `handle` rule.

inductive ProcRed (F : List EffSig) (D : List ProcDef) : Proc → PLabel → Proc → Prop where

  | send (p : PName) (c : Const) :
      ProcRed F D
        (.app (.val (.send p)) (.val (.const c)))
        (.sendL p c)
        (.val .bot)

  | recv (p : PName) (c : Const) :
      ProcRed F D
        (.app (.val (.recv p)) (.val .bot))
        (.recvL p c)
        (.val (.const c))

  | choice (p : PName) (l : BrLabel) (body : Proc) :
      ProcRed F D (.select p l body) (.selectL p l) body

  | offer (p : PName) (l : BrLabel) (branches : List (BrLabel × Proc)) (body : Proc) :
      (l, body) ∈ branches →
      ProcRed F D (.offer p branches) (.offerL p l) body

  -- (mu-offer)   μk:τ. &_p{l : B, …}  ↦^{&_p l}  B[1 := ⊥][0 := λ_:⊥. μk:τ. &_p{…}]
  --   The recursive offer unfolds only together with the offer (branch `handler-muoffer`).
  | muOffer (t : Ty) (p : PName) (l : BrLabel) (branches : List (BrLabel × Proc)) (body : Proc) :
      (l, body) ∈ branches →
      ProcRed F D (.mu t (.offer p branches)) (.offerL p l)
        (substProc 0 (.lam .bot (shiftProc 0 1 (.mu t (.offer p branches)))) (substProc 1 .bot body))

  -- (mu-bot)   μk:τ. ⊥  ↦  ⊥
  --   An outside observer that takes part in neither clause (it occurs in the handler only
  --   through a type annotation) has nothing to wait for.  On a spine-tight choreography its
  --   projection is already `⊥`, so this step is absorbed, never ahead.
  | muBot (t : Ty) :
      ProcRed F D (.mu t (.val .bot)) .silent (.val .bot)

  -- (β)   (λ τ. P) v  ↦  P[0 := v]
  | pApp (ty : Ty) (body : Proc) (v : Val) :
      ProcRed F D
        (.app (.val (.lam ty body)) (.val v))
        .silent
        (substProc 0 v body)

  | pIfTrue (pt pe : Proc) :
      ProcRed F D (.ite (.val (.const (.bool true)))  pt pe) .silent pt

  | pIfFalse (pt pe : Proc) :
      ProcRed F D (.ite (.val (.const (.bool false))) pt pe) .silent pe

  | pBot :
      ProcRed F D (.app (.val .bot) (.val .bot)) .silent (.val .bot)

  -- (fix)   (μ f. λ x:τ. P) v  ↦  P[0 := v][1 := μ f. λ x:τ. P]
  --   idx 0 in P = x (arg), idx 1 in P = f (self)
  --   Substitute self first (closing idx 1), then arg (closing idx 0).
  | pFix (tf : Ty) (ty : Ty) (body : Proc) (v : Val) :
      ProcRed F D
        (.app (.val (.fix tf ty body)) (.val v))
        .silent
        (substProc 0 v (substProc 1 (.fix tf ty body) body))

  -- (def)   f(p̄)  ↦  P[q̄ := p̄]
  | pDef (f : ProcName) (ps qs : List PName) (ty : Ty) (ē : List Effect) (body : Proc) :
      ⟨f, qs, ty, ē, body⟩ ∈ D →
      ps.length = qs.length →
      ProcRed F D (.call f ps) .silent (substPNamesProc qs ps body)

  -- (p-handle)   mirrors Choreo's ChoreoRed.handle exactly (see
  --   Choreo/Semantics.lean); substitute x (idx 1) first, then k (idx 0), so
  --   the continuation's own ambient context is exactly Γ (no leftover
  --   h.effVarTy binder), matching a single shift-by-1 of ctx/h below.
  --
  --   handle_p̄ ℰ[raise_{F(p̄)} v] with h
  --     ↦  h.effBody[1 := v][0 := cont]
  --   where cont = λ (sig.retType[sig.params := h.eff.params]).
  --                  handle_p̄ (shiftEvalCtx ℰ)[#0] with (shiftHandler h)
  --   In h.effBody: index 0 = k, index 1 = x.
  --   (sig is the signature of the raised effect h.eff, looked up in F; the
  --   continuation's parameter type is the *return* type of that effect
  --   instantiated at h.eff's actual process-name arguments — NOT h.contVarTy
  --   itself, which is the type of the continuation as a whole, an arrow type.
  --   h itself must be shifted too, since it is reused one binder (cont's own
  --   parameter) deeper than where it originally sat.)
  | pHandle (ctx : EvalCtx) (h : Handler) (v : Val) (sig : EffSig) :
      h.eff ∉ ctx.boundHandlers →
      sig ∈ F →
      sig.name = h.eff.name →
      ProcRed F D
        (.handle (ctx.fill (.raise h.eff (.val v))) h)
        .silent
        (substProc 0
          (Val.lam (substPNamesTy sig.params h.eff.params sig.retType)
            (.handle ((shiftEvalCtx 0 1 ctx).fill (.val (.var 0))) (shiftHandler 0 1 h)))
          (substProc 1 v h.effBody))

  -- (p-return)   handle_p̄ v with h  ↦  h.retBody[0 := v]
  | pReturn (h : Handler) (v : Val) :
      ProcRed F D (.handle (.val v) h) .silent (substProc 0 v h.retBody)

inductive ProcStep (F : List EffSig) (D: List ProcDef) : Proc → PLabel →  Proc → Prop where
  | step (P P' : Proc) (ctx : EvalCtx) (l : PLabel) (hRed : ProcRed F D P l P') :
      ProcStep F D (ctx.fill P) l (ctx.fill P')

-- ─── Network-level labels and evaluation ─────────────────────────────────────

inductive NLabel : Type where
  | silent : NLabel
  | com    : PName → PName → NLabel
  | sel    : PName → PName → BrLabel → NLabel

inductive NetStep (F : List EffSig) (D : List ProcDef) : Network → NLabel → Network → Prop where

  | tau (p : PName) (ctx : EvalCtx) (P P' : Proc) (N : Network) :
      Finmap.lookup p N = some (ctx.fill P) →
      ProcRed F D P .silent P' →
      NetStep F D N .silent (Finmap.insert p (ctx.fill P') N)

  | com (p q : PName) (ctx1 ctx2 : EvalCtx) (P1 P1' P2 P2' : Proc) (N : Network) (c : Const) :
      Finmap.lookup p N = some (ctx1.fill P1) →
      Finmap.lookup q N = some (ctx2.fill P2) →
      ProcRed F D P1 (.sendL q c) P1' →
      ProcRed F D P2 (.recvL p c) P2' →
      NetStep F D N (.com p q)
        (Finmap.insert q (ctx2.fill P2') (Finmap.insert p (ctx1.fill P1') N))

  | select (p q : PName) (ctx1 ctx2 : EvalCtx) (P1 P1' P2 P2' : Proc) (N : Network) (l : BrLabel) :
      Finmap.lookup p N = some (ctx1.fill P1) →
      Finmap.lookup q N = some (ctx2.fill P2) →
      ProcRed F D P1 (.selectL q l) P1' →
      ProcRed F D P2 (.offerL  p l) P2' →
      NetStep F D N (.sel p q l)
        (Finmap.insert q (ctx2.fill P2') (Finmap.insert p (ctx1.fill P1') N))

inductive NetStepSilent_Star (F : List EffSig) (D : List ProcDef) : Network → Network → Prop where
  | refl (N : Network) : NetStepSilent_Star F D N N
  | step (N1 N2 N3 : Network) :
      NetStep F D N1 .silent N2 → NetStepSilent_Star F D N2 N3 → NetStepSilent_Star F D N1 N3

end Choreff.Network

import Choreff.Projection.Defs
import Choreff.Network.Semantics
import Choreff.Network.Typing

namespace Choreff.Prophecy

open Network (Proc Ty Frame Handler Network pnTy pnProc)

inductive DegenerateFrame : Type where
  | select : PName → BrLabel → DegenerateFrame
  | offer  : PName → BrLabel → DegenerateFrame
  | lamapp : Ty → Proc → DegenerateFrame

def DegenerateFrame.fill (df : DegenerateFrame) (P : Proc) : Proc :=
  match df with
  | .select p l => .select p l P
  | .offer p l => .offer p [(l, P)]
  | .lamapp t P' => .app (.val (.lam t P)) P'

-- Number of binders a `DegenerateFrame` puts between its root and its hole.
-- Only `lamapp` binds (the hole is the λ-body); `select`/`offer` do not.
def DegenerateFrame.binderCount : DegenerateFrame → Nat
  | .select _ _ => 0
  | .offer _ _  => 0
  | .lamapp _ _ => 1

def DegenerateFrame.pn (Γ : Network.TyCtx) : DegenerateFrame → Finset PName
  | .select p _ => {p}
  | .offer p _ => {p}
  | .lamapp t P' => pnTy t ∪ pnProc Γ P'

mutual

inductive DegenerateCtx : Type where
  | hole : DegenerateCtx
  | frame : Frame → DegenerateCtx → DegenerateCtx
  | degFrame : DegenerateFrame → DegenerateCtx → DegenerateCtx
  -- &_p {…before…} ∪ {l : •} ∪ {…after…} — the appendix writes this as a set
  -- union, so the hole may sit at any branch position, not only the first.
  | offer  : PName → List (BrLabel × Proc) → BrLabel → DegenerateCtx →
               List (BrLabel × Proc) → DegenerateCtx
  | lam : Ty → DegenerateCtx → DegenerateCtx
  | appR : Proc → DegenerateCtx → DegenerateCtx
  | ifThen : Proc → DegenerateCtx → Proc → DegenerateCtx
  | ifElse : Proc → Proc → DegenerateCtx → DegenerateCtx
  | handle : Proc → DegenerateHdlCtx → DegenerateCtx
  | fix : Ty → Ty → DegenerateCtx → DegenerateCtx

inductive DegenerateHdlCtx : Type where
  | handler : Effect → Ty → Ty → DegenerateCtx → Ty → Proc → DegenerateHdlCtx
  | return_ : Effect → Ty → Ty → Proc → Ty → DegenerateCtx → DegenerateHdlCtx

end

mutual

def DegenerateCtx.fill: DegenerateCtx → Proc → Proc
  | .hole, P => P
  | .frame F C, P => F.fill (C.fill P)
  | .degFrame df C, P => df.fill (C.fill P)
  | .offer p before l C after, P => Proc.offer p (before ++ [(l, C.fill P)] ++ after)
  | .lam t C, P => Proc.val (.lam t (C.fill P))
  | .appR P' C, P => Proc.app P' (C.fill P)
  | .ifThen P' C P2, P => Proc.ite P' (C.fill P) P2
  | .ifElse P' P1 C, P => Proc.ite P' P1 (C.fill P)
  | .handle P' hdlCtx ,P => Proc.handle P' (hdlCtx.fill P)
  | .fix tf t C, P => Proc.val (.fix tf t (C.fill P))

def DegenerateHdlCtx.fill : DegenerateHdlCtx → Proc → Handler
  | .handler e tx tk C tr P_ret, P => Handler.mk e tx tk (C.fill P) tr P_ret
  | .return_ e tx tk P_eff tr C, P => Handler.mk e tx tk P_eff tr (C.fill P)

end

inductive ProphecyRed (FSig : List Network.EffSig) (D : List Network.ProcDef): Proc → Proc → Prop where
  | compute (P P' : Proc) (hStep : Network.ProcRed FSig D P .silent P') :
      ProphecyRed FSig D P P'
  | prune (q : PName) (branches : List (BrLabel × Proc)) (branches' : List (BrLabel × Proc))
      (hSub : branches' ⊆ branches) :
      ProphecyRed FSig D (Proc.offer q branches) (Proc.offer q branches')
  -- (Commute2)   ℱ[ℬ[P]]  ⇝  ℬ[ℱ[P]]
  --
  -- The side condition mirrors Choreo's `ChoreoRed.commute` exactly (see
  -- Choreo/Semantics.lean): the swap is blocked precisely when ℱ is a handler
  -- for F(p̄) and every name in p̄ already occurs in ℬ, since that is the
  -- configuration in which commuting could expose a `raise` that was
  -- previously sitting inside the handler.
  --
  -- `pnProc` ignores its type context (`Network.pnProc_ctx_irrel`), so the
  -- empty context is used here rather than threading a Γ through the relation.
  -- When ℬ = (λ x:τ. •) Q the hole moves under ℬ's binder, so free indices in
  -- the frame's contents must be lifted by `B.binderCount` to stay valid —
  -- exactly the `shiftFrame 0 a.binderCount f` of `ChoreoRed.commute`.  For
  -- `select`/`offer` frames `binderCount = 0` and `shiftFrame` is a no-op.
  | commute (F : Frame) (B : DegenerateFrame) (P : Proc)
      (hNotHandle : ¬∃ (h : Handler), F = Frame.handle h ∧ h.eff.params.toFinset ⊆ B.pn []) :
      ProphecyRed FSig D
        (F.fill (B.fill P))
        (B.fill ((Network.shiftFrame 0 B.binderCount F).fill P))
  | bottom (P : Proc) :
      ProphecyRed FSig D (.app (.val .bot) P) (.app (.val (.lam .bot (.val .bot))) P)

inductive ProphecyProcRed (FSig : List Network.EffSig) (D : List Network.ProcDef) : Proc → Proc → Prop where
  | step (P P' : Proc) (O : DegenerateCtx) (hStep : ProphecyRed FSig D P P') :
      ProphecyProcRed FSig D (O.fill P) (O.fill P')

inductive ProphecyProcRedStar (FSig : List Network.EffSig) (D : List Network.ProcDef) : Proc → Proc → Prop where
  | refl (P : Proc) :
      ProphecyProcRedStar FSig D P P
  | trans (P P' P'' : Proc) (hStep : ProphecyProcRed FSig D P P') (hStar : ProphecyProcRedStar FSig D P' P'') :
      ProphecyProcRedStar FSig D P P''

inductive ProphecyStep (FSig : List Network.EffSig) (D : List Network.ProcDef) : Network.Network → Network.Network → Prop where
  | step (p : PName) (P P' : Proc) (O : DegenerateCtx) (N : Network.Network)
      (hLookup : Finmap.lookup p N = some (O.fill P))
      (hStep : ProphecyRed FSig D P P') :
      ProphecyStep FSig D N (Finmap.insert p (O.fill P') N)

end Choreff.Prophecy

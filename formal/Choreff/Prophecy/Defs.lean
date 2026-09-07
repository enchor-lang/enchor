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

def DegenerateFrame.pn (Γ : Network.TyCtx) : DegenerateFrame → Finset PName
  | .select p _ => {p}
  | .offer p _ => {p}
  | .lamapp t P' => pnTy t ∪ pnProc Γ P'

mutual

inductive DegenerateCtx : Type where
  | hole : DegenerateCtx
  | frame : Frame → DegenerateCtx → DegenerateCtx
  | degFrame : DegenerateFrame → DegenerateCtx → DegenerateCtx
  | offer  : PName → BrLabel → DegenerateCtx → List (BrLabel × Proc) → DegenerateCtx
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
  | .offer p l C branches, P => Proc.offer p ([(l, C.fill P)] ++ branches)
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
  | commute (F : Frame) (B : DegenerateFrame) (P : Proc)
      (hNotRaise : ¬∃ (τ : Ty) (ctx : Network.EvalCtx) (eff : Effect) (v : Network.Val), B = DegenerateFrame.lamapp τ (ctx.fill (.app (.val (.raise eff)) (.val v)))) :
      ProphecyRed FSig D (F.fill (B.fill P)) (B.fill (F.fill P))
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

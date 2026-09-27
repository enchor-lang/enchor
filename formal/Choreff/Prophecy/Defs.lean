import Choreff.Projection.Defs
import Choreff.Network.Semantics
import Choreff.Network.Typing
import Choreff.Network.Properties
import Choreff.Network.Erase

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
  -- μk:t. &_p ({…before…} ∪ {l : •} ∪ {…after…})  (branch `handler-muoffer`).  The hole
  -- is always in a branch: a `μ`'s own rules read the offer at its head, so a prophecy
  -- step never rewrites that head.
  | mu : Ty → PName → List (BrLabel × Proc) → BrLabel → DegenerateCtx →
           List (BrLabel × Proc) → DegenerateCtx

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
  | .mu t p before l C after, P => Proc.mu t (.offer p (before ++ [(l, C.fill P)] ++ after))

def DegenerateHdlCtx.fill : DegenerateHdlCtx → Proc → Handler
  | .handler e tx tk C tr P_ret, P => Handler.mk e tx tk (C.fill P) tr P_ret
  | .return_ e tx tk P_eff tr C, P => Handler.mk e tx tk P_eff tr (C.fill P)

end

-- ─── Binder types on the path to the hole ────────────────────────────────────
--
-- `tyCtx O` lists the types `O` binds around its hole, innermost first, so that
-- a hole in `O` sits in term context `O.tyCtx ++ Γ` whenever `O.fill P` sits in
-- `Γ`.  (`tyCtx.length = depth`; see Prophecy/Ctx.lean.)

def DegenerateFrame.tyCtx : DegenerateFrame → Network.TyCtx
  | .select _ _ => []
  | .offer _ _  => []
  | .lamapp t _ => [t]          -- the hole is the λ-body

mutual

def DegenerateCtx.tyCtx : DegenerateCtx → Network.TyCtx
  | .hole            => []
  | .frame _ C       => C.tyCtx                      -- no `Frame` binds at its hole
  | .degFrame df C   => C.tyCtx ++ df.tyCtx
  | .offer _ _ _ C _ => C.tyCtx
  | .lam t C         => C.tyCtx ++ [t]
  | .appR _ C        => C.tyCtx
  | .ifThen _ C _    => C.tyCtx
  | .ifElse _ _ C    => C.tyCtx
  | .handle _ hc     => hc.tyCtx
  -- μ f. λ x. •  — idx 0 = x : t, idx 1 = f : tf
  | .fix tf t C      => C.tyCtx ++ [t, tf]
  -- μk:t. …  — idx 0 = k : t, idx 1 = x : ⊥
  | .mu t _ _ _ C _  => C.tyCtx ++ [t, .bot]

def DegenerateHdlCtx.tyCtx : DegenerateHdlCtx → Network.TyCtx
  -- effect clause binds k : tk (idx 0) and x : tx (idx 1)
  | .handler _ tx tk C _ _ => C.tyCtx ++ [tk, tx]
  -- return clause binds x : tr (idx 0)
  | .return_ _ _ _ _ tr C  => C.tyCtx ++ [tr]

end

-- ─── Typing for degenerate contexts ──────────────────────────────────────────
--
--   TypedDegenerateCtx F D Θ Γ O τ₁ ē₁ τ₂ ē₂
--
-- reads "plugging a term of type τ₁ | ē₁ (in context `O.tyCtx ++ Γ`) into `O`
-- yields a term of type τ₂ | ē₂ in context Γ" — the `DegenerateCtx` analogue of
-- `Network.TypedEC`, which it reuses for the pure-`Frame` layer.
--
-- Unlike `Network.EvalCtx`, a `DegenerateCtx` binds around its hole, so the
-- inner judgment is stated at an *extended* Γ.  The effect row at the hole is
-- genuinely not determined by ē₂ (under `lam`/`fix`/`lamapp` it comes from the
-- arrow type), which is why this has to be a judgment rather than a function.

-- Kept a *single* (non-mutual) inductive even though the underlying contexts are
-- mutual: the two `DegenerateHdlCtx` shapes appear as the `handleEff`/`handleRet`
-- constructors below.  Lean's `induction` tactic does not support mutual
-- inductives, and every proof over this judgment wants it.
inductive TypedDegenerateCtx (F : List Network.EffSig) (D : List Network.ProcDef)
    (Θ : Network.PCtx)
    : Network.TyCtx → DegenerateCtx → Ty → List Effect → Ty → List Effect → Prop where

  | hole (Γ : Network.TyCtx) (τ : Ty) (ē : List Effect) :
      TypedDegenerateCtx F D Θ Γ .hole τ ē τ ē

  -- A pure `Frame` layer: reuse `TypedEC` at the singleton context [Fr].
  | frame (Γ : Network.TyCtx) (Fr : Frame) (C : DegenerateCtx)
          (τ₁ τm τ₂ : Ty) (ē₁ ēm ē₂ : List Effect) :
      TypedDegenerateCtx F D Θ Γ C τ₁ ē₁ τm ēm →
      Network.TypedEC F D Θ Γ [Fr] τm τ₂ ēm ē₂ →
      TypedDegenerateCtx F D Θ Γ (.frame Fr C) τ₁ ē₁ τ₂ ē₂

  -- ⊕_p l •
  | dfSelect (Γ : Network.TyCtx) (p : PName) (l : BrLabel) (C : DegenerateCtx)
             (τ₁ τ₂ : Ty) (ē₁ ē₂ : List Effect) :
      p ∈ Θ →
      TypedDegenerateCtx F D Θ Γ C τ₁ ē₁ τ₂ ē₂ →
      TypedDegenerateCtx F D Θ Γ (.degFrame (.select p l) C) τ₁ ē₁ τ₂ ē₂

  -- &_p {l : •}
  | dfOffer (Γ : Network.TyCtx) (p : PName) (l : BrLabel) (C : DegenerateCtx)
            (τ₁ τ₂ : Ty) (ē₁ ē₂ : List Effect) :
      p ∈ Θ →
      TypedDegenerateCtx F D Θ Γ C τ₁ ē₁ τ₂ ē₂ →
      TypedDegenerateCtx F D Θ Γ (.degFrame (.offer p l) C) τ₁ ē₁ τ₂ ē₂

  -- (λ x:t. •) Q — the hole is the λ-body, so Γ grows by t
  | dfLamapp (Γ : Network.TyCtx) (t : Ty) (Q : Proc) (C : DegenerateCtx)
             (τ₁ τ₂ : Ty) (ē₁ ē : List Effect) :
      TypedDegenerateCtx F D Θ (t :: Γ) C τ₁ ē₁ τ₂ ē →
      Network.TypedN F D Θ Γ Q t ē →
      Network.pnTy (.arrow t ē τ₂) ⊆ Θ →
      TypedDegenerateCtx F D Θ Γ (.degFrame (.lamapp t Q) C) τ₁ ē₁ τ₂ ē

  -- &_p ({…before…} ∪ {l : •} ∪ {…after…})
  | offer (Γ : Network.TyCtx) (p : PName) (before after : List (BrLabel × Proc))
          (l : BrLabel) (C : DegenerateCtx) (τ₁ τ₂ : Ty) (ē₁ ē₂ : List Effect) :
      p ∈ Θ →
      (∀ l' P', (l', P') ∈ before ++ after → Network.TypedN F D Θ Γ P' τ₂ ē₂) →
      TypedDegenerateCtx F D Θ Γ C τ₁ ē₁ τ₂ ē₂ →
      TypedDegenerateCtx F D Θ Γ (.offer p before l C after) τ₁ ē₁ τ₂ ē₂

  -- λ x:t. •  (a value, hence effect row [])
  | lam (Γ : Network.TyCtx) (t τ' : Ty) (ē' : List Effect) (C : DegenerateCtx)
        (τ₁ : Ty) (ē₁ : List Effect) :
      TypedDegenerateCtx F D Θ (t :: Γ) C τ₁ ē₁ τ' ē' →
      Network.pnTy (.arrow t ē' τ') ⊆ Θ →
      TypedDegenerateCtx F D Θ Γ (.lam t C) τ₁ ē₁ (.arrow t ē' τ') []

  -- P' •
  | appR (Γ : Network.TyCtx) (P' : Proc) (C : DegenerateCtx)
         (τ₁ τm τ₂ : Ty) (ē₁ ē : List Effect) :
      Network.TypedN F D Θ Γ P' (.arrow τm ē τ₂) ē →
      TypedDegenerateCtx F D Θ Γ C τ₁ ē₁ τm ē →
      TypedDegenerateCtx F D Θ Γ (.appR P' C) τ₁ ē₁ τ₂ ē

  -- if P' then • else P2
  | ifThen (Γ : Network.TyCtx) (P' P2 : Proc) (C : DegenerateCtx)
           (τ₁ τ₂ : Ty) (ē₁ ē₂ : List Effect) :
      Network.TypedN F D Θ Γ P' (.base "Bool") ē₂ →
      Network.TypedN F D Θ Γ P2 τ₂ ē₂ →
      TypedDegenerateCtx F D Θ Γ C τ₁ ē₁ τ₂ ē₂ →
      TypedDegenerateCtx F D Θ Γ (.ifThen P' C P2) τ₁ ē₁ τ₂ ē₂

  -- if P' then P1 else •
  | ifElse (Γ : Network.TyCtx) (P' P1 : Proc) (C : DegenerateCtx)
           (τ₁ τ₂ : Ty) (ē₁ ē₂ : List Effect) :
      Network.TypedN F D Θ Γ P' (.base "Bool") ē₂ →
      Network.TypedN F D Θ Γ P1 τ₂ ē₂ →
      TypedDegenerateCtx F D Θ Γ C τ₁ ē₁ τ₂ ē₂ →
      TypedDegenerateCtx F D Θ Γ (.ifElse P' P1 C) τ₁ ē₁ τ₂ ē₂

  -- handle P' with { eff ↦ λ(x,k). •, return ↦ λx. P_ret }
  -- (premises mirror `Network.TypedN.handle` / `TypedEC.handle`)
  | handleEff (Γ : Network.TyCtx) (P' : Proc) (eff : Effect) (tx tk tr : Ty)
              (C : DegenerateCtx) (P_ret : Proc) (τ₁ τ₂ : Ty) (ē₁ ē₂ : List Effect)
              (qs : List PName) (sig : Network.EffSig) :
      sig ∈ F →
      sig.name = eff.name →
      sig.params = qs →
      eff.params.length = qs.length →
      eff.params.Nodup →
      tx = Network.substPNamesTy qs eff.params sig.argType →
      tk = .arrow (Network.substPNamesTy qs eff.params sig.retType) ē₂ τ₂ →
      eff.params.toFinset ⊆ Θ →
      TypedDegenerateCtx F D Θ (tk :: tx :: Γ) C τ₁ ē₁ τ₂ ē₂ →
      Network.TypedN F D Θ (tr :: Γ) P_ret τ₂ ē₂ →
      Network.TypedN F D Θ Γ P' tr (eff :: ē₂) →
      TypedDegenerateCtx F D Θ Γ
        (.handle P' (.handler eff tx tk C tr P_ret)) τ₁ ē₁ τ₂ ē₂

  -- handle P' with { eff ↦ λ(x,k). P_eff, return ↦ λx. • }
  | handleRet (Γ : Network.TyCtx) (P' : Proc) (eff : Effect) (tx tk tr : Ty)
              (P_eff : Proc) (C : DegenerateCtx) (τ₁ τ₂ : Ty) (ē₁ ē₂ : List Effect)
              (qs : List PName) (sig : Network.EffSig) :
      sig ∈ F →
      sig.name = eff.name →
      sig.params = qs →
      eff.params.length = qs.length →
      eff.params.Nodup →
      tx = Network.substPNamesTy qs eff.params sig.argType →
      tk = .arrow (Network.substPNamesTy qs eff.params sig.retType) ē₂ τ₂ →
      eff.params.toFinset ⊆ Θ →
      Network.TypedN F D Θ (tk :: tx :: Γ) P_eff τ₂ ē₂ →
      TypedDegenerateCtx F D Θ (tr :: Γ) C τ₁ ē₁ τ₂ ē₂ →
      Network.TypedN F D Θ Γ P' tr (eff :: ē₂) →
      TypedDegenerateCtx F D Θ Γ
        (.handle P' (.return_ eff tx tk P_eff tr C)) τ₁ ē₁ τ₂ ē₂

  -- μ f. λ x:t. •  (a value, hence effect row [])
  | fix (Γ : Network.TyCtx) (t τ' : Ty) (ē' : List Effect) (C : DegenerateCtx)
        (τ₁ : Ty) (ē₁ : List Effect) :
      TypedDegenerateCtx F D Θ (t :: .arrow t ē' τ' :: Γ) C τ₁ ē₁ τ' ē' →
      Network.pnTy (.arrow t ē' τ') ⊆ Θ →
      TypedDegenerateCtx F D Θ Γ (.fix (.arrow t ē' τ') t C) τ₁ ē₁ (.arrow t ē' τ') []

  -- μk:t. &_p ({…before…} ∪ {l : •} ∪ {…after…})   (mirrors `Network.TypedN.mu`)
  | mu (Γ : Network.TyCtx) (t : Ty) (p : PName) (before after : List (BrLabel × Proc))
       (l : BrLabel) (C : DegenerateCtx) (τ₁ τ₂ : Ty) (ē₁ ē₂ : List Effect) :
      t = .arrow .bot ē₂ τ₂ →
      Network.pnTy t ⊆ Θ →
      p ∈ Θ →
      (∀ l' P', (l', P') ∈ before ++ after →
        Network.TypedN F D Θ (t :: .bot :: Γ) P' τ₂ ē₂) →
      TypedDegenerateCtx F D Θ (t :: .bot :: Γ) C τ₁ ē₁ τ₂ ē₂ →
      TypedDegenerateCtx F D Θ Γ (.mu t p before l C after) τ₁ ē₁ τ₂ ē₂

  | sub (Γ : Network.TyCtx) (C : DegenerateCtx) (τ₁ τ₂ τ₁' τ₂' : Ty)
        (ē₁ ē₂ ē₁' ē₂' : List Effect) :
      Network.TySub Θ τ₁' τ₁ →
      Network.TySub Θ τ₂ τ₂' →
      Network.EffRow.sub Θ ē₁' ē₁ →
      Network.EffRow.sub Θ ē₂ ē₂' →
      TypedDegenerateCtx F D Θ Γ C τ₁ ē₁ τ₂ ē₂ →
      TypedDegenerateCtx F D Θ Γ C τ₁' ē₁' τ₂' ē₂'

-- ─── The prophecy relation ───────────────────────────────────────────────────
--
-- `ProphecyRed FSig D Θ Γ ē P P'` is one notion of reduction at ambient type
-- context Γ and effect row ē.  Only `commute` reads Θ/Γ/ē; the other three
-- rules are purely syntactic.

inductive ProphecyRed (FSig : List Network.EffSig) (D : List Network.ProcDef)
    (Θ : Network.PCtx) (Γ : Network.TyCtx) (ē : List Effect) : Proc → Proc → Prop where

  | compute (P P' : Proc) (hStep : Network.ProcRed FSig D P .silent P') :
      ProphecyRed FSig D Θ Γ ē P P'

  -- Pruning must leave at least one branch: `NTOffer` requires a non-empty
  -- branch list (with `branches = []` its ∀-premise is vacuous and would leave
  -- τ, ē unconstrained), so `&_q {}` is untypeable and pruning to it would break
  -- preservation.  The appendix's "dropping branches preserves typing" tacitly
  -- assumes this.
  --
  -- The kept branches form a *sublist* (order-preserving, no duplication), not
  -- merely a subset.  Soundness needs this: with repeated labels,
  -- `&{(l,A),(l,B)} ⇝ &{(l,B)}` would let the real step pick `A` while the
  -- pruned process can only pick `B`.  A sublist keeps "labels are distinct"
  -- invariant, which is what `ParRed.strip` assumes of the offer it fires.
  -- (The intended use — cutting a merged `ite`-observer offer back to one
  -- side — is a prefix or suffix, hence a sublist.)
  | prune (q : PName) (branches : List (BrLabel × Proc)) (branches' : List (BrLabel × Proc))
      (hSub : branches'.Sublist branches) (hNonempty : branches' ≠ []) :
      ProphecyRed FSig D Θ Γ ē (Proc.offer q branches) (Proc.offer q branches')

  -- (Commute2)   ℱ[ℬ[P]]  ⇝  ℬ[(shift ℱ)[P]]
  --
  -- Side condition: commuting a handler for F(p̄) inwards past `(λ x:t. •) Q`
  -- is blocked unless `Q` can be typed *without* F(p̄) — i.e. unless `Q` cannot
  -- raise the effect the handler is there to catch.  This replaces the earlier
  -- `pn`-based proxy, which is not stable under substitution at the network
  -- level (`pn` grows when a value replaces a variable).
  --
  -- The condition must be stated existentially and relative to the ambient row:
  --   * universally ("every row of Q omits F(p̄)") it is false for every
  --     typeable Q, since `TypedN.sub` can always widen a row;
  --   * without `ē' ⊆ ē` the preservation proof cannot subsume `Q`'s derivation
  --     back up to the ambient row.
  --
  -- When ℬ = (λ x:t. •) Q the hole moves under ℬ's binder, so free indices in
  -- the frame must be lifted by `B.binderCount` — the `shiftFrame 0
  -- a.binderCount f` of `ChoreoRed.commute`.  For `select`/`offer` frames
  -- `binderCount = 0` and `shiftFrame` is a no-op.
  | commute (F : Frame) (B : DegenerateFrame) (P : Proc)
      (hSide : ∀ (h : Handler), F = Frame.handle h →
          ∀ (t : Ty) (Q : Proc), B = DegenerateFrame.lamapp t Q →
            ∃ ē' : List Effect,
              ē' ⊆ ē ∧ h.eff ∉ ē' ∧ Network.TypedN FSig D Θ Γ Q t ē') :
      ProphecyRed FSig D Θ Γ ē
        (F.fill (B.fill P))
        (B.fill ((Network.shiftFrame 0 B.binderCount F).fill P))

  -- (HandleRet)   handle P with h  ⇝  (λ x:τ_r. P_ret) P
  --
  -- An *inert* handler is its return clause: if the body cannot raise `h.eff`,
  -- the handler will certainly return, so the network may anticipate it.  This is
  -- what lets a projection that has already discharged an inert handler (the
  -- choreography's (return-early) rule turns `handle M with H` into
  -- `let x = M in H.retBody`) be reached from the process that still holds the
  -- `handle`.  Side condition exactly as in `commute`: `P` is typable without
  -- `h.eff`, relative to the ambient row.
  | handleRet (P : Proc) (h : Handler)
      (hSide : ∃ ē' : List Effect, ē' ⊆ ē ∧ h.eff ∉ ē' ∧
        Network.TypedN FSig D Θ Γ P h.retVarTy ē') :
      ProphecyRed FSig D Θ Γ ē (.handle P h) (.app (.val (.lam h.retVarTy h.retBody)) P)

  | bottom (P : Proc) :
      ProphecyRed FSig D Θ Γ ē (.app (.val .bot) P) (.app (.val (.lam .bot (.val .bot))) P)

  -- (Narrow)   (λ x:τ. B) Q  ⇝  (λ x:τ'. B) Q     if τ' ≤ τ and Q : τ'
  --
  -- A projected `let` whose choreographic type has been re-tightened: the
  -- participant's λ annotation shrinks (an effect shared with a process that has
  -- left the bound term drops out of the row).  No computation happens; real steps
  -- cannot tell the two annotations apart.  Side condition relative to the ambient
  -- row, as in `commute` / `handleRet`.
  | narrow (τ τ' : Ty) (B Q : Proc)
      (hSub : Network.TySub Θ τ' τ) (hPn : Network.pnTy τ' ⊆ Θ)
      (hQ : ∃ ē' : List Effect, ē' ⊆ ē ∧ Network.TypedN FSig D Θ Γ Q τ' ē') :
      ProphecyRed FSig D Θ Γ ē (.app (.val (.lam τ B)) Q) (.app (.val (.lam τ' B)) Q)

  -- (BotFold)  λ x:⊥. ⊥  ⇝  ⊥   — the converse of `bottom`, folding the
  -- equirecursive ⊥ ≅ ⊥ → ⊥ back up.
  --
  -- Needed because projection collapses a non-participating subterm all the way
  -- to ⊥, while *substitution* on an already-projected term only replaces the
  -- leaves: `⟦λ x:T. M⟧_p [y := ⟦V⟧_p]` can be `λ x:⊥. ⊥` where
  -- `⟦(λ x:T. M)[y := V]⟧_p` is `⊥`.  (This happens whenever `pn(T_y) ⊄ pn(V)`,
  -- which effect-row subsumption on an arrow type makes unavoidable.)  Both
  -- sides are otherwise ⇝-normal, so no existing rule can bridge them.
  --
  -- The domain annotation must be `⊥`: that is what makes the rule type-safe
  -- (`⊥ ≤ ⊥ →^ē τ` needs the domain below ⊥), and it is also what keeps the
  -- *real* semantics in step — an application of `λ x:⊥. ⊥` has a ⊥-typed
  -- argument, which can only be ⊥, so the collapsed `⊥ ⊥` still reduces by
  -- `pBot`.
  | botLam :
      ProphecyRed FSig D Θ Γ ē (.val (.lam .bot (.val .bot))) (.val .bot)

  -- (BotVar)  x  ⇝  ⊥   when  x : ⊥ ∈ Γ.
  --
  -- A `⊥`-typed variable can only ever be instantiated by `⊥` (or by another
  -- `⊥`-typed variable), so replacing it by `⊥` is invisible to the real
  -- semantics.  Needed by projection completeness: the network's (p-handle)
  -- builds the continuation `λ x:⊥. handle ℰ[x] with h`, where projecting the
  -- choreography's continuation at a participant absent from the resumed type
  -- gives `λ x:⊥. handle ℰ'[⊥] with h` (the variable projects to `⊥`).  No
  -- other rule rewrites a variable.
  | botVar (i : Nat) (hΓ : Γ[i]? = some .bot) :
      ProphecyRed FSig D Θ Γ ē (.val (.var i)) (.val .bot)

  -- (MuUnfold)  μk:t. &_q{…}  ⇝  &_q{…}[1 := ⊥][0 := λ_:⊥. μk:t. &_q{…}]
  --
  -- An outside observer's handler (branch `handler-muoffer`) anticipates its own
  -- unrolling: after the choreography's (handle) step, the observer's projection is the
  -- effect clause with the continuation substituted, i.e. the unrolled offer.  Only for
  -- an offer body, so the unrolled term still waits for the same selection: the real
  -- `muOffer` step and `offer` after unrolling land on the same term.
  | muUnfold (t : Ty) (q : PName) (brs : List (BrLabel × Proc)) :
      ProphecyRed FSig D Θ Γ ē (.mu t (.offer q brs))
        (Network.substProc 0 (.lam .bot (Network.shiftProc 0 1 (.mu t (.offer q brs))))
          (Network.substProc 1 .bot (.offer q brs)))

-- A prophecy step under a well-typed degenerate context.  The context typing
-- fixes the type and effect row at the hole, which is what the `commute` side
-- condition is stated against; `hP` records that the redex itself is well-typed
-- there, so preservation is a local argument plus context re-assembly.
inductive ProphecyProcRed (FSig : List Network.EffSig) (D : List Network.ProcDef)
    (Θ : Network.PCtx) (Γ : Network.TyCtx) (τ : Ty) (ē : List Effect) : Proc → Proc → Prop where
  | step (P P' : Proc) (O : DegenerateCtx) (τ₁ : Ty) (ē₁ : List Effect)
      (hCtx : TypedDegenerateCtx FSig D Θ Γ O τ₁ ē₁ τ ē)
      (hP : Network.TypedN FSig D Θ (O.tyCtx ++ Γ) P τ₁ ē₁)
      (hStep : ProphecyRed FSig D Θ (O.tyCtx ++ Γ) ē₁ P P') :
      ProphecyProcRed FSig D Θ Γ τ ē (O.fill P) (O.fill P')
  -- Branch `handler-tight`: change type annotations anywhere, keeping the typing at
  -- the ambient `τ | ē`.  Needed for re-tightening a handler's continuation annotation
  -- at a process sharing an effect with the erased one: real steps copy that
  -- annotation (under the (p-handle) continuation λ, into an unrolled `fix`), so a
  -- root rule would not commute with them.  Erasure-equal terms step in lockstep
  -- (`Network.ProcStep.erase_lockstep`).
  | retype (P P' : Proc)
      (hP : Network.TypedN FSig D Θ Γ P τ ē)
      (hP' : Network.TypedN FSig D Θ Γ P' τ ē)
      (hE : Network.eraseProc P = Network.eraseProc P') :
      ProphecyProcRed FSig D Θ Γ τ ē P P'

inductive ProphecyProcRedStar (FSig : List Network.EffSig) (D : List Network.ProcDef)
    (Θ : Network.PCtx) (Γ : Network.TyCtx) (τ : Ty) (ē : List Effect) : Proc → Proc → Prop where
  | refl (P : Proc) :
      ProphecyProcRedStar FSig D Θ Γ τ ē P P
  | trans (P P' P'' : Proc) (hStep : ProphecyProcRed FSig D Θ Γ τ ē P P')
      (hStar : ProphecyProcRedStar FSig D Θ Γ τ ē P' P'') :
      ProphecyProcRedStar FSig D Θ Γ τ ē P P''

inductive ProphecyStep (FSig : List Network.EffSig) (D : List Network.ProcDef)
    (Θ : Network.PCtx) : Network.Network → Network.Network → Prop where
  | step (p : PName) (Q Q' : Proc) (N : Network.Network) (τ : Ty) (ē : List Effect)
      (hLookup : Finmap.lookup p N = some Q)
      (hStep : ProphecyProcRed FSig D Θ [] τ ē Q Q') :
      ProphecyStep FSig D Θ N (Finmap.insert p Q' N)

end Choreff.Prophecy

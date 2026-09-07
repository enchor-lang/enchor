import Choreff.Network.Properties
import Choreff.Prophecy.Defs

-- Structural algebra for prophecy contexts.
--
-- `DegenerateCtx`/`DegenerateHdlCtx` (Prophecy/Defs.lean) are one-hole contexts
-- over `Proc`.  This file gives them the three operations every prophecy proof
-- in the appendix needs:
--
--   * composition (`comp`), so a `ProphecyProcRed` step can be re-plugged under
--     an outer context — the congruence rule the handwritten proofs use
--     silently whenever they say "by taking 𝒞 = …";
--   * `depth`, the number of binders on the path to the hole, together with
--     `subst`/`shift`, which push a de Bruijn substitution through a context.
--     In the appendix these are the "if x = x₁ … otherwise" splits at every
--     binder case; under de Bruijn they collapse into `depth` bookkeeping.
--
-- Also collects the missing closure properties of `ProphecyProcRedStar`.

namespace Choreff.Network

-- ─── Substitution for `Frame`/`EvalCtx` ──────────────────────────────────────
-- The `substProc` counterparts of `shiftFrame`/`shiftEvalCtx`
-- (Network/Semantics.lean).  An `EvalCtx` never binds around its hole, so the
-- index is unchanged as substitution descends into it.

def Frame.subst (i : Nat) (v : Val) : Frame → Frame
  | .appL P2   => .appL (substProc i v P2)
  | .appR w    => .appR (substVal i v w)
  | .ite pt pe => .ite (substProc i v pt) (substProc i v pe)
  | .handle h  => .handle (substHandler i v h)

def substEvalCtx (i : Nat) (v : Val) (ctx : EvalCtx) : EvalCtx :=
  ctx.map (Frame.subst i v)

theorem substProc_frame_fill (i : Nat) (v : Val) (f : Frame) (P : Proc) :
    substProc i v (f.fill P) = (f.subst i v).fill (substProc i v P) := by
  cases f <;> simp [Frame.fill, Frame.subst, substProc]

theorem substProc_evalCtx_fill (i : Nat) (v : Val) (ctx : EvalCtx) (P : Proc) :
    substProc i v (ctx.fill P) = (substEvalCtx i v ctx).fill (substProc i v P) := by
  induction ctx generalizing P with
  | nil => rfl
  | cons f rest ih =>
      simp only [EvalCtx.fill, substEvalCtx, List.map_cons, List.foldl_cons]
      rw [← substProc_frame_fill]
      exact ih (f.fill P)

theorem substBrs_append (i : Nat) (v : Val) :
    ∀ bs as : List (BrLabel × Proc),
      substBrs i v (bs ++ as) = substBrs i v bs ++ substBrs i v as
  | [], _ => rfl
  | (l, b) :: rest, as => by simp [substBrs, substBrs_append i v rest as]

theorem shiftBrs_append (c d : Nat) :
    ∀ bs as : List (BrLabel × Proc),
      shiftBrs c d (bs ++ as) = shiftBrs c d bs ++ shiftBrs c d as
  | [], _ => rfl
  | (l, b) :: rest, as => by simp [shiftBrs, shiftBrs_append c d rest as]

theorem EvalCtx.boundHandlers_substEvalCtx (i : Nat) (v : Val) (ctx : EvalCtx) :
    (substEvalCtx i v ctx).boundHandlers = ctx.boundHandlers := by
  induction ctx with
  | nil => rfl
  | cons f rest ih =>
      cases f <;>
        simp [substEvalCtx, EvalCtx.boundHandlers, Frame.subst, Handler.eff] at ih ⊢ <;>
        first
          | exact ih
          | (cases ‹Handler›; simp [substHandler]; exact ih)

end Choreff.Network

namespace Choreff.Prophecy

open Network (Proc Val Ty Frame Handler substProc substVal substHandler substBrs
  shiftProc shiftVal shiftHandler shiftBrs)

-- ─── Composition ─────────────────────────────────────────────────────────────

mutual

def DegenerateCtx.comp : DegenerateCtx → DegenerateCtx → DegenerateCtx
  | .hole,             C2 => C2
  | .frame F C,        C2 => .frame F (C.comp C2)
  | .degFrame df C,    C2 => .degFrame df (C.comp C2)
  | .offer p bs l C as, C2 => .offer p bs l (C.comp C2) as
  | .lam t C,          C2 => .lam t (C.comp C2)
  | .appR P' C,        C2 => .appR P' (C.comp C2)
  | .ifThen P' C P2,   C2 => .ifThen P' (C.comp C2) P2
  | .ifElse P' P1 C,   C2 => .ifElse P' P1 (C.comp C2)
  | .handle P' hc,     C2 => .handle P' (hc.comp C2)
  | .fix tf t C,       C2 => .fix tf t (C.comp C2)

def DegenerateHdlCtx.comp : DegenerateHdlCtx → DegenerateCtx → DegenerateHdlCtx
  | .handler e tx tk C tr Pr, C2 => .handler e tx tk (C.comp C2) tr Pr
  | .return_ e tx tk Pe tr C, C2 => .return_ e tx tk Pe tr (C.comp C2)

end

mutual

theorem DegenerateCtx.fill_comp : ∀ (C1 C2 : DegenerateCtx) (P : Proc),
    (C1.comp C2).fill P = C1.fill (C2.fill P)
  | .hole,            C2, P => rfl
  | .frame F C,       C2, P => by
      simp [DegenerateCtx.comp, DegenerateCtx.fill, DegenerateCtx.fill_comp C C2 P]
  | .degFrame df C,   C2, P => by
      simp [DegenerateCtx.comp, DegenerateCtx.fill, DegenerateCtx.fill_comp C C2 P]
  | .offer p bs l C as, C2, P => by
      simp [DegenerateCtx.comp, DegenerateCtx.fill, DegenerateCtx.fill_comp C C2 P]
  | .lam t C,         C2, P => by
      simp [DegenerateCtx.comp, DegenerateCtx.fill, DegenerateCtx.fill_comp C C2 P]
  | .appR P' C,       C2, P => by
      simp [DegenerateCtx.comp, DegenerateCtx.fill, DegenerateCtx.fill_comp C C2 P]
  | .ifThen P' C P2,  C2, P => by
      simp [DegenerateCtx.comp, DegenerateCtx.fill, DegenerateCtx.fill_comp C C2 P]
  | .ifElse P' P1 C,  C2, P => by
      simp [DegenerateCtx.comp, DegenerateCtx.fill, DegenerateCtx.fill_comp C C2 P]
  | .handle P' hc,    C2, P => by
      simp [DegenerateCtx.comp, DegenerateCtx.fill, DegenerateHdlCtx.fill_comp hc C2 P]
  | .fix tf t C,      C2, P => by
      simp [DegenerateCtx.comp, DegenerateCtx.fill, DegenerateCtx.fill_comp C C2 P]

theorem DegenerateHdlCtx.fill_comp : ∀ (H1 : DegenerateHdlCtx) (C2 : DegenerateCtx) (P : Proc),
    (H1.comp C2).fill P = H1.fill (C2.fill P)
  | .handler e tx tk C tr Pr, C2, P => by
      simp [DegenerateHdlCtx.comp, DegenerateHdlCtx.fill, DegenerateCtx.fill_comp C C2 P]
  | .return_ e tx tk Pe tr C, C2, P => by
      simp [DegenerateHdlCtx.comp, DegenerateHdlCtx.fill, DegenerateCtx.fill_comp C C2 P]

end

-- ─── Congruence and closure properties ───────────────────────────────────────

variable {FSig : List Network.EffSig} {D : List Network.ProcDef}

-- A prophecy step stays a prophecy step under any surrounding degenerate
-- context: the appendix's ubiquitous "by taking 𝒞 = …" move.
theorem ProphecyProcRed.under (O : DegenerateCtx) {P P' : Proc}
    (h : ProphecyProcRed FSig D P P') :
    ProphecyProcRed FSig D (O.fill P) (O.fill P') := by
  cases h with
  | step R R' O' hStep =>
      have hstep := ProphecyProcRed.step (FSig := FSig) (D := D) R R' (O.comp O') hStep
      rwa [DegenerateCtx.fill_comp, DegenerateCtx.fill_comp] at hstep

theorem ProphecyProcRedStar.single {P P' : Proc} (h : ProphecyProcRed FSig D P P') :
    ProphecyProcRedStar FSig D P P' :=
  .trans P P' P' h (.refl P')

theorem ProphecyProcRedStar.append {P P' P'' : Proc}
    (h1 : ProphecyProcRedStar FSig D P P') (h2 : ProphecyProcRedStar FSig D P' P'') :
    ProphecyProcRedStar FSig D P P'' := by
  induction h1 with
  | refl _ => exact h2
  | trans A B C hStep _ ih => exact .trans A B P'' hStep (ih h2)

theorem ProphecyProcRedStar.under (O : DegenerateCtx) {P P' : Proc}
    (h : ProphecyProcRedStar FSig D P P') :
    ProphecyProcRedStar FSig D (O.fill P) (O.fill P') := by
  induction h with
  | refl A => exact .refl _
  | trans A B C hStep _ ih => exact .trans _ _ _ (hStep.under O) ih

-- ─── Binder depth ────────────────────────────────────────────────────────────
--
-- `depth C` = how many binders sit between the root of `C` and its hole.  This
-- is what replaces the appendix's per-binder "x = x₁ / x = k / neither" case
-- splits: a substitution reaching the hole has simply had its index raised by
-- `depth C`.

mutual

def DegenerateCtx.depth : DegenerateCtx → Nat
  | .hole            => 0
  | .frame _ C       => C.depth                       -- no `Frame` binds at its hole
  | .degFrame df C   => df.binderCount + C.depth
  | .offer _ _ _ C _ => C.depth
  | .lam _ C         => 1 + C.depth
  | .appR _ C        => C.depth
  | .ifThen _ C _    => C.depth
  | .ifElse _ _ C    => C.depth
  | .handle _ hc     => hc.depth
  | .fix _ _ C       => 2 + C.depth                   -- μ f. λ x. •

def DegenerateHdlCtx.depth : DegenerateHdlCtx → Nat
  | .handler _ _ _ C _ _ => 2 + C.depth               -- effect clause binds x, k
  | .return_ _ _ _ _ _ C => 1 + C.depth               -- return clause binds x

end

-- ─── Pushing a substitution through a context ────────────────────────────────

def DegenerateFrame.subst (i : Nat) (v : Val) : DegenerateFrame → DegenerateFrame
  | .select p l  => .select p l
  | .offer p l   => .offer p l
  | .lamapp t P' => .lamapp t (substProc i v P')

mutual

def DegenerateCtx.subst (i : Nat) (v : Val) : DegenerateCtx → DegenerateCtx
  | .hole            => .hole
  | .frame F C       => .frame (F.subst i v) (C.subst i v)
  | .degFrame df C   => .degFrame (df.subst i v) (C.subst (i + df.binderCount) v)
  | .offer p bs l C as => .offer p (substBrs i v bs) l (C.subst i v) (substBrs i v as)
  | .lam t C         => .lam t (C.subst (i + 1) v)
  | .appR P' C       => .appR (substProc i v P') (C.subst i v)
  | .ifThen P' C P2  => .ifThen (substProc i v P') (C.subst i v) (substProc i v P2)
  | .ifElse P' P1 C  => .ifElse (substProc i v P') (substProc i v P1) (C.subst i v)
  | .handle P' hc    => .handle (substProc i v P') (hc.subst i v)
  | .fix tf t C      => .fix tf t (C.subst (i + 2) v)

def DegenerateHdlCtx.subst (i : Nat) (v : Val) : DegenerateHdlCtx → DegenerateHdlCtx
  | .handler e tx tk C tr Pr => .handler e tx tk (C.subst (i + 2) v) tr (substProc (i + 1) v Pr)
  | .return_ e tx tk Pe tr C => .return_ e tx tk (substProc (i + 2) v Pe) tr (C.subst (i + 1) v)

end

theorem DegenerateFrame.subst_fill (i : Nat) (v : Val) (df : DegenerateFrame) (P : Proc) :
    substProc i v (df.fill P)
      = (df.subst i v).fill (substProc (i + df.binderCount) v P) := by
  cases df <;>
    simp [DegenerateFrame.fill, DegenerateFrame.subst, DegenerateFrame.binderCount,
          substProc, substVal, substBrs]

mutual

theorem DegenerateCtx.subst_fill : ∀ (i : Nat) (v : Val) (C : DegenerateCtx) (P : Proc),
    substProc i v (C.fill P) = (C.subst i v).fill (substProc (i + C.depth) v P)
  | i, v, .hole, P => by simp [DegenerateCtx.fill, DegenerateCtx.subst, DegenerateCtx.depth]
  | i, v, .frame F C, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.subst, DegenerateCtx.depth]
      rw [Network.substProc_frame_fill, DegenerateCtx.subst_fill i v C P]
  | i, v, .degFrame df C, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.subst, DegenerateCtx.depth, ← Nat.add_assoc]
      rw [DegenerateFrame.subst_fill, DegenerateCtx.subst_fill (i + df.binderCount) v C P]
  | i, v, .offer p bs l C as, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.subst, DegenerateCtx.depth,
        substProc, Network.substBrs_append, substBrs]
      rw [DegenerateCtx.subst_fill i v C P]
  | i, v, .lam t C, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.subst, DegenerateCtx.depth,
        substProc, substVal, ← Nat.add_assoc]
      rw [DegenerateCtx.subst_fill (i + 1) v C P]
  | i, v, .appR P' C, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.subst, DegenerateCtx.depth, substProc]
      rw [DegenerateCtx.subst_fill i v C P]
  | i, v, .ifThen P' C P2, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.subst, DegenerateCtx.depth, substProc]
      rw [DegenerateCtx.subst_fill i v C P]
  | i, v, .ifElse P' P1 C, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.subst, DegenerateCtx.depth, substProc]
      rw [DegenerateCtx.subst_fill i v C P]
  | i, v, .handle P' hc, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.subst, DegenerateCtx.depth, substProc]
      rw [DegenerateHdlCtx.subst_fill i v hc P]
  | i, v, .fix tf t C, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.subst, DegenerateCtx.depth,
        substProc, substVal, ← Nat.add_assoc]
      rw [DegenerateCtx.subst_fill (i + 2) v C P]

theorem DegenerateHdlCtx.subst_fill : ∀ (i : Nat) (v : Val) (H : DegenerateHdlCtx) (P : Proc),
    Network.substHandler i v (H.fill P) = (H.subst i v).fill (substProc (i + H.depth) v P)
  | i, v, .handler e tx tk C tr Pr, P => by
      simp only [DegenerateHdlCtx.fill, DegenerateHdlCtx.subst, DegenerateHdlCtx.depth,
        substHandler, ← Nat.add_assoc]
      rw [DegenerateCtx.subst_fill (i + 2) v C P]
  | i, v, .return_ e tx tk Pe tr C, P => by
      simp only [DegenerateHdlCtx.fill, DegenerateHdlCtx.subst, DegenerateHdlCtx.depth,
        substHandler, ← Nat.add_assoc]
      rw [DegenerateCtx.subst_fill (i + 1) v C P]

end

-- ─── Pushing a shift through a context ───────────────────────────────────────
--
-- Same shape as `subst`, with `shiftProc`/`shiftFrame` in place of `substProc`.
-- Needed for `sub_prophecy`: `substProc i v P` inserts `shiftVal 0 i v` under
-- the binders it crosses, so a prophecy step on `v` must survive shifting.

def DegenerateFrame.shift (c d : Nat) : DegenerateFrame → DegenerateFrame
  | .select p l  => .select p l
  | .offer p l   => .offer p l
  | .lamapp t P' => .lamapp t (shiftProc c d P')

mutual

def DegenerateCtx.shift (c d : Nat) : DegenerateCtx → DegenerateCtx
  | .hole            => .hole
  | .frame F C       => .frame (Network.shiftFrame c d F) (C.shift c d)
  | .degFrame df C   => .degFrame (df.shift c d) (C.shift (c + df.binderCount) d)
  | .offer p bs l C as => .offer p (shiftBrs c d bs) l (C.shift c d) (shiftBrs c d as)
  | .lam t C         => .lam t (C.shift (c + 1) d)
  | .appR P' C       => .appR (shiftProc c d P') (C.shift c d)
  | .ifThen P' C P2  => .ifThen (shiftProc c d P') (C.shift c d) (shiftProc c d P2)
  | .ifElse P' P1 C  => .ifElse (shiftProc c d P') (shiftProc c d P1) (C.shift c d)
  | .handle P' hc    => .handle (shiftProc c d P') (hc.shift c d)
  | .fix tf t C      => .fix tf t (C.shift (c + 2) d)

def DegenerateHdlCtx.shift (c d : Nat) : DegenerateHdlCtx → DegenerateHdlCtx
  | .handler e tx tk C tr Pr => .handler e tx tk (C.shift (c + 2) d) tr (shiftProc (c + 1) d Pr)
  | .return_ e tx tk Pe tr C => .return_ e tx tk (shiftProc (c + 2) d Pe) tr (C.shift (c + 1) d)

end

theorem DegenerateFrame.shift_fill (c d : Nat) (df : DegenerateFrame) (P : Proc) :
    shiftProc c d (df.fill P)
      = (df.shift c d).fill (shiftProc (c + df.binderCount) d P) := by
  cases df <;>
    simp [DegenerateFrame.fill, DegenerateFrame.shift, DegenerateFrame.binderCount,
          shiftProc, shiftVal, shiftBrs]

mutual

theorem DegenerateCtx.shift_fill : ∀ (c d : Nat) (C : DegenerateCtx) (P : Proc),
    shiftProc c d (C.fill P) = (C.shift c d).fill (shiftProc (c + C.depth) d P)
  | c, d, .hole, P => by simp [DegenerateCtx.fill, DegenerateCtx.shift, DegenerateCtx.depth]
  | c, d, .frame F C, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.shift, DegenerateCtx.depth]
      rw [Network.shiftProc_frame_fill, DegenerateCtx.shift_fill c d C P]
  | c, d, .degFrame df C, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.shift, DegenerateCtx.depth, ← Nat.add_assoc]
      rw [DegenerateFrame.shift_fill, DegenerateCtx.shift_fill (c + df.binderCount) d C P]
  | c, d, .offer p bs l C as, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.shift, DegenerateCtx.depth,
        shiftProc, Network.shiftBrs_append, shiftBrs]
      rw [DegenerateCtx.shift_fill c d C P]
  | c, d, .lam t C, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.shift, DegenerateCtx.depth,
        shiftProc, shiftVal, ← Nat.add_assoc]
      rw [DegenerateCtx.shift_fill (c + 1) d C P]
  | c, d, .appR P' C, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.shift, DegenerateCtx.depth, shiftProc]
      rw [DegenerateCtx.shift_fill c d C P]
  | c, d, .ifThen P' C P2, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.shift, DegenerateCtx.depth, shiftProc]
      rw [DegenerateCtx.shift_fill c d C P]
  | c, d, .ifElse P' P1 C, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.shift, DegenerateCtx.depth, shiftProc]
      rw [DegenerateCtx.shift_fill c d C P]
  | c, d, .handle P' hc, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.shift, DegenerateCtx.depth, shiftProc]
      rw [DegenerateHdlCtx.shift_fill c d hc P]
  | c, d, .fix tf t C, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.shift, DegenerateCtx.depth,
        shiftProc, shiftVal, ← Nat.add_assoc]
      rw [DegenerateCtx.shift_fill (c + 2) d C P]

theorem DegenerateHdlCtx.shift_fill : ∀ (c d : Nat) (H : DegenerateHdlCtx) (P : Proc),
    shiftHandler c d (H.fill P) = (H.shift c d).fill (shiftProc (c + H.depth) d P)
  | c, d, .handler e tx tk C tr Pr, P => by
      simp only [DegenerateHdlCtx.fill, DegenerateHdlCtx.shift, DegenerateHdlCtx.depth,
        shiftHandler, ← Nat.add_assoc]
      rw [DegenerateCtx.shift_fill (c + 2) d C P]
  | c, d, .return_ e tx tk Pe tr C, P => by
      simp only [DegenerateHdlCtx.fill, DegenerateHdlCtx.shift, DegenerateHdlCtx.depth,
        shiftHandler, ← Nat.add_assoc]
      rw [DegenerateCtx.shift_fill (c + 1) d C P]

end

theorem DegenerateFrame.binderCount_shift (c d : Nat) (df : DegenerateFrame) :
    (df.shift c d).binderCount = df.binderCount := by
  cases df <;> rfl

theorem DegenerateFrame.binderCount_subst (i : Nat) (v : Val) (df : DegenerateFrame) :
    (df.subst i v).binderCount = df.binderCount := by
  cases df <;> rfl

-- Shifting touches only de Bruijn indices, never process names, so the
-- `Commute2` side condition is invariant under it.
theorem DegenerateFrame.pn_shift (Γ : Network.TyCtx) (c d : Nat) (df : DegenerateFrame) :
    (df.shift c d).pn Γ = df.pn Γ := by
  cases df <;> simp [DegenerateFrame.shift, DegenerateFrame.pn, Network.pnProc_shift]

end Choreff.Prophecy

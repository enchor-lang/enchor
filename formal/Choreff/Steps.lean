import Choreff.Choreo.Properties
import Choreff.Projection.Properties
import Choreff.Prophecy

namespace Choreff

open Choreo (pnTy pnChoreo pnCHandler pnVal AnsCtx Frame EvalCtx TypedEC TypedC PCtx CEffSig CProcDef TyCtx Ty Val Choreo CHandler ChoreoRed ChoreoNormRed ChoreoCommuteRed IsChoreoCommuteStep ChoreoStep Steppable SteppableAll CLabel shiftFrame shiftAnsCtx shiftEvalCtx shiftCHandler shiftChoreo)
open Network  (Proc Handler ProcRed ProcStep PLabel substProc substVal substBrs substPNamesProc substHandler NetStep NetStepSilent_Star)
open Projection (ProphecyRed ProphecyProcRed ProphecyProcRed_Refl ProphecyStep DegenerateCtx DegenerateHdlCtx DegenerateFrame)

-- ─── Definitions ─────────────────────────────────────────────────────────────

def pnLbl : CLabel → Finset PName
  | .norm => ∅
  | .com p q => {p, q}
  | .sel p q _ => {p, q}
  | .parts ps => ps

def normalForm (F : List CEffSig) (D : List CProcDef) (Γ : TyCtx) (M : Choreo) : Prop :=
  ∀ (ctx: EvalCtx) (Δ: Choreo),
    M = ctx.fill Δ →
    -- Δ is not a (commute) or (app) redex
    ¬ (∃ M', Choreo.ChoreoRed F D Γ Δ .norm M')

def maximalCtx (M : Choreo) (Γ : TyCtx) (ctx : EvalCtx) (p : PName) (M' : Choreo) : Prop :=
  M = ctx.fill M' ∧
  p ∈ pnChoreo Γ M' ∧
  ¬ (∃ (f: Frame) (M'': Choreo), M' = f.fill M'')
  ∧ ¬ (∃ (a: AnsCtx) (M'': Choreo), M' = a.fill M'' ∧ p ∉ a.pn Γ)

def commuteNormalForm (M : Choreo) (Γ : TyCtx) (p : PName) : Prop :=
  ∀ (ctx: EvalCtx) (M': Choreo),
    maximalCtx M Γ ctx p M' →
    ∃ (as: List AnsCtx) (fs: List Frame),
    -- ctx = as[fs]
    ctx = as.foldr (fun a acc => .ans a acc) (fs.foldr (fun f acc => .frame f acc) .nil)

inductive redexAt (F: List CEffSig) (D: List CProcDef) (Γ : TyCtx) (p : PName) : Choreo → Prop where
  | norm (Δ : Choreo) (Δ' : Choreo) (hRed : ChoreoRed F D Γ Δ .norm Δ')
    : redexAt F D Γ p Δ
  | step (Δ : Choreo) (Δ' : Choreo) (lbl: CLabel) (hRed : ChoreoRed F D Γ Δ lbl Δ') (hp : p ∈ pnLbl lbl)
    : redexAt F D Γ p Δ
  -- | recv (q : PName) (M: Choreo) (hpq: p ≠ q)
  --   : redexAt F D Γ p (.app (.val (.com q p)) M)
  | ite (p' : PName) (M M1 M2: Choreo) (hp : p ∈ (pnChoreo Γ M1 ∪ pnChoreo Γ M2) \ pnChoreo Γ M)
    : redexAt F D Γ p (.ite p' M M1 M2)
  | handle (M: Choreo) (H: CHandler) (hp : p ∈ pnCHandler Γ H \ H.eff.params.toFinset)
    : redexAt F D Γ p (.handle M H)
  -- (∃ (Δ' : Choreo), ChoreoNormRed F D Γ Δ Δ')
  -- ∨ ∃ (Δ' : Choreo) (ps: Finset PName), ChoreoRed F D Γ Δ (.parts ps) Δ' ∧ p ∈ ps
  -- ∨ ∃ (q: PName) (M: Choreo), Δ = .app (.val (.com q p)) M                -- Might not need this case; could be deleted later
  -- ∨ ∃ (M M1 M2: Choreo), Δ = .ite M M1 M2 ∧ p ∈ (pnChoreo Γ M1 ∪ pnChoreo Γ M2) \ pnChoreo Γ M
  -- ∨ ∃ (M: Choreo) (H: CHandler), Δ = .handle M H ∧ p ∈ pnCHandler Γ H \ pnChoreo Γ M


-- --- Auxiliary helpers ───────────────────────────────────────────────────────

-- Accumulated shift of a frame after bubbling it outward through a list of AnsCtxs.
-- Each AnsCtx a_i in as_ shifts by a_i.binderCount (for the let-binder it introduces).
private def shiftFrameThroughAnss (f : Frame) (as_ : List AnsCtx) : Frame :=
  as_.foldl (fun f' a => shiftFrame 0 a.binderCount f') f

-- Build an A*[F*] eval context: answering contexts outermost, frames innermost.
private def mkAFCtx (as_ : List AnsCtx) (fs : List Frame) : EvalCtx :=
  as_.foldr (fun a acc => EvalCtx.ans a acc) (fs.foldr (fun f acc => EvalCtx.frame f acc) EvalCtx.nil)

-- (EvalCtx.ans a .nil).boundVariables = a.binders
private lemma boundVars_ans_nil (a : AnsCtx) :
    (EvalCtx.ans a EvalCtx.nil).boundVariables = a.binders := by
  cases a <;> simp [EvalCtx.boundVariables, AnsCtx.binders]

-- Fill distributes over context composition for AnsCtx lists:
--   (as_.foldr .ans .nil).fill (ctx_inner.fill N) = (as_.foldr .ans ctx_inner).fill N
private lemma lem_ans_fill_compose (as_ : List AnsCtx) (ctx_inner : EvalCtx) (N : Choreo) :
    (as_.foldr (fun a acc => EvalCtx.ans a acc) EvalCtx.nil).fill (ctx_inner.fill N) =
    (as_.foldr (fun a acc => EvalCtx.ans a acc) ctx_inner).fill N := by
  induction as_ with
  | nil => simp [EvalCtx.fill]
  | cons a as' ih =>
    simp only [List.foldr, EvalCtx.fill, ih]

-- Congruence: lift a commute reduction under a single frame.
private lemma ChoreoCommuteRed.under_frame
    {D : List CProcDef} {Γ : TyCtx} {m m' : Choreo} (f : Frame)
    (h : ChoreoCommuteRed D Γ m m') :
    ChoreoCommuteRed D Γ (f.fill m) (f.fill m') := by
  have h1 : ChoreoCommuteRed D ([] ++ Γ) m m' := by simpa using h
  have h2 := ChoreoCommuteRed.lift Γ (EvalCtx.frame f EvalCtx.nil) m m' h1
  simpa [EvalCtx.fill, EvalCtx.boundVariables] using h2

-- Congruence: lift a commute reduction under a single AnsCtx.
private lemma ChoreoCommuteRed.under_ans
    {D : List CProcDef} {Γ : TyCtx} {m m' : Choreo} (a : AnsCtx)
    (h : ChoreoCommuteRed D (a.binders ++ Γ) m m') :
    ChoreoCommuteRed D Γ (a.fill m) (a.fill m') := by
  have heq := boundVars_ans_nil a
  have h1 : ChoreoCommuteRed D ((EvalCtx.ans a EvalCtx.nil).boundVariables ++ Γ) m m' := heq ▸ h
  have h2 := ChoreoCommuteRed.lift Γ (EvalCtx.ans a EvalCtx.nil) m m' h1
  simpa [EvalCtx.fill] using h2

-- Helper: from Steppable through mkAFCtx, derive Steppable through the AnsCtx-only part.
private lemma steppable_mkAFCtx_to_ans
    (q : PName) (Γ : TyCtx) (as_ : List AnsCtx) (fs : List Frame) :
    Steppable q Γ (mkAFCtx as_ fs) →
    Steppable q Γ (as_.foldr (fun a acc => EvalCtx.ans a acc) EvalCtx.nil) := by
  induction as_ generalizing Γ with
  | nil => intro _; exact Steppable.hole q Γ
  | cons a as' ih =>
    simp only [mkAFCtx, List.foldr]
    intro hSt
    have hqa : q ∉ a.pn Γ := by cases hSt; assumption
    have hSt_inner : Steppable q (a.binders ++ Γ) (mkAFCtx as' fs) := by cases hSt; assumption
    exact Steppable.ans q Γ a _ hqa (ih (a.binders ++ Γ) hSt_inner)

-- Helper: AnsCtx-only Steppable implies Steppable through any mkAFCtx (frames never block).
private lemma steppable_ans_to_mkAFCtx
    (q : PName) (Γ : TyCtx) (as_ : List AnsCtx) (fs : List Frame) :
    Steppable q Γ (as_.foldr (fun a acc => EvalCtx.ans a acc) EvalCtx.nil) →
    Steppable q Γ (mkAFCtx as_ fs) := by
  induction as_ generalizing Γ with
  | nil =>
    intro _
    simp only [mkAFCtx, List.foldr]
    induction fs with
    | nil => exact Steppable.hole q Γ
    | cons f₀ fs₀ ih₀ => exact Steppable.frame q Γ f₀ _ ih₀
  | cons a as' ih =>
    simp only [mkAFCtx, List.foldr]
    intro hSt
    have hqa : q ∉ a.pn Γ := by cases hSt; assumption
    have hSt_inner : Steppable q (a.binders ++ Γ)
        (as'.foldr (fun a acc => EvalCtx.ans a acc) EvalCtx.nil) := by cases hSt; assumption
    exact Steppable.ans q Γ a _ hqa (ih (a.binders ++ Γ) hSt_inner)

-- lem_bubble_frame_through_ans_ctxs:
-- Bubble frame f outward past answering-context list as_:
--   f[as_[M]] →*_commute as_[(shiftFrameThroughAnss f as_)[M]]
-- Requires q steppable through as_ and q ∈ pnChoreo Γ (as_[M]).
-- For handle frames, the commute condition is proved from q ∈ pnChoreo (a.binders++Γ) M'
-- (derived from hqM and q ∉ a.pn Γ) together with q ∉ a.pn Γ.
private lemma lem_bubble_frame_through_ans_ctxs
    (D : List CProcDef) (q : PName) (f : Frame) (as_ : List AnsCtx) (M : Choreo) :
    ∀ (Γ : TyCtx),
    Steppable q Γ (as_.foldr (fun a acc => EvalCtx.ans a acc) EvalCtx.nil) →
    q ∈ pnChoreo Γ ((as_.foldr (fun a acc => EvalCtx.ans a acc) EvalCtx.nil).fill M) →
    ChoreoCommuteRed D Γ
      (f.fill ((as_.foldr (fun a acc => EvalCtx.ans a acc) EvalCtx.nil).fill M))
      ((as_.foldr (fun a acc => EvalCtx.ans a acc) EvalCtx.nil).fill
        ((shiftFrameThroughAnss f as_).fill M)) := by
  induction as_ generalizing f with
  | nil =>
    intro Γ _hSt _hqM
    simp [shiftFrameThroughAnss, EvalCtx.fill]
    exact ChoreoCommuteRed.base _ _
  | cons a as' ih =>
    intro Γ hSt hqM
    simp only [List.foldr, EvalCtx.fill, shiftFrameThroughAnss, List.foldl]
    let f' := shiftFrame 0 a.binderCount f
    let M' := (as'.foldr (fun a acc => EvalCtx.ans a acc) EvalCtx.nil).fill M
    -- Decompose hSt
    have hqa : q ∉ a.pn Γ := by cases hSt; assumption
    have hSt' : Steppable q (a.binders ++ Γ)
        (as'.foldr (fun a acc => EvalCtx.ans a acc) EvalCtx.nil) := by cases hSt; assumption
    -- q ∈ pnChoreo (a.binders ++ Γ) M': since q ∉ a.pn Γ, q must come from M', not a's own pn
    have hqM' : q ∈ pnChoreo (a.binders ++ Γ) M' := by
      cases a with
      | letA ty m1 =>
        simp only [List.foldr, EvalCtx.fill, AnsCtx.fill, AnsCtx.pn,
                   pnChoreo, Finset.mem_union] at hqM hqa
        rcases hqM with ((h | h) | h)
        · exact absurd (Or.inl h) hqa
        · exact absurd (Or.inr h) hqa
        · exact h
      | selA p' q' l' =>
        simp only [List.foldr, EvalCtx.fill, AnsCtx.fill, AnsCtx.pn,
                   pnChoreo, Finset.mem_union,
                   Finset.mem_insert, Finset.mem_singleton] at hqM hqa
        rcases hqM with ((rfl | rfl) | h)
        · exact absurd (Or.inl rfl) hqa
        · exact absurd (Or.inr rfl) hqa
        · exact h
    -- Step 1: top-level commute  f[a[M']] →_commute a[f'[M']]
    -- For handle f: commute condition holds since q ∈ pnChoreo (a.binders++Γ) M' and q ∉ a.pn Γ.
    have hstep : IsChoreoCommuteStep Γ (f.fill (a.fill M')) (a.fill (f'.fill M')) :=
      ⟨f, a, M', rfl, rfl, by
        by_cases hHandle : ∃ H, f = Frame.handle H
        · right; intro h; exact absurd (h hqM') hqa
        · left; exact hHandle⟩
    have step1 : ChoreoCommuteRed D Γ (f.fill (a.fill M')) (a.fill (f'.fill M')) :=
      ChoreoCommuteRed.step _ _ _ _ hstep (ChoreoCommuteRed.base _ _)
    -- Step 2: lift IH for f' under a.
    -- IH applied at (a.binders ++ Γ) gives ChoreoCommuteRed D (a.binders ++ Γ); under_ans applies.
    have step2 : ChoreoCommuteRed D Γ (a.fill (f'.fill M'))
        (a.fill ((as'.foldr (fun a acc => EvalCtx.ans a acc) EvalCtx.nil).fill
          ((shiftFrameThroughAnss f' as').fill M))) := by
      apply ChoreoCommuteRed.under_ans
      exact ih f' (a.binders ++ Γ) hSt' hqM'
    exact ChoreoCommuteRed.trans _ _ _ _ step1 step2

-- lem_cnf_aux:
-- For any EvalCtx E steppable at q, rearrange E.fill N to (mkAFCtx as_ fs).fill N via commute steps.
-- Requires: q ∈ pnChoreo Γ' N for all Γ' (q appears as a literal in N, context-independent).
private lemma lem_cnf_aux
    (D : List CProcDef) (q : PName) (N : Choreo)
    (hqN : ∀ Γ', q ∈ pnChoreo Γ' N) (E : EvalCtx) :
    ∀ (Γ : TyCtx), Steppable q Γ E →
    ∃ (as_ : List AnsCtx) (fs : List Frame),
      Steppable q Γ (mkAFCtx as_ fs) ∧
      ChoreoCommuteRed D Γ (E.fill N) ((mkAFCtx as_ fs).fill N) := by
  induction E with
  | nil =>
    intro Γ _hStep
    exact ⟨[], [], Steppable.hole q Γ, ChoreoCommuteRed.base _ _⟩
  | frame f rest ih =>
    intro Γ hStep
    have hStep' : Steppable q Γ rest := by cases hStep; assumption
    obtain ⟨as', fs', hSt', hred'⟩ := ih Γ hStep'
    -- Lift hred' under f: f[rest.fill N] →*_commute f[A*'[F*'[N]]]
    have hred_f := ChoreoCommuteRed.under_frame f hred'
    -- Split mkAFCtx as' fs' for the bubble call
    have h_lhs : (mkAFCtx as' fs').fill N =
        (as'.foldr (fun a acc => EvalCtx.ans a acc) EvalCtx.nil).fill
          ((fs'.foldr (fun f' acc => EvalCtx.frame f' acc) EvalCtx.nil).fill N) := by
      unfold mkAFCtx; rw [← lem_ans_fill_compose]
    have h_rhs : (mkAFCtx as' (shiftFrameThroughAnss f as' :: fs')).fill N =
        (as'.foldr (fun a acc => EvalCtx.ans a acc) EvalCtx.nil).fill
          ((shiftFrameThroughAnss f as').fill
            ((fs'.foldr (fun f' acc => EvalCtx.frame f' acc) EvalCtx.nil).fill N)) := by
      unfold mkAFCtx; simp only [List.foldr]
      rw [← lem_ans_fill_compose]; simp only [EvalCtx.fill]
    -- Steppable through ans-only part and pnChoreo witness for the bubble call
    have hSt_ans := steppable_mkAFCtx_to_ans q Γ as' fs' hSt'
    have hqM_bubble : q ∈ pnChoreo Γ
        ((as'.foldr (fun a acc => EvalCtx.ans a acc) EvalCtx.nil).fill
          ((fs'.foldr (fun f' acc => EvalCtx.frame f' acc) EvalCtx.nil).fill N)) := by
      rw [← h_lhs]; exact (Choreo.evalCtx_fill_pn Γ (mkAFCtx as' fs') N).2.2 (hqN _)
    -- Bubble f outward through as': f[A*'[F*'[N]]] →*_commute A*'[(shift^k f)[F*'[N]]]
    have hbubble : ChoreoCommuteRed D Γ
        (f.fill ((mkAFCtx as' fs').fill N))
        ((mkAFCtx as' ((shiftFrameThroughAnss f as') :: fs')).fill N) := by
      rw [h_lhs, h_rhs]
      exact lem_bubble_frame_through_ans_ctxs D q f as' _ Γ hSt_ans hqM_bubble
    exact ⟨as', (shiftFrameThroughAnss f as') :: fs',
      steppable_ans_to_mkAFCtx q Γ as' _ hSt_ans,
      ChoreoCommuteRed.trans _ _ _ _ hred_f hbubble⟩
  | ans a rest ih =>
    intro Γ hStep
    have hqa : q ∉ a.pn Γ := by cases hStep; assumption
    have hStep' : Steppable q (a.binders ++ Γ) rest := by cases hStep; assumption
    obtain ⟨as', fs', hSt', hred'⟩ := ih (a.binders ++ Γ) hStep'
    -- Lift hred' under a: IH gives ChoreoCommuteRed D (a.binders ++ Γ), so under_ans applies directly.
    have hred_a : ChoreoCommuteRed D Γ (a.fill (rest.fill N)) (a.fill ((mkAFCtx as' fs').fill N)) :=
      ChoreoCommuteRed.under_ans a hred'
    have heq : a.fill ((mkAFCtx as' fs').fill N) = (mkAFCtx (a :: as') fs').fill N := by
      simp [mkAFCtx, EvalCtx.fill]
    exact ⟨a :: as', fs', Steppable.ans q Γ a _ hqa hSt', heq ▸ hred_a⟩

-- lem_extract_maxCtx:
-- For any choreography M and process q, extract the maximal steppable prefix context.
-- Returns ctx and N such that M = ctx.fill N, ctx is steppable at q, and N is stuck:
--   no Frame or non-blocking AnsCtx can be peeled from N.
-- Proof: structural recursion on M via mutual block (Choreo is mutually inductive).
-- Frames are always peelable; AnsCtx.selA is peelable only when q ∉ {p', q'}.
mutual
private lemma lem_extract_maxCtx (q : PName) (M : Choreo) (Γ : TyCtx) :
    ∃ ctx N, Steppable q Γ ctx ∧ M = ctx.fill N ∧
      ¬ (∃ (f : Frame) (M'' : Choreo), N = f.fill M'') ∧
      ¬ (∃ (a : AnsCtx) (M'' : Choreo), N = a.fill M'' ∧ q ∉ a.pn (ctx.boundVariables ++ Γ)) := by
  cases M with
  | val v =>
    refine ⟨.nil, .val v, .hole q Γ, rfl, ?_, ?_⟩
    · rintro ⟨f, _, h⟩; cases f <;> simp [Frame.fill] at h
    · rintro ⟨a, _, h, _⟩; cases a <;> simp [AnsCtx.fill] at h
  | app M1 M2 =>
    obtain ⟨ctx1, N1, hSt1, hEq1, hNF1, hNA1⟩ := lem_extract_maxCtx q M1 Γ

    refine ⟨.frame (.appL M2) ctx1, N1, .frame q Γ (.appL M2) ctx1 hSt1, ?_, hNF1, hNA1⟩
    simp only [EvalCtx.fill, Frame.fill]; rw [← hEq1]
  | letIn T M1 M2 =>
    by_cases hq_la : q ∉ (AnsCtx.letA T M1).pn Γ
    · -- (letA T M1) is non-blocking for q: follow q into the body M2
      obtain ⟨ctx2, N2, hSt2, hEq2, hNF2, hNA2⟩ := lem_extract_maxCtx q M2 ([T] ++ Γ)
      refine ⟨.ans (.letA T M1) ctx2, N2, .ans q Γ (.letA T M1) ctx2 hq_la hSt2, ?_, hNF2, ?_⟩
      · simp only [EvalCtx.fill, AnsCtx.fill]; rw [← hEq2]
      · simp [EvalCtx.boundVariables]; simp at hNA2; exact hNA2
    · -- (letA T M1) is blocking for q (q ∈ pnTy T ∪ pnChoreo Γ M1): fall through into M1
      obtain ⟨ctx1, N1, hSt1, hEq1, hNF1, hNA1⟩ := lem_extract_maxCtx q M1 Γ
      refine ⟨.frame (.letL T M2) ctx1, N1, .frame q Γ (.letL T M2) ctx1 hSt1, ?_, hNF1, hNA1⟩
      simp only [EvalCtx.fill, Frame.fill]; rw [← hEq1]
  | ite p M1 M2 M3 =>
    obtain ⟨ctx1, N1, hSt1, hEq1, hNF1, hNA1⟩ := lem_extract_maxCtx q M1 Γ
    refine ⟨.frame (.ite p M2 M3) ctx1, N1, .frame q Γ (.ite p M2 M3) ctx1 hSt1, ?_, hNF1, hNA1⟩
    simp only [EvalCtx.fill, Frame.fill]; rw [← hEq1]
  | select p' q' l M1 =>
    by_cases hqa : q ∉ (AnsCtx.selA p' q' l).pn Γ
    · obtain ⟨ctx1, N1, hSt1, hEq1, hNF1, hNA1⟩ := lem_extract_maxCtx q M1 Γ
      refine ⟨.ans (.selA p' q' l) ctx1, N1, .ans q Γ (.selA p' q' l) ctx1 hqa hSt1, ?_, hNF1, hNA1⟩
      simp only [EvalCtx.fill, AnsCtx.fill]; rw [← hEq1]
    · push Not at hqa
      refine ⟨.nil, .select p' q' l M1, .hole q Γ, rfl, ?_, ?_⟩
      · rintro ⟨f, _, h⟩; cases f <;> simp [Frame.fill] at h
      · rintro ⟨a, M'', hfill, hpn⟩
        cases a with
        | letA t m => simp [AnsCtx.fill] at hfill
        | selA p'' q'' l'' =>
            simp only [AnsCtx.fill, AnsCtx.pn] at hfill hpn
            have hp : p' = p'' := by injection hfill
            have hq' : q' = q'' := by injection hfill
            rw [← hp, ← hq'] at hpn
            exact absurd hqa hpn
  | handle M1 H =>
    obtain ⟨ctx1, N1, hSt1, hEq1, hNF1, hNA1⟩ := lem_extract_maxCtx q M1 Γ
    refine ⟨.frame (.handle H) ctx1, N1, .frame q Γ (.handle H) ctx1 hSt1, ?_, hNF1, hNA1⟩
    simp only [EvalCtx.fill, Frame.fill]; rw [← hEq1]
  | call f' ps =>
    refine ⟨.nil, .call f' ps, .hole q Γ, rfl, ?_, ?_⟩
    · rintro ⟨f, _, h⟩; cases f <;> simp [Frame.fill] at h
    · rintro ⟨a, _, h, _⟩; cases a <;> simp [AnsCtx.fill] at h
end

-- [REMOVED] lem_uniqueness_of_maximalCtx was dropped because uniqueness of maximalCtx
-- decompositions fails: for `app (val v₁) (val v₂)` with q ∈ pn(v₁) ∩ pn(v₂), both
-- (frame (appL (val v₂)) nil, val v₁) and (frame (appR v₁) nil, val v₂) are valid.
-- The weaker statement "all maximalCtx decompositions have ctx in A*[F*] form" suffices
-- for commuteNormalForm, which already quantifies over all decompositions.

-- --- New supporting lemmas ───────────────────────────────────────────────────

-- lem_cnf_form:
-- If M = (mkAFCtx as_ fs_).fill N where q passes all as_ layers (Steppable q [] (mkAFCtx as_ fs_))
-- and N is stuck at q (no frame at top; any AnsCtx a at top has q ∈ a.pn []), then
-- every maximalCtx decomposition of M at q has ctx in A*[F*] form, i.e., commuteNormalForm M [] q.
--
-- Proof sketch: any maximalCtx (ctx', N') of M at q must peel all as_ AnsCtx layers
-- (leaving one would mean N' starts with a non-blocking AnsCtx for q, violating condition 2),
-- then some frames (stopping mid-frame-list would leave a frame at top of N', violating condition 1).
-- The remaining ctx' is as_ (answers) followed by some Frame sequence — exactly A*[F*] form.
--
-- [SEMANTIC GAP] A subtle difficulty: after peeling all as_ and all fs_, we're at N.
-- N is stuck (hNoFrame, hNoAns). But could there be another maximalCtx decomposition where
-- we peel FEWER layers by peeling from within a frame's payload? For example, if fs_ = [appL m2]
-- and N = val v (so M' = app (val v) m2), we can also peel appR v and get N' = m2.
-- In that case ctx' = frame (appR v) nil, which is still A*[F*] form. So the conclusion holds
-- but the proof must account for all such "alternative" peeling paths.
private lemma lem_cnf_form (D : List CProcDef) (q : PName)
    (as_ : List AnsCtx) (fs_ : List Frame) (N : Choreo)
    (hStep : Steppable q [] (mkAFCtx as_ fs_))
    (hNoFrame : ¬ ∃ (f : Frame) (M'' : Choreo), N = f.fill M'')
    (hNoAns : ¬ ∃ (a : AnsCtx) (M'' : Choreo), N = a.fill M'' ∧ q ∉ a.pn []) :
    commuteNormalForm ((mkAFCtx as_ fs_).fill N) [] q := by
  sorry

-- lem_commuteNormalForm_stable:
-- Commute steps (for process q) preserve commuteNormalForm at any other participant p.
-- A single commute step f[a[m]] → a[f'[m]] reorders a frame past an AnsCtx.
-- Since commuteNormalForm requires ctx to be in A*[F*] form for ALL decompositions,
-- and this reordering preserves the A*[F*] property (it moves a frame inward, which
-- doesn't break the "answers before frames" invariant), the property is maintained.
--
-- [SEMANTIC GAP] The proof requires case analysis on where p appears relative to the
-- commuted frame/AnsCtx: if p is inside m (unchanged), if p is in the frame f contents
-- (now shifted to f'), or if p is in the AnsCtx a. Each case must show the new ctx for p
-- is in A*[F*] form. The most subtle case is when p appears in a's pn: then a was blocking
-- p before the step (so p's maximalCtx was outside the commuted region), and after the step
-- a is still blocking p (the AnsCtx is unchanged), so the situation is symmetric.
private lemma lem_commuteNormalForm_stable (D : List CProcDef) (p : PName) :
    ∀ (M M' : Choreo),
    ChoreoCommuteRed D [] M M' →
    commuteNormalForm M [] p →
    commuteNormalForm M' [] p := by
  sorry

-- --- Lemmas and Theorems ────────────────────────────────────────────────────

-- lem_existenceCommuteNormalForm (Existence of Commute-Normal Form)
-- Let ps be a (possibly empty) list of process names and q ∉ ps.
-- Let M be a closed choreography in commute-normal form for ps.
-- Then, there exists M' in commute-normal form for ps and q
-- such that M reduces to M' using only (commute) reductions.
theorem lem_existenceCommuteNormalForm
    (F : List CEffSig) (D : List CProcDef)
    (θ: PCtx)
    (M : Choreo) (ps : List PName) (q : PName)
    (τ : Ty) (ē : List Effect)
    (hM : TypedC F D θ [] M τ ē) (hN: ∀ p, p ∈ ps → commuteNormalForm M [] p) (hq: q ∉ ps) :
    ∃ M', (∀ p, p ∈ q :: ps → commuteNormalForm M' [] p) ∧ ChoreoCommuteRed D [] M M' := by
  -- Step 1: Extract the maximal steppable context for q in M.
  obtain ⟨ctx, N, hStep, hMaxEq, hNoFrame, hNoAns⟩ := lem_extract_maxCtx q M []
  -- Step 2: Rearrange ctx into A*[F*] form via commute steps.
  -- [SEMANTIC GAP] hqN requires q ∈ pnChoreo Γ' N for all Γ'. The true condition needed
  -- by lem_cnf_aux is q ∈ pnChoreo (ctx.boundVariables ++ []) N (i.e., q appears in N
  -- at the effective context). lem_extract_maxCtx does NOT guarantee this: for `app M1 M2`
  -- where q only appears in M2 (not M1), the extraction goes into M1 and N doesn't contain q.
  --
  -- Fix path A: Modify lem_extract_maxCtx to take q ∈ pnChoreo Γ M as input and output
  --   q ∈ pnChoreo (ctx.boundVariables ++ Γ) N. The app case must check whether q ∈ pnChoreo Γ M1
  --   (use appL) or q ∈ pnChoreo Γ M2 with M1 = val v (use appR), otherwise declare vacuous.
  -- Fix path B: Check whether q ∈ pnChoreo ctx.boundVariables N; if not, take M' = M
  --   (commuteNormalForm is vacuous since any maximalCtx at q requires q ∈ pnChoreo [] N').
  -- If q ∈ pnChoreo ctx.boundVariables N, then q ∈ pnChoreo Γ' N for all Γ' via monotonicity:
  --   pnChoreo [] N ⊆ pnChoreo Γ' N holds because for var i: pnChoreo [] (var i) = ∅ ⊆ anything,
  --   and literal process names (com, const, select, etc.) appear in pnChoreo for any Γ'.
  --   However, q ∈ pnChoreo ctx.bv N does NOT imply q ∈ pnChoreo [] N (variable lookup differs),
  --   so additional care is needed when ctx.boundVariables is non-empty.
  have hqN : ∀ Γ', q ∈ pnChoreo Γ' N := sorry
  obtain ⟨as_, fs_, hSt_, hRed⟩ := lem_cnf_aux D q N hqN ctx [] hStep
  -- Witness: M' = (mkAFCtx as_ fs_).fill N = A*[F*[N]]
  refine ⟨(mkAFCtx as_ fs_).fill N, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · -- Case p = q: apply lem_cnf_form to show commuteNormalForm at q.
      -- We pass the stuck conditions on N. hNoAns from lem_extract_maxCtx uses
      -- a.pn (ctx.boundVariables ++ []), while lem_cnf_form expects a.pn [].
      -- Since a.pn [] ⊆ a.pn ctx.bv (pnChoreo monotone in context), q ∉ a.pn ctx.bv
      -- implies q ∉ a.pn []. So hNoAns implies the condition for lem_cnf_form.
      -- After `rcases rfl`, Lean substitutes q := p, so use p here.
      apply lem_cnf_form D p as_ fs_ N hSt_ hNoFrame
      -- Remaining goal: ¬ ∃ (a : AnsCtx) M'', N = a.fill M'' ∧ p ∉ a.pn []
      -- We have hNoAns : ¬ ∃ a M'', N = a.fill M'' ∧ p ∉ AnsCtx.pn (ctx.boundVariables ++ []) a
      -- Since a.pn [] ⊆ a.pn ctx.bv (pnChoreo monotone), p ∉ a.pn ctx.bv implies p ∉ a.pn [].
      -- [SEMANTIC GAP] Requires monotonicity: a.pn [] ⊆ a.pn (ctx.boundVariables ++ []).
      -- For selA: a.pn is constant in Γ. For letA ty m: pnChoreo [] m ⊆ pnChoreo ctx.bv m.
      intro ⟨a, M'', hfill, hpn⟩
      apply hNoAns
      exact ⟨a, M'', hfill, fun hq_ctx => hpn (by sorry)⟩
    · -- Case p ∈ ps: commute steps preserve commuteNormalForm at p by lem_commuteNormalForm_stable.
      exact lem_commuteNormalForm_stable D p M _ (hMaxEq ▸ hRed) (hN p hp)
  · rw [hMaxEq]; exact hRed

-- -- lem_existenceNormalForm (Existence of Normal Form)
-- -- For any closed choreography M (Γ = []), there exists M_r in normal form
-- -- such that M reduces to M_r using only (commute) and (app) reductions.
theorem lem_existenceNormalForm
    (F : List CEffSig) (D : List CProcDef)
    (θ: PCtx)
    (M : Choreo) (τ : Ty) (ē : List Effect)
    (hM : TypedC F D θ [] M τ ē) :
    ∃ (M_r : Choreo), normalForm F D [] M_r ∧ ChoreoNormRed F D [] M M_r := by
    -- Proof: Apply lem_existenceCommuteNormalForm repeatedly until M is commute-normal for all processes,
    -- then apply (app) to get to normal form (which may introduce new commute reductions).
    -- Repeat the above process until no more (app) redexes remain.
    -- This process terminates since the number of (app) redexes is bounded by the number of lambda abstractions in M,
    -- and (app) decreases this number by 1 while (commute) does not change it.
  sorry

-- -- lem_chorNextStepEff (Next Step with Effects)
-- -- Let M be a closed choreography with Θ ; [] ⊢ M : τ | ē and p ∈ pnChoreo [] M.
-- -- Then one of the following holds:
-- --   (1) M = ℰ[Δ] for some ℰ, Δ where Δ is a redex at p and ℰ is steppable at p, or
-- --   (2) M = 𝒜₁[𝒜₂[…[V]…]] for a stack of answering contexts where V is a value and p ∉ pn(𝒜⋆), or
-- --   (3) M = ℰ[raise_{F(p̄)} V] for some ℰ where p̄ are steppable in ℰ, F(p̄) ∈ ē, and F(p̄) ∉ ℰ.boundHandlers.
theorem lem_chorNextStepEff
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (Θ : PCtx) (M : Choreo) (τ : Ty) (ē : List Effect) (p: PName)
    (hM : TypedC F D Θ [] M τ ē)
    (hp : p ∈ pnChoreo [] M) :
    -- Case 1: M decomposes as ℰ[Δ] where Δ is a redex at p
    (∃ (ctx : EvalCtx) (Δ : Choreo),
        Steppable p [] ctx ∧
        redexAt F D [] p Δ ∧
        ctx.fill Δ = M) ∨
    -- Case 2: M is a handled value (stack of answering contexts around a value)
    (∃ (ansCtxs : List AnsCtx) (v : Val),
        -- build up typing context for inner answering contexts
        (ansCtxs.foldr (fun a (Γ, res) =>
          match a with
          | .letA t _ => (Γ, p ∉ a.pn Γ ∧ res)
          | .selA p q _ => (Γ, p ∉ a.pn Γ ∧ res)) ([], True)).snd ∧
        ansCtxs.foldr (fun a acc => a.fill acc) (.val v) = M) ∨
    -- Case 3: M decomposes as ℰ[raise eff V]
    (∃ (ctx : EvalCtx) (eff : Effect) (v : Val),
        p ∈ eff.params ∧
        SteppableAll eff.params [] ctx ∧
        eff ∈ ē ∧
        eff ∉ ctx.boundHandlers ∧
        ctx.fill (.app (.val (.raise eff)) (.val v)) = M)
        := by
    -- Proof: Structural induction on hM (mutual induction on TypedC/TypedH needed).
  cases M with
  | val v =>
    -- M is a value, so it cannot be a redex. It also cannot be a raise since raise is not a value.
    -- So M must be a stack of answering contexts around a value.
    exact Or.inr (Or.inl ⟨[], v, by simp⟩)
  | call f ps =>
    -- Notice p ∈ ps because we assumed p ∈ pn(M).
    -- Hence M = ctx [Δ] where ctx = • and Δ = M.
    have hPinPs : p ∈ ps := by
      simp [pnChoreo] at hp
      exact hp
    -- use hM to show f is in D and has the correct type
    have hDef : ∃ (qs : List PName) (τ' : Ty) (ē' : List Effect) (M' : Choreo),
      {name := f, params := qs, ty := τ', effs := ē', body := M'} ∈ D
      ∧ ps.length = qs.length
      ∧ ps.Nodup
      ∧ τ = Choreo.substPNamesTy qs ps τ' ∧ ē' = Choreo.substPNamesEffRow qs ps ē := by
      sorry
    rcases hDef with ⟨qs, τ', ē', M', hDef, hLen, hNodup, hτ, hē⟩
    exact Or.inl ⟨EvalCtx.nil, .call f ps, by simp [Steppable.hole], redexAt.step _ _ _ (ChoreoRed.def_ f _ _ _ _ _ hDef hLen hNodup) (by simp [pnLbl, hPinPs]), by simp [EvalCtx.fill]⟩
  | select q r l m =>
    -- 1. If p is q or r, then M = ctx [Δ] where ctx = • and Δ = M.
    -- 2. Otherwise, by the inductive hypothesis, we have three cases:
    --   (a) m = ctx [Δ] where Δ is a redex at p, so M = sel q r l (ctx [Δ]) = (sel q r l ctx) [Δ].
    --   (b) m = 𝒜₁[𝒜₂[…[v]…]] where p ∉ pn(𝒜⋆), so M = sel q r l (𝒜₁[𝒜₂[…[v]…]]).
    --   (c) m = ctx [raise V] where p is steppable in ctx, F(p̄) ∈ ē, and F(p̄) ∉ ctx.boundHandlers,
    --       so M = sel q r l (ctx [raise V]) = (sel q r l ctx) [raise V].
    by_cases hpr : p = q ∨ p = r
    · -- Case 1: p is q or r, so M = ctx [Δ] where ctx = • and Δ = M.
      exact Or.inl ⟨EvalCtx.nil, .select q r l m, by simp [Steppable.hole], redexAt.step _ _ _ (ChoreoRed.select q r l m) (by simp [pnLbl, hpr]), by simp [EvalCtx.fill]⟩
    · -- Case 2: p is not q or r, so we apply the inductive hypothesis to m.
      simp [pnChoreo] at hp
      have hpn := (Choreo.lem_pn_in_pctx F D hWFF hWFD _ _ _ _ _ hM).1
      simp [pnChoreo] at hpn
      obtain ⟨hq, hr, hm⟩ := Choreo.lem_inv_sel F D Θ [] q r l _ _ _ hM
      rw [not_or] at hpr
      simp [hpr] at hp
      have hInd := lem_chorNextStepEff F D hWFF hWFD Θ m τ ē p hm hp
      cases hInd with
      | inl hl => sorry
      | inr hr => sorry
  | letIn t m1 m2 => sorry
    -- 1. If p ∉ pn(m1), then p ∈ pn(m2). Let a = (letin t m1 •). By induction hypothesis for m2, there are three cases:
    --  (a) m2 = ctx' [Δ] where Δ is a redex at p and ctx' is steppable at p, so M = (letin t m1 ctx') [Δ].
    --  (b) m2 = 𝒜₁[𝒜₂[…[v]…]] where p ∉ pn(𝒜⋆), so M = (letin t m1 𝒜₁[𝒜₂[…[v]…]]).
    --  (c) m2 = ctx' [raise eff V] where eff.params are steppable in ctx', eff ∈ ē, and eff ∉ ctx'.boundHandlers,
    --       so M = (letin t m1 ctx') [raise eff V].
    -- 2. If p ∈ pn(m1), then by induction hypothesis for m1, there are three cases:
    --  (a) m1 = ctx [Δ] where Δ is a redex at p and ctx is steppable at p, so M = (letin t ctx m2) [Δ].
    --  (b) m1 = 𝒜₁[𝒜₂[…[v]…]] where p ∉ pn(𝒜⋆). We further split into two cases:
    --      i. If 𝒜⋆ = •, then m1 = v. Then M = ctx [Δ] where ctx = • and Δ = letin t v m1.
    --     ii. If 𝒜⋆ ≠ •, then 𝒜⋆ = 𝒜₁[𝒜'⋆ ] and M = letin t 𝒜₁[𝒜'⋆ [v]] m2, which is a (commute) redex
    --         since p ∉ pn(𝒜₁) but p ∈ pn(v) implies pn(𝒜'⋆ [v]) ⊈ pn(𝒜₁).
    --  (c) m1 = ctx [raise eff V] where p is steppable in ctx, eff ∈ ē, and eff ∉ ctx.boundHandlers,
    --      so M = (letin t ctx m2) [raise eff V].
  | ite m m1 m2 => sorry
    -- 1. If p ∉ pn(m), then p ∈ pn(m1) or p ∈ pn(m2). Hence, M is a redex at p with ctx = • and Δ = M.
    -- 2. Otherwise, by the inductive hypothesis for m, we have three cases:
    --   (a) m = ctx [Δ] where Δ is a redex at p, so M = ite q (ctx [Δ]) m1 m2 = (ite q ctx m1 m2) [Δ].
    --   (b) m = 𝒜₁[𝒜₂[…[v]…]] where p ∉ pn(𝒜⋆). We split into two cases similar to the argument for letIn.
    --   (c) m = ctx [raise eff V] where p is steppable in ctx, eff ∈ ē, and eff ∉ ctx.boundHandlers,
    --       so M = ite q (ctx [raise eff V]) m1 m2 = (ite q ctx m1 m2) [raise eff V].
  | app m1 m2 =>
    -- We show that M = ctx [Δ] where Δ is a redex at p and ctx is steppable at p.
    have hApp: ∃ (ctx : EvalCtx) (Δ : Choreo), Steppable p [] ctx ∧
        redexAt F D [] p Δ ∧
        ctx.fill Δ = .app m1 m2 := by
      cases hM with
      | app Θ Γ m1' m2' t t' ps ē hm1 hm2 =>
        -- We induct on the typing derivation for m1.
        generalize ht : (t.arrow ps ē τ) = t' at hm1
        generalize hΓ : [] = Γ at hm1
        induction hm1 with
        | com Θ Γ p q α hp hq => sorry
        | sel Θ Γ p q l m t ē hp hq hm ihm =>
          have hCommuteCond : (¬∃ H, Frame.appL m2 = Frame.handle H) ∨ ¬pnChoreo ((AnsCtx.selA p q l).binders ++ Γ) m ⊆ AnsCtx.pn Γ (AnsCtx.selA p q l) := by simp [AnsCtx.pn, AnsCtx.binders]
          have hCommute := ChoreoRed.commute (F := F) (D := D) (Frame.appL m2) (AnsCtx.selA p q l) m hCommuteCond
          exact ⟨.nil, (Choreo.select p q l m).app m2, by simp [Steppable.hole], redexAt.norm _ _ hCommute, by simp [EvalCtx.fill]⟩
        | var Θ Γ x t hLookup hPn => subst hΓ; contradiction
        | const Θ Γ c p hp => contradiction
        | abs Θ Γ t t' ps ē body hBody hPn ihBody =>
          exact ⟨.nil, (Choreo.val (Val.lam t body)).app m2, by simp [Steppable.hole], redexAt.norm _ _ (ChoreoRed.app _ _ _), by simp [EvalCtx.fill]⟩
        | app Θ Γ m1' m2' t t' ps ē hm1' hm2' ihm1' ihm2' => sorry
        | ite Θ Γ m m1' m2' p t ē hp' hm hm1' hm2' ihm ihm1' ihm2' => sorry
        | letIn Θ Γ t1 t2 m1' m2' ē hm1 hm2 ihm1 ihm2 =>
          have hCommuteCond : (¬∃ H, Frame.appL m2 = Frame.handle H) ∨ ¬pnChoreo ((AnsCtx.letA t1 m1').binders ++ Γ) m2' ⊆ AnsCtx.pn Γ (AnsCtx.letA t1 m1') := by simp [AnsCtx.pn, AnsCtx.binders]
          have hCommute := ChoreoRed.commute (F := F) (D := D) (Frame.appL m2) (AnsCtx.letA t1 m1') m2' hCommuteCond
          simp [AnsCtx.binderCount, AnsCtx.fill, Frame.fill] at hCommute
          exact ⟨.nil, (Choreo.letIn t1 m1' m2').app m2, by simp [Steppable.hole], redexAt.norm _ _ hCommute, by simp [EvalCtx.fill]⟩
        | call Θ Γ f ps qs t ē body hDef hLen hNodup => sorry
        | handle Θ Γ m h t ē qs rs sig hSig hName hSigPs hLen hNodup hIn hT1 hTk hPn hEff hRet hm ihEff ihRet ihm => sorry
        | raise Θ Γ ps qs t1 t2 sig eff hSig hName hSigPs hEffPs hLen hNodup ht1 ht2 => sorry
        | sub Θ Γ m t₁ t₂ ē₁ ē₂ hInner hTySub hEffSub ihInner => sorry
      | sub Θ Γ m t₁ t₂ ē₁ ē₂ hInner hTySub hEffSub => sorry
    left
    exact hApp
  | handle m h => sorry
    -- 1. If p ∉ pn(m), then p ∈ pn(h). Hence, M is a redex at p with ctx = • and Δ = M.
    -- 2. Otherwise, by the inductive hypothesis for m, we have three cases:
    --   (a) m = ctx [Δ] where Δ is a redex at p, so M = (handle ctx h) [Δ].
    --   (b) m = 𝒜₁[𝒜₂[…[v]…]] where p ∉ pn(𝒜⋆). We split into two cases.
    --      i. If 𝒜⋆ = •, then m = v. Then M = is a redex for (return).
    --     ii. If 𝒜⋆ ≠ •, then 𝒜⋆ = 𝒜₁[𝒜'⋆ ] and M = (handle 𝒜₁[𝒜'⋆ [v]] h), which is a (commute) redex
    --        since p ∉ pn(𝒜₁) but p ∈ pn(v) implies pn(𝒜'⋆ [v]) ⊈ pn(𝒜₁).
    --   (c) m = ctx [raise eff V] where eff.params are steppable in ctx, eff ∈ ē, and eff ∉ ctx.boundHandlers.
    --       If h is a handler for eff, then M is a redex for (handle).
    --       Otherwise, M = (handle ctx h) [raise eff V] with eff.params steppable in (handle ctx h), eff ∈ ē, and eff ∉ (handle ctx h).boundHandlers.

-- lem_chorNextStep (Next Step, effect-free)
-- Let M be a closed choreography with θ ; [] ⊢ M : τ | [] and p ∈ pnChoreo [] M.
-- Then one of the following holds:
--   (1) M = ℰ[Δ] for some ℰ, Δ where Δ is a redex at p and ℰ is steppable at p, or
--   (2) M = 𝒜₁[𝒜₂[…[V]…]] for a stack of answering contexts where V is a value and p ∉ pn(𝒜⋆).
theorem lem_chorNextStep
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (Θ : PCtx) (M : Choreo) (τ : Ty) (p: PName)
    (hM : TypedC F D Θ [] M τ [])
    (hp : p ∈ pnChoreo [] M) :
    -- Case 1: M decomposes as ℰ[Δ] where Δ is a redex at p
     (∃ (ctx : EvalCtx) (Δ : Choreo),
        Steppable p [] ctx ∧
        redexAt F D [] p Δ ∧
        ctx.fill Δ = M) ∨
    -- Case 2: M is a stack of answering contexts around a value
    (∃ (ansCtxs : List AnsCtx) (v : Val),
       (ansCtxs.foldr (fun a (Γ, res) =>
          match a with
          | .letA _ _ => (Γ, p ∉ a.pn Γ ∧ res)
          | .selA p _ _ => (Γ, p ∉ a.pn Γ ∧ res)) ([], True)).snd ∧
        ansCtxs.foldr (fun a acc => a.fill acc) (.val v) = M) := by
    -- Apply lem_chorNextStepEff and rule out the third case since ē = [].
  have h := lem_chorNextStepEff F D hWFF hWFD Θ M τ [] p hM hp
  rcases h with h1 | h2 | ⟨_, eff, _, _, _, hEffMem, _⟩
  · exact Or.inl h1
  · exact Or.inr h2
  · simp at hEffMem

-- lem_contextSub (Context Substitution)
-- If  Θ ; Γ ⊢ ℰ : Θ' ; τ₁ ∣ ē₁ → τ₂ | ē₂
-- and Θ' ; bv(ℰ) ++ Γ ⊢ M : τ₁ | bh(ℰ) ++ ē₁,
-- then Θ ; Γ ⊢ ℰ[M] : τ₂ | ē₂.

/- OLD PROOF (induction on ctx, written for the single-effect TypedEC without [ESub]; kept for reference)
theorem lem_contextSub ... := by
  induction ctx generalizing Θ Γ τ₂ ē₁ ē₂ with
  | nil =>
      cases hCtx with
      | empty Γ τ ē =>
          simp [EvalCtx.fill, EvalCtx.boundVariables, EvalCtx.boundHandlers] at hM ⊢
          exact hM
  | frame f rest ih =>
    have hBoundVars : ... := by simp [EvalCtx.boundVariables]
    cases f with
    | appL m₂ =>
      cases hCtx with
      | appL ... hRest hm =>
        simp [...] at hM
        exact TypedC.app ... (ih ... hRest hM) hm
    | appR v => ...
    | ite mt me => ...
    | letL t m₁ => ...
    | handle h =>
      cases hCtx with
      | hdl ... hRest =>
        simp [...] at hM
        -- NOTE: ih Θ Γ h.retVarTy (h.eff :: ē) hRest hM worked in the single-effect design
        -- because the single effect of hRest was (h.eff :: ē) and hM had (rest.bh ++ h.eff :: ē).
        exact TypedC.handle ... (ih ... hRest hM) ...
  | ans a rest ih =>
    cases a with
    | letA t m => cases hCtx with | letR ... hRest hm => ... (ih ... hRest hM) ...
    | selA p q l => cases hCtx with | selA ... hRest => ... (ih ... hRest hM) ...
-/

-- ─── §5.2 Lemma 9: Redex maps to redex ──────────────────────────────────────

-- TODO: Replace D_n with the projection of D_c
theorem lem_proj_redex_to_redex
    -- (F   : List Choreo.CEffSig) (D_c : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D_c)
    (D_n : List Network.ProcDef) (hD : IsProjProcDefs F D_c hWFF hWFD D_n)
    (Γ : List Choreo.Ty) (Δ : Choreo.Choreo) (r : PName)
    (hTypedΔ : Choreo.TypedC F D_c Θ Γ Δ τ ē)
    (hRed : redexAt F D_c Γ r Δ)
    (hNotNorm : ¬∃ M, Choreo.ChoreoRed F D_c Γ Δ .norm M)
    -- (hNotApp : ∀ v M, Δ ≠ .app (.val v) M)
    (Pδ : Network.Proc) (hPδ : ProjChoreo F D_c hWFF hWFD r Γ Δ Pδ) :
    ∃ (lbl : Network.PLabel) (δ' : Network.Proc),
      Network.ProcRed D_n Pδ lbl δ' := by
    cases Δ with
    | val v =>
      cases hRed with
      | norm _ Δ' hRed =>
        absurd hNotNorm
        exact ⟨Δ', hRed⟩
      | step _ Δ' lbl hRed hp =>
        generalize hv : Choreo.val v = Δ at hRed
        cases hRed with
        | _ => contradiction
    | app m1 m2 =>
      cases hRed with
      | norm _ Δ' hRed =>
        absurd hNotNorm
        exact ⟨Δ', hRed⟩
      | step _ Δ' lbl hRed hp =>
        generalize hApp : Choreo.app m1 m2 = Δ at hRed
        cases hRed with
        | com p q c =>
          simp [pnLbl] at hp
          obtain ⟨rfl, rfl⟩ := hApp
          cases hPδ with
          | app_in _ _ _ P1 P2 hr h1 h2 =>
            cases h1 with
            | val _ _ vP hv =>
              cases hv with
              | com_bot _ _ _ hrp hrq =>
                absurd hp
                rw [not_or]
                exact ⟨hrp, hrq⟩
              | com_send =>
                cases hp with
                | inl _ =>
                  cases h2 with
                  | val _ _ vP2 hv2 =>
                    cases hv2 with
                    | const_in => exact ⟨_, _, Network.ProcRed.send q c⟩
                    | const_bot => contradiction
                | inr _ => contradiction
              | com_recv =>
                cases hp with
                | inl _ => contradiction
                | inr _ =>
                  cases h2 with
                  | val _ _ vP2 hv2 =>
                    cases hv2 with
                    | const_in => contradiction
                    | const_bot => exact ⟨_, _, Network.ProcRed.recv p c⟩
          | app_bot _ _ _ P1 P2 hr h1 h2 =>
            simp [pnChoreo, pnVal] at hr
            absurd hp
            rw [not_or]
            exact hr.1
        | _ => contradiction
    | call f ps =>
      have hDef : ∃ (qs : List PName) (τ' : Ty) (ē' : List Effect) (M' : Choreo),
        {name := f, params := qs, ty := τ', effs := ē', body := M'} ∈ D_c
        ∧ ps.length = qs.length
        ∧ ps.Nodup
        ∧ τ = Choreo.substPNamesTy qs ps τ' ∧ ē' = Choreo.substPNamesEffRow qs ps ē := by
        sorry
      rcases hDef with ⟨qs, τ', ē', M', hDef, hLen, hNodup, hτ, hē⟩
      sorry
    | select p q l m =>
      cases hRed with
      | norm _ Δ' hRed =>
        absurd hNotNorm
        exact ⟨Δ', hRed⟩
      | step _ Δ' lbl hRed hp =>
        generalize hSel : Choreo.select p q l m = Δ at hRed
        cases hRed with
        | select =>
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hSel
          simp [pnLbl] at hp
          cases hPδ with
          | select_sender _ _ _ _ PM hrq hM => exact ⟨_, _, Network.ProcRed.choice q l PM⟩
          | select_receiver _ _ _ _ PM hrp hM => exact ⟨_, _, Network.ProcRed.offer p l _ PM (by simp)⟩
          | select_obs _ _ _ _ _ _ hrp hrq => absurd hp; rw [not_or]; exact ⟨hrp, hrq⟩
        | _ => contradiction
    | letIn t m1 m2 =>
        generalize hLet : Choreo.letIn t m1 m2 = Δ at hRed
        cases hRed with
        | step _ Δ' lbl hRed hr =>
          cases hRed with
          | letVal t v m =>
            obtain ⟨rfl, rfl, rfl⟩ := hLet
            cases hPδ with
            | letIn_in _ _ _ _ P1 P2 hp h1 h2 =>
              cases h1 with
              | val _ _ vP hv =>
                exact ⟨_, _, Network.ProcRed.pApp _ _ _⟩
            | letIn_obs _ _ _ _ _ hp h2 =>
              simp [pnChoreo] at hp
              simp [pnLbl] at hr
              absurd hr
              exact hp.2
          | _ => contradiction
        | norm _ _ hRed =>
          subst hLet
          absurd hNotNorm
          exact ⟨_, hRed⟩
        | _ => contradiction
    | ite p m m1 m2 =>
      cases hPδ with
      | ite_owner _ _ _ _ PM PM1 PM2 hM hM1 hM2 =>
        cases hRed with
        | norm _ Δ' hRed =>
          absurd hNotNorm
          exact ⟨Δ', hRed⟩
        | ite _ _ _ _ hp =>
          simp at hp
          -- absurd Choreo.lem_baseat_pname_in_pnChoreo F D_c hWFF hWFD _ _ _ _ _ _ hTypedM
          -- exact hp.2
          sorry
        | step _ Δ' lbl hRed hp =>
          generalize hIte : Choreo.ite r m m1 m2 = Δ at hRed
          cases hRed with
          | ifTrue =>
            simp [pnLbl] at hp
            subst hp
            obtain ⟨rfl, rfl, rfl⟩ := hIte
            cases hM with
            | val _ _ vP hv =>
              cases hv with
              | const_bot => contradiction
              | const_in =>
                exact ⟨_, _, Network.ProcRed.pIfTrue _ _⟩
          | ifFalse =>
            simp [pnLbl] at hp
            subst hp
            obtain ⟨rfl, rfl, rfl⟩ := hIte
            cases hM with
            | val _ _ vP hv =>
              cases hv with
              | const_bot => contradiction
              | const_in =>
                exact ⟨_, _, Network.ProcRed.pIfFalse _ _⟩
          | _ => contradiction
      | ite_obs_in _ _ _ _ PM PM1 PM2 merged hrM q hrq hM hM1 hM2 hMerge =>
        cases hRed with
        | norm _ Δ' hRed =>
          absurd hNotNorm
          exact ⟨Δ', hRed⟩
        | ite _ _ _ _ hp =>
          simp at hp
          absurd hrM
          exact hp.2
        | step _ Δ' lbl hRed hp =>
          generalize hIte : Choreo.ite p m m1 m2 = Δ at hRed
          cases hRed with
          | ifTrue | ifFalse =>
            simp [pnLbl] at hp
            subst hp
            obtain ⟨_, _, rfl⟩ := hIte
            contradiction
          | _ => contradiction
      | ite_obs_out _ _ _ _ PM1 PM2 merge hrM q hrq hM1 hM2 hMerge =>
        cases hRed with
        | norm _ Δ' hRed =>
          absurd hNotNorm
          exact ⟨Δ', hRed⟩
        | step _ Δ' lbl hRed hp =>
          generalize hIte : Choreo.ite p m m1 m2 = Δ at hRed
          cases hRed with
          | ifTrue | ifFalse =>
            simp [pnLbl] at hp
            subst hp
            obtain ⟨rfl, rfl, rfl⟩ := hIte
            simp [pnChoreo, pnVal] at hrM
          | _ => contradiction
        | ite _ _ _ _ hp =>
          have hNotBot : PM1 ≠ .val .bot ∨ PM2 ≠ .val .bot := by
            simp at hp
            by_cases hpn: r ∈ pnChoreo Γ m1
            · exact Or.inl ((lem_proj_bot hM1).not.mpr (by simp [hpn]))
            · simp [hpn] at hp
              exact Or.inr ((lem_proj_bot hM2).not.mpr (by simp [hp]))
          cases hMerge with
          | merge_bot => cases hNotBot with | _ => contradiction
          | merge_offer bs1 bs2 p hbs1 hbs2 hDisjoint =>
            exact ⟨_, _, Network.ProcRed.offer p (bs1.head hbs1).1 (bs1 ++ bs2) (bs1.head hbs1).2 (by simp)⟩
    | handle m h =>
      cases hPδ with
      | handle_in _ _ _ PM nh hps hM hh =>
        cases hRed with
        | norm _ Δ' hRed =>
          absurd hNotNorm
          exact ⟨Δ', hRed⟩
        | handle _ _ hp =>
          simp at hp
          absurd hps
          exact hp.2
        | step _ Δ' lbl hRed hp =>
          generalize hHandle : Choreo.handle m h = Δ at hRed
          cases hRed with
          | handle sig ctx _ v hSteppable hSig hName hNotBound =>
            obtain ⟨rfl, rfl⟩ := hHandle
            obtain ⟨t, _, _, _, _, hSub1, _, _, _, _, _, _, _, _, _, _, _, hRet, hBody⟩ :=
              Choreo.lem_inv_handle F D_c Θ Γ _ _ _ _ hTypedΔ
            obtain ⟨Θ', ⟨t', ē', hCtx, hRaise⟩⟩ :=
              Choreo.lem_effectsToContexts F D_c hWFF hWFD _ _ _ _ _ _ hBody
            -- TODO: complete lem_proj_frame_in
            have hRaiseProj : ∃ PRaise, ProjChoreo F D_c hWFF hWFD r (ctx.boundVariables ++ Γ) ((Choreo.val (Val.raise h.eff)).app (Choreo.val v)) PRaise := by
               -- TODO: prove a lemma: if (ctx.fill M) is projectable, then M is projectable
              sorry
            rcases hRaiseProj with ⟨PRaise, hRaiseProj⟩
            have hPM : ∃ (PCtx : Network.EvalCtx), PM = PCtx.fill PRaise := by sorry
            rcases hPM with ⟨PCtx, hPM⟩
            rw [hPM]
            have hNotBound' : nh.eff ∉ PCtx.boundHandlers := by sorry
            cases hRaiseProj with
            | app_in _ _ _ P1 P2 hr h1 h2 =>
              cases h1 with
              | val _ _ vRaise hRaise =>
                cases hRaise with
                | raise_in _ _ neff hneff =>
                  have hnhEff : neff = nh.eff := by sorry
                  rw [hnhEff]
                  cases h2 with
                  | val _ _ vP hv =>
                    exact ⟨_, _, Network.ProcRed.pHandle _ _ _ hNotBound'⟩
                | raise_bot _ _ hEff =>
                  simp [pnChoreo, pnVal, Choreo.pnEff] at hr
                  simp [projEffect] at hEff
                  -- TODO: hEff contradicts hr.1
                  sorry
            | app_bot _ _ _ P1 P2 hr h1 h2 =>
              simp [pnChoreo, pnVal, Choreo.pnEff] at hr
              absurd hps
              exact hr.1
          | return_ _ v =>
            obtain ⟨rfl, rfl⟩ := hHandle
            cases hM with
            | val _ _ vP hv =>
              exact ⟨_, _, Network.ProcRed.pReturn _ _⟩
          | _ => contradiction
      | handle_obs _ _ _ _ hps hpn hPM =>
        cases hRed with
        | norm _ Δ' hRed =>
          absurd hNotNorm
          exact ⟨Δ', hRed⟩
        | handle _ _ hp =>
          simp at hp
          absurd hpn
          exact hp.1
        | step _ Δ' lbl hRed hp =>
          generalize hHandle : Choreo.handle m h = Δ at hRed
          cases hRed with
          | handle sig ctx _ v hSteppable hSig hName hNotBound =>
            obtain ⟨rfl, rfl⟩ := hHandle
            simp [pnLbl] at hp
            contradiction
          | return_ _ v =>
            obtain ⟨rfl, rfl⟩ := hHandle
            simp [pnLbl] at hp
            contradiction
          | _ => contradiction
      | handle_handler _ _ _ PM fixProc hps hpn hM hh =>
        cases hRed with
        | norm _ Δ' hRed =>
          absurd hNotNorm
          exact ⟨Δ', hRed⟩
        | step _ Δ' lbl hRed hp =>
           generalize hHandle : Choreo.handle m h = Δ at hRed
           cases hRed with
           | handle sig ctx _ v hSteppable hSig hName hNotBound =>
             obtain ⟨rfl, rfl⟩ := hHandle
             simp [pnLbl] at hp
             contradiction
           | return_ _ v =>
             obtain ⟨rfl, rfl⟩ := hHandle
             simp [pnLbl] at hp
             contradiction
           | _ => contradiction
        | handle _ _ hp =>
          simp at hp
          cases hh with
          | mk _ eff tx tk tr effBody retBody PeffBody PretBody merged hEff hRet hMerge =>
            obtain ⟨t, _, _, _, _, hSub1, _, _, _, _, _, _, _, _, _, _, _, _, hm⟩ :=
              Choreo.lem_inv_handle F D_c Θ Γ _ _ _ _ hTypedΔ
            have hPnM := Choreo.lem_pn_in_pctx F D_c hWFF hWFD _ _ _ _ _ hm
            simp [CHandler.eff] at hps hPnM
            have hrM : r ∉ pnChoreo Γ m := by
              intro h
              absurd hps
              exact (List.mem_toFinset.mp (hPnM.1 h))
            have hMBot := (lem_proj_bot hM).mpr hrM
            subst hMBot
            exact ⟨_, _, Network.ProcRed.pFix _ _ _⟩

-- Prophecy Theorems

-- Helper: no EvalCtx.fill can produce a Proc.val (values don't step).
private lemma evalCtx_fill_ne_val (E : Network.EvalCtx) (P : Proc) (v : Network.Val)
    (h : Network.EvalCtx.fill E P = Proc.val v) : E = [] ∧ P = Proc.val v := by
  revert P v h
  induction E with
  | nil => intro P v h; exact ⟨rfl, h⟩
  | cons f tl ih =>
    intro P v h
    obtain ⟨_, hfP⟩ := ih (Network.Frame.fill f P) v h
    cases f <;> simp [Network.Frame.fill] at hfP

private lemma ProcStep_val_false (D : List Network.ProcDef) (v : Network.Val)
    (lbl : PLabel) (P2 : Proc) (hStep : ProcStep D (Proc.val v) lbl P2) : False := by
  generalize hQ : Proc.val v = Q at hStep
  rcases hStep with ⟨δ, δ', E, lbl', hRed⟩
  obtain ⟨_, hδ⟩ := evalCtx_fill_ne_val E δ v hQ.symm
  cases hδ ▸ hRed

-- Helper: fill distributes over append-singleton (last frame determines outermost ctor).
private lemma evalCtx_fill_append_singleton (E : Network.EvalCtx) (f : Network.Frame) (δ : Proc) :
    Network.EvalCtx.fill (E ++ [f]) δ = Network.Frame.fill f (Network.EvalCtx.fill E δ) := by
  simp only [Network.EvalCtx.fill, List.foldl_append, List.foldl_cons, List.foldl_nil]

-- Helper: if E.fill δ = Proc.ite R X Y, either E is empty and δ equals the ite,
-- or E ends with Frame.ite X Y and the prefix fills δ to R.
private lemma fill_ite_inv (E : Network.EvalCtx) (δ R X Y : Proc)
    (h : Network.EvalCtx.fill E δ = Proc.ite R X Y) :
    (E = [] ∧ δ = Proc.ite R X Y)
    ∨ (∃ E' : Network.EvalCtx, E = E' ++ [Network.Frame.ite X Y]
       ∧ Network.EvalCtx.fill E' δ = R) := by
  revert δ
  induction E with
  | nil =>
    intro δ h; simp only [Network.EvalCtx.fill, List.foldl] at h
    exact Or.inl ⟨rfl, h⟩
  | cons f tl ih =>
    intro δ h
    -- (f :: tl).fill δ = tl.fill (f.fill δ) by def of foldl
    rcases ih (Network.Frame.fill f δ) h with ⟨htl, hfδ⟩ | ⟨tl', htl, hR⟩
    · -- tl = [], f.fill δ = ite R X Y
      subst htl
      cases f with
      | appL p2 => simp [Network.Frame.fill] at hfδ
      | appR v  => simp [Network.Frame.fill] at hfδ
      | ite pt pe =>
        simp only [Network.Frame.fill] at hfδ
        -- hfδ : Proc.ite δ pt pe = Proc.ite R X Y
        obtain ⟨hδR, rfl, rfl⟩ := Proc.ite.inj hfδ
        exact Or.inr ⟨[], by simp, hδR⟩
      | handle hnd => simp [Network.Frame.fill] at hfδ
    · -- tl = tl' ++ [Frame.ite X Y], tl'.fill (f.fill δ) = R
      subst htl
      exact Or.inr ⟨f :: tl', by simp [List.cons_append], hR⟩

-- Helper: if E.fill δ = Proc.select p l X, E must be empty.
-- (No Network.Frame.fill produces a select at top level.)
private lemma fill_select_inv (E : Network.EvalCtx) (δ : Proc) (p : PName) (l : BrLabel) (X : Proc)
    (h : Network.EvalCtx.fill E δ = Proc.select p l X) :
    E = [] ∧ δ = Proc.select p l X := by
  revert δ
  induction E with
  | nil => intro δ h; exact ⟨rfl, h⟩
  | cons f tl ih =>
    intro δ h
    simp only [Network.EvalCtx.fill, List.foldl_cons] at h
    obtain ⟨_, hfδ⟩ := ih (Network.Frame.fill f δ) h
    cases f <;> simp [Network.Frame.fill] at hfδ

-- Helper: if E.fill δ = Proc.offer p branches, E must be empty.
private lemma fill_offer_inv (E : Network.EvalCtx) (δ : Proc) (p : PName)
    (branches : List (BrLabel × Proc))
    (h : Network.EvalCtx.fill E δ = Proc.offer p branches) :
    E = [] ∧ δ = Proc.offer p branches := by
  revert δ
  induction E with
  | nil => intro δ h; exact ⟨rfl, h⟩
  | cons f tl ih =>
    intro δ h
    simp only [Network.EvalCtx.fill, List.foldl_cons] at h
    obtain ⟨_, hfδ⟩ := ih (Network.Frame.fill f δ) h
    cases f <;> simp [Network.Frame.fill] at hfδ

-- Helper: if E.fill δ = Proc.app P Q, three cases:
--   (1) E = [] and δ = app P Q (top-level),
--   (2) E = E' ++ [appL Q] and E'.fill δ = P (step inside function),
--   (3) E = E' ++ [appR v] and E'.fill δ = Q and P = val v (step inside argument).
private lemma fill_app_inv (E : Network.EvalCtx) (δ P Q : Proc)
    (h : Network.EvalCtx.fill E δ = Proc.app P Q) :
    (E = [] ∧ δ = Proc.app P Q)
    ∨ (∃ E' : Network.EvalCtx, E = E' ++ [Network.Frame.appL Q]
        ∧ Network.EvalCtx.fill E' δ = P)
    ∨ (∃ (E' : Network.EvalCtx) (v : Network.Val), E = E' ++ [Network.Frame.appR v]
        ∧ Network.EvalCtx.fill E' δ = Q ∧ P = Proc.val v) := by
  revert δ
  induction E with
  | nil => intro δ h; exact Or.inl ⟨rfl, h⟩
  | cons f tl ih =>
    intro δ h
    rcases ih (Network.Frame.fill f δ) h with ⟨htl, hfδ⟩ | ⟨tl', htl, hP⟩ | ⟨tl', v, htl, hQ, hPval⟩
    · -- tl = [], f.fill δ = app P Q
      subst htl
      cases f with
      | appL p2 =>
        simp only [Network.Frame.fill] at hfδ
        obtain ⟨hδP, hQp2⟩ := Proc.app.inj hfδ
        exact Or.inr (Or.inl ⟨[], by simp [hQp2], hδP ▸ rfl⟩)
      | appR v =>
        simp only [Network.Frame.fill] at hfδ
        obtain ⟨hPval, hδQ⟩ := Proc.app.inj hfδ
        exact Or.inr (Or.inr ⟨[], v, by simp, hδQ ▸ rfl, hPval.symm⟩)
      | ite pt pe => simp [Network.Frame.fill] at hfδ
      | handle hnd => simp [Network.Frame.fill] at hfδ
    · subst htl
      exact Or.inr (Or.inl ⟨f :: tl', by simp [List.cons_append], hP⟩)
    · subst htl
      exact Or.inr (Or.inr ⟨f :: tl', v, by simp [List.cons_append], hQ, hPval⟩)

inductive ProphecyProcRed_Star (D : List Network.ProcDef) : Proc → Proc → Prop where
  | refl (P : Proc) : ProphecyProcRed_Star D P P
  | step (P1 P2 P3 : Proc) : ProphecyProcRed D P1 P2 → ProphecyProcRed_Star D P2 P3 → ProphecyProcRed_Star D P1 P3

inductive ProphecyStep_Star (D : List Network.ProcDef) : Network.Network → Network.Network → Prop where
  | refl (N : Network.Network) : ProphecyStep_Star D N N
  | step (N1 N2 N3 : Network.Network) : ProphecyStep D N1 N2 → ProphecyStep_Star D N2 N3 → ProphecyStep_Star D N1 N3

theorem lem_prophecy_sub
    -- (hWFD : Network.WFProcDefs F D)
    (hProphecy : ProphecyProcRed D P P') (v: Network.Val) (i : ℕ):
    ProphecyProcRed D (substProc i v P) (substProc i v P') := by
  cases hProphecy with
  | step Δ Δ' O hRed =>
    cases O with
    | hole =>
      simp [DegenerateCtx.fill]
      cases hRed with
      | compute _ _ hCompute =>
        cases hCompute with
        | pApp t R v' =>
          simp [substProc, substVal]
          sorry
        | pIfTrue _ pe =>
          simp [substProc, substVal]
          exact ProphecyProcRed.step _ _ (DegenerateCtx.hole) (ProphecyRed.compute _ _ (ProcRed.pIfTrue _ _))
        | pIfFalse pt _ =>
          simp [substProc, substVal]
          exact ProphecyProcRed.step _ _ (DegenerateCtx.hole) (ProphecyRed.compute _ _ (ProcRed.pIfFalse _ _))
        | pBot =>
          simp [substProc, substVal]
          exact ProphecyProcRed.step _ _ (DegenerateCtx.hole) (ProphecyRed.compute _ _ (ProcRed.pBot))
        | pFix t R v =>
          simp [substProc, substVal]
          -- exact ProphecyProcRed.step _ _ (DegenerateCtx.hole) (ProphecyRed.compute _ _ (ProcRed.pFix _ _ _))
          sorry
        | pDef f ps qs t ē P hDef hLen =>
          simp [substProc]
          -- TODO: need well-formedness of D to show that P is closed
          sorry
        | pHandle E h v' hEff =>
          cases h with
          | mk eff tx tk R_eff tr R_ret =>
            simp [substProc, Handler.eff, Handler.contVarTy, Handler.effBody]
            simp [Handler.eff] at hEff
            sorry
        | pReturn h v =>
          cases h with
          | mk eff tx tk R_eff tr R_ret =>
            simp [substProc, Handler.retBody]
            sorry
      | prune q br br' hSub =>
        simp [substProc]
        have hSub' : (substBrs i v br') ⊆ (substBrs i v br) := by sorry
        exact ProphecyProcRed.step _ _ (DegenerateCtx.hole) (ProphecyRed.prune q (substBrs i v br) (substBrs i v br') hSub')
      | commute => sorry
      | bottom R =>
        simp [substProc, substVal]
        exact ProphecyProcRed.step _ _ (DegenerateCtx.hole) (ProphecyRed.bottom _)
    | frame F O' =>
      simp [DegenerateCtx.fill]
      sorry
    | degFrame B O' =>
      simp [DegenerateCtx.fill]
      sorry
    | offer => sorry
    | lam t O' =>
      simp [DegenerateCtx.fill, substProc, substVal]
      -- have h' := lem_prophecy_sub hWFD (ProphecyProcRed.step _ _ O' hRed) v (i + 1)
      sorry
    | appR R O' =>
      simp [DegenerateCtx.fill, substProc]
      -- have h' := lem_prophecy_sub hWFD (ProphecyProcRed.step _ _ O' hRed) v i
      sorry
    | ifThen R O' R' =>
      simp [DegenerateCtx.fill, substProc]
      -- have h' := lem_prophecy_sub hWFD (ProphecyProcRed.step _ _ O' hRed) v (i + 1)
      sorry
    | ifElse R R' O'=>
      simp [DegenerateCtx.fill, substProc]
      -- have h' := lem_prophecy_sub hWFD (ProphecyProcRed.step _ _ O' hRed) v (i + 1)
      sorry
    | handle R HO' =>
      simp [DegenerateCtx.fill, substProc]
      -- have h' := lem_prophecy_sub hWFD (ProphecyProcRed.step _ _ O' hRed) v (i + 1)
      sorry
    | fix t O' =>
      simp [DegenerateCtx.fill, substProc, substVal]
      -- have h' := lem_prophecy_sub hWFD (ProphecyProcRed.step _ _ O' hRed) v (i + 2)
      sorry

theorem lem_prophecy_shiftVal
    (h: ProphecyProcRed D (.val v) (.val v')) (c d : ℕ) :
    ProphecyProcRed D (.val (Network.shiftVal c d v)) (.val (Network.shiftVal c d v')) := by
  generalize hQ : Proc.val v = Q at h
  generalize hQ' : Proc.val v' = Q' at h
  cases h with
  | step Δ Δ' O hRed =>
    cases O with
    | hole =>
      simp [DegenerateCtx.fill] at hQ hQ'
      cases hRed with
      | compute _ _ hCompute =>
        rw [←hQ, ←hQ'] at hCompute
        cases hCompute
      | prune q branches branches' hSub => contradiction
      | commute F B P =>
        cases F with
        | _ => simp [Network.Frame.fill] at hQ
      | bottom R => contradiction
    | frame F O' =>
      cases F with
      | _ => simp [DegenerateCtx.fill, Network.Frame.fill] at hQ
    | degFrame B O' =>
      cases B with
      | _ => simp [DegenerateCtx.fill, DegenerateFrame.fill] at hQ
    | lam t O' =>
      simp [DegenerateCtx.fill] at hQ hQ'
      subst hQ hQ'
      simp [Network.shiftVal]
      sorry
    | fix t O' => sorry
    | _ => simp [DegenerateCtx.fill] at hQ hQ'

theorem lem_sub_prophecy
    (hProphecy: ProphecyProcRed D (.val v) (.val v')) (P : Proc) (i : ℕ):
    ProphecyProcRed_Star D (substProc i v P) (substProc i v' P) := by
  cases P with
  | val vP =>
    cases vP with
    | var x =>
      -- simp [substProc, substVal]
      by_cases hxi : x = i
      · simp [hxi, substProc, substVal]
        -- TODO: hProphecy is only possible if v and v' are wrapped inside a lam or fix degenerate context.
        sorry
      · simp [hxi, substProc, substVal]
        exact ProphecyProcRed_Star.refl _
    | lam t R =>
      simp [substProc, substVal]
      have h' := lem_sub_prophecy hProphecy R (i + 1)
      -- TODO: wrapping a lam degenerate frame around a ProphecyProcRed step is still a ProphecyProcRed step
      sorry
    | fix t R =>
      simp [substProc, substVal]
      have h' := lem_sub_prophecy hProphecy R (i + 2)
      -- TODO: similar to above
      sorry
    | _ =>
      simp [substProc, substVal]
      exact ProphecyProcRed_Star.refl _
  | app R1 R2 =>
    simp [substProc]
    sorry
  | ite R R1 R2 => sorry
  | select p l R => sorry
  | offer p br => sorry
  | handle R h => sorry
  | call f ps => sorry

theorem lem_raise_prophecy
    (E : Network.EvalCtx) (v : Network.Val) (eff : Effect)
    (hNotBound : eff ∉ E.boundHandlers)
    (hProphecy : ProphecyRed D (E.fill (Proc.app (Proc.val (Network.Val.raise eff)) (Proc.val v))) P1) :
    ∃ (E' : Network.EvalCtx) (v' : Network.Val),
      eff ∉ E'.boundHandlers ∧
      P1 = E'.fill (Proc.app (Proc.val (Network.Val.raise eff)) (Proc.val v')) ∧
      ProphecyProcRed_Refl D (E.fill (Proc.val (Network.Val.var 0))) (E'.fill (Proc.val (Network.Val.var 0))) := by
  sorry


-- Lift a ProcStep under a fixed value left argument in app.
private lemma procStep_wrap_appR {D : List Network.ProcDef} {P P' : Proc} {lbl : PLabel}
    (v : Network.Val) (hStep : ProcStep D P lbl P') :
    ProcStep D (Proc.app (Proc.val v) P) lbl (Proc.app (Proc.val v) P') := by
  rcases hStep with ⟨δ, δ', E, l, hRed⟩
  -- After rcases: P = E.fill δ, P' = E.fill δ', l = lbl.
  -- Rewrite both sides as (E ++ [appR v]).fill δ / δ'.
  have hfill : ∀ x, Network.EvalCtx.fill (E ++ [Network.Frame.appR v]) x =
      Proc.app (Proc.val v) (Network.EvalCtx.fill E x) := fun x => by
    rw [evalCtx_fill_append_singleton]; simp [Network.Frame.fill]
  simp only [← hfill]
  exact ProcStep.step δ δ' _ lbl hRed

-- Lift a ProcStep under a fixed right argument in app (step in function position).
private lemma procStep_wrap_appL {D : List Network.ProcDef} {P P' : Proc} {lbl : PLabel}
    (R : Proc) (hStep : ProcStep D P lbl P') :
    ProcStep D (Proc.app P R) lbl (Proc.app P' R) := by
  rcases hStep with ⟨δ, δ', E, l, hRed⟩
  have hfill : ∀ x, Network.EvalCtx.fill (E ++ [Network.Frame.appL R]) x =
      Proc.app (Network.EvalCtx.fill E x) R := fun x => by
    rw [evalCtx_fill_append_singleton]; simp [Network.Frame.fill]
  simp only [← hfill]
  exact ProcStep.step δ δ' _ lbl hRed

-- Lift ProphecyProcRed_Star under a fixed right argument in app (step in function position).
private lemma prophecyProcRed_star_appL {D : List Network.ProcDef} {P P' : Proc}
    (R : Proc) (hProp : ProphecyProcRed_Star D P P') :
    ProphecyProcRed_Star D (Proc.app P R) (Proc.app P' R) := by
  induction hProp with
  | refl => exact ProphecyProcRed_Star.refl _
  | step A B C hAB _ ih =>
    rcases hAB with ⟨α, β, O', hR'⟩
    exact ProphecyProcRed_Star.step _ _ _
      (ProphecyProcRed.step α β (DegenerateCtx.frame (Network.Frame.appL R) O') hR')
      ih

-- Lift a ProcStep under a fixed then/else in ite (step in condition position).
private lemma procStep_wrap_ite {D : List Network.ProcDef} {P P' : Proc} {lbl : PLabel}
    (R1 R2 : Proc) (hStep : ProcStep D P lbl P') :
    ProcStep D (Proc.ite P R1 R2) lbl (Proc.ite P' R1 R2) := by
  rcases hStep with ⟨δ, δ', E, l, hRed⟩
  have hfill : ∀ x, Network.EvalCtx.fill (E ++ [Network.Frame.ite R1 R2]) x =
      Proc.ite (Network.EvalCtx.fill E x) R1 R2 := fun x => by
    rw [evalCtx_fill_append_singleton]; simp [Network.Frame.fill]
  simp only [← hfill]
  exact ProcStep.step δ δ' _ lbl hRed

-- Lift ProphecyProcRed_Star under a fixed then/else in ite (step in condition position).
private lemma prophecyProcRed_star_ite {D : List Network.ProcDef} {P P' : Proc}
    (R1 R2 : Proc) (hProp : ProphecyProcRed_Star D P P') :
    ProphecyProcRed_Star D (Proc.ite P R1 R2) (Proc.ite P' R1 R2) := by
  induction hProp with
  | refl => exact ProphecyProcRed_Star.refl _
  | step A B C hAB _ ih =>
    rcases hAB with ⟨α, β, O', hR'⟩
    exact ProphecyProcRed_Star.step _ _ _
      (ProphecyProcRed.step α β (DegenerateCtx.frame (Network.Frame.ite R1 R2) O') hR')
      ih

-- Lift ProphecyProcRed_Star under a fixed left argument in app.
private lemma prophecyProcRed_star_appR {D : List Network.ProcDef} {P P' : Proc}
    (R : Proc) (hProp : ProphecyProcRed_Star D P P') :
    ProphecyProcRed_Star D (Proc.app R P) (Proc.app R P') := by
  induction hProp with
  | refl => exact ProphecyProcRed_Star.refl _
  | step A B C hAB _ ih =>
    rcases hAB with ⟨α, β, O', hR'⟩
    exact ProphecyProcRed_Star.step _ _ _
      (ProphecyProcRed.step α β (DegenerateCtx.appR R O') hR')
      ih

-- Prophecy Theorem (Completeness)

-- DegenerateCtx is mutually inductive with DegenerateHdlCtx so `induction` is unavailable.
-- This auxiliary takes O explicitly to allow `termination_by sizeOf O`.
private theorem lem_prophecy_completeness_proc_aux
    {D : List Network.ProcDef} {Δ Δ' : Proc} {lbl : PLabel} {P2 : Proc}
    (O : DegenerateCtx)
    (hPropRed : ProphecyRed D Δ Δ')
    (hStep : ProcStep D (O.fill Δ') lbl P2) :
    ∃ P3,
      (ProcStep D (O.fill Δ) lbl P3 ∨ (∃ P', ProcStep D (O.fill Δ) .silent P' ∧ ProcStep D P' lbl P3))
      ∧ ProphecyProcRed_Star D P3 P2 := by
  cases O with

  -- ─── Case O = hole ───────────────────────────────────────────────────────
  -- P = Δ, P1 = Δ', hStep : ProcStep D Δ' lbl P2
  -- Case split on the prophecy reduction rule.
  | hole =>
    simp only [DegenerateCtx.fill] at hStep ⊢
    cases hPropRed with

    | compute _ _ hCompute =>
      -- (compute): Δ --τ--> Δ'.  P --τ--> P1 --μ--> P2.  P3 = P2.
      exact ⟨P2, Or.inr ⟨Δ', ProcStep.step Δ Δ' [] .silent hCompute, hStep⟩,
             ProphecyProcRed_Star.refl _⟩

    | prune q branches branches' hSub =>
      -- P = offer q branches, P1 = offer q branches', P1 --μ--> P2.
      -- Step must have E = [] (no frame produces offer), so hRed = ProcRed.offer.
      -- (l', body) ∈ branches' ⊆ branches, so P can take the same step. P3 = P2.
      generalize hQ : Proc.offer q branches' = Q at hStep
      rcases hStep with ⟨δ, δ', E, lbl', hRed⟩
      obtain ⟨rfl, rfl⟩ := fill_offer_inv E δ q branches' hQ.symm
      simp only [Network.EvalCtx.fill, List.foldl] at *
      cases hRed with
      | offer _ l' _ _ hmem =>
        exact ⟨δ', Or.inl (ProcStep.step _ δ' [] (.offerL q l') (ProcRed.offer q l' branches δ' (hSub hmem))),
               ProphecyProcRed_Star.refl _⟩

    | commute F B R hNotRaise =>
      -- (commute): P = F.fill (B.fill R), P1 = B.fill (F.fill R).
      -- Case split on the shape of B.
      cases B with
      | select p l =>
        -- P1 = select p l (F.fill R).  No frame produces select, so E = [] and hRed = choice.
        -- P = F.fill (select p l R) takes the same step via EvalCtx [F].  P3 = F.fill R = P2.
        simp only [DegenerateFrame.fill] at *
        generalize hQ : Proc.select p l (Network.Frame.fill F R) = Q at hStep
        rcases hStep with ⟨δ, δ', E, lbl', hRed⟩
        obtain ⟨rfl, rfl⟩ := fill_select_inv E δ p l (Network.Frame.fill F R) hQ.symm
        simp only [Network.EvalCtx.fill, List.foldl] at *
        cases hRed with
        | choice _ _ _ =>
          exact ⟨Network.Frame.fill F R,
            Or.inl (ProcStep.step _ _ [F] (.selectL p l) (ProcRed.choice p l R)),
            ProphecyProcRed_Star.refl _⟩
      | offer p l =>
        -- P1 = offer p [(l, F.fill R)].  No frame produces offer, so E = [] and hRed = offer.
        -- The single branch (l, F.fill R) ∈ P1 maps to (l, R) ∈ P via [F]. P3 = F.fill R = P2.
        simp only [DegenerateFrame.fill] at *
        generalize hQ : Proc.offer p [(l, Network.Frame.fill F R)] = Q at hStep
        rcases hStep with ⟨δ, δ', E, lbl', hRed⟩
        obtain ⟨rfl, rfl⟩ := fill_offer_inv E δ p [(l, Network.Frame.fill F R)] hQ.symm
        simp only [Network.EvalCtx.fill, List.foldl] at *
        cases hRed with
        | offer _ l'' _ _ hmem =>
          -- obtain replaces l by l'' (direction: l := l''), so use l'' throughout
          obtain ⟨rfl, rfl⟩ : l'' = l ∧ δ' = Network.Frame.fill F R :=
            Prod.mk.inj (List.mem_singleton.mp hmem)
          exact ⟨Network.Frame.fill F R,
            Or.inl (ProcStep.step _ _ [F] (.offerL p l'') (ProcRed.offer p l'' [(l'', R)] R (by simp))),
            ProphecyProcRed_Star.refl _⟩
      | lamapp τ R' =>
        -- P1 = app (val (lam τ (F.fill R))) L.
        -- (a) L is a value: step is β, P2 = (F.fill R)[0 := L] = F.fill (R[0 := L]).
        --     P takes the same β step.  P --τ--> P3 = P2.
        -- (b) L is not a value: step reduces L to L', P2 = app (val (lam τ (F.fill R))) L'.
        --     P --μ--> P3 = F.fill (app (val (lam τ R)) L') ~> P2 by one (commute) step.
        -- Note: hNotRaise ensures L is not a raise expression (excludes raise-in-arg case).
        -- TODO: decompose hStep; case-split on E ([] vs [appR (lam τ (F.fill R))] ++ E').
        simp only [DegenerateFrame.fill] at *
        by_cases hVal : ∃ (L : Network.Val), R' = Proc.val L
        · rcases hVal with ⟨L, hVal⟩
          subst hVal
          sorry
        · sorry

    | bottom R =>
      -- (bottom): P = app (val bot) R, P1 = app (val (lam bot (val bot))) R.
      -- (DegenerateCtx.fill was already simplified by the hole => simp above.)
      generalize hQ : Proc.app (Proc.val (Network.Val.lam Network.Ty.bot (Proc.val Network.Val.bot))) R = Q
        at hStep
      rcases hStep with ⟨δ, δ', E, lbl', hRed⟩
      rcases fill_app_inv E δ
              (Proc.val (Network.Val.lam Network.Ty.bot (Proc.val Network.Val.bot))) R hQ.symm with
        ⟨rfl, rfl⟩ | ⟨E', rfl, hP⟩ | ⟨E', v, rfl, hR, hPval⟩

      · -- E = []: top-level step on app (val (lam bot (val bot))) R
        -- Only pApp can fire (function = val (lam bot (val bot))), forcing R = val v.
        simp only [Network.EvalCtx.fill, List.foldl] at *
        -- P2 = δ'. hRed : ProcRed D (app (val (lam bot (val bot))) R) lbl' δ'
        cases hRed with
        | pApp ty body v =>
          -- Lean unifies: ty = bot, body = val bot, R = val v.
          -- δ' = substProc 0 v (val bot) = val bot.
          -- (a) v = bot: P = app (val bot) (val bot) --pBot--> val bot
          -- (b) v ≠ bot: P = app (val bot) (val v) has no matching step
          --     (pBot needs both args = val bot; no other rule applies).
          --     This case requires a typing hypothesis (well-typed bot-application
          --     implies the argument also has type bot, hence equals val bot).
          by_cases hVBot : v = Network.Val.bot
          · subst hVBot
            simp [substProc, substVal]
            exact ⟨Proc.val Network.Val.bot,
              Or.inl (ProcStep.step _ _ [] .silent Network.ProcRed.pBot),
              ProphecyProcRed_Star.refl _⟩
          · -- Semantic gap: app (val bot) (val v) with v ≠ bot has no ProcRed rule.
            -- Requires typing to establish v = bot.

            sorry

      · -- E = E' ++ [appL R]: step inside the function position.
        -- But the function (val (lam bot (val bot))) is a value, so this is impossible.
        obtain ⟨rfl, rfl⟩ := evalCtx_fill_ne_val E' δ
            (Network.Val.lam Network.Ty.bot (Proc.val Network.Val.bot)) hP
        -- δ = val (lam bot (val bot)) is a value; no ProcRed rule applies.
        cases hRed

      · -- E = E' ++ [appR v]: step inside R, so v = lam bot (val bot) (from hPval).
        -- P2 = app (val v) (E'.fill δ').
        -- P = app (val bot) R = app (val bot) (E'.fill δ)   (since hR : E'.fill δ = R).
        -- Step: P --lbl'--> app (val bot) (E'.fill δ')  via (E' ++ [appR Val.bot]).
        -- Prophecy: app (val bot) (E'.fill δ') ~> P2 via bottom.
        rw [evalCtx_fill_append_singleton] at *
        simp only [Network.Frame.fill] at *
        have hveq := Proc.val.inj hPval
        -- hveq : Val.lam bot (val bot) = v
        subst hveq
        -- P2 = app (val (lam bot (val bot))) (E'.fill δ')
        -- hR  : E'.fill δ = R
        refine ⟨Proc.app (Proc.val Network.Val.bot) (Network.EvalCtx.fill E' δ'),
          Or.inl ?_, ?_⟩
        · -- ProcStep D (app (val bot) R) lbl' (app (val bot) (E'.fill δ'))
          rw [show Proc.app (Proc.val Network.Val.bot) R =
                Network.EvalCtx.fill (E' ++ [Network.Frame.appR Network.Val.bot]) δ from by
                rw [evalCtx_fill_append_singleton]; simp [Network.Frame.fill, hR],
              show Proc.app (Proc.val Network.Val.bot) (Network.EvalCtx.fill E' δ') =
                Network.EvalCtx.fill (E' ++ [Network.Frame.appR Network.Val.bot]) δ' from by
                rw [evalCtx_fill_append_singleton]; simp [Network.Frame.fill]]
          exact ProcStep.step δ δ' _ lbl hRed
        · -- ProphecyProcRed_Star D (app (val bot) (E'.fill δ')) (app (val (lam bot (val bot))) (E'.fill δ'))
          exact ProphecyProcRed_Star.step _ _ _
            (ProphecyProcRed.step _ _ DegenerateCtx.hole
              (ProphecyRed.bottom (Network.EvalCtx.fill E' δ')))
            (ProphecyProcRed_Star.refl _)

  -- ─── Case O = frame F rest ───────────────────────────────────────────────
  -- P = F.fill (rest.fill Δ), P1 = F.fill (rest.fill Δ')
  -- hStep : ProcStep D (F.fill (rest.fill Δ')) lbl P2
  -- IH: lem_prophecy_completeness_proc (ProphecyProcRed.step Δ Δ' rest hPropRed) _
  | frame F rest =>
    simp only [DegenerateCtx.fill] at hStep ⊢
    cases F with
    | appL R =>
      -- P = app (rest.fill Δ) R, P1 = app (rest.fill Δ') R.
      simp only [Network.Frame.fill] at hStep ⊢
      generalize hQ : Proc.app (rest.fill Δ') R = Q at hStep
      rcases hStep with ⟨δ, δ', E, l, hRed⟩
      rcases fill_app_inv E δ (rest.fill Δ') R hQ.symm with
        ⟨rfl, rfl⟩ | ⟨E', rfl, hP⟩ | ⟨E', v, rfl, hInner, hPval⟩
      · simp only [Network.EvalCtx.fill, List.foldl] at *
        by_cases hVal : ∃ (v : Network.Val), rest.fill Δ = Proc.val v
        · rcases hVal with ⟨v, hVal⟩
          rw [hVal]
          cases rest with
          | lam t O'' =>
            simp [DegenerateCtx.fill] at *
            cases hRed with
            | pApp _ _ v' =>
              subst hVal
              exact ⟨substProc 0 v' (O''.fill Δ),
                Or.inl (ProcStep.step _ _ [] .silent (ProcRed.pApp t (O''.fill Δ) v')),
                ProphecyProcRed_Star.step _ _ _ (lem_prophecy_sub (ProphecyProcRed.step _ _ O'' hPropRed) v' 0) (ProphecyProcRed_Star.refl _)⟩
          | hole =>
            simp [DegenerateCtx.fill] at *
            cases hPropRed with
            | compute _ _ hStep =>
              cases hStep with | _ => contradiction
            | prune => contradiction
            | commute F B P =>
              cases F with | _ => contradiction
            | bottom => contradiction
          | frame F => cases F with | _ => contradiction
          | degFrame B => cases B with | _ => contradiction
          | fix t O'' =>
            simp [DegenerateCtx.fill] at *
            cases hRed with
            | pFix _ _ v' =>
              subst hVal
              exact ⟨substProc 0 v' (substProc 1 (Network.Val.fix t (O''.fill Δ)) (O''.fill Δ)),
                -- Or.inl (ProcStep.step _ _ [] .silent (ProcRed.pApp t (O''.fill Δ) v')),
                Or.inl (ProcStep.step _ _ [] .silent (ProcRed.pFix t (O''.fill Δ) v')),
                ProphecyProcRed_Star.step _ _ _
                  -- TODO: for the remaining sorry, we need to apply a combination of lem_prophecy_sub and lem_sub_prophecy
                  (lem_prophecy_sub (by sorry) v' 0)
                  (ProphecyProcRed_Star.refl _)⟩
          | _ => simp [DegenerateCtx.fill] at *
        · generalize hQ' : Proc.app (rest.fill Δ') R = Q' at hRed
          cases hRed with
          | pApp t body v =>
            obtain ⟨h, rfl⟩ := Network.Proc.app.inj hQ'
            -- rw [h]
            cases hPropRed with
            | compute _ _ hStep => sorry
            | prune =>
              absurd hVal
              -- exact ⟨_, h⟩
              sorry
            | _ =>
              sorry
          | _ => sorry
      · -- E = E' ++ [appL R]: step inside rest.fill Δ' (function position). Apply IH.
        rw [evalCtx_fill_append_singleton] at *
        simp only [Network.Frame.fill] at *
        have hInnerStep : ProcStep D (rest.fill Δ') lbl (Network.EvalCtx.fill E' δ') :=
          hP ▸ ProcStep.step δ δ' E' lbl hRed
        rcases lem_prophecy_completeness_proc_aux rest hPropRed hInnerStep with
          ⟨P3', hStep3, hProp3⟩
        refine ⟨Proc.app P3' R, ?_, ?_⟩
        · rcases hStep3 with hDirect | ⟨Pmid, hSilent, hLabeled⟩
          · exact Or.inl (procStep_wrap_appL R hDirect)
          · exact Or.inr ⟨Proc.app Pmid R,
              procStep_wrap_appL R hSilent, procStep_wrap_appL R hLabeled⟩
        · exact prophecyProcRed_star_appL R hProp3
      · -- E = E' ++ [appR v]: step inside R with rest.fill Δ' = val v.
        -- To use appR v from P = app (rest.fill Δ) R we need rest.fill Δ to be
        -- a value too. The prophecy on rest doesn't guarantee this directly.
        -- Gap: requires knowing the prophecy corresponds to a compute (silent) step.
        rw [evalCtx_fill_append_singleton] at *
        simp only [Network.Frame.fill] at *
        sorry
    | appR v =>
      -- P = app (val v) (rest.fill Δ), P1 = app (val v) (rest.fill Δ').
      simp only [Network.Frame.fill] at hStep ⊢
      generalize hQ : Proc.app (Proc.val v) (rest.fill Δ') = Q at hStep
      rcases hStep with ⟨δ, δ', E, l, hRed⟩
      rcases fill_app_inv E δ (Proc.val v) (rest.fill Δ') hQ.symm with
        ⟨rfl, rfl⟩ | ⟨E', rfl, hP⟩ | ⟨E', v', rfl, hInner, hPval⟩
      · -- E = []: top-level step on app (val v) (rest.fill Δ').
        -- Requires rest.fill Δ' to be a value. Same gap as in DegenerateCtx.appR.
        -- Gap: requires knowing the prophecy step on rest is a compute step.
        simp only [Network.EvalCtx.fill, List.foldl] at *
        sorry
      · -- E = E' ++ [appL (rest.fill Δ')]: step inside val v. Impossible (val is a value).
        obtain ⟨rfl, rfl⟩ := evalCtx_fill_ne_val E' δ v hP
        cases hRed
      · -- E = E' ++ [appR v']: step inside rest.fill Δ' with val v = val v' so v' = v.
        rw [evalCtx_fill_append_singleton] at *
        simp only [Network.Frame.fill] at *
        have hveq := Proc.val.inj hPval
        subst hveq
        have hInnerStep : ProcStep D (rest.fill Δ') lbl (Network.EvalCtx.fill E' δ') :=
          hInner ▸ ProcStep.step δ δ' E' lbl hRed
        rcases lem_prophecy_completeness_proc_aux rest hPropRed hInnerStep with
          ⟨P3', hStep3, hProp3⟩
        refine ⟨Proc.app (Proc.val v) P3', ?_, ?_⟩
        · rcases hStep3 with hDirect | ⟨Pmid, hSilent, hLabeled⟩
          · exact Or.inl (procStep_wrap_appR v hDirect)
          · exact Or.inr ⟨Proc.app (Proc.val v) Pmid,
              procStep_wrap_appR v hSilent, procStep_wrap_appR v hLabeled⟩
        · exact prophecyProcRed_star_appR (Proc.val v) hProp3
    | ite R1 R2 =>
      -- P = ite (rest.fill Δ) R1 R2, P1 = ite (rest.fill Δ') R1 R2.
      simp only [Network.Frame.fill] at hStep ⊢
      generalize hQ : Proc.ite (rest.fill Δ') R1 R2 = Q at hStep
      rcases hStep with ⟨δ, δ', E, l, hRed⟩
      rcases fill_ite_inv E δ (rest.fill Δ') R1 R2 hQ.symm with
        ⟨rfl, rfl⟩ | ⟨E', rfl, hR⟩
      · -- E = []: top-level step (pIfTrue or pIfFalse); rest.fill Δ' is a bool value.
        -- Same gap as appL: the prophecy might not be a compute step.
        -- Gap: requires knowing the prophecy on rest is a compute step.
        simp only [Network.EvalCtx.fill, List.foldl] at *
        sorry
      · -- E = E' ++ [ite R1 R2]: step inside condition rest.fill Δ'. Apply IH.
        rw [evalCtx_fill_append_singleton] at *
        simp only [Network.Frame.fill] at *
        have hInnerStep : ProcStep D (rest.fill Δ') lbl (Network.EvalCtx.fill E' δ') :=
          hR ▸ ProcStep.step δ δ' E' lbl hRed
        rcases lem_prophecy_completeness_proc_aux rest hPropRed hInnerStep with
          ⟨P3', hStep3, hProp3⟩
        refine ⟨Proc.ite P3' R1 R2, ?_, ?_⟩
        · rcases hStep3 with hDirect | ⟨Pmid, hSilent, hLabeled⟩
          · exact Or.inl (procStep_wrap_ite R1 R2 hDirect)
          · exact Or.inr ⟨Proc.ite Pmid R1 R2,
              procStep_wrap_ite R1 R2 hSilent, procStep_wrap_ite R1 R2 hLabeled⟩
        · exact prophecyProcRed_star_ite R1 R2 hProp3
    | handle h =>
      -- P = handle (rest.fill Δ) h, P1 = handle (rest.fill Δ') h.
      -- E = [], step = pReturn: rest.fill Δ' is a value → compute gap.
      -- E = [], step = pHandle: rest.fill Δ' = E'[raise eff v] → compute gap or direct step.
      -- E = [handle h] ++ E': IH + wrap. Requires handle inversion lemma (not yet available).
      -- Gap: handle-frame inversion and the top-level cases need auxiliary lemmas.
      simp only [Network.Frame.fill] at hStep ⊢
      sorry

  -- ─── Case O = degFrame B rest ────────────────────────────────────────────
  -- (degFrame B rest).fill Δ = rest.fill (B.fill Δ)
  -- P = rest.fill (B.fill Δ), P1 = rest.fill (B.fill Δ')
  -- IH: apply lem_prophecy_completeness_proc to rest with a lifted ProphecyRed for B.fill Δ ~> B.fill Δ'
  | degFrame B rest =>
    simp only [DegenerateCtx.fill, DegenerateFrame.fill] at hStep ⊢
    cases B with
    | select p l =>
      -- B.fill Δ = select p l Δ, B.fill Δ' = select p l Δ'.
      -- Build ProphecyRed D (select p l Δ) (select p l Δ') via ProphecyRed.commute,
      -- then apply IH for rest.
      -- TODO: construct the lifted ProphecyProcRed witness and apply IH
      sorry
    | offer p l =>
      -- B.fill Δ = offer p [(l, Δ)], B.fill Δ' = offer p [(l, Δ')].
      -- Build ProphecyRed via ProphecyRed.prune (single-branch sub-list), apply IH for rest.
      -- TODO: construct lifted witness and apply IH
      sorry
    | lamapp τ L =>
      -- B.fill Δ = app (val (lam τ Δ)) L, B.fill Δ' = app (val (lam τ Δ')) L.
      -- This is the paper's case O = B[O'] with B = (λx:τ. •) L.
      -- Build ProphecyRed for the lamapp-wrapped terms (via ProphecyRed.commute applied to the
      -- lam frame and the underlying hPropRed), then apply IH for rest.
      -- TODO: construct lifted ProphecyProcRed and apply IH
      sorry

  -- ─── Case O = offer p l rest branches ────────────────────────────────────
  -- P = offer p ([(l, rest.fill Δ)] ++ branches), P1 = offer p ([(l, rest.fill Δ')] ++ branches)
  -- Step from P1 selects branch l' from the list.
  --   l' = l: step enters rest.fill Δ'. Apply IH to rest; result gives step from rest.fill Δ, wrap.
  --   l' ≠ l: step enters branches, which P shares unchanged.  P --μ--> P3 = P2.
  -- TODO: decompose hStep; case-split on which branch is selected.
  | offer p l rest branches =>
    simp only [DegenerateCtx.fill] at hStep ⊢
    sorry

  -- ─── Case O = lam τ rest ─────────────────────────────────────────────────
  -- P1 = val (lam τ (rest.fill Δ')) is a value; no eval context reaches inside a λ-body.
  -- hStep : ProcStep D (val (lam τ ...)) lbl P2 is vacuously false.
  -- TODO: prove ProcStep on a val is impossible (no matching ProcRed rule whose EvalCtx.fill
  --       produces a val) and derive contradiction.
  | lam τ rest =>
    simp only [DegenerateCtx.fill] at hStep ⊢
    exact absurd hStep (fun h => ProcStep_val_false D _ lbl P2 h)

  -- ─── Case O = ifThen R rest R2 ───────────────────────────────────────────
  -- P  = ite R (rest.fill Δ)  R2
  -- P1 = ite R (rest.fill Δ') R2
  -- Split on whether the step reduces the whole ite (pIfTrue/pIfFalse on R)
  -- or steps inside R via a trailing Frame.ite eval-context.
  | ifThen R rest R2 =>
    simp only [DegenerateCtx.fill] at hStep ⊢
    generalize hQ : Proc.ite R (rest.fill Δ') R2 = Q at hStep
    rcases hStep with ⟨δ, δ', E, lbl', hRed⟩
    -- hQ : ite R (rest.fill Δ') R2 = E.fill δ
    rcases fill_ite_inv E δ R (rest.fill Δ') R2 hQ.symm with ⟨rfl, rfl⟩ | ⟨E', rfl, hR⟩
    · -- E = [], δ = ite R (rest.fill Δ') R2
      -- hRed : ProcRed D (ite R (rest.fill Δ') R2) lbl' δ'
      -- P2 (in goal) = δ'
      simp only [Network.EvalCtx.fill, List.foldl] at *
      cases hRed with
      | pIfTrue =>
        -- R = val true, δ' = rest.fill Δ', lbl' = silent
        exact ⟨rest.fill Δ,
          Or.inl (ProcStep.step _ _ [] .silent (Network.ProcRed.pIfTrue (rest.fill Δ) R2)),
          ProphecyProcRed_Star.step _ _ _
            (ProphecyProcRed.step Δ Δ' rest hPropRed) (ProphecyProcRed_Star.refl _)⟩
      | pIfFalse =>
        -- R = val false, δ' = R2, lbl' = silent
        exact ⟨R2,
          Or.inl (ProcStep.step _ _ [] .silent (Network.ProcRed.pIfFalse (rest.fill Δ) R2)),
          ProphecyProcRed_Star.refl _⟩
    · -- E = E' ++ [Frame.ite (rest.fill Δ') R2], E'.fill δ = R
      -- hRed : ProcRed D δ lbl' δ'
      -- P2 (in goal) = ite (E'.fill δ') (rest.fill Δ') R2
      -- Take P3 = ite (E'.fill δ') (rest.fill Δ) R2
      refine ⟨Proc.ite (Network.EvalCtx.fill E' δ') (rest.fill Δ) R2, Or.inl ?_, ?_⟩
      · -- ProcStep D (ite R (rest.fill Δ) R2) lbl (ite (E'.fill δ') (rest.fill Δ) R2)
        rw [show Proc.ite R (rest.fill Δ) R2 =
              Network.EvalCtx.fill (E' ++ [Network.Frame.ite (rest.fill Δ) R2]) δ from by
              rw [evalCtx_fill_append_singleton]; simp only [Network.Frame.fill]; rw [hR],
            show Proc.ite (Network.EvalCtx.fill E' δ') (rest.fill Δ) R2 =
              Network.EvalCtx.fill (E' ++ [Network.Frame.ite (rest.fill Δ) R2]) δ' from by
              rw [evalCtx_fill_append_singleton]; simp only [Network.Frame.fill]]
        exact ProcStep.step δ δ' _ lbl hRed
      · -- ProphecyProcRed_Star D P3 P2
        -- P2 = (E' ++ [Frame.ite (rest.fill Δ') R2]).fill δ' = ite (E'.fill δ') (rest.fill Δ') R2
        have hP2 : Network.EvalCtx.fill (E' ++ [Network.Frame.ite (rest.fill Δ') R2]) δ' =
            Proc.ite (Network.EvalCtx.fill E' δ') (rest.fill Δ') R2 := by
          simp [Network.EvalCtx.fill, List.foldl_append, Network.Frame.fill]
        simp only [hP2]
        exact ProphecyProcRed_Star.step _ _ _
          (ProphecyProcRed.step Δ Δ' (DegenerateCtx.ifThen (Network.EvalCtx.fill E' δ') rest R2) hPropRed)
          (ProphecyProcRed_Star.refl _)

  -- ─── Case O = ifElse R R1 rest ───────────────────────────────────────────
  -- P  = ite R R1 (rest.fill Δ)
  -- P1 = ite R R1 (rest.fill Δ')
  -- Symmetric to ifThen: fill_ite_inv decomposes the step on P1 the same way.
  | ifElse R R1 rest =>
    simp only [DegenerateCtx.fill] at hStep ⊢
    generalize hQ : Proc.ite R R1 (rest.fill Δ') = Q at hStep
    rcases hStep with ⟨δ, δ', E, lbl', hRed⟩
    rcases fill_ite_inv E δ R R1 (rest.fill Δ') hQ.symm with ⟨rfl, rfl⟩ | ⟨E', rfl, hR⟩
    · -- E = [], δ = ite R R1 (rest.fill Δ')
      simp only [Network.EvalCtx.fill, List.foldl] at *
      cases hRed with
      | pIfTrue =>
        -- R = val true, δ' = R1, P2 = R1
        exact ⟨R1,
          Or.inl (ProcStep.step _ _ [] .silent (Network.ProcRed.pIfTrue R1 (rest.fill Δ))),
          ProphecyProcRed_Star.refl _⟩
      | pIfFalse =>
        -- R = val false, δ' = rest.fill Δ', P2 = rest.fill Δ'
        exact ⟨rest.fill Δ,
          Or.inl (ProcStep.step _ _ [] .silent (Network.ProcRed.pIfFalse R1 (rest.fill Δ))),
          ProphecyProcRed_Star.step _ _ _
            (ProphecyProcRed.step Δ Δ' rest hPropRed) (ProphecyProcRed_Star.refl _)⟩
    · -- E = E' ++ [Frame.ite R1 (rest.fill Δ')], E'.fill δ = R
      -- P2 = ite (E'.fill δ') R1 (rest.fill Δ')
      -- Take P3 = ite (E'.fill δ') R1 (rest.fill Δ)
      refine ⟨Proc.ite (Network.EvalCtx.fill E' δ') R1 (rest.fill Δ), Or.inl ?_, ?_⟩
      · rw [show Proc.ite R R1 (rest.fill Δ) =
              Network.EvalCtx.fill (E' ++ [Network.Frame.ite R1 (rest.fill Δ)]) δ from by
              rw [evalCtx_fill_append_singleton]; simp only [Network.Frame.fill]; rw [hR],
            show Proc.ite (Network.EvalCtx.fill E' δ') R1 (rest.fill Δ) =
              Network.EvalCtx.fill (E' ++ [Network.Frame.ite R1 (rest.fill Δ)]) δ' from by
              rw [evalCtx_fill_append_singleton]; simp only [Network.Frame.fill]]
        exact ProcStep.step δ δ' _ lbl hRed
      · have hP2 : Network.EvalCtx.fill (E' ++ [Network.Frame.ite R1 (rest.fill Δ')]) δ' =
            Proc.ite (Network.EvalCtx.fill E' δ') R1 (rest.fill Δ') := by
          simp [Network.EvalCtx.fill, List.foldl_append, Network.Frame.fill]
        simp only [hP2]
        exact ProphecyProcRed_Star.step _ _ _
          (ProphecyProcRed.step Δ Δ' (DegenerateCtx.ifElse (Network.EvalCtx.fill E' δ') R1 rest) hPropRed)
          (ProphecyProcRed_Star.refl _)

  -- ─── Case O = app R rest ───────────────────────────────────────────
  -- P = app R (rest.fill Δ), P1 = app R (rest.fill Δ').
  | appR R rest =>
    simp only [DegenerateCtx.fill] at hStep ⊢
    generalize hQ : Proc.app R (rest.fill Δ') = Q at hStep
    rcases hStep with ⟨δ, δ', E, lbl', hRed⟩
    rcases fill_app_inv E δ R (rest.fill Δ') hQ.symm with
      ⟨rfl, rfl⟩ | ⟨E', rfl, hP⟩ | ⟨E', v, rfl, hInner, hRval⟩

    · -- E = []: top-level step on app R (rest.fill Δ').
      -- This fires when rest.fill Δ' is a value and R has the right shape (e.g. lam, fix).
      -- Handling requires knowing whether the prophecy step on rest corresponds to a silent
      -- step (compute case) or purely structural rewriting (prune/commute/bottom).
      -- Leave as sorry: a full proof would case-split on hPropRed and show that
      -- rest.fill Δ can silent-step to rest.fill Δ' (compute) or take the same top-level
      -- step directly (if Δ = Δ', i.e. no change in the relevant part).
      sorry

    · -- E = E' ++ [appL (rest.fill Δ')]: step inside R (the function position).
      -- R = E'.fill δ, and the step does not touch rest.fill Δ' at all.
      -- Take the same step in P = app R (rest.fill Δ) via E' ++ [appL (rest.fill Δ)].
      -- P3 = app (E'.fill δ') (rest.fill Δ).
      -- ProphecyProcRed_Star: app (E'.fill δ') (rest.fill Δ) ~> app (E'.fill δ') (rest.fill Δ')
      --   via one prophecy step at DegenerateCtx.appR (E'.fill δ') rest.
      rw [evalCtx_fill_append_singleton] at *
      simp only [Network.Frame.fill] at *
      -- hP : E'.fill δ = R
      refine ⟨Proc.app (Network.EvalCtx.fill E' δ') (rest.fill Δ), Or.inl ?_, ?_⟩
      · rw [show Proc.app R (rest.fill Δ) =
              Network.EvalCtx.fill (E' ++ [Network.Frame.appL (rest.fill Δ)]) δ from by
              rw [evalCtx_fill_append_singleton]; simp [Network.Frame.fill, hP],
            show Proc.app (Network.EvalCtx.fill E' δ') (rest.fill Δ) =
              Network.EvalCtx.fill (E' ++ [Network.Frame.appL (rest.fill Δ)]) δ' from by
              rw [evalCtx_fill_append_singleton]; simp [Network.Frame.fill]]
        exact ProcStep.step δ δ' _ lbl hRed
      · -- P2 = app (E'.fill δ') (rest.fill Δ') after the simp above; one prophecy step suffices.
        exact ProphecyProcRed_Star.step _ _ _
          (ProphecyProcRed.step Δ Δ' (DegenerateCtx.appR (Network.EvalCtx.fill E' δ') rest) hPropRed)
          (ProphecyProcRed_Star.refl _)

    · -- E = E' ++ [appR v]: step inside rest.fill Δ' with R = val v.
      -- Apply IH (recursive call) to rest with the inner ProcStep.
      rw [evalCtx_fill_append_singleton] at *
      simp only [Network.Frame.fill] at *
      -- hRval : R = Proc.val v, hInner : E'.fill δ = rest.fill Δ'
      subst hRval
      -- Inner step: ProcStep D (rest.fill Δ') lbl (E'.fill δ')
      have hInnerStep : ProcStep D (rest.fill Δ') lbl (Network.EvalCtx.fill E' δ') :=
        hInner ▸ ProcStep.step δ δ' E' lbl hRed
      -- IH applied to rest
      rcases lem_prophecy_completeness_proc_aux rest hPropRed hInnerStep with
        ⟨P3', hStep3, hProp3⟩
      -- Wrap result: P3_out = app (val v) P3'
      refine ⟨Proc.app (Proc.val v) P3', ?_, ?_⟩
      · rcases hStep3 with hDirect | ⟨Pmid, hSilent, hLabeled⟩
        · exact Or.inl (procStep_wrap_appR v hDirect)
        · exact Or.inr ⟨Proc.app (Proc.val v) Pmid,
            procStep_wrap_appR v hSilent, procStep_wrap_appR v hLabeled⟩
      · -- P2 = app (val v) (E'.fill δ'), lift hProp3 under app (val v) –
        exact prophecyProcRed_star_appR (Proc.val v) hProp3

  -- ─── Case O = handle R hdlCtx ────────────────────────────────────────────
  -- (handle R hdlCtx).fill Δ = handle R (hdlCtx.fill Δ)
  -- The prophecy modifies the handler body.
  | handle R hdlCtx =>
    simp only [DegenerateCtx.fill] at hStep ⊢
    cases hdlCtx with
    | handler eff tx tk rest tr P_ret =>
      -- P = handle R (Handler.mk eff tx tk (rest.fill Δ) tr P_ret)
      -- P1 = handle R (Handler.mk eff tx tk (rest.fill Δ') tr P_ret)
      -- Step from P1: p-return (R is a value, fires ret body, unrelated to rest) → P3 = P2.
      -- Step from P1: p-handle (raise in R fires eff body = rest.fill Δ', then subst).
      --   By lem_prophecy-sub, we get a corresponding step from eff body = rest.fill Δ with ~>.
      -- TODO: case-split on step rule; apply lem_prophecy-sub for the subst case.
      sorry
    | return_ eff tx tk P_eff tr rest =>
      -- P = handle R (Handler.mk eff tx tk P_eff tr (rest.fill Δ))
      -- P1 = handle R (Handler.mk eff tx tk P_eff tr (rest.fill Δ'))
      -- Step from P1: p-return fires ret body = rest.fill Δ', then subst.
      -- By lem_prophecy-sub, step from ret body = rest.fill Δ gives the same result with ~>.
      -- TODO: apply lem_prophecy-sub for the subst case.
      sorry

  -- ─── Case O = fix τ rest ─────────────────────────────────────────────────
  -- P1 = val (fix τ (rest.fill Δ')) is a value; impossible for hStep, same as lam.
  -- TODO: same impossibility argument as lam case.
  | fix τ rest =>
    simp only [DegenerateCtx.fill] at hStep ⊢
    exact absurd hStep (fun h => ProcStep_val_false D _ lbl P2 h)

termination_by sizeOf O

theorem lem_prophecy_completeness_proc
    (hProphecy : ProphecyProcRed D P P1)
    (hStep : ProcStep D P1 lbl P2) :
    ∃ P3,
      (ProcStep D P lbl P3 ∨ (∃ P', ProcStep D P .silent P' ∧ ProcStep D P' lbl P3))
      ∧ ProphecyProcRed_Star D P3 P2 := by
  rcases hProphecy with ⟨Δ, Δ', O, hPropRed⟩
  exact lem_prophecy_completeness_proc_aux O hPropRed hStep

theorem lem_prophecy_completeness
    (M : Choreo) (N : Network.Network)
    (hProj : Projection F D_c hWFF hWFD ps M PM)
    (hProphecy : ProphecyStep_Star D N PM)
    (hStep : NetStep D PM μ Ñ') :
    ∃ N' N'', NetStepSilent_Star D N N'' ∧ NetStep D N'' μ N' ∧ ProphecyStep_Star D N' Ñ' := by
  cases μ with
  | silent => sorry
  | com => sorry
  | sel => sorry

-- Prophecy Theorem (Soundness)

theorem lem_prophecy_soundness_proc
    (hStep : ProcStep D P μ P1 ) (hProphecy : ProphecyProcRed D P P2):
    ∃ P3, ProphecyProcRed_Star D P1 P3 ∧ (P3 = P2 ∨ ProcStep D P2 μ P3) := by
  sorry

theorem lem_prophecy_soundness_silent
    (M : Choreo) (N : Network.Network)
    (hProj : Projection F D_c hWFF hWFD ps M PM)
    (hProphecy : ProphecyStep_Star D N PM)
    (hStep : NetStep D N .silent N') :
    ProphecyStep_Star D N' PM ∨ ∃ Ñ', NetStep D PM .silent Ñ' ∧ ProphecyStep_Star D N' Ñ' := by
  sorry

theorem lem_prophecy_soundness_nonsilent
    (M : Choreo) (N : Network.Network)
    (hProj : Projection F D_c hWFF hWFD ps M PM)
    (hProphecy : ProphecyStep_Star D N PM)
    (hStep : NetStep D N μ N')
    (hμ : μ ≠ .silent) :
    ∃ Ñ', NetStep D PM μ Ñ' ∧ ProphecyStep_Star D N' Ñ' := by
  sorry

-- Projection Theorem (Completeness)

theorem projection_completeness
    (hTyped : TypedC F D_c Θ [] M₁ T [])
    (hStep : ChoreoRed F D_c [] M₁ μ M₂)
    (hμ : μ ≠ .norm)
    (hProjM1 : Projection F D_c hWFF hWFD (pnChoreo [] M₁) M₁ PM₁)
    (hProjM2 : Projection F D_c hWFF hWFD (pnChoreo [] M₂) M₂ PM₂) :
    -- TODO: μ' is the projection of μ, and D is the projection of D_c
    ∃ N, NetStep D PM₁ μ' N ∧ ProphecyStep_Star D N PM₂ := by
  sorry

-- Projection Theorem (Soundness)

theorem projection_soundness
    (hTyped : TypedC F D_c Θ [] M₁ T [])
    (hProjM1 : Projection F D_c hWFF hWFD (pnChoreo [] M₁) M₁ PM₁)
    (hStep : NetStep D PM₁ μ N₂) :
    -- TODO: μ is the projectin of μ', and D is the projection of D_c
    ∃ M₂ PM₂ M',
      Projection F D_c hWFF hWFD (pnChoreo [] M₂) M₂ PM₂ ∧
      ProphecyStep_Star D N₂ PM₂ ∧
      ChoreoNormRed F D_c [] M₁ M' ∧
      ChoreoRed F D_c [] M' μ' M₂ := by
  sorry

-- Bisimulation

-- theorem bisimulation_completeness
--     (M : Choreo) (N : Network.Network)
--     (hTypedM : TypedC F D_c Θ [] M T [])
--     (hTypedN : TypedN )
--     (hProj : Projection F D_c hWFF hWFD ps M PM)
--     (hProphecy : ProphecyStep_Star D N PM)
--     (hStep : ChoreoRed F D_c [] M μ M') :
--     ∃ N', NetStep D N μ N' ∧ ProphecyStep_Star D N' PM := by
--   sorry

end Choreff

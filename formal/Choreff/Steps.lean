import Choreff.Choreo.Properties
import Choreff.Projection.Properties
import Choreff.Projection.Prophecy

namespace Choreff

open Choreo (pnTy pnChoreo pnCHandler pnVal AnsCtx Frame EvalCtx TypedEC TypedC PCtx CEffSig CProcDef TyCtx Ty Val Choreo CHandler ChoreoRed ChoreoNormRed ChoreoCommuteRed ChoreoStep Steppable SteppableAll CLabel)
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
  ¬ (∃ (f: Frame) (M'': Choreo), M' = f.fill M'')
  ∧ ¬ (∃ (a: AnsCtx) (M'': Choreo), M' = a.fill M'' ∧ p ∉ a.pn Γ)

def commuteNormalForm (M : Choreo) (Γ : TyCtx) (p : PName) : Prop :=
  ∀ (ctx: EvalCtx) (M': Choreo),
    maximalCtx M Γ ctx p M' →
    ∃ (as: List AnsCtx) (fs: List Frame),
    -- ctx = as[fs]
    ctx = fs.foldr (fun f acc => .frame f acc) (as.foldr (fun a acc => .ans a acc) .nil)

inductive redexAt (F: List CEffSig) (D: List CProcDef) (Γ : TyCtx) (p : PName) : Choreo → Prop where
  | norm (Δ : Choreo) (Δ' : Choreo) (hRed : ChoreoRed F D Γ Δ .norm Δ')
    : redexAt F D Γ p Δ
  | step (Δ : Choreo) (Δ' : Choreo) (lbl: CLabel) (hRed : ChoreoRed F D Γ Δ lbl Δ') (hp : p ∈ pnLbl lbl)
    : redexAt F D Γ p Δ
  -- | recv (q : PName) (M: Choreo) (hpq: p ≠ q)
  --   : redexAt F D Γ p (.app (.val (.com q p)) M)
  | ite (M M1 M2: Choreo) (hp : p ∈ (pnChoreo Γ M1 ∪ pnChoreo Γ M2) \ pnChoreo Γ M)
    : redexAt F D Γ p (.ite M M1 M2)
  | handle (M: Choreo) (H: CHandler) (hp : p ∈ pnCHandler Γ H \ H.eff.params.toFinset)
    : redexAt F D Γ p (.handle M H)
  -- (∃ (Δ' : Choreo), ChoreoNormRed F D Γ Δ Δ')
  -- ∨ ∃ (Δ' : Choreo) (ps: Finset PName), ChoreoRed F D Γ Δ (.parts ps) Δ' ∧ p ∈ ps
  -- ∨ ∃ (q: PName) (M: Choreo), Δ = .app (.val (.com q p)) M                -- Might not need this case; could be deleted later
  -- ∨ ∃ (M M1 M2: Choreo), Δ = .ite M M1 M2 ∧ p ∈ (pnChoreo Γ M1 ∪ pnChoreo Γ M2) \ pnChoreo Γ M
  -- ∨ ∃ (M: Choreo) (H: CHandler), Δ = .handle M H ∧ p ∈ pnCHandler Γ H \ pnChoreo Γ M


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
  sorry
--   -- Proof. Let Eq be an evaluation context. (i.e. it is steppable at q.)
--   -- We begin by proving that for any N where Eq [N] is in commute-normal form for p,
--   -- there exists E ̃ q such that: (1) Eq [N] τ  ↠ E ̃ q [N] using only (commute) reductions;
--   -- (2) E ̃ q [N] is in commute-normal form for p; and
--   -- (3) E ̃ q = A∗ [F ∗] for some A∗, F ∗  where q ∉ pn(A∗).
--   -- We prove the result by induction on the structure of Eq.
--   --   (1) If Eq = • then E ̃ q = Eq.
--   --   (2) Let Eq = E′  q [F ]. By the induction hypothesis, E′  q[F [N]] τ  ↠ E ̃ ′  q [F [N]] using only (commute)  reductions,
--   --       where E ̃ ′  q = A∗ [F ∗] and q ∉ pn(A∗).
--   --       Then E ̃ q = E ̃ ′  q[F ].
--   --   (3) Let Eq = E′  q [A], where q ∉ pn(A).
--   --       By the induction hypothesis, E′  q[A[N]] τ  ↠ E ̃ ′  q [A [N ]]  using only (commute) reductions,
--   --       where E ̃ ′  q = A∗ [F ∗] and q ∉ pn(A∗).
--   --       Observe E ̃ ′  q[A[N]] τ  ↠ A∗ [A [F ∗ [N]]] using only (commute) steps.
--   --       Let E ̃ q = A∗ [A [F ∗]].  It remains only to show E ̃ q [N] is in commute-normal form for each p ∈ p.
--   --       1. Assume p ∉ pn(A∗). Then A∗ [F ∗] is an evaluation context at p.
--   --          Since we assumed  E ̃ ′  q [A [N]] was in commute-normal form for p, there are two possibilities for A:
--   --          a. A = selectr,s l • where p ∈ {r, s}. Then E ̃ q [N] = A∗ [selectr,s l F ∗ [N]], which is in  commute-normal form for p.
--   --          b. A = let x : T = M′ in • where p ∈ pn(M′). Then E ̃ q [N] = A∗ [let x : T =  M′ in F ∗ [N]], which is in commute-normal form for p.
--   --       2. Otherwise, p ∈ pn(A∗). There are two cases:
--   --          a. A∗ = A∗  1 [selectr,s l A∗  2] where p ∈ {r, s}. Then E ̃ q [N] = A∗  1 [selectr,s l A∗  2[A[F ∗[N]]]]  is still in commute-normal form for p.
--   --          b. A∗ = A∗  1 [let x : T = M′ in A∗  2] where p ∈ pn(M′). Then E ̃ q [N] is still in commutenormal form for p.
--   -- Now, let Eq be the maximal evaluation context such that M = Eq [N] for some N.
--   -- As we showed  above, there exists E ̃ q such that (1) Eq [N] τ  ↠ E ̃ q [N] using only (commute) reductions, (2) E ̃ q [N] is  in commute-normal form for p, and (3) E ̃ q = A∗ [F ∗] for some A∗, F ∗ where q ∉ pn(A∗).
--   -- Hence  E ̃ q [N] is in commute-normal form for p and q.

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
    -- use hM to show f is in D and has the correct type,
    -- then use the definition of ChoreoRed to show Δ = .call f ps is a redex at p.
    -- exact Or.inl ⟨[], .call f ps, by simp [Steppable.hole, EvalCtx.fill, redexAt]⟩
    sorry
  | select q r l m =>
    -- 1. If p is q or r, then M = ctx [Δ] where ctx = • and Δ = M.
    -- 2. Otherwise, by the inductive hypothesis, we have three cases:
    --   (a) m = ctx [Δ] where Δ is a redex at p, so M = sel q r l (ctx [Δ]) = (sel q r l ctx) [Δ].
    --   (b) m = 𝒜₁[𝒜₂[…[v]…]] where p ∉ pn(𝒜⋆), so M = sel q r l (𝒜₁[𝒜₂[…[v]…]]).
    --   (c) m = ctx [raise V] where p is steppable in ctx, F(p̄) ∈ ē, and F(p̄) ∉ ctx.boundHandlers,
    --       so M = sel q r l (ctx [raise V]) = (sel q r l ctx) [raise V].
    sorry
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
        -- TODO
        generalize ht : (t.arrow ps ē τ) = t' at hm1
        generalize hΓ : [] = Γ at hm1
        induction hm1 with
        | com Γ p q α hp hq => sorry
        | sel Γ p q l m t ē hp hq hm ihm => sorry
        | var Γ x t hLookup hPn => sorry
        | const Γ c p hp => sorry
        | abs Γ t t' ps ē body hBody hPn ihBody => sorry
        | app Γ m1 m2 t t' ps ē hm1 hm2 ihm1 ihm2 => sorry
        | ite Γ m m1 m2 p t ē hp hm hm1 hm2 ihm ihm1 ihm2 => sorry
        | letIn Γ t1 t2 m1 m2 ē hm1 hm2 ihm1 ihm2 => sorry
        | call Γ f ps qs t ē body hDef hLen hNodup => sorry
        | handle Γ m h t ē qs rs sig hSig hName hSigPs hLen hNodup hIn hT1 hTk hPn hEff hRet hm ihEff ihRet ihm => sorry
        | raise Γ ps qs t1 t2 sig eff hSig hName hSigPs hEffPs hLen hNodup ht1 ht2 => sorry
        | sub Γ m t₁ t₂ ē₁ ē₂ hInner hTySub hEffSub ihInner => sorry
      | sub Γ m t₁ t₂ ē₁ ē₂ hInner hTySub hEffSub => sorry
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
  have h := lem_chorNextStepEff F D Θ M τ [] p hM hp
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
    (D_n : List Network.ProcDef)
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
    | call f ps => sorry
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
    | ite m m1 m2 =>
      cases hPδ with
      | ite_owner _ _ _ _ PM PM1 PM2 hTypedM hM hM1 hM2 =>
        cases hRed with
        | norm _ Δ' hRed =>
          absurd hNotNorm
          exact ⟨Δ', hRed⟩
        | ite _ _ _ hp =>
          simp at hp
          absurd Choreo.lem_baseat_pname_in_pnChoreo F D_c hWFF hWFD _ _ _ _ _ _ hTypedM
          exact hp.2
        | step _ Δ' lbl hRed hp =>
          generalize hIte : Choreo.ite m m1 m2 = Δ at hRed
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
      | ite_obs_in _ _ _ _ PM PM1 PM2 merged hrM q hrq hTypedM hM hM1 hM2 hMerge =>
        cases hRed with
        | norm _ Δ' hRed =>
          absurd hNotNorm
          exact ⟨Δ', hRed⟩
        | ite _ _ _ hp =>
          simp at hp
          absurd hrM
          exact hp.2
        | step _ Δ' lbl hRed hp =>
          generalize hIte : Choreo.ite m m1 m2 = Δ at hRed
          cases hRed with
          | ifTrue | ifFalse =>
            simp [pnLbl] at hp
            subst hp
            obtain ⟨rfl, rfl, rfl⟩ := hIte
            have hqM := Choreo.lem_baseat_pname_in_pnChoreo F D_c hWFF hWFD _ _ _ _ _ _ hTypedM
            simp [pnChoreo, pnVal] at hqM
            absurd hqM
            exact hrq.symm
          | _ => contradiction
      | ite_obs_out _ _ _ _ PM1 PM2 merge hrM hM1 hM2 hMerge =>
        cases hRed with
        | norm _ Δ' hRed =>
          absurd hNotNorm
          exact ⟨Δ', hRed⟩
        | step _ Δ' lbl hRed hp =>
          generalize hIte : Choreo.ite m m1 m2 = Δ at hRed
          cases hRed with
          | ifTrue | ifFalse =>
            simp [pnLbl] at hp
            subst hp
            obtain ⟨rfl, rfl, rfl⟩ := hIte
            simp [pnChoreo, pnVal] at hrM
          | _ => contradiction
        | ite _ _ _ hp =>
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
                  simp [projEffect] at hEff
                  -- contradiction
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

inductive ProphecyProcRed_Star (D : List Network.ProcDef) : Proc → Proc → Prop where
  | refl (P : Proc) : ProphecyProcRed_Star D P P
  | step (P1 P2 P3 : Proc) : ProphecyProcRed D P1 P2 → ProphecyProcRed_Star D P2 P3 → ProphecyProcRed_Star D P1 P3

inductive ProphecyStep_Star (D : List Network.ProcDef) : Network.Network → Network.Network → Prop where
  | refl (N : Network.Network) : ProphecyStep_Star D N N
  | step (N1 N2 N3 : Network.Network) : ProphecyStep D N1 N2 → ProphecyStep_Star D N2 N3 → ProphecyStep_Star D N1 N3

theorem lem_prophecy_sub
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
      have h' := lem_prophecy_sub (ProphecyProcRed.step _ _ O' hRed) v (i + 1)
      sorry
    | appR R O' =>
      simp [DegenerateCtx.fill, substProc]
      have h' := lem_prophecy_sub (ProphecyProcRed.step _ _ O' hRed) v i
      sorry
    | ifThen R O' R' =>
      simp [DegenerateCtx.fill, substProc]
      have h' := lem_prophecy_sub (ProphecyProcRed.step _ _ O' hRed) v (i + 1)
      sorry
    | ifElse R R' O'=>
      simp [DegenerateCtx.fill, substProc]
      have h' := lem_prophecy_sub (ProphecyProcRed.step _ _ O' hRed) v (i + 1)
      sorry
    | handle R HO' =>
      simp [DegenerateCtx.fill, substProc]
      -- have h' := lem_prophecy_sub (ProphecyProcRed.step _ _ O' hRed) v (i + 1)
      sorry
    | fix t O' =>
      simp [DegenerateCtx.fill, substProc, substVal]
      have h' := lem_prophecy_sub (ProphecyProcRed.step _ _ O' hRed) v (i + 2)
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


-- Prophecy Theorem (Completeness)

-- Auxiliary: DegenerateCtx is mutually inductive with DegenerateHdlCtx so `induction` is
-- unavailable. The proof is structured as `cases O` with explicit recursive calls to
-- lem_prophecy_completeness_proc on smaller witnesses (marked sorry for now).
theorem lem_prophecy_completeness_proc
  (hProphecy : ProphecyProcRed D P P1)
  (hStep : ProcStep D P1 lbl P2) :
  ∃ P3,
    (ProcStep D P lbl P3 ∨ (∃ P', ProcStep D P .silent P' ∧ ProcStep D P' lbl P3))
    ∧ (ProphecyProcRed_Star D P3 P2) := by
  -- Decompose ProphecyProcRed: P = O.fill Δ, P1 = O.fill Δ', hPropRed : ProphecyRed D Δ Δ'
  cases hProphecy with
  | step Δ Δ' O hPropRed =>
  -- hStep : ProcStep D (O.fill Δ') lbl P2
  -- Structural case split on the degenerate context O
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
      | lamapp τ L =>
        -- P1 = app (val (lam τ (F.fill R))) L.
        -- (a) L is a value: step is β, P2 = (F.fill R)[0 := L] = F.fill (R[0 := L]).
        --     P takes the same β step.  P --τ--> P3 = P2.
        -- (b) L is not a value: step reduces L to L', P2 = app (val (lam τ (F.fill R))) L'.
        --     P --μ--> P3 = F.fill (app (val (lam τ R)) L') ~> P2 by one (commute) step.
        -- Note: hNotRaise ensures L is not a raise expression (excludes raise-in-arg case).
        -- TODO: decompose hStep; case-split on E ([] vs [appR (lam τ (F.fill R))] ++ E').
        simp only [DegenerateFrame.fill] at *
        sorry

    | bottom R =>
      -- (bottom): P = app (val bot) R, P1 = app (val (lam bot (val bot))) R.
      -- (a) R = val bot: P1 --τ--> val bot = P2.  P --τ--> val bot too, P3 = val bot.
      -- (b) R ≠ val bot: step from P1 reduces R, E = [appR (lam bot (val bot))] ++ E'.
      --     P --μ--> P3 = app (val bot) (E'.fill δ') ~> P2 by (bottom).
      -- TODO: case-split on R; decompose hStep accordingly.
      sorry

  -- ─── Case O = frame F rest ───────────────────────────────────────────────
  -- P = F.fill (rest.fill Δ), P1 = F.fill (rest.fill Δ')
  -- hStep : ProcStep D (F.fill (rest.fill Δ')) lbl P2
  -- IH: lem_prophecy_completeness_proc (ProphecyProcRed.step Δ Δ' rest hPropRed) _
  | frame F rest =>
    simp only [DegenerateCtx.fill] at hStep ⊢
    cases F with
    | appL R =>
      -- P = app (rest.fill Δ) R, P1 = app (rest.fill Δ') R.
      -- Analyse E from hStep:
      --   E = [appL R] ++ E' (step inside function): apply IH to rest; wrap with appL R.
      --   E = [appR v] ++ E' with rest.fill Δ' = v (step in R): rest.fill Δ ~> v via compute;
      --     P --τ--> P1, direct step.
      --   E = [] (whole app is redex, e.g. β): rest.fill Δ' is a λ/fix/call value;
      --     propagate via compute, P --τ--> P1.
      -- TODO: decompose hStep and case-split on E
      sorry
    | appR v =>
      -- P = app (val v) (rest.fill Δ), P1 = app (val v) (rest.fill Δ').
      -- E starts with [appR v] ++ E'; apply IH to rest with inner step, wrap with appR v.
      -- TODO: extract inner step and apply IH recursively
      sorry
    | ite R1 R2 =>
      -- P = ite (rest.fill Δ) R1 R2, P1 = ite (rest.fill Δ') R1 R2.
      -- E = [] (p-if): rest.fill Δ' is a bool value, rest.fill Δ ~> via compute, P --τ--> P1.
      -- E = [ite R1 R2] ++ E': apply IH to rest; wrap with ite.
      -- TODO: decompose and case-split on E
      sorry
    | handle h =>
      -- P = handle (rest.fill Δ) h, P1 = handle (rest.fill Δ') h.
      -- E = [], step = p-return: rest.fill Δ' is a value → compute, P --τ--> P1.
      -- E = [], step = p-handle: rest.fill Δ' = E'[raise eff v].
      --   By lem_raise-prophecy-converse: either rest.fill Δ --τ--> rest.fill Δ' (P --τ--> P1),
      --   or rest.fill Δ = E''[raise eff v] and we step from P directly.
      -- E = [handle h] ++ E': apply IH to rest; wrap with handle.
      -- TODO: decompose and case-split on E and step rule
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
    sorry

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

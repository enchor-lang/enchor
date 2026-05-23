import Choreff.Choreo.Typing
import Choreff.Choreo.Semantics

-- Properties of Choreography (Section 5.1)
--
-- Evaluation context typing judgment:
--   Θ ; Γ ⊢ ℰ : Θ' | τ₁ → τ₂ | ē
--
-- Convention: EvalCtx list head = OUTERMOST frame/ctx.
-- Lemmas that connect to EvalCtx.fill use ctx.reverse.fill.
--
-- Parameters:
--   Θ, Γ  — outer process/term context (whole expression)
--   Θ'    — inner process context (hole)
--   τ₁    — hole type
--   τ₂    — result type

namespace Choreff.Choreo

-- ─── Effect erasure ──────────────────────────────────────────────────────────

-- erase_{F(p̄)}(T): remove effect F(p̄) from all effect rows in T.
def eraseEffTy (eff : Effect) : Ty → Ty
  | .baseat α p       => .baseat α p
  | .arrow t1 ps ē t2 =>
      .arrow (eraseEffTy eff t1) ps (ē.filter (· ≠ eff)) (eraseEffTy eff t2)

def eraseEffRow (eff : Effect) (ē : List Effect) : List Effect :=
  ē.filter (· ≠ eff)

-- ─── TySub reflexivity ───────────────────────────────────────────────────────

theorem TySub.refl : ∀ (t : Ty), TySub t t := by
  intro t
  induction t with
  | baseat α p => exact baseat α p
  | arrow t1 ps ē t2 ih1 ih2 => exact TySub.arrow t1 t2 t1 t2 ps ps ē ē ih1 ih2 (List.Subset.refl _) (List.Subset.refl _)

-- ─── TySub transitivity ───────────────────────────────────────────────────────

theorem TySub.trans : ∀ (t₁ t₂ t₃ : Ty), TySub t₁ t₂ → TySub t₂ t₃ → TySub t₁ t₃ := by
  sorry

-- ─── Commute-only reduction ───────────────────────────────────────────────────
--
-- A single commute step: ℱ[𝒜[M]] → 𝒜[shift(ℱ)[M]] when pn(M) ⊄ pn(𝒜).
def IsChoreoCommuteStep (Γ : TyCtx) (m m' : Choreo) : Prop :=
  ∃ (f : Frame) (a : AnsCtx) (inner : Choreo),
    m  = f.fill (a.fill inner) ∧
    m' = a.fill ((shiftFrame 0 a.binderCount f).fill inner) ∧
    ¬ (∀ p, p ∈ pnChoreo Γ inner → p ∈ a.pn Γ)

-- Reflexive-transitive closure of commute steps only.
inductive ChoreoCommuteRed (D : List CProcDef) (Γ : TyCtx) : Choreo → Choreo → Prop where
  | base (m : Choreo) :
      ChoreoCommuteRed D Γ m m
  | step (m m'' m' : Choreo) :
      IsChoreoCommuteStep Γ m m'' →
      ChoreoCommuteRed D Γ m'' m' →
      ChoreoCommuteRed D Γ m m'

-- ─── Evaluation context typing ────────────────────────────────────────────────
--
-- TypedEC F D Θ Γ ctx Θ' τ₁ τ₂ ē₁ ē₂
-- means: in outer context Θ; Γ, the evaluation context ctx maps a hole of
-- type τ₁ (in inner process context Θ') to result type τ₂, under effects ē.
--
-- Rules [EEmpty], [EAppL], [EAppR], [EIf], [ELetL], [ELetR], [ESelect], [EHandle].

inductive TypedEC (F : List CEffSig) (D : List CProcDef)
    : PCtx → TyCtx → EvalCtx → PCtx → Ty → Ty → List Effect → List Effect → Prop where

  -- [EEmpty]   Θ ; Γ ⊢ • : Θ ; τ ∣ ē → τ | ē
  | empty (Θ : PCtx) (Γ : TyCtx) (τ : Ty) (ē : List Effect) :
      TypedEC F D Θ Γ .nil Θ τ τ ē ē

  -- [EAppL]   Θ ; Γ ⊢ M : τ₂ | ē   Θ ; Γ ⊢ ℰ : Θ' ; τ₁ ∣ ē' → (τ₂ →_p̄^ē τ₃) | ē
  --           ─────────────────────────────────────────────────────────────────
  --           Θ ; Γ ⊢ ℰ M : Θ' ; τ₁ ∣ ē' → τ₃ | ē
  | appL (Θ : PCtx) (Γ : TyCtx) (rest : EvalCtx) (Θ' : PCtx)
         (m₂ : Choreo) (ps : List PName) (τ₁ τ₂ τ₃ : Ty) (ē ē' : List Effect) :
      TypedEC F D Θ Γ rest Θ' τ₁ (.arrow τ₂ ps ē τ₃) ē' ē →
      TypedC F D Θ Γ m₂ τ₂ ē →
      TypedEC F D Θ Γ (.frame (.appL m₂) rest) Θ' τ₁ τ₃ ē' ē

  -- [EAppR]   Θ ; Γ ⊢ V : τ₂ →_p̄^ē τ₃   Θ ; Γ ⊢ ℰ : Θ' ; τ₁ ∣ ē' → τ₂ | ē
  --           ─────────────────────────────────────────────────────────────────
  --           Θ ; Γ ⊢ V ℰ : Θ' ; τ₁ ∣ ē' → τ₃ | ē
  | appR (Θ : PCtx) (Γ : TyCtx) (rest : EvalCtx) (Θ' : PCtx)
         (v : Val) (ps : List PName) (τ₁ τ₂ τ₃ : Ty) (ē ē' : List Effect) :
      TypedEC F D Θ Γ rest Θ' τ₁ τ₂ ē' ē →
      TypedC F D Θ Γ (.val v) (.arrow τ₂ ps ē τ₃) [] →
      TypedEC F D Θ Γ (.frame (.appR v) rest) Θ' τ₁ τ₃ ē' ē

  -- [EIf]   Θ ; Γ ⊢ ℰ : Θ' ; τ₁ ∣ ē' → Bool@p | ē   Θ ; Γ ⊢ Mₜ : τ₂ | ē   Θ ; Γ ⊢ Mₑ : τ₂ | ē
  --         ──────────────────────────────────────────────────────────────────────────────────
  --         Θ ; Γ ⊢ if ℰ then Mₜ else Mₑ : Θ' ; τ₁ ∣ ē' → τ₂ | ē
  | ite (Θ : PCtx) (Γ : TyCtx) (rest : EvalCtx) (Θ' : PCtx)
        (p : PName) (ps : List PName) (mt me : Choreo) (τ₁ τ₂ : Ty) (ē ē' : List Effect) :
      p ∈ Θ →
      TypedEC F D Θ Γ rest Θ' τ₁ (.baseat "Bool" p) ē' ē →
      TypedC F D Θ Γ mt τ₂ ē →
      TypedC F D Θ Γ me τ₂ ē →
      TypedEC F D Θ Γ (.frame (.ite mt me) rest) Θ' τ₁ τ₂ ē' ē

  -- [ELetL]   Θ ; Γ, t ⊢ M₂ : τ₂ | ē   Θ ; Γ ⊢ ℰ : Θ' ; τ₁ ∣ ē' → t | ē
  --           ──────────────────────────────────────────────────────────
  --           Θ ; Γ ⊢ let t = ℰ in M₂ : Θ' ; τ₁ ∣ ē' → τ₂ | ē
  | letL (Θ : PCtx) (Γ : TyCtx) (rest : EvalCtx) (Θ' : PCtx)
         (m₂ : Choreo) (ps : List PName) (t τ₁ τ₂ : Ty) (ē ē' : List Effect) :
      pnTy t ⊆ Θ →
      TypedEC F D Θ Γ rest Θ' τ₁ t ē' ē →
      TypedC F D Θ (t :: Γ) m₂ τ₂ ē →
      TypedEC F D Θ Γ (.frame (.letL t m₂) rest) Θ' τ₁ τ₂ ē' ē

  -- [ELetR]   Θ ; Γ ⊢ M : t | ē   Θ ; Γ, t ⊢ ℰ : Θ' ; τ₁ ∣ ē' → τ₂ | ē
  --           ──────────────────────────────────────────────────────────
  --           Θ ; Γ ⊢ let t = M in ℰ : Θ' ; τ₁ ∣ ē' → τ₂ | ē
  --
  -- The hole lives under the let binder, so the recursive premise extends Γ by t.
  | letR (Θ : PCtx) (Γ : TyCtx) (rest : EvalCtx) (Θ' : PCtx)
         (m : Choreo) (t τ₁ τ₂ : Ty) (ē ē' : List Effect) :
      pnTy t ⊆ Θ →
      TypedEC F D Θ (t :: Γ) rest Θ' τ₁ τ₂ ē' ē →
      TypedC F D Θ Γ m t ē →
      TypedEC F D Θ Γ (.ans (.letA t m) rest) Θ' τ₁ τ₂ ē' ē

  -- [ESelect]   p, q ∈ Θ   Θ ; Γ ⊢ ℰ : Θ' ; τ₁ ∣ ē' → τ₂ | ē
  --             ────────────────────────────────────────────
  --             Θ ; Γ ⊢ select_{p,q} l ℰ : Θ' ; τ₁ ∣ ē' → τ₂ | ē
  | selA (Θ : PCtx) (Γ : TyCtx) (rest : EvalCtx) (Θ' : PCtx)
         (p q : PName) (l : BrLabel) (τ₁ τ₂ : Ty) (ē ē' : List Effect) :
      p ∈ Θ → q ∈ Θ →
      TypedEC F D Θ Γ rest Θ' τ₁ τ₂ ē' ē →
      TypedEC F D Θ Γ (.ans (.selA p q l) rest) Θ' τ₁ τ₂ ē' ē

  -- [EHandle]   Θ ; Γ ⊢ H : F(p̄) | t → τ₂ | ē   p̄ ; Γ ⊢ ℰ : Θ' ; τ₁ ∣ ē' → t | (F(p̄) :: ē)
  --             ────────────────────────────────────────────────────────────────────────────
  --             Θ ; Γ ⊢ handle_p̄ ℰ with H : Θ' ; τ₁ ∣ ē' → τ₂ | ē
  | hdl (Θ : PCtx) (Γ : TyCtx) (rest : EvalCtx) (Θ' : PCtx)
        (h : CHandler) (τ₁ τ₂ : Ty) (ē ē': List Effect) (qs rs : List PName) (sig : CEffSig) :
      sig ∈ F →
      sig.name = h.eff.name →
      sig.params = qs →
      h.eff.params.length = qs.length →
      h.eff.params.Nodup →
      h.eff.params ⊆ Θ →
      h.effVarTy = substPNamesTy qs h.eff.params sig.argType →
      h.contVarTy = .arrow (substPNamesTy qs h.eff.params sig.retType) rs ē τ₂ →
      pnTy h.contVarTy = h.eff.params →
      EvalCtx.pn Γ rest ⊆ h.eff.params →
      Θ' ⊆ h.eff.params →
      TypedC F D Θ (h.contVarTy :: h.effVarTy :: Γ) h.effBody τ₂ ē →
      TypedC F D Θ (h.retVarTy :: Γ) h.retBody τ₂ ē →
      TypedEC F D Θ Γ rest Θ' τ₁ h.retVarTy ē' (h.eff :: ē) →
      TypedEC F D Θ Γ (.frame (.handle h) rest) Θ' τ₁ τ₂ ē' ē

  -- [ESub]   Θ ; Γ ⊢ ℰ : Θ' ; τ₁ ∣ ē₁' → τ₂ | ē₁
  --          pnTy τ₁', pnTy τ₂', pnEffRow ē₁', pnEffRow ē₂' ⊆ Θ'
  --          τ₁' <: τ₁   τ₂ <: τ₂'  ē₁' ⊆ ē₁   ē₂ ⊆ ē₂'
  --          ───────────────────────────────────────────────────────────────────────────────
  --          Θ ; Γ ⊢ ℰ : Θ' ; τ₁ ∣ ē₁' → τ₃ | ē₂
  | sub (Θ : PCtx) (Γ : TyCtx) (ℰ : EvalCtx) (Θ' : PCtx)
        (τ₁ τ₂ τ₁' τ₂' : Ty) (ē₁ ē₂ ē₁' ē₂' : List Effect) :
      pnTy τ₁' ⊆ Θ' →
      pnTy τ₂' ⊆ Θ' →
      pnEffRow ē₁' ⊆ Θ' →
      pnEffRow ē₂' ⊆ Θ' →
      TySub τ₁' τ₁ →
      TySub τ₂ τ₂' →
      EffRow.sub ē₁' ē₁ →
      EffRow.sub ē₂ ē₂' →
      TypedEC F D Θ Γ ℰ Θ' τ₁ τ₂ ē₁ ē₂ →
      TypedEC F D Θ Γ ℰ Θ' τ₁' τ₂' ē₁' ē₂'

-- ─── Section 5.1: Properties of Choreography ─────────────────────────────────

-- ─── Definitions ─────────────────────────────────────────────────────────────

def normalForm (D : List CProcDef) (Γ : TyCtx) (M : Choreo) : Prop :=
  ∀ (ctx: EvalCtx) (Δ: Choreo),
    M = ctx.fill Δ →
    -- Δ is not a (commute) or (app) redex
    ¬ (∃ M', ChoreoRed D Γ Δ .norm M')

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

def redexAt (D: List CProcDef) (Γ : TyCtx) (Δ : Choreo) (p : PName) : Prop :=
  ∃ (Δ' : Choreo), ChoreoNormRed D Γ Δ Δ'
  ∨ ∃ (Δ' : Choreo) (ps: List PName), ChoreoRed D Γ Δ (.parts ps) Δ' ∧ p ∈ ps
  ∨ ∃ (q: PName) (M: Choreo), Δ = .app (.val (.com q p)) M                -- Might not need this case; could be deleted later
  ∨ ∃ (M M1 M2: Choreo), Δ = .ite M M1 M2 ∧ p ∈ List.filter (fun p => p ∉ pnChoreo Γ M) (pnChoreo Γ M1 ++ pnChoreo Γ M2)
  ∨ ∃ (M: Choreo) (H: CHandler), Δ = .handle M H ∧ p ∈ List.filter (fun p => p ∉ pnChoreo Γ M) (pnCHandler Γ H)


-- ─── Lemmas and Theorems ─────────────────────────────────────────────────────

-- lem_pn_subset_val and lem_pn_subset_choreo are mutually recursive:
--   • lem_pn_subset_val (abs case) needs lem_pn_subset_choreo for the body.
--   • lem_pn_subset_choreo (val case) needs lem_pn_subset_val.
-- We prove them jointly in a mutual block.
mutual

-- Note: The following theorem is false because abs and raise allow extra processes in their type.
-- We will decide later whether to fix the theorem statement or the typing rules.

-- lem_pn_subset_val (Mentioned Processes of a Value)
-- If V is a value and Θ ; Γ ⊢ V : τ | ē, then pn(type(V)) ⊆ pn(V).
theorem lem_pn_subset_val
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (V : Val) (τ : Ty) (ē : List Effect)
    (hV : TypedC F D Θ Γ (.val V) τ ē) :
          pnTy τ ⊆ pnVal Γ V := by
    sorry
  -- Generalize the fixed `.val V` so that `induction` can work uniformly,
  -- then carry `V` along via `generalizing`.
  -- generalize h : Choreo.val V = m at hV
  -- induction hV generalizing V with
  -- | com Θ Γ p q α hp hq =>
  --   simp at h
  --   simp [h, pnVal, pnTy]
  -- | sel Θ Γ p q l m' t ē hp hq hm ihm => cases h
  -- | var Θ Γ x t hLookup hPn =>
  --   simp at h
  --   simp [h, pnVal, hLookup]
  -- | const Θ Γ c p α hp =>
  --   simp at h
  --   simp [h, pnVal, pnTy]
  -- | abs Θ Θ' Γ t t' ps ē body hSub hPn hBody ihBody =>
  --   simp at h
  --   simp [pnTy] at hPn
  --   simp only [h, pnVal, pnTy, List.append_assoc, hPn]
  --   sorry
  -- | app Θ Γ m1 m2 t t' ps ē hm1 hm2 ihm1 ihm2 => cases h
  -- | ite Θ Γ m' m1 m2 p t ē hp hm hm1 hm2 ihm ihm1 ihm2 => cases h
  -- | letIn Θ Γ t1 t2 m1 m2 ē hm1 hm2 ihm1 ihm2 => cases h
  -- | call Θ Γ f ps qs t ē body hDef hLen hNodup => cases h
  -- | handle Θ ps Γ m' h t t1 t2 tk ē qs rs sig
  --     hSig hName hSigPs hLen hNodup hIn hT1 hT2 hTk hPn hEff hRet hm ihEff ihRet ihm => cases h
  -- | raise Θ Γ ps qs rs t1 t2 sig eff
  --     hSig hName hSigPs hEffPs hLen hNodup ht1 ht2 hPn =>
  --   simp at h
  --   simp [h, pnVal, pnEff]
  --   sorry
  -- | sub Θ Γ m' t1 t2 ē1 ē2 hInner hTySub hEffSub ihInner =>
  --   -- have hSub := ihInner V h
  --   -- rcases hSub with ⟨⟩
  --   -- exact ⟨t1, ē1, ⟨hInner, ihInner V h⟩⟩
  --   sorry

-- lem_pn_subset_choreo (Mentioned Processes of a Choreography)
-- If Θ ; Γ ⊢ M : τ | ē, then pn(type(M)) ⊆ pn(M).
theorem lem_pn_subset_choreo
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (M : Choreo) (τ : Ty) (ē : List Effect)
    (hM : TypedC F D Θ Γ M τ ē)
    (hNoSub: ¬ ∃τ' ē', TypedC F D Θ Γ M τ' ē' ∧ τ' ≠ τ ∧ TySub τ' τ) :
    pnTy τ ⊆ pnChoreo Γ M := by
  induction hM with
  | com Γ p q α hp hq =>
    simp [pnChoreo, pnVal, pnTy]
  | sel Γ p q l m t ē hp hq hm ihm =>
    simp [pnChoreo]
    have hNoSub' : ¬∃ τ' ē', TypedC F D Θ Γ m τ' ē' ∧ τ' ≠ t ∧ TySub τ' t := by
      intro hSub
      rcases hSub with ⟨τ', ē', ⟨hTyped, hNeq, hTySub⟩⟩
      have hSel := TypedC.sel (F := F) (D := D) Θ Γ p q l m τ' ē' hp hq hTyped
      exact hNoSub ⟨τ', ē', by simp [hNeq, hTySub, hSel]⟩
    simp [ihm hNoSub']
  | var Γ x t hLookup hPn =>
    simp [pnChoreo, pnVal, hLookup]
  | const Γ c p α hp =>
    simp [pnChoreo, pnVal, pnTy]
  | abs Γ t t' ps ē body hPn hBody ihBody =>
    simp only [pnChoreo, pnVal, pnTy]
    sorry
  | app Γ m1 m2 t t' ps ē hm1 hm2 ihm1 ihm2 => sorry
  | ite Γ m m1 m2 p t ē hp hm hm1 hm2 ihm ihm1 ihm2 => sorry
  | letIn Γ t1 t2 m1 m2 ē hm1 hm2 ihm1 ihm2 => sorry
  | call Γ f ps qs t ē body hDef hLen hNodup => sorry
  | handle Γ m h t ē qs rs sig
      hSig hName hSigPs hLen hNodup hIn hT1 hTk hTkPn hPn hEff hRet hm ihEff ihRet ihm => sorry
  | raise Γ ps qs t1 t2 sig eff
      hSig hPs hName hSigPs hEffPs hLen hNodup ht1 ht2 =>
    simp [pnChoreo, pnVal, pnTy, pnEff]
    sorry
  | sub Γ m t1 t2 ē1 ē2 hInner hTyPn hEffPn hTySub hEffSub ihInner =>
    by_cases hEq : t1 = t2
    · rw [hEq] at ihInner
      exact ihInner hNoSub
    · have hContra : ∃ τ' ē', TypedC F D Θ Γ m τ' ē' ∧ τ' ≠ t2 ∧ TySub τ' t2 := by
        exists t1, ē1
      contradiction
end

mutual
theorem lem_weakening_general
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ Γ' : TyCtx) (t: Ty) (M : Choreo) (τ : Ty) (ē : List Effect)
    (h : TypedC F D Θ (Γ' ++ Γ) M τ ē) :
    TypedC F D Θ (Γ' ++ t :: Γ) (shiftChoreo Γ'.length 1 M) τ ē := by
  -- generalize hΓ : (Γ' ++ Γ) = Γ'' at h
  -- induction h generalizing Γ' with
  -- | com _ p q α hp hq =>
  --   simp [shiftChoreo]
  --   exact TypedC.com Θ (Γ' ++ t :: Γ) p q α hp hq
  -- | sel _ p q l m τ ē hp hq hm ihm =>
  --   simp [shiftChoreo]
  --   exact TypedC.sel Θ (Γ' ++ t :: Γ) p q l (shiftChoreo Γ'.length 1 m) τ ē hp hq (ihm Γ' hΓ)
  -- | var Γ'' x t' hLookup hPn =>
  --   simp [shiftChoreo, shiftVal]
  --   by_cases hLen : x < List.length Γ'
  --   · simp [hLen]
  --     have hLookup' : (Γ' ++ t :: Γ)[x]? = some t' := by
  --       sorry
  --     exact TypedC.var Θ (Γ' ++ t :: Γ) x t' hLookup' hPn
  --   · simp [hLen]
  --     have hLookup' : (Γ' ++ t :: Γ)[x + 1]? = some t' := by
  --       sorry
  --     exact TypedC.var Θ (Γ' ++ t :: Γ) (x + 1) t' hLookup' hPn
  -- | const _ c p α hp =>
  --   simp [shiftChoreo, shiftVal]
  --   exact TypedC.const Θ (Γ' ++ t :: Γ) c p α hp
  -- | abs _ t1 t2 ps ē body hBody hPnT hPn ihBody =>
  --   simp [shiftChoreo, shiftVal]
  --   have hPn' : pnTy (t1.arrow ps ē t2) = pnVal (Γ' ++ t :: Γ) (Val.lam t1 (shiftChoreo 0 (Γ'.length + 1) body)) := by sorry
  --   exact TypedC.abs Θ (Γ' ++ t :: Γ) t1 t2 ps ē (shiftChoreo Γ'.length 1 body) (ihBody (Γ' ++ [t])) hPnT hPn'
  --   sorry
  -- | _ => sorry
  sorry

theorem lem_weakening_choreo
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ Γ' : TyCtx) (M : Choreo) (τ : Ty) (ē : List Effect)
    (h : TypedC F D Θ Γ M τ ē) :
    TypedC F D Θ (Γ' ++ Γ) (shiftChoreo 0 Γ'.length M) τ ē := by
  induction Γ' with
  | nil => simp [List.nil_append, shiftChoreo_zero, h]
  | cons t Γ'' ih => sorry
    -- simp [List.cons_append]
    -- induction h with
    -- | var Θ Γ x t hLookup hPn =>
    --   simp [shiftChoreo, shiftVal]
    --   -- exact TypedC.var (F := F) (D := D) Θ (t :: Γ'' ++ Γ) x t hLookup
    --   sorry
    -- | com Θ Γ p q α hp hq =>
    --   simp [shiftChoreo]
    --   exact TypedC.com (F := F) (D := D) Θ (t :: Γ'' ++ Γ) p q α hp hq
    -- | sel Θ Γ p q l m τ ē hp hq hm ihm =>
    --   simp [shiftChoreo]
    --   cases ih with
    --   | sel Θ Γ p' q' l' _ t' ē' _ _ hm' =>
    --     exact TypedC.sel (F := F) (D := D) Θ (t :: Γ'' ++ Γ) p q l (shiftChoreo 0 (Γ''.length + 1) m) τ ē hp hq (ihm hm')
    --   | sub Θ Γ t' t'' _ _ _ hInner hTySub hEffSub => sorry
    -- | const Θ Γ c p α hp => sorry


theorem lem_weakening_val
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ Γ' : TyCtx) (V : Val) (τ : Ty) (ē : List Effect)
    (h : TypedC F D Θ Γ (.val V) τ ē) :
    TypedC F D Θ (Γ' ++ Γ) (.val (shiftVal 0 Γ'.length V)) τ ē := by
  have hChoreo := lem_weakening_choreo F D Θ Γ Γ' (.val V) τ ē h
  simp [shiftChoreo] at hChoreo
  exact hChoreo

theorem lem_pn_in_pctx (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (M : Choreo) (T : Ty) (ē : List Effect)
    (hM : TypedC F D Θ Γ M T ē) :
    pnChoreo Γ M ⊆ Θ ∧ pnTy T ⊆ Θ ∧ (pnEffRow ē) ⊆ Θ := by
    induction hM with
    | com Γ p q α hp hq => simp [pnChoreo, pnVal, pnTy, pnEffRow, hp, hq]
    | sel Γ p q l m t ē hp hq hM ih => simp [pnChoreo, hp, hq, ih]
    | var Γ x t hΓ hp => simp [pnChoreo, pnVal, pnEffRow, hΓ, hp]
    | const Γ c p α hp => simp [pnChoreo, pnVal, pnTy, pnEffRow, hp]
    | abs Γ t t' ps ē body hM hPnT hPn ih =>
      simp [pnTy, pnVal] at hPn
      have hPs : ps ⊆ Θ := by
        -- Proof sketch:
        -- 1. From hPn, we have ps ⊆ pnTy t ++ pnCHoreo (t :: Γ) body.
        -- 2. From hPnT, we have pnTy t ⊆ Θ.
        -- 3. From the induction hypothesis (ih), we have pnChoreo (t :: Γ) body ⊆ Θ.
        -- 4. Therefore, ps ⊆ pnTy t ++ pnCHoreo (t :: Γ) body ⊆ Θ.
        sorry
      simp [pnEffRow] at ih
      simp [pnChoreo, pnVal, pnTy, pnEffRow, hPnT, ih, hPs]
    | app Γ m1 m2 t t' ps ē hm1 hm2 ihm1 ihm2 =>
      simp [pnTy] at ihm1
      simp [pnChoreo, ihm1, ihm2]
    | ite Γ m m1 m2 p t ē hp hm hm1 hm2 ihm ihm1 ihm2 => simp [pnChoreo, ihm, ihm1, ihm2]
    | letIn Γ t1 t2 m1 m2 ē ht hm1 hm2 ihm1 ihm2 => simp [pnChoreo, ht, ihm1, ihm2]
    | call Γ f ps qs t ē body hDef hLen hNodup hPn =>
      simp [pnChoreo, hPn]
      -- TODO: require well-formedness of procedure definitions
      sorry
    | handle Γ m h t ē qs rs sig hSig hName hSigPs hLen hNodup hIn hT1 hTk hTkPn hPn hEffBody hRetBody hRest ihEffBody ihRetBody ihm =>
      cases h with
      | mk eff tx tk body_eff tr body_ret =>
        -- sorry
        simp [CHandler.eff] at hIn hT1 ihRetBody ihm
        simp [CHandler.effVarTy] at hT1 ihEffBody
        simp [CHandler.retVarTy, CHandler.retBody] at ihRetBody ihm
        simp [CHandler.contVarTy, CHandler.eff] at hTk hTkPn ihEffBody
        simp [CHandler.effBody] at ihEffBody
        rw [hTk] at hTkPn
        simp [pnTy] at hTkPn
        simp [pnChoreo, pnCHandler]
        simp [pnEffRow] at ihm
        -- TODO : require well-formedness of effect signatures
        exact ⟨⟨ihm.1, by simp [pnEff]; exact hIn, by sorry, by sorry,
          ihEffBody.1, ihm.2.1, ihRetBody.1⟩, ihEffBody.2.1, ihm.2.2.2⟩
    | raise Γ ps qs t1 t2 sig eff hSig hPs hName hSigPs hEffPs hLen hNodup ht1 ht2 =>
      -- TODO : require well-formedness of effect signatures
      simp [pnChoreo, pnVal, pnTy, pnEff, pnEffRow, hEffPs, hPs]
      sorry
    | sub Γ m t1 t2 ē1 ē2 hInner hTyPn hEffPn hTySub hEffSub ihInner =>
      simp [ihInner, hTyPn, hEffPn]
end

-- lem_pctx_narrow_choreo (Process Context Narrowing)
-- If Θ' ⊆ Θ and pnChoreo Γ M ⊆ Θ', then Θ ; Γ ⊢ M : τ | ē implies Θ' ; Γ ⊢ M : τ | ē.
-- abs/ite/handle cases need auxiliary lemmas (sorry); all other cases proved.
-- theorem lem_pctx_narrow_choreo
--     (F : List CEffSig) (D : List CProcDef)
--     (Θ Θ' : PCtx) (Γ : TyCtx) (M : Choreo) (τ : Ty) (ē : List Effect)
--     (hM : TypedC F D Θ Γ M τ ē)
--     (hΘ' : Θ' ⊆ Θ)
--     (hPN : pnChoreo Γ M ⊆ Θ') :
--     TypedC F D Θ' Γ M τ ē := by
--   induction hM generalizing Θ' with
--   | var _ x _ hLookup _ =>
--     exact TypedC.var (F := F) (D := D) Θ' _ x _ hLookup
--       (by simp only [pnChoreo, pnVal, hLookup] at hPN; exact hPN)
--   | com _ p q α _ _ =>
--     simp only [pnChoreo, pnVal] at hPN
--     exact TypedC.com (F := F) (D := D) Θ' _ p q α
--       (hPN (by simp)) (hPN (by simp))
--   | sel _ p q l m t _ _ _ _ ihm =>
--     simp only [pnChoreo] at hPN
--     exact TypedC.sel (F := F) (D := D) Θ' _ p q l m t _
--       (hPN (by simp)) (hPN (by simp))
--       (ihm Θ' hΘ' (List.Subset.trans (List.subset_append_right _ _) hPN))
--   | const _ c p α _ =>
--     simp only [pnChoreo, pnVal] at hPN
--     exact TypedC.const (F := F) (D := D) Θ' _ c p α (hPN (by simp))
--   | abs Γ t t' ps ē₀ body _ _ hPn ihBody =>
--     simp only [pnChoreo, pnVal, List.append_subset] at hPN
--     obtain ⟨hPnTy, hPnBody⟩ := hPN
--     exact TypedC.abs (F := F) (D := D) Θ' Γ t t' ps ē₀ body (ihBody Θ' hΘ' hPnBody) hPnTy hPn
--   | app _ m1 m2 t t' ps ē _ _ ihm1 ihm2 =>
--     simp only [pnChoreo] at hPN
--     exact TypedC.app (F := F) (D := D) Θ' _ m1 m2 t t' ps ē
--       (ihm1 Θ' hΘ' (List.Subset.trans (List.subset_append_left _ _) hPN))
--       (ihm2 Θ' hΘ' (List.Subset.trans (List.subset_append_right _ _) hPN))
--   | ite Γ m m1 m2 p t ē hp hm _ _ ihm ihm1 ihm2 =>
--     -- Need p ∈ Θ'; requires lem_pn_in_pctx: p ∈ pnTy (.baseat "Bool" p) ⊆ pnChoreo Γ m ⊆ Θ'.
--     simp only [pnChoreo, List.append_subset] at hPN
--     obtain ⟨⟨hPnM, hPnM1⟩, hPnM2⟩ := hPN
--     have hNoSub : (¬∃ τ' ē', TypedC F D Θ Γ m τ' ē' ∧ τ' ≠ Ty.baseat "Bool" p ∧ TySub τ' (Ty.baseat "Bool" p)) := by
--       intro h
--       rcases h with ⟨τ', ē', ⟨hM, hNeq, hSub⟩⟩
--       cases hSub with
--       | baseat _ _ => contradiction
--     have hp' : p ∈ Θ' := by
--       have h := lem_pn_subset_choreo F D Θ Γ m (.baseat "Bool" p) ē hm hNoSub
--       simp [pnTy] at h
--       exact hPnM h
--     exact TypedC.ite (F := F) (D := D) Θ' Γ m m1 m2 p t _ hp' (ihm Θ' hΘ' hPnM) (ihm1 Θ' hΘ' hPnM1) (ihm2 Θ' hΘ' hPnM2)
--   | letIn _ t1 t2 m1 m2 _ ht _ _ ihm1 ihm2 =>
--     simp only [pnChoreo] at hPN
--     -- pnTy t1 ++ pnChoreo Γ m1 ++ pnChoreo (t1 :: Γ) m2 ⊆ Θ' (left-assoc: (A++B)++C)
--     exact TypedC.letIn (F := F) (D := D) Θ' _ t1 t2 m1 m2 _ (by simp [List.append_subset] at hPN; exact hPN.1)
--       (ihm1 Θ' hΘ' (List.Subset.trans
--         (List.Subset.trans (List.subset_append_right _ _) (List.subset_append_left _ _)) hPN))
--       (ihm2 Θ' hΘ' (List.Subset.trans (List.subset_append_right _ _) hPN))
--   | call _ f ps' qs' t _ body hDef hLen hNodup hPn =>
--     exact TypedC.call (F := F) (D := D) Θ' _ f ps' qs' t _ body hDef hLen hNodup (by simp [pnChoreo] at hPN; exact hPN)
--   | handle Γ m h t _ qs rs sig hSig hName hSigPs hLen hNodup hIn
--            hT1 hTk hTkPn hPn hEffBody hRetBody hm ihEff ihRet ihm =>
--     -- h.eff.params ⊆ Θ' follows from pnEff h.eff ⊆ pnCHandler Γ h ⊆ Θ'.
--     -- Body narrowing (effBody, retBody) needs extended-ctx monotonicity (same issue as abs).
--     cases h with
--     | mk eff _ _ _ _ _ =>
--       simp only [pnChoreo, pnCHandler, List.append_subset] at hPN
--       obtain ⟨hPnM, ⟨⟨⟨⟨⟨hPnEff, _⟩, _⟩, hPnEffBody⟩, _⟩ , hPnRet⟩⟩ := hPN
--       simp [CHandler.eff] at hIn
--       simp [pnEff] at hPnEff
--       -- simp [CHandler.effBody] at ihEff
--       -- exact TypedC.handle (F := F) (D := D) Θ' Γ m (.mk eff _ _ _ _ _) t t' _ qs rs sig
--       --   hSig hName hSigPs hLen hNodup hPnEff hT1 hT2 hTk hTkPn hPn
--       --   (ihEff Θ' hΘ' hPnEffBody)
--       sorry
--   | raise _ ps qs t1 t2 sig eff hSig hPs hName hSigPs hEffPs hLen hNodup ht1 ht2 =>
--     have hPs' : ps ⊆ Θ' := by simp only [pnChoreo, pnVal, pnEff] at hPN; rwa [hEffPs] at hPN
--     exact TypedC.raise (F := F) (D := D) Θ' _ ps qs t1 t2 sig eff
--       hSig hPs' hName hSigPs hEffPs hLen hNodup ht1 ht2
--   | sub Γ m t1 t2 ē1 ē2 hm hTyPn hEffPn hTySub hEffSub ihInner =>
--     have h := ihInner Θ' hΘ' hPN
--     obtain ⟨hChoreo, hTy, hEff⟩ := lem_pn_in_pctx F D Θ' Γ m t1 ē1 h
--     exact TypedC.sub _ _ _ _ _ _ _ (ihInner Θ' hΘ' hPN) hTyPn hEffPn hTySub hEffSub

-- -- lem_pctx_narrow_val: corollary of lem_pctx_narrow_choreo for values.
-- theorem lem_pctx_narrow_val
--     (F : List CEffSig) (D : List CProcDef)
--     (Θ Θ' : PCtx) (Γ : TyCtx) (V : Val) (τ : Ty) (ē : List Effect)
--     (hV : TypedC F D Θ Γ (.val V) τ ē)
--     (hΘ' : Θ' ⊆ Θ)
--     (hPN : pnVal Γ V ⊆ Θ') :
--     TypedC F D Θ' Γ (.val V) τ ē :=
--   lem_pctx_narrow_choreo F D Θ Θ' Γ (.val V) τ ē hV hΘ' (by simp [pnChoreo]; exact hPN)

-- lem_val_EffectFree (Values are Effect-Free)
-- If Θ ; Γ ⊢ V : τ | ē  (V a choreographic value),  then Θ ; Γ ⊢ V : τ | [].
theorem lem_val_EffectFree
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (V : Val) (τ : Ty) (ē : List Effect)
    (h : TypedC F D Θ Γ (.val V) τ ē) :
    TypedC F D Θ Γ (.val V) τ [] := by
  generalize h' : (Choreo.val V) = v at h
  induction h generalizing V with
  | com Γ p q α hp hq =>
    simpa [h'] using TypedC.sub _ _ _ _ _ _ _
      (TypedC.com (F := F) (D := D) Θ Γ p q α hp hq) (by simp [pnTy, hp, hq]) (by simp [pnEffRow]) (TySub.refl _) (List.nil_subset _)
  | sel Γ p q l m t ē hp hq hm ihm => cases h'
  | var Γ x t hLookup hPn =>
    simpa [h'] using (TypedC.var (F := F) (D := D) Θ Γ x t hLookup hPn)
  | const Γ c p α hp =>
    simpa [h'] using (TypedC.const (F := F) (D := D) Θ Γ c p α hp)
  | abs Γ t t' ps ē body hBody hPnT hPn ihBody =>
    simpa [h'] using TypedC.sub _ _ _ _ _ _ _
      (TypedC.abs (F := F) (D := D) Θ Γ t t' ps ē body hBody hPnT hPn)
      (by rw [hPn]; simp [pnVal]; exact ⟨hPnT, (lem_pn_in_pctx F D Θ (t :: Γ) body t' ē hBody).1⟩)
      (by simp [pnEffRow]) (TySub.refl _) (List.nil_subset _)
  | app => cases h'
  | ite => cases h'
  | letIn => cases h'
  | call => cases h'
  | handle => cases h'
  | raise Γ ps qs t1 t2 sig eff hSig hPs hName hSigPs hEffPs hLen hNodup ht1 ht2 =>
    -- TODO : require well-formedness of effect signatures
    simpa [h'] using TypedC.sub _ _ _ _ _ _ _
      (TypedC.raise (F := F) (D := D) Θ Γ ps qs t1 t2 sig eff hSig hPs hName hSigPs hEffPs hLen hNodup ht1 ht2)
      (by simp [pnTy]; sorry) (by simp [pnEffRow])
      (TySub.refl _) (List.nil_subset _)
  | sub Γ m t₁ t₂ ē₁ ē₂ hInner hTyPn hEffPn hTySub hEffSub ihInner =>
    exact TypedC.sub _ _ _ _ _ _ _ (ihInner V h') hTyPn (by simp [pnEffRow]) hTySub (List.Subset.refl _)

-- lem_varSub_choreo_generalized (Generalized Variable Substitution)
-- If Θ ; Γ₁ ++ τ₂ :: Γ ⊢ M : τ | ē  and  Θ ; Γ ⊢ V : τ₂ | ē₂, then Θ ; Γ₁ ++ Γ ⊢ M[V/x] : τ | ē.
theorem lem_varSub_choreo_generalized
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ₁ Γ : TyCtx) (M : Choreo) (V : Val) (τ τ₂ : Ty) (ē ē₂: List Effect)
    (hM : TypedC F D Θ (Γ₁ ++ τ₂ :: Γ) M τ ē)
    (hV : TypedC F D Θ Γ (.val V) τ₂ ē₂) :
    TypedC F D Θ (Γ₁ ++ Γ) (substChoreo Γ₁.length V M) τ ē := by
    -- Proof: Structural induction on hM (mutual induction on TypedC/TypedH needed).
    generalize h' : Γ₁ ++ τ₂ :: Γ = Γ' at hM
    induction hM generalizing Γ Γ₁ with
    | com _ p q α hp hq =>
      exact TypedC.com (F := F) (D := D) Θ (Γ₁ ++ Γ) p q α hp hq
    | sel Γ' p q l m t ē hp hq hm ihm =>
      exact TypedC.sel (F := F) (D := D) Θ (Γ₁ ++ Γ) p q l (substChoreo Γ₁.length V m) t ē hp hq (ihm Γ₁ Γ hV h')
    | var Γ' x t hx hpn =>
      by_cases hVarSub : x = Γ₁.length
      · simp [hVarSub, substChoreo, substVal]
        have ht : τ₂ = t := by
          simp [hVarSub] at hx
          rw [<-h'] at hx
          simp at hx
          exact hx
        simp [hVarSub] at hx
        rw [ht] at hV
        exact lem_val_EffectFree F D Θ (Γ₁ ++ Γ) (shiftVal 0 Γ₁.length V) t ē₂ (lem_weakening_val F D Θ Γ Γ₁ V t ē₂ hV)
      · simp [substChoreo, substVal, hVarSub]
        by_cases hVar : x < Γ₁.length
        · simp only [hVar, ↓reduceIte]
          apply TypedC.var (F := F) (D := D) Θ (Γ₁ ++ Γ) x t _ hpn
          rw [← h'] at hx
          rw [List.getElem?_append_left hVar] at hx
          rwa [List.getElem?_append_left hVar]
        · simp only [hVar, ↓reduceIte]
          apply TypedC.var (F := F) (D := D) Θ (Γ₁ ++ Γ) (x - 1) t _ hpn
          rw [← h'] at hx
          simp only [List.getElem?_append, hVar, ↓reduceIte] at hx
          obtain ⟨m, hm⟩ : ∃ m, x - List.length Γ₁ = m + 1 := ⟨x - List.length Γ₁ - 1, by omega⟩
          rw [hm, List.getElem?_cons_succ] at hx
          simp only [List.getElem?_append, show ¬x - 1 < List.length Γ₁ from by omega, ↓reduceIte]
          rw [show x - 1 - List.length Γ₁ = m from by omega]
          exact hx
    | const Γ' c p α hp =>
      exact TypedC.const (F := F) (D := D) Θ (Γ₁ ++ Γ) c p α hp
    | abs Γ' t t' ps ē body hBody hPnT hPn ihBody =>
      have hΓ : t :: Γ₁ ++ τ₂ :: Γ = t :: Γ' := by exact congrArg (t :: ·) h'
      have hPn' : pnTy (t.arrow ps ē t') = pnVal (Γ₁ ++ Γ) (Val.lam t (substChoreo (t :: Γ₁).length V body)) := by
        rw [hPn, <-h']
        simp [pnVal]
        -- TODO: Need a result relating pnChoreo before/after substitution
        sorry
      exact TypedC.abs (F := F) (D := D) Θ (Γ₁ ++ Γ) t t' ps ē (substChoreo (t :: Γ₁).length V body) (ihBody (t :: Γ₁) Γ hV hΓ) hPnT hPn'
    | app Γ' m1 m2 t t' ps ē hm1 hm2 ihm1 ihm2 =>
      exact TypedC.app (F := F) (D := D) Θ (Γ₁ ++ Γ) (substChoreo Γ₁.length V m1) (substChoreo Γ₁.length V m2) t t' ps ē (ihm1 Γ₁ Γ hV h') (ihm2 Γ₁ Γ hV h')
    | ite Γ' m m1 m2 p t ē hp hm hm1 hm2 ihm ihm1 ihm2 =>
      exact TypedC.ite (F := F) (D := D) Θ (Γ₁ ++ Γ) (substChoreo Γ₁.length V m) (substChoreo Γ₁.length V m1) (substChoreo Γ₁.length V m2) p t ē hp (ihm Γ₁ Γ hV h') (ihm1 Γ₁ Γ hV h') (ihm2 Γ₁ Γ hV h')
    | letIn Γ' t1 t2 m1 m2 ē ht hm1 hm2 ihm1 ihm2 =>
      have hΓ : t1 :: Γ₁ ++ τ₂ :: Γ = t1 :: Γ' := by exact congrArg (t1 :: ·) h'
      exact TypedC.letIn (F := F) (D := D) Θ (Γ₁ ++ Γ) t1 t2 (substChoreo Γ₁.length V m1) (substChoreo (Γ₁.length + 1) V m2) ē ht (ihm1 Γ₁ Γ hV h') (ihm2 (t1 :: Γ₁) Γ hV hΓ)
    | call _ f ps' qs' t ē body hDef hLen hNodup hPn =>
      exact TypedC.call (F := F) (D := D) Θ (Γ₁ ++ Γ) f ps' qs' t ē body hDef hLen hNodup hPn
    | handle Γ' m h t ē qs rs sig hSig hName hSigPs hLen hNodup hIn hT1 hT2 hTk hPn hEff hRet hm ihEff ihRet ihm =>
      let tk := h.contVarTy
      let t' := h.retVarTy
      let t1 := h.effVarTy
      have h1' : tk :: t1 :: Γ₁ ++ τ₂ :: Γ = tk :: t1 :: Γ' := by exact congrArg (tk :: ·) (congrArg (t1 :: ·) h')
      have h2' : t' :: Γ₁ ++ τ₂ :: Γ = t' :: Γ' := by exact congrArg (t' :: ·) h'
      cases h with
      | mk eff _ _ _ _ _ =>
        -- `ihm` needs TypedC F D eff.params Γ (.val V) τ₂ ē₂, but hV has Θ.
        -- Case split: if pnVal Γ V ⊆ eff.params, narrow hV; otherwise var Γ₁.length
        -- cannot appear in m (its type τ₂ would have processes outside eff.params,
        -- violating the var rule in context eff.params), so a "variable unused" lemma applies.
        by_cases hPnSub : pnVal Γ V ⊆ eff.params
        ·
          -- exact TypedC.handle (F := F) (D := D) Θ (Γ₁ ++ Γ) (substChoreo Γ₁.length V m) (substCHandler Γ₁.length V (.mk eff _ _ _ _ _)) t t' t1 t2 tk ē qs rs sig hSig
          --   hName hSigPs hLen hNodup hIn hT1 hT2 hTk hPn
            -- (ihEff (tk :: t1 :: Γ₁) Γ hV h1') (ihRet (t' :: Γ₁) Γ hV h2')
            -- (ihm Γ₁ Γ (lem_pctx_narrow_val F D Θ eff.params Γ V τ₂ ē₂ hV hIn hPnSub) h')
            sorry
        · -- pnVal Γ V ⊄ eff.params: var Γ₁.length is unused in m, so substitution still
          -- preserves typing; a formal proof needs a "variable unused" lemma.
          sorry
    | raise Γ' ps qs t1 t2 sig eff hSig hPs hName hSigPs hEffPs hLen hNodup ht1 ht2 =>
      exact TypedC.raise (F := F) (D := D) Θ (Γ₁ ++ Γ) ps qs t1 t2 sig eff hSig hPs hName hSigPs hEffPs hLen hNodup ht1 ht2
    | sub Γ' m t₁ t₂ ē₁ ē₂ hInner hTyPn hEffPn hTySub hEffSub ihInner =>
      exact TypedC.sub _ _ _ _ _ _ _ (ihInner Γ₁ Γ hV h') hTyPn hEffPn hTySub hEffSub

-- lem_varSub_choreo (Variable Substitution)
-- If Θ ; τ₂ :: Γ ⊢ M : τ | ē  and  Θ ; Γ ⊢ V : τ₂ | ē₂, then Θ ; Γ ⊢ M[V/x] : τ | ē.
theorem lem_varSub_choreo
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (M : Choreo) (V : Val) (τ τ₂ : Ty) (ē ē₂: List Effect)
    (hM : TypedC F D Θ (τ₂ :: Γ) M τ ē)
    (hV : TypedC F D Θ Γ (.val V) τ₂ ē₂) :
    TypedC F D Θ Γ (substChoreo 0 V M) τ ē := by
  exact lem_varSub_choreo_generalized F D Θ [] Γ M V τ τ₂ ē ē₂ hM hV


-- theorem lem_procsub_in_pctx
--     (Θ : PCtx)
--     (ps qs : List PName) (p : PName) :
--     p ∈ Θ →
--     ps.length = qs.length →
--     ps ⊆ Θ →
--     substPName qs ps p ∈ Θ := by
--   intro hPContain _ hPsContain
--   by_cases hIdx : qs.findIdx (· == p) < ps.length
--   · have hMem : substPName qs ps p ∈ ps := by
--       have hGetMem : ps.get ⟨qs.findIdx (· == p), hIdx⟩ ∈ ps :=
--         List.get_mem _ _
--       have hEq : substPName qs ps p = ps.get ⟨qs.findIdx (· == p), hIdx⟩ := by
--         simp [substPName, hIdx]
--       exact hEq ▸ hGetMem
--     exact hPsContain hMem
--   · simpa [substPName, hIdx] using hPContain

-- theorem lem_procsub_in_eff
--     (Θ : PCtx)
--     (ps qs : List PName) (eff : Effect) :
--     ps.length = qs.length →
--     ps ⊆ Θ →
--     eff.params ⊆ Θ →
--     (substPNamesEffect qs ps eff).params ⊆ Θ := by
--   intros hLen hPsContain hEffContain
--   intro x hx
--   simp [substPNamesEffect] at hx
--   rcases hx with ⟨p', hp'mem, rfl⟩
--   have hP' : p' ∈ Θ := hEffContain hp'mem
--   exact lem_procsub_in_pctx Θ ps qs p' hP' hLen hPsContain

-- theorem lem_procsub_in_ty
--     (Θ : PCtx)
--     (ps qs : List PName) (t: Ty) :
--     ps.length = qs.length →
--     pnTy t ⊆ Θ →
--     ps ⊆ Θ →
--     pnTy (substPNamesTy qs ps t) ⊆ Θ := by
--   intro hLen hPnContain hPsContain
--   induction t
--   case baseat α p =>
--     simp [pnTy, substPNamesTy]
--     simp [pnTy] at hPnContain
--     exact lem_procsub_in_pctx Θ ps qs p hPnContain hLen hPsContain
--   case arrow t1 ps' ē t2 iht1 iht2 =>
--     simp [pnTy, substPNamesTy]
--     simp [pnTy] at hPnContain
--     rcases hPnContain with ⟨hPs'Contain, ht1Contain, ht2Contain, hParams⟩
--     simp [ht1Contain, ht2Contain] at iht1 iht2
--     have hEff : List.flatMap pnEff (substPNamesEffRow qs ps ē) ⊆ Θ := by
--       simp [substPNamesEffRow]
--       intro x hx
--       rw [List.mem_flatMap] at hx
--       rcases hx with ⟨eff', ⟨hEff'Mem, hxMem⟩⟩
--       simp at hEff'Mem
--       rcases hEff'Mem with ⟨eff, ⟨hEffMem, rfl⟩⟩
--       simp only [pnEff, substPNamesEffect, List.mem_map] at hxMem
--       obtain ⟨p', hp'mem, rfl⟩ := hxMem
--       have hp'InΘ : p' ∈ Θ := by
--         apply hParams
--         rw [List.mem_flatMap]
--         refine ⟨eff, hEffMem, ?_⟩
--         simp only [pnEff]
--         exact hp'mem
--       exact lem_procsub_in_pctx Θ ps qs p' hp'InΘ hLen hPsContain
--     have hPs' : List.map (substPName qs ps) ps' ⊆ Θ := by
--       intro x hx
--       simp [List.mem_map] at hx
--       rcases hx with ⟨p', hp'mem, rfl⟩
--       have hP' : p' ∈ Θ := hPs'Contain hp'mem
--       exact lem_procsub_in_pctx Θ ps qs p' hP' hLen hPsContain
--     exact ⟨hPs', iht1, iht2, hEff⟩


-- lem_procsub_choreo (Process Substitution)
-- If Θ ; Γ ⊢ M : τ | ē  and
-- ps, qs are lists of distinct process names contained in Θ,
-- then Θ ; Γ ⊢ M[ps/qs] : τ[ps/qs] | ē[ps/qs].
--
-- Note: the formal statement omits the distinctness/containment hypotheses from the informal,
-- as they may not be needed for the conclusion to hold.
-- theorem lem_procsub_choreo
--     (F : List CEffSig) (D : List CProcDef)
--     (Θ : PCtx) (Γ : TyCtx) (M : Choreo) (τ : Ty) (ē : List Effect)
  --   (ps qs : List PName)
  --   (hM : TypedC F D Θ Γ M τ ē) :
  --   ps.length = qs.length →
  --   ps.Nodup → qs.Nodup →
  --   ps ⊆ Θ →
  --   qs ⊆ Θ →
  --   pnChoreo Γ M ⊆ qs →
  --   TypedC F D Θ (Γ.map (substPNamesTy qs ps)) (substPNamesChoreo qs ps M) (substPNamesTy qs ps τ) (ē.map (substPNamesEffect qs ps)) := by
  -- intros hLen hPsNodup hQsNodup hPsContain hQsContain hPnContain
  -- induction hM generalizing ps qs with
  -- | com Θ Γ p q α hp hq =>
  --   have hp' : substPName qs ps p ∈ Θ := lem_procsub_in_pctx Θ ps qs p hp hLen hPsContain
  --   have hq' : substPName qs ps q ∈ Θ := lem_procsub_in_pctx Θ ps qs q hq hLen hPsContain
  --   exact .com (F := F) (D := D) Θ (Γ.map (substPNamesTy qs ps)) (substPName qs ps p) (substPName qs ps q) α hp' hq'
  -- | sel Θ Γ p q l m t ē hp hq hm ihm =>
  --   have hp' : substPName qs ps p ∈ Θ := lem_procsub_in_pctx Θ ps qs p hp hLen hPsContain
  --   have hq' : substPName qs ps q ∈ Θ := lem_procsub_in_pctx Θ ps qs q hq hLen hPsContain
  --   simp [pnChoreo] at hPnContain
  --   rcases hPnContain with ⟨_, _, hPnContain⟩
  --   exact .sel (F := F) (D := D) Θ (Γ.map (substPNamesTy qs ps)) (substPName qs ps p) (substPName qs ps q) l (substPNamesChoreo qs ps m) (substPNamesTy qs ps t) (ē.map (substPNamesEffect qs ps)) hp' hq'
  --     (ihm ps qs hLen hPsNodup hQsNodup hPsContain hQsContain hPnContain)
  -- | var Θ Γ x t hLookup hPn =>
  --   have hLookup' : (Γ.map (substPNamesTy qs ps))[x]? = some (substPNamesTy qs ps t) := by
  --     simp [List.getElem?_map, hLookup]
  --   have hPn' : pnTy (substPNamesTy qs ps t) ⊆ Θ := lem_procsub_in_ty Θ ps qs t hLen hPn hPsContain
  --   exact .var (F := F) (D := D) Θ (Γ.map (substPNamesTy qs ps)) x (substPNamesTy qs ps t) hLookup' hPn'
  -- | const Θ Γ c p α hp =>
  --   have hp' : substPName qs ps p ∈ Θ := lem_procsub_in_pctx Θ ps qs p hp hLen hPsContain
  --   exact .const (F := F) (D := D) Θ (Γ.map (substPNamesTy qs ps)) c (substPName qs ps p) α hp'
  -- | abs Θ Θ' Γ t t' ps' ē' body hSub hPn hBody ihBody => sorry
  --   -- .exact .abs (F := F) (D := D) Θ Θ' (Γ.map (substPNamesTy qs ps)) (substPNamesTy qs ps t) (substPNamesTy qs ps t') (ps'.map (substPName qs ps)) (ē'.map (substPNamesEffect qs ps)) body
  --   --   (ihBody ps qs hLen hPsNodup hQsNodup hPsContain hQsContain hPnContain)
  --   --   (lem_procsub_in_ty Θ ps qs t hLen hPn hPsContain)
  --   --    -- We need to show that the processes mentioned in the type of the body are still contained in Θ after substitution, so that we can apply the induction hypothesis to the body.
  --   --   (hPn)
  -- | app Θ Γ m1 m2 t t' ps' ē hm1 hm2 ihm1 ihm2 =>
  --   simp [pnChoreo] at hPnContain
  --   rcases hPnContain with ⟨hPnM1, hPnM2⟩
  --   simp [substPNamesTy] at ihm1 ihm2
  --   .exact .app (F := F) (D := D) Θ (Γ.map (substPNamesTy qs ps)) (substPNamesChoreo qs ps m1) (substPNamesChoreo qs ps m2) (substPNamesTy qs ps t) (substPNamesTy qs ps t') (ps'.map (substPName qs ps)) (ē.map (substPNamesEffect qs ps))
  --     (ihm1 ps qs hLen hPsNodup hQsNodup hPsContain hQsContain hPnM1) (ihm2 ps qs hLen hPsNodup hQsNodup hPsContain hQsContain hPnM2)
  -- | ite Θ Γ m m1 m2 p t ē hp hm hm1 hm2 ihm ihm1 ihm2 =>
  --   have hp' : substPName qs ps p ∈ Θ := lem_procsub_in_pctx Θ ps qs p hp hLen hPsContain
  --   simp [pnChoreo] at hPnContain
  --   rcases hPnContain with ⟨_, hPnContain, hPnContainM1, hPnContainM2⟩
  --   exact .ite (F := F) (D := D) Θ (Γ.map (substPNamesTy qs ps)) (substPNamesChoreo qs ps m) (substPNamesChoreo qs ps m1) (substPNamesChoreo qs ps m2) (substPName qs ps p) (substPNamesTy qs ps t) (ē.map (substPNamesEffect qs ps)) hp'
  --     (ihm ps qs hLen hPsNodup hQsNodup hPsContain hQsContain hPnContain) (ihm1 ps qs hLen hPsNodup hQsNodup hPsContain hQsContain hPnContainM1) (ihm2 ps qs hLen hPsNodup hQsNodup hPsContain hQsContain hPnContainM2)
  -- | letIn Θ Γ t1 t2 m1 m2 ē hm1 hm2 ihm1 ihm2 =>
  --   simp [pnChoreo] at hPnContain
  --   rcases hPnContain with ⟨_, hPnContainM1, hPnContainM2⟩
  --   exact .letIn (F := F) (D := D) Θ (Γ.map (substPNamesTy qs ps)) (substPNamesTy qs ps t1) (substPNamesTy qs ps t2) (substPNamesChoreo qs ps m1) (substPNamesChoreo qs ps m2) (ē.map (substPNamesEffect qs ps)) (ihm1 ps qs hLen hPsNodup hQsNodup hPsContain hQsContain hPnContainM1) (ihm2 ps qs hLen hPsNodup hQsNodup hPsContain hQsContain hPnContainM2)
  -- | call Θ Γ f ps' qs' t' ē' body hDef hLen' hNodup =>
  --   have hLen'' : (List.map (substPName qs ps) ps').length = qs'.length := by
  --     simp [List.length_map, hLen']
  --   have hNodup' : (List.map (substPName qs ps) ps').Nodup := by sorry
  --   simp [substPNamesChoreo]
  --   have hSubstTy : substPNamesTy qs ps (substPNamesTy qs' ps' t') = substPNamesTy qs' (List.map (substPName qs ps) ps') t' := by sorry
  --   have hSubstEff : List.map (substPNamesEffect qs ps) (substPNamesEffRow qs' ps' ē') = substPNamesEffRow qs' (List.map (substPName qs ps) ps') ē' := by sorry
  --   rw [hSubstTy, hSubstEff]
  --   exact .call (F := F) (D := D) Θ (Γ.map (substPNamesTy qs ps)) f (List.map (substPName qs ps) ps') qs' t' ē' body hDef hLen'' hNodup'
  -- | handle Θ ps Γ m h t t1 t2 tk ē qs rs sig hSig hName hSigPs hLen hNodup hIn hT1 hT2 hTk hPn hEff hRet hm ihEff ihRet ihm => sorry
  -- | raise Θ Γ ps' qs' rs t1 t2 sig eff hSig hName hSigPs hEffPs hLen' hNodup ht1 ht2 hPn =>
  --   have hEffPs' : (substPNamesEffect qs ps eff).params = List.map (substPName qs ps) ps' := by
  --     simp [substPNamesEffect, hEffPs]
  --   have hLen' :(List.map (substPName qs ps) ps').length = qs'.length := by
  --     simp [List.length_map, hLen']
  --   have hNodup' : (List.map (substPName qs ps) ps').Nodup := by sorry
  --     -- simp [substPName]
  --   have ht1' : substPNamesTy qs ps t1 = substPNamesTy qs' (List.map (substPName qs ps) ps') sig.argType := by sorry
  --   have ht2' : substPNamesTy qs ps t2 = substPNamesTy qs' (List.map (substPName qs ps) ps') sig.retType := by sorry
  --   have hPn' : ∀ (p : PName), p ∈ pnTy ((substPNamesTy qs ps t1).arrow (List.map (substPName qs ps) rs) [substPNamesEffect qs ps eff]
  --       (substPNamesTy qs ps t2)) →
  --       p ∈ Θ := by sorry
  --   simp [substPNamesChoreo, substPNamesVal, substPNamesTy, substPNamesEffect]
  --   exact .raise (F := F) (D := D) Θ (Γ.map (substPNamesTy qs ps)) (List.map (substPName qs ps) ps') qs' (List.map (substPName qs ps) rs) (substPNamesTy qs ps t1) (substPNamesTy qs ps t2) sig (substPNamesEffect qs ps eff) hSig hName hSigPs hEffPs' hLen' hNodup' ht1' ht2' hPn'
  -- | sub Θ Γ m t1 t2 ē1 ē2 hInner hTySub hEffSub ihInner =>
  --   have hInner' : TypedC F D Θ (Γ.map (substPNamesTy qs ps)) (substPNamesChoreo qs ps m) (substPNamesTy qs ps t1) (ē1.map (substPNamesEffect qs ps)) := ihInner ps qs hLen hPsNodup hQsNodup hPsContain hQsContain hPnContain
  --   have hTySub' : TySub (substPNamesTy qs ps t1) (substPNamesTy qs ps t2) := by sorry
  --   have hEffSub' : (ē1.map (substPNamesEffect qs ps)) ⊆ (ē2.map (substPNamesEffect qs ps)) := by
  --     intros e he
  --     simp [List.mem_map] at he
  --     rcases he with ⟨e', he'mem, rfl⟩
  --     exact List.mem_map_of_mem (hEffSub he'mem)
  --   exact .sub (F := F) (D := D) Θ (Γ.map (substPNamesTy qs ps)) (substPNamesChoreo qs ps m) (substPNamesTy qs ps t1) (substPNamesTy qs ps t2) (ē1.map (substPNamesEffect qs ps)) (ē2.map (substPNamesEffect qs ps)) hInner' hTySub' hEffSub'


theorem lem_procsub_in_p
    (qs ps : List PName) (p : PName) :
    p ∈ qs →
    ps.length = qs.length →
    substPName qs ps p ∈ ps := by
  intro hp hLen
  have hGetMem : ps.get ⟨qs.findIdx (· == p), by simp [hLen, hp]⟩ ∈ ps :=
    List.get_mem _ _
  have hEq : substPName qs ps p = ps.get ⟨qs.findIdx (· == p), by simp [hLen, hp]⟩ := by
    have hIdx : qs.findIdx (· == p) < ps.length := by
      simp [hLen, hp]
    simp [substPName, hIdx]
  exact hEq ▸ hGetMem

theorem lem_procsub_in_eff
    (qs ps : List PName) (eff : Effect) :
    ps.length = qs.length →
    eff.params ⊆ qs →
    (substPNamesEffect qs ps eff).params ⊆ ps := by
  intros hLen hPsContain
  intro x hx
  simp [substPNamesEffect] at hx
  rcases hx with ⟨p', hp'mem, rfl⟩
  have hp' := hPsContain hp'mem
  exact lem_procsub_in_p qs ps p' hp' hLen

theorem lem_procsub_in_ty
    (qs ps : List PName) (t: Ty) :
    ps.length = qs.length →
    pnTy t ⊆ qs →
    pnTy (substPNamesTy qs ps t) ⊆ ps := by
  intro hLen hPnContain
  induction t with
  | baseat α p =>
    simp [pnTy, substPNamesTy]
    simp [pnTy] at hPnContain
    exact lem_procsub_in_p qs ps p hPnContain hLen
  | arrow t1 ps' ē t2 iht1 iht2 =>
    simp [pnTy, substPNamesTy]
    simp [pnTy] at hPnContain
    rcases hPnContain with ⟨hPs'Contain, ht1Contain, ht2Contain, hParams⟩
    simp [ht1Contain, ht2Contain] at iht1 iht2
    have hEff : List.flatMap pnEff (substPNamesEffRow qs ps ē) ⊆ ps := by
      simp [substPNamesEffRow]
      intro x hx
      rw [List.mem_flatMap] at hx
      rcases hx with ⟨eff', ⟨hEff'Mem, hxMem⟩⟩
      simp at hEff'Mem
      rcases hEff'Mem with ⟨eff, ⟨hEffMem, rfl⟩⟩
      simp [pnEff, substPNamesEffect, List.mem_map] at hxMem
      obtain ⟨p', hp'mem, rfl⟩ := hxMem
      have hp'InΘ : p' ∈ qs := by
        apply hParams
        rw [List.mem_flatMap]
        refine ⟨eff, hEffMem, ?_⟩
        simp [pnEff]
        exact hp'mem
      exact lem_procsub_in_p qs ps p' hp'InΘ hLen
    have hPs' : List.map (substPName qs ps) ps' ⊆ ps := by
      intro x hx
      simp [List.mem_map] at hx
      rcases hx with ⟨p', hp'mem, rfl⟩
      have hP' : p' ∈ qs := hPs'Contain hp'mem
      exact lem_procsub_in_p qs ps p' hP' hLen
    exact ⟨hPs', iht1, iht2, hEff⟩

theorem lem_procsub_choreo
    (F : List CEffSig) (D : List CProcDef)
    (Γ : TyCtx) (M : Choreo) (τ : Ty) (ē : List Effect)
    (qs ps : List PName) :
    ps.length = qs.length →
    ps.Nodup →
    qs.Nodup →
    (hM : TypedC F D qs Γ M τ ē) →
    TypedC F D ps (Γ.map (substPNamesTy qs ps)) (substPNamesChoreo qs ps M) (substPNamesTy qs ps τ) (ē.map (substPNamesEffect qs ps)) := by
  intros hLen hPsNodup hQsNodup hM
  induction hM generalizing ps with
  | com Γ p q α hp hq =>
    have hp' : substPName qs ps p ∈ ps := lem_procsub_in_p qs ps p hp hLen
    have hq' : substPName qs ps q ∈ ps := lem_procsub_in_p qs ps q hq hLen
    exact .com (F := F) (D := D) ps (Γ.map (substPNamesTy qs ps)) (substPName qs ps p) (substPName qs ps q) α hp' hq'
  | sel Γ p q l m t ē hp hq hm ihm =>
    have hp' : substPName qs ps p ∈ ps := lem_procsub_in_p qs ps p hp hLen
    have hq' : substPName qs ps q ∈ ps := lem_procsub_in_p qs ps q hq hLen
    .exact .sel (F := F) (D := D) ps (Γ.map (substPNamesTy qs ps)) (substPName qs ps p) (substPName qs ps q) l (substPNamesChoreo qs ps m) (substPNamesTy qs ps t) (ē.map (substPNamesEffect qs ps)) hp' hq'
      (ihm ps hLen hPsNodup)
  | var Γ x t hx hPn =>
    have hLookup' : (Γ.map (substPNamesTy qs ps))[x]? = some (substPNamesTy qs ps t) := by
      simp [List.getElem?_map, hx]
    have hPn' : pnTy (substPNamesTy qs ps t) ⊆ ps := lem_procsub_in_ty qs ps t hLen hPn
    .exact .var (F := F) (D := D) ps (Γ.map (substPNamesTy qs ps)) x (substPNamesTy qs ps t) hLookup' hPn'
  | const Γ c p α hp =>
    have hp' : substPName qs ps p ∈ ps := lem_procsub_in_p qs ps p hp hLen
    .exact .const (F := F) (D := D) ps (Γ.map (substPNamesTy qs ps)) c (substPName qs ps p) α hp'
  | abs Γ t t' ps' ē body hBody ht hPnT ihBody =>
    have hBody' : TypedC F D ps (substPNamesTy qs ps t :: List.map (substPNamesTy qs ps) Γ) (substPNamesChoreo qs ps body)
      (substPNamesTy qs ps t') (List.map (substPNamesEffect qs ps) ē) := by
      have h := ihBody ps hLen hPsNodup
      simp [List.map_cons] at h
      exact h
    have hPnT' : pnTy
      ((substPNamesTy qs ps t).arrow (List.map (substPName qs ps) ps') (List.map (substPNamesEffect qs ps) ē)
      (substPNamesTy qs ps t')) =
      pnVal (List.map (substPNamesTy qs ps) Γ) (Val.lam (substPNamesTy qs ps t) (substPNamesChoreo qs ps body)) := by sorry
    exact TypedC.abs (F := F) (D := D) ps (Γ.map (substPNamesTy qs ps)) (substPNamesTy qs ps t) (substPNamesTy qs ps t') (ps'.map (substPName qs ps)) (ē.map (substPNamesEffect qs ps)) (substPNamesChoreo qs ps body)
      hBody' (lem_procsub_in_ty qs ps t hLen ht) hPnT'
  | app Γ m1 m2 t t' ps' ē hm1 hm2 ihm1 ihm2 =>
    .exact .app (F := F) (D := D) ps (Γ.map (substPNamesTy qs ps)) (substPNamesChoreo qs ps m1) (substPNamesChoreo qs ps m2) (substPNamesTy qs ps t) (substPNamesTy qs ps t') (ps'.map (substPName qs ps)) (ē.map (substPNamesEffect qs ps))
      (ihm1 ps hLen hPsNodup) (ihm2 ps hLen hPsNodup)
  | ite Γ m m1 m2 p t ē hp hm hm1 hm2 ihm ihm1 ihm2 =>
    have hp' : substPName qs ps p ∈ ps := lem_procsub_in_p qs ps p hp hLen
    .exact .ite (F := F) (D := D) ps (Γ.map (substPNamesTy qs ps)) (substPNamesChoreo qs ps m) (substPNamesChoreo qs ps m1) (substPNamesChoreo qs ps m2) (substPName qs ps p) (substPNamesTy qs ps t) (ē.map (substPNamesEffect qs ps)) hp'
      (ihm ps hLen hPsNodup) (ihm1 ps hLen hPsNodup) (ihm2 ps hLen hPsNodup)
  | letIn Γ t1 t2 m1 m2 ē ht hm1 hm2 ihm1 ihm2 =>
    .exact .letIn (F := F) (D := D) ps (Γ.map (substPNamesTy qs ps)) (substPNamesTy qs ps t1) (substPNamesTy qs ps t2) (substPNamesChoreo qs ps m1) (substPNamesChoreo qs ps m2) (ē.map (substPNamesEffect qs ps)) (lem_procsub_in_ty qs ps t1 hLen ht) (ihm1 ps hLen hPsNodup) (ihm2 ps hLen hPsNodup)
  | call Γ f ps' qs' t ē body hDef hLen' hNodup hPn =>
    -- TODO : requires well-formedness of the procedure definitions
    have hNodup' : (List.map (substPName qs ps) ps').Nodup := by
      -- Proof sketch:
      -- 1. Procedure well-formedness implies qs.Nodup.
      -- 2. Along with hPsNodup, this implies (substPName qs ps) is injective.
      -- 3. Furthermore, hPn : ps' ⊆ qs implies that every p' ∈ ps' is substituted with some p ∈ ps.
      -- 4. Finally, hNodup : ps'.Nodup implies that the substituted list (List.map (substPName qs ps) ps') is also Nodup.
      sorry
    simp [substPNamesChoreo]
    have hSubstTy : substPNamesTy qs ps (substPNamesTy qs' ps' t) = substPNamesTy qs' (List.map (substPName qs ps) ps') t := by sorry
    have hSubstEff : List.map (substPNamesEffect qs ps) (substPNamesEffRow qs' ps' ē) = substPNamesEffRow qs' (List.map (substPName qs ps) ps') ē := by sorry
    have hPn' : List.map (substPName qs ps) ps' ⊆ ps := by
      intro x hx
      simp [List.mem_map] at hx
      rcases hx with ⟨p', hp'mem, rfl⟩
      have hP' : p' ∈ qs := hPn hp'mem
      exact lem_procsub_in_p qs ps p' hP' hLen
    rw [hSubstTy, hSubstEff]
    .exact .call (F := F) (D := D) ps (Γ.map (substPNamesTy qs ps)) f (List.map (substPName qs ps) ps') qs' t ē body hDef (by simp [List.length_map, hLen']) hNodup' hPn'
  | handle ps Γ m h t ē qs' rs sig hSig hName hSigPs hLen hNodup hIn hT1 hTk hPn hEff hRet hm ihEff ihRet ihm => sorry
  | raise Γ ps' qs' t1 t2 sig eff hSig hPs hName hSigPs hEffPs hLen' hNodup ht1 ht2 =>
    have hNodup' : (List.map (substPName qs ps) ps').Nodup := by
      -- Proof sketch: Similar as above, except that we need effect definition well-formedness to get qs.Nodup.
      sorry
    have hSubstT1 : substPNamesTy qs ps t1 = substPNamesTy qs' (List.map (substPName qs ps) ps') sig.argType := by sorry
    have hSubstT2 : substPNamesTy qs ps t2 = substPNamesTy qs' (List.map (substPName qs ps) ps') sig.retType := by sorry
    have hPs' : List.map (substPName qs ps) ps' ⊆ ps := by
      intro x hx
      simp [List.mem_map] at hx
      rcases hx with ⟨p', hp'mem, rfl⟩
      have hP' : p' ∈ qs := hPs hp'mem
      exact lem_procsub_in_p qs ps p' hP' hLen
    have hPn' : pnTy ((substPNamesTy qs ps t1).arrow (List.map (substPName qs ps) []) [substPNamesEffect qs ps eff] (substPNamesTy qs ps t2)) ⊆ ps := by sorry
    .exact .raise (F := F) (D := D) ps (Γ.map (substPNamesTy qs ps))
      (List.map (substPName qs ps) ps') qs' (substPNamesTy qs ps t1) (substPNamesTy qs ps t2) sig (substPNamesEffect qs ps eff)
      hSig hPs' hName hSigPs (by simp [substPNamesEffect, hEffPs]) (by simp [List.length_map, hLen']) hNodup' hSubstT1 hSubstT2
  | sub Γ m t1 t2 ē1 ē2 hInner hTyPn hEffPn hTySub hEffSub ihInner =>
    have hInner' : TypedC F D ps (Γ.map (substPNamesTy qs ps)) (substPNamesChoreo qs ps m) (substPNamesTy qs ps t1) (ē1.map (substPNamesEffect qs ps)) := ihInner ps hLen hPsNodup
    have hTyPn' : pnTy (substPNamesTy qs ps t2) ⊆ ps := lem_procsub_in_ty qs ps t2 hLen hTyPn
    have hEffPn' : pnEffRow (List.map (substPNamesEffect qs ps) ē2) ⊆ ps := by
      -- Proof sketch: apply lem_procsub_in_eff to each effect in ē2.
      sorry
    have hTySub' : TySub (substPNamesTy qs ps t1) (substPNamesTy qs ps t2) := by sorry
    have hEffSub' : (ē1.map (substPNamesEffect qs ps)) ⊆ (ē2.map (substPNamesEffect qs ps)) := by
      intros e he
      simp [List.mem_map] at he
      rcases he with ⟨e', he'mem, rfl⟩
      exact List.mem_map_of_mem (hEffSub he'mem)
    .exact .sub (F := F) (D := D) ps (Γ.map (substPNamesTy qs ps)) (substPNamesChoreo qs ps m) (substPNamesTy qs ps t1) (substPNamesTy qs ps t2) (ē1.map (substPNamesEffect qs ps)) (ē2.map (substPNamesEffect qs ps)) hInner' hTyPn' hEffPn' hTySub' hEffSub'

-- lem_pctx_extend (Process Context Extension)
-- If Θ ; Γ ⊢ M : τ | ē and Θ ⊆ Θ', then Θ' ; Γ ⊢ M : τ | ē.
theorem lem_pctx_extend
    (F : List CEffSig) (D : List CProcDef)
    (Θ Θ' : PCtx) (Γ : TyCtx) (M : Choreo) (τ : Ty) (ē : List Effect)
    (h : TypedC F D Θ Γ M τ ē) (hSubset : Θ ⊆ Θ') :
    TypedC F D Θ' Γ M τ ē := by
  induction h generalizing Θ' with
  | com Γ p q α hp hq =>
    exact .com (F := F) (D := D) Θ' Γ p q α (hSubset hp) (hSubset hq)
  | sel Γ p q l m t ē hp hq hm ihm =>
    exact .sel (F := F) (D := D) Θ' Γ p q l m t ē (hSubset hp) (hSubset hq) (ihm Θ' hSubset)
  | var Γ x t hLookup hPn =>
    exact .var (F := F) (D := D) Θ' Γ x t hLookup (List.Subset.trans hPn hSubset)
  | const Γ c p α hp =>
    exact .const (F := F) (D := D) Θ' Γ c p α (hSubset hp)
  | abs Γ t t' ps ē body hBody hPnT hPn ihBody =>
    -- Body is typed in Θ; extend to Θ' via the IH for the body.
    exact .abs (F := F) (D := D) Θ' Γ t t' ps ē body (ihBody Θ' hSubset) (List.Subset.trans hPnT hSubset) hPn
  | app Γ m1 m2 t t' ps ē hm1 hm2 ihm1 ihm2 =>
    exact .app (F := F) (D := D) Θ' Γ m1 m2 t t' ps ē (ihm1 Θ' hSubset) (ihm2 Θ' hSubset)
  | ite Γ m m1 m2 p t ē hp hm hm1 hm2 ihm ihm1 ihm2 =>
    exact .ite (F := F) (D := D) Θ' Γ m m1 m2 p t ē (hSubset hp) (ihm Θ' hSubset) (ihm1 Θ' hSubset) (ihm2 Θ' hSubset)
  | letIn Γ t1 t2 m1 m2 ē ht hm1 hm2 ihm1 ihm2 =>
    exact .letIn (F := F) (D := D) Θ' Γ t1 t2 m1 m2 ē (List.Subset.trans ht hSubset) (ihm1 Θ' hSubset) (ihm2 Θ' hSubset)
  | call Γ f ps qs t ē body hDef hLen hNodup hPn =>
    exact .call (F := F) (D := D) Θ' Γ f ps qs t ē body hDef hLen hNodup (List.Subset.trans hPn hSubset)
  | handle Γ m h t ē qs rs sig hSig hName hSigPs hLen hNodup hIn hT1 hTk hTkPn hPn hEff hRet hm ihEff ihRet ihm =>
    exact .handle (F := F) (D := D) Θ' Γ m h t ē qs rs sig hSig hName hSigPs hLen hNodup (List.Subset.trans hIn hSubset)
      hT1 hTk hTkPn hPn (ihEff Θ' hSubset) (ihRet Θ' hSubset) (ihm Θ' hSubset)
  | raise Γ ps qs t1 t2 sig eff hSig hPs hName hSigPs hEffPs hLen hNodup ht1 ht2 =>
    -- raise conclusion does not involve Θ; just re-apply the rule with Θ'.
    exact .raise (F := F) (D := D) Θ' Γ ps qs t1 t2 sig eff hSig (by exact List.Subset.trans hPs hSubset) hName hSigPs hEffPs hLen hNodup ht1 ht2
  | sub Γ m t₁ t₂ ē₁ ē₂ hInner hTyPn hEffPn hTySub hEffSub ihInner =>
    exact .sub _ _ _ _ _ _ _ (ihInner Θ' hSubset) (List.Subset.trans hTyPn hSubset) (List.Subset.trans hEffPn hSubset) hTySub hEffSub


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
  -- Proof. Let Eq be an evaluation context. (i.e. it is steppable at q.)
  -- We begin by proving that for any N where Eq [N] is in commute-normal form for p,
  -- there exists E ̃ q such that: (1) Eq [N] τ  ↠ E ̃ q [N] using only (commute) reductions;
  -- (2) E ̃ q [N] is in commute-normal form for p; and
  -- (3) E ̃ q = A∗ [F ∗] for some A∗, F ∗  where q ∉ pn(A∗).
  -- We prove the result by induction on the structure of Eq.
  --   (1) If Eq = • then E ̃ q = Eq.
  --   (2) Let Eq = E′  q [F ]. By the induction hypothesis, E′  q[F [N]] τ  ↠ E ̃ ′  q [F [N]] using only (commute)  reductions,
  --       where E ̃ ′  q = A∗ [F ∗] and q ∉ pn(A∗).
  --       Then E ̃ q = E ̃ ′  q[F ].
  --   (3) Let Eq = E′  q [A], where q ∉ pn(A).
  --       By the induction hypothesis, E′  q[A[N]] τ  ↠ E ̃ ′  q [A [N ]]  using only (commute) reductions,
  --       where E ̃ ′  q = A∗ [F ∗] and q ∉ pn(A∗).
  --       Observe E ̃ ′  q[A[N]] τ  ↠ A∗ [A [F ∗ [N]]] using only (commute) steps.
  --       Let E ̃ q = A∗ [A [F ∗]].  It remains only to show E ̃ q [N] is in commute-normal form for each p ∈ p.
  --       1. Assume p ∉ pn(A∗). Then A∗ [F ∗] is an evaluation context at p.
  --          Since we assumed  E ̃ ′  q [A [N]] was in commute-normal form for p, there are two possibilities for A:
  --          a. A = selectr,s l • where p ∈ {r, s}. Then E ̃ q [N] = A∗ [selectr,s l F ∗ [N]], which is in  commute-normal form for p.
  --          b. A = let x : T = M′ in • where p ∈ pn(M′). Then E ̃ q [N] = A∗ [let x : T =  M′ in F ∗ [N]], which is in commute-normal form for p.
  --       2. Otherwise, p ∈ pn(A∗). There are two cases:
  --          a. A∗ = A∗  1 [selectr,s l A∗  2] where p ∈ {r, s}. Then E ̃ q [N] = A∗  1 [selectr,s l A∗  2[A[F ∗[N]]]]  is still in commute-normal form for p.
  --          b. A∗ = A∗  1 [let x : T = M′ in A∗  2] where p ∈ pn(M′). Then E ̃ q [N] is still in commutenormal form for p.
  -- Now, let Eq be the maximal evaluation context such that M = Eq [N] for some N.
  -- As we showed  above, there exists E ̃ q such that (1) Eq [N] τ  ↠ E ̃ q [N] using only (commute) reductions, (2) E ̃ q [N] is  in commute-normal form for p, and (3) E ̃ q = A∗ [F ∗] for some A∗, F ∗ where q ∉ pn(A∗).
  -- Hence  E ̃ q [N] is in commute-normal form for p and q.

-- lem_existenceNormalForm (Existence of Normal Form)
-- For any closed choreography M (Γ = []), there exists M_r in normal form
-- such that M reduces to M_r using only (commute) and (app) reductions.
theorem lem_existenceNormalForm
    (F : List CEffSig) (D : List CProcDef)
    (θ: PCtx)
    (M : Choreo) (τ : Ty) (ē : List Effect)
    (hM : TypedC F D θ [] M τ ē) :
    ∃ (M_r : Choreo), normalForm D [] M_r ∧ ChoreoNormRed D [] M M_r := by
    -- Proof: Apply lem_existenceCommuteNormalForm repeatedly until M is commute-normal for all processes,
    -- then apply (app) to get to normal form (which may introduce new commute reductions).
    -- Repeat the above process until no more (app) redexes remain.
    -- This process terminates since the number of (app) redexes is bounded by the number of lambda abstractions in M,
    -- and (app) decreases this number by 1 while (commute) does not change it.
  sorry

-- lem_chorNextStepEff (Next Step with Effects)
-- Let M be a closed choreography with Θ ; [] ⊢ M : τ | ē and p ∈ pnChoreo [] M.
-- Then one of the following holds:
--   (1) M = ℰ[Δ] for some ℰ, Δ where Δ is a redex at p and ℰ is steppable at p, or
--   (2) M = 𝒜₁[𝒜₂[…[V]…]] for a stack of answering contexts where V is a value and p ∉ pn(𝒜⋆), or
--   (3) M = ℰ[raise_{F(p̄)} V] for some ℰ where p̄ are steppable in ℰ, F(p̄) ∈ ē, and F(p̄) ∉ ℰ.boundHandlers.
theorem lem_chorNextStepEff
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (M : Choreo) (τ : Ty) (ē : List Effect) (p: PName)
    (hM : TypedC F D Θ [] M τ ē)
    (hp : p ∈ pnChoreo [] M) :
    -- Case 1: M decomposes as ℰ[Δ] where Δ is a redex at p
    (∃ (ctx : EvalCtx) (Δ : Choreo),
        Steppable p [] ctx ∧
        redexAt D [] Δ p ∧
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
        redexAt D [] Δ p ∧
        ctx.fill Δ = .app m1 m2 := by
      cases hM with
      | app Γ m1' m2' t t' ps ē hm1 hm2 =>
        -- We induct on the typing derivation for m1.
        -- TODO
        generalize ht : (t.arrow ps ē τ) = t' at hm1
        generalize hΓ : [] = Γ at hm1
        induction hm1 with
        | com Γ p q α hp hq => sorry
        | sel Γ p q l m t ē hp hq hm ihm => sorry
        | var Γ x t hLookup hPn => sorry
        | const Γ c p α hp => sorry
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
        redexAt D [] Δ p ∧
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

-- NEW PROOF: restructured to induct on hCtx directly.
-- Inducting on hCtx handles the new [ESub] rule in one place (the sub case),
-- rather than requiring a sub-branch at every cases hCtx site.
theorem lem_contextSub
    (F : List CEffSig) (D : List CProcDef)
    (Θ Θ' : PCtx) (Γ : TyCtx) (ctx : EvalCtx) (M : Choreo) (τ₁ τ₂ : Ty) (ē₁ ē₂ : List Effect)
    (hCtx : TypedEC F D Θ Γ ctx Θ' τ₁ τ₂ ē₁ ē₂)
    (hM   : TypedC F D Θ' (ctx.boundVariables ++ Γ) M τ₁ ē₁) :
    TypedC F D Θ Γ (ctx.fill M) τ₂ ē₂ := by
  induction hCtx generalizing M with
  | empty Γ τ ē =>
      simp [EvalCtx.fill, EvalCtx.boundVariables, EvalCtx.boundHandlers] at hM ⊢
      exact hM
  | appL Γ rest Θ' m₂ ps τ₁ τ₂ τ₃ ē ē' hRest hm₂ ih =>
      -- ctx.bv = rest.bv,  ctx.bh = rest.bh  (appL adds neither)
      simp [EvalCtx.boundVariables, EvalCtx.boundHandlers] at hM
      exact TypedC.app (F := F) (D := D) Θ Γ (rest.fill M) m₂ τ₂ τ₃ ps ē (ih M hM) hm₂
  | appR Γ rest Θ' v ps τ₁ τ₂ τ₃ ē ē' hRest hv ih =>
      -- ctx.bv = rest.bv,  ctx.bh = rest.bh  (appR adds neither)
      simp [EvalCtx.boundVariables, EvalCtx.boundHandlers] at hM
      have hPn := lem_pn_in_pctx F D Θ Γ (Choreo.val v) (τ₂.arrow ps ē τ₃) [] hv
      have ihPn := lem_pn_in_pctx F D Θ Γ (rest.fill M) τ₂ ē (ih M hM)
      exact TypedC.app (F := F) (D := D) Θ Γ (.val v) (rest.fill M) τ₂ τ₃ ps ē
        (TypedC.sub Θ Γ (Choreo.val v) _ _ [] ē hv hPn.2.1 ihPn.2.2 (TySub.refl _) (by simp [EffRow.sub])) (ih M hM)
  | ite Γ rest Θ' p ps mt me τ₁ τ₂ ē ē' hp hRest hmt hme ih =>
      -- ctx.bv = rest.bv,  ctx.bh = rest.bh  (ite adds neither)
      simp [EvalCtx.boundVariables, EvalCtx.boundHandlers] at hM
      exact TypedC.ite (F := F) (D := D) Θ Γ (rest.fill M) mt me p τ₂ ē hp (ih M hM) hmt hme
  | letL Γ rest Θ' m₂ _ t τ₁ τ₂ ē ē' hPn hRest hm₂ ih =>
      -- ctx.bv = rest.bv,  ctx.bh = rest.bh  (letL adds neither)
      simp [EvalCtx.boundVariables, EvalCtx.boundHandlers] at hM
      exact TypedC.letIn (F := F) (D := D) Θ Γ t τ₂ (rest.fill M) m₂ ē hPn (ih M hM) hm₂
  | letR Γ rest Θ' m t τ₁ τ₂ ē ē' hPn hRest hm ih =>
      -- ctx = .ans (.letA t m) rest
      -- ctx.bv = rest.bv ++ [t],  ctx.bh = rest.bh
      -- After simp: hM : TypedC F D Θ' (rest.bv ++ t :: Γ) M τ₁ (rest.bh ++ ē')
      simp [EvalCtx.boundVariables, EvalCtx.boundHandlers] at hM
      exact TypedC.letIn (F := F) (D := D) Θ Γ t τ₂ m (rest.fill M) ē hPn hm (ih M hM)
  | selA Γ rest Θ' p q l τ₁ τ₂ ē ē' hp hq hRest ih =>
      -- ctx = .ans (.selA p q l) rest
      -- ctx.bv = rest.bv,  ctx.bh = rest.bh  (selA adds neither)
      simp [EvalCtx.boundVariables, EvalCtx.boundHandlers] at hM
      exact TypedC.sel (F := F) (D := D) Θ Γ p q l (rest.fill M) τ₂ ē hp hq (ih M hM)
  | hdl Γ rest Θ' h τ₁ τ₂ ē ē' qs rs sig
        hSig hName hSigPs hLen hNodup hIn hT1 hTk hTkPn hRestPn hθ' hEffBody hRetBody hRest ih =>
      -- ctx = .frame (.handle h) rest
      -- ctx.bv = rest.bv,  ctx.bh = rest.bh ++ [h.eff]
      -- After simp: hM : TypedC F D Θ' (rest.bv ++ Γ) M τ₁ (rest.bh ++ h.eff :: ē')
      --
      -- DESIGN MISMATCH: ih expects TypedC F D Θ' (rest.bv ++ Γ) M' τ₁ (rest.bh ++ ē'),
      -- but hM has effects (rest.bh ++ h.eff :: ē').
      -- TypedC.sub can only widen effects (ē₁ ⊆ ē₂), not narrow them, so h.eff cannot be
      -- removed from hM's effect row to match what ih needs.
      --
      -- Potential fix: change [EHandle] so the inner hRest has input effects (h.eff :: ē')
      -- instead of ē', i.e.:
      --   hRest : TypedEC F D Θ Γ rest Θ' τ₁ h.retVarTy (h.eff :: ē') (h.eff :: ē)
      -- Then ih would expect (rest.bh ++ h.eff :: ē'), which matches hM. ✓
      simp [EvalCtx.boundVariables, EvalCtx.boundHandlers] at hM
      have hPn : pnChoreo Γ (rest.fill M) ⊆ h.eff.params := by
        have hPn' := (evalCtx_fill_pn Γ rest M).1
        have hPnM := lem_pn_in_pctx F D Θ' (rest.boundVariables ++ Γ) M τ₁
                       ē' hM
        exact List.Subset.trans hPn'
          (List.append_subset.mpr ⟨hRestPn, List.Subset.trans hPnM.1 hθ'⟩)
      -- Cannot apply ih directly due to effects mismatch (see above).

      exact TypedC.handle (F := F) (D := D) Θ Γ (rest.fill M) h τ₂ ē qs rs sig
        hSig hName hSigPs hLen hNodup hIn hT1 hTk hTkPn hPn hEffBody hRetBody
        (ih M hM)
  | sub Γ ℰ Θ' τ₁ τ₂ τ₁' τ₂' ē₁ ē₂ ē₁' ē₂'
        hPnτ₁' hPnτ₂' hPnē₁' hPnē₂' hτ₁Sub hτ₂Sub hē₁Sub hē₂Sub hInner ih =>
      -- hM : TypedC F D Θ' (ℰ.bv ++ Γ) M τ₁' (ℰ.bh ++ ē₁')
      -- ih : ∀ M', TypedC F D Θ' (ℰ.bv ++ Γ) M' τ₁ (ℰ.bh ++ ē₁)
      --          → TypedC F D Θ Γ (ℰ.fill M') τ₂ ē₂
      -- Goal: TypedC F D Θ Γ (ℰ.fill M) τ₂' ē₂'
      --
      -- Step 1: lift hM from (τ₁' | ℰ.bh ++ ē₁') up to (τ₁ | ℰ.bh ++ ē₁) via TypedC.sub.
      -- Requires pnTy τ₁ ⊆ Θ' and pnEffRow (ℰ.bh ++ ē₁) ⊆ Θ', which come from a
      -- TypedEC well-formedness lemma (not yet proved here).
      have hM' := TypedC.sub _ _ _ _ _ _  ē₁ hM (by sorry) (by sorry) hτ₁Sub hē₁Sub
      --
      -- Step 2: apply ih to get TypedC F D Θ Γ (ℰ.fill M) τ₂ ē₂.
      have hM'' := ih M hM'
      --
      -- Step 3: lift from (τ₂ | ē₂) to (τ₂' | ē₂') via TypedC.sub.
      -- Requires pnTy τ₂' ⊆ Θ and pnEffRow ē₂' ⊆ Θ.
      -- We have pnTy τ₂' ⊆ Θ' (from hPnτ₂'); closing the gap to Θ needs Θ' ⊆ Θ,
      -- again from a TypedEC well-formedness lemma.
      exact TypedC.sub _ _ _ _ _ _  ē₂' hM'' (by sorry) (by sorry) hτ₂Sub hē₂Sub

-- ─── Inversion lemmas (chase through TypedC.sub wrappers) ────────────────────
--
-- Each lemma inverts a specific term constructor, threading through any number
-- of TypedC.sub layers by inducting on the derivation rather than using cases.
-- The sub case applies TypedC.sub to upgrade inner types/effects to the outer ones.

-- lem_inv_app: invert TypedC for an application.
-- Returns: ∃ t ps, m1 : (t →_ps^ē τ) | ē  ∧  m2 : t | ē
private theorem lem_inv_app
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (m1 m2 : Choreo) (τ : Ty) (ē : List Effect)
    (hM : TypedC F D Θ Γ (.app m1 m2) τ ē) :
    ∃ t ps, TypedC F D Θ Γ m1 (.arrow t ps ē τ) ē ∧ TypedC F D Θ Γ m2 t ē := by
  generalize h : (Choreo.app m1 m2) = M at hM
  induction hM generalizing m1 m2 with
  | app _ _ _ t _ ps _ hm1 hm2 =>
    simp only [Choreo.app.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨t, ps, hm1, hm2⟩
  | sub Γ _ t₁ t₂ ē₁ ē₂ _ hTyPn hEffPn hTySub hEffSub ihInner =>
    obtain ⟨t', ps', hm1', hm2'⟩ := ihInner m1 m2 h
    have hm1Pn := lem_pn_in_pctx F D Θ Γ m1 _ _ hm1'
    simp [pnTy] at hm1Pn
    exact ⟨t', ps',
      TypedC.sub _ _ _ _ _ _ _ hm1' (by simp [pnTy]; exact ⟨hm1Pn.2.1.1, hm1Pn.2.1.2.1, hTyPn, hEffPn⟩) hEffPn
        (TySub.arrow t' t₁ t' t₂ ps' ps' ē₁ ē₂ (TySub.refl _) hTySub (List.Subset.refl _) hEffSub) hEffSub,
      TypedC.sub _ _ _ _ _ _ _ hm2' hm1Pn.2.1.2.1 hEffPn (TySub.refl _) hEffSub⟩
  | _ => simp at h

-- lem_inv_ite: invert TypedC for a conditional.
-- Returns: ∃ p, p ∈ Θ  ∧  cond : Bool@p | ē  ∧  branches : τ | ē
private theorem lem_inv_ite
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (m mt me : Choreo) (τ : Ty) (ē : List Effect)
    (hM : TypedC F D Θ Γ (.ite m mt me) τ ē) :
    ∃ p, p ∈ Θ ∧ TypedC F D Θ Γ m (.baseat "Bool" p) ē ∧
         TypedC F D Θ Γ mt τ ē ∧ TypedC F D Θ Γ me τ ē := by
  generalize h : (Choreo.ite m mt me) = M at hM
  induction hM generalizing m mt me with
  | ite _ _ _ _ p _ _ hp hm hmt hme =>
    simp only [Choreo.ite.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨p, hp, hm, hmt, hme⟩
  | sub _ _ t₁ t₂ ē₁ ē₂ _ hTyPn hEffPn hTySub hEffSub ihInner =>
    obtain ⟨p, hpΘ, hm', hmt', hme'⟩ := ihInner m mt me h
    exact ⟨p, hpΘ,
      TypedC.sub _ _ _ _ _ _ _ hm' (by simp [pnTy]; exact hpΘ) hEffPn (TySub.refl _) hEffSub,
      TypedC.sub _ _ _ _ _ _ _ hmt' hTyPn hEffPn hTySub hEffSub,
      TypedC.sub _ _ _ _ _ _ _ hme' hTyPn hEffPn hTySub hEffSub⟩
  | _ => simp at h

-- lem_inv_letIn: invert TypedC for a let expression.
-- Returns: m1 : t | ē  ∧  m2 (under t) : τ₂ | ē
-- Note: the type annotation t in .letIn t m1 m2 pins the type of m1 exactly.
private theorem lem_inv_letIn
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (t : Ty) (m1 m2 : Choreo) (τ₂ : Ty) (ē : List Effect)
    (hM : TypedC F D Θ Γ (.letIn t m1 m2) τ₂ ē) :
    pnTy t ⊆ Θ ∧ TypedC F D Θ Γ m1 t ē ∧ TypedC F D Θ (t :: Γ) m2 τ₂ ē := by
  generalize h : (Choreo.letIn t m1 m2) = M at hM
  induction hM generalizing t m1 m2 with
  | letIn _ _ _ _ _ _ ht hm1 hm2 =>
    simp only [Choreo.letIn.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨ht, hm1, hm2⟩
  | sub _ _ t₁ t₂ ē₁ ē₂ _ hTyPn hEffPn hTySub hEffSub ihInner =>
    obtain ⟨ht, hm1', hm2'⟩ := ihInner t m1 m2 h
    exact ⟨ht,
      TypedC.sub _ _ _ _ _ _ _ hm1' ht hEffPn (TySub.refl _) hEffSub,
      TypedC.sub _ _ _ _ _ _ _ hm2' hTyPn hEffPn hTySub hEffSub⟩
  | _ => simp at h

-- lem_inv_sel: invert TypedC for a select expression.
-- Returns: p ∈ Θ  ∧  q ∈ Θ  ∧  body : τ | ē
private theorem lem_inv_sel
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (p q : PName) (l : BrLabel) (m : Choreo) (τ : Ty) (ē : List Effect)
    (hM : TypedC F D Θ Γ (.select p q l m) τ ē) :
    p ∈ Θ ∧ q ∈ Θ ∧ TypedC F D Θ Γ m τ ē := by
  generalize h : (Choreo.select p q l m) = M at hM
  induction hM generalizing p q l m with
  | sel _ _ _ _ _ _ _ hp hq hm =>
    simp only [Choreo.select.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨hp, hq, hm⟩
  | sub _ _ _ t₂ ē₁ ē₂ _ hTyPn hEffPn hTySub hEffSub ihInner =>
    obtain ⟨hp, hq, hm'⟩ := ihInner p q l m h
    exact ⟨hp, hq, TypedC.sub _ _ _ _ _ _ _ hm' hTyPn hEffPn hTySub hEffSub⟩
  | _ => simp at h

-- lem_inv_handle: invert TypedC for a handle expression.
-- Returns the inner (pre-sub) structural decomposition with a TySub/EffRow.sub witness.
-- The result carries the inner result type t and effects ē₀ (with t ≤ τ, ē₀ ⊆ ē) so
-- that the caller can use them with TypedEC.hdl and then wrap via TypedC.sub.
--
-- NOTE: the handle case of lem_effectsToContexts cannot use this lemma directly to
-- build a TypedEC.hdl, because TypedEC.hdl requires tk = .arrow t2 rs ē τ (embedding
-- the *outer* ē and τ), but effBody is only typed under tk₀ = .arrow t2 rs ē₀ t
-- (the inner ones). Upgrading from tk₀ to tk requires a context-narrowing lemma
-- (TySub tk₀ tk holds, but we need lem_ctx_narrow to re-type effBody under tk).
-- Therefore lem_effectsToContexts leaves the handle case as sorry pending that lemma.
private theorem lem_inv_handle
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (m : Choreo) (h : CHandler) (τ : Ty) (ē : List Effect)
    (hM : TypedC F D Θ Γ (.handle m h) τ ē) :
    ∃ (t : Ty) (ē₀ : List Effect) (qs rs : List PName) (sig : CEffSig),
      TySub t τ ∧ ē₀ ⊆ ē ∧
      sig ∈ F ∧ sig.name = h.eff.name ∧ sig.params = qs ∧
      h.eff.params.length = qs.length ∧ h.eff.params.Nodup ∧ h.eff.params ⊆ Θ ∧
      h.effVarTy = substPNamesTy qs h.eff.params sig.argType ∧
      h.contVarTy = .arrow (substPNamesTy qs h.eff.params sig.retType) rs ē₀ t ∧ pnTy h.contVarTy = h.eff.params ∧
      pnChoreo Γ m ⊆ h.eff.params ∧
      TypedC F D Θ (h.contVarTy :: h.effVarTy :: Γ) h.effBody t ē₀ ∧
      TypedC F D Θ (h.retVarTy :: Γ) h.retBody t ē₀ ∧
      TypedC F D Θ Γ m h.retVarTy (h.eff :: ē₀) := by
  generalize heq : (Choreo.handle m h) = M at hM
  induction hM generalizing m h with
  | handle _ _ _ t _ qs rs sig
      hSig hName hSigPs hLen hNodup hIn hT1 hTk hTkPn hPn hEff hRet hm =>
    simp only [Choreo.handle.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    exact ⟨t, _, qs, rs, sig,
      TySub.refl _, List.Subset.refl _,
      hSig, hName, hSigPs, hLen, hNodup, hIn, hT1, hTk, hTkPn, hPn, hEff, hRet, hm⟩
  | sub _ _ t₁ t₂ ē₁ ē₂ _ hTyPn hEffPn hTySub hEffSub ihInner =>
    obtain ⟨t, ē₀, qs, rs, sig,
      hSub, hESub, hSig, hName, hSigPs, hLen, hNodup, hIn, hT1, hT2, hTk, hPn,
      hEff, hRet, hm⟩ := ihInner m h heq
    -- Compose the TySub and EffRow.sub witnesses
    exact ⟨t, ē₀, qs, rs, sig,
      -- TySub.trans not yet proved; leave as sorry pending that lemma
      TySub.trans t t₁ t₂ hSub hTySub, List.Subset.trans hESub hEffSub,
      hSig, hName, hSigPs, hLen, hNodup, hIn, hT1, hT2, hTk, hPn, hEff, hRet, hm⟩
  | _ => simp at heq

-- ─── Helpers: TySub on baseat is reflexive-only ──────────────────────────────

private theorem TySub_baseat_right {α : BaseTy} {p : PName} {t : Ty}
    (h : TySub t (.baseat α p)) : t = .baseat α p := by
  cases h; rfl

private theorem TySub_baseat_left {α : BaseTy} {p : PName} {t : Ty}
    (h : TySub (.baseat α p) t) : t = .baseat α p := by
  cases h; rfl

-- ─── lem_inv_lam ─────────────────────────────────────────────────────────────
-- Inversion for a lambda value typed at an arrow type.
-- Uses existential return (instead of fixing arrow components) to allow induction.
private theorem lem_inv_lam
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (ty : Ty) (body : Choreo)
    (τ : Ty) (ē_outer : List Effect)
    (hM : TypedC F D Θ Γ (.val (.lam ty body)) τ ē_outer) :
    ∃ t t' ps ē, τ = .arrow t ps ē t' ∧
    pnTy ty ⊆ Θ ∧ TySub t ty ∧ TypedC F D Θ (ty :: Γ) body t' ē := by
  generalize h : (Choreo.val (Val.lam ty body)) = M at hM
  -- No generalizing: ihInner is already the existential (not a function).
  induction hM with
  | abs _ ty_abs t'_abs ps_abs ē_abs body_abs hBody_abs hPn_abs _ =>
    simp only [Choreo.val.injEq, Val.lam.injEq] at h
    obtain ⟨rfl, rfl⟩ := h  -- ty_abs := ty, body_abs := body
    exact ⟨ty, t'_abs, ps_abs, ē_abs, rfl, hPn_abs, TySub.refl _, hBody_abs⟩
  | sub _ _ t_mid _ ē_mid _ _ hTyPn hEffPn hTySub _ ihInner =>
    -- ihInner : h_premise → ∃ ...; apply it to h which is still in scope
    obtain ⟨t_a, t'_a, ps_a, ē_a, hτ, hPn, hSub, hBody⟩ := ihInner h
    subst hτ
    cases hTySub with
    | arrow t1 t1' t2 t2' ps0 ps0' e1 e2 hCont hCo _ hEff =>
      -- Lean unifies t1=t_a, ps0=ps_a, e1=ē_a, t1'=t'_a; use post-subst names
      simp [pnTy] at hTyPn
      exact ⟨t2, t2', ps_a, e2, rfl, hPn,
             TySub.trans t2 t_a ty hCont hSub,
             TypedC.sub _ _ _ _ _ _ _ hBody hTyPn.2.2.1 hTyPn.2.2.2 hCo hEff⟩
  | _ => simp at h

-- ─── lem_inv_com ─────────────────────────────────────────────────────────────
-- Inversion for a communication value typed at an arrow type.
-- Uses existential return to avoid fixing arrow index components.
private theorem lem_inv_com
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (p q : PName)
    (τ : Ty) (ē_outer : List Effect)
    (hM : TypedC F D Θ Γ (.val (.com p q)) τ ē_outer) :
    ∃ (α : BaseTy) (ps_c : List PName) (ē_c : List Effect),
    p ∈ Θ ∧ q ∈ Θ ∧ τ = .arrow (.baseat α p) ps_c ē_c (.baseat α q) := by
  generalize h : (Choreo.val (Val.com p q)) = M at hM
  -- No generalizing: ihInner takes the premise h.
  induction hM with
  | com _ p0 q0 α hp0 hq0 =>
    simp only [Choreo.val.injEq, Val.com.injEq] at h
    obtain ⟨rfl, rfl⟩ := h  -- p0 := p, q0 := q
    exact ⟨α, [], [], hp0, hq0, rfl⟩
  | sub _ _ t_mid _ ē_mid _ _ _ _ hTySub _ ihInner =>
    obtain ⟨α, ps_c, ē_c, hp, hq, hτ⟩ := ihInner h
    subst hτ
    cases hTySub with
    | arrow t1 t1' t2 t2' ps0 ps0' e1 e2 hCont hCo _ hEff =>
      -- Lean unifies t1=.baseat α p, ps0=ps_c, e1=ē_c, t1'=.baseat α q
      -- hCont : TySub t2 t1 = TySub t2 (.baseat α p)
      -- hCo   : TySub t1' t2' = TySub (.baseat α q) t2'
      have ht2  : t2  = .baseat α p := TySub_baseat_right hCont
      have ht2' : t2' = .baseat α q := TySub_baseat_left hCo
      subst ht2; subst ht2'
      exact ⟨α, ps_c, e2, hp, hq, rfl⟩
  | _ => simp at h

-- lem_effectsToContexts (Effects to Contexts)
-- If Θ ; Γ ⊢ ℰ[M] : τ | ē, then there exists θ',τ',ē' such that
--   Θ ; Γ ⊢ ℰ : Θ' ; τ' | ē' → τ | ē   and   Θ' ; bv(ℰ) ++ Γ ⊢ M : τ' | ē'.
theorem lem_effectsToContexts
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (ctx : EvalCtx) (M : Choreo) (τ : Ty) (ē : List Effect)
    (hM : TypedC F D Θ Γ (ctx.fill M) τ ē) :
    ∃ (Θ' : PCtx) (τ' : Ty) (ē' : List Effect),
      TypedEC F D Θ Γ ctx Θ' τ' τ ē' ē ∧
      TypedC F D Θ' (ctx.boundVariables ++ Γ) M τ' ē' := by
  -- Generalise Θ, Γ, ē so the letA ans case can extend Γ to t :: Γ via the IH.
  induction ctx generalizing Θ Γ τ ē with
  | nil =>
      simp [EvalCtx.fill, EvalCtx.boundVariables, EvalCtx.boundHandlers] at hM ⊢
      exact ⟨Θ, τ, ē, TypedEC.empty Θ Γ τ ē, hM⟩
  | frame f rest ih =>
      match f with
      | .appL m₂ =>
        simp only [EvalCtx.fill, Frame.fill] at hM
        obtain ⟨t, ps, hm1, hm2⟩ := lem_inv_app F D Θ Γ (rest.fill M) m₂ τ ē hM
        simp only [EvalCtx.boundVariables, EvalCtx.boundHandlers]
        obtain ⟨Θ', τ', ē', hRest, hHole⟩ := ih Θ Γ (.arrow t ps ē τ) ē hm1
        exact ⟨Θ', τ', ē', TypedEC.appL Θ Γ rest Θ' m₂ ps τ' t τ ē ē' hRest hm2, hHole⟩
      | .appR v =>
        simp only [EvalCtx.fill, Frame.fill] at hM
        obtain ⟨t, ps, hv, hm⟩ := lem_inv_app F D Θ Γ (.val v) (rest.fill M) τ ē hM
        simp only [EvalCtx.boundVariables, EvalCtx.boundHandlers]
        obtain ⟨Θ', τ', ē', hRest, hHole⟩ := ih Θ Γ t ē hm
        exact ⟨Θ', τ', ē', TypedEC.appR Θ Γ rest Θ' v ps τ' t τ ē ē' hRest (lem_val_EffectFree F D Θ Γ v _ ē hv), hHole⟩
      | .ite mt me =>
        simp only [EvalCtx.fill, Frame.fill] at hM
        obtain ⟨p, hpΘ, hm, hmt, hme⟩ := lem_inv_ite F D Θ Γ (rest.fill M) mt me τ ē hM
        simp only [EvalCtx.boundVariables, EvalCtx.boundHandlers]
        obtain ⟨Θ', τ', ē', hRest, hHole⟩ := ih Θ Γ (.baseat "Bool" p) ē hm
        exact ⟨Θ', τ', ē', TypedEC.ite Θ Γ rest Θ' p [] mt me τ' τ ē ē' hpΘ hRest hmt hme, hHole⟩
      | .letL t m₂ =>
        simp only [EvalCtx.fill, Frame.fill] at hM
        obtain ⟨ht, hm1, hm2⟩ := lem_inv_letIn F D Θ Γ t (rest.fill M) m₂ τ ē hM
        simp only [EvalCtx.boundVariables, EvalCtx.boundHandlers]
        obtain ⟨Θ', τ', ē', hRest, hHole⟩ := ih Θ Γ t ē hm1
        exact ⟨Θ', τ', ē', TypedEC.letL Θ Γ rest Θ' m₂ [] t τ' τ ē ē' ht hRest hm2, hHole⟩
      | .handle h =>
        -- Stuck: upgrading effBody from inner tk₀ to outer tk requires lem_ctx_narrow.
        -- See the comment on lem_inv_handle for details.
        simp only [EvalCtx.fill, Frame.fill] at hM
        obtain ⟨t, ē₀, qs, rs, sig,
          hSub, hESub, hSig, hName, hSigPs, hLen, hNodup, hIn, hT1, hTk, hTkPn, hPn,
          hEffBody, hRetBody, hRest⟩ := lem_inv_handle F D Θ Γ (rest.fill M) h τ ē hM
        simp only [EvalCtx.boundVariables, EvalCtx.boundHandlers]
        obtain ⟨Θ', τ', ē', hRest, hHole⟩ := ih Θ Γ h.retVarTy (h.eff :: ē₀) hRest
        have hPn' : EvalCtx.pn Γ rest ⊆ h.eff.params := by
          exact List.Subset.trans (evalCtx_fill_pn Γ rest M).2.1 hPn
        have hΘ : Θ' ⊆ h.eff.params := by sorry
        have hHdl := TypedEC.hdl Θ Γ rest Θ' h τ' t ē₀ ē' qs rs sig hSig hName hSigPs hLen hNodup hIn hT1 hTk hTkPn hPn' hΘ hEffBody hRetBody hRest
        have hPnHole := lem_pn_in_pctx F D Θ' (rest.boundVariables ++ Γ) M τ' ē' hHole
        have hHdlSub := TypedEC.sub _ _ (EvalCtx.frame (Frame.handle h) rest) Θ' τ' t τ' τ ē' ē₀ ē' ē hPnHole.2.1 (by sorry) hPnHole.2.2 (by sorry) (TySub.refl _) hSub (List.Subset.refl _) hESub hHdl
        exact ⟨Θ', τ', ē',
          hHdlSub,
          hHole⟩
  | ans a rest ih =>
      match a with
      | .letA t m =>
        simp only [EvalCtx.fill, AnsCtx.fill] at hM
        obtain ⟨ht, hm, hbody⟩ := lem_inv_letIn F D Θ Γ t m (rest.fill M) τ ē hM
        -- The hole rests in the body, which is typed under the extended context t :: Γ.
        -- Apply the IH at t :: Γ; then rewrite the bv list alignment.
        obtain ⟨Θ', τ', ē', hRest, hHole⟩ := ih Θ (t :: Γ) τ ē hbody
        -- hHole : TypedC F D Θ' (rest.bv ++ (t :: Γ)) M τ' (ē ++ rest.bh)
        -- Need : TypedC F D Θ' ((rest.bv ++ [t]) ++ Γ) M τ' (ē ++ rest.bh)
        rw [show rest.boundVariables ++ (t :: Γ) = (rest.boundVariables ++ [t]) ++ Γ by
              simp [List.append_assoc]] at hHole
        simp only [EvalCtx.boundVariables, EvalCtx.boundHandlers]
        exact ⟨Θ', τ', ē', TypedEC.letR Θ Γ rest Θ' m t τ' τ ē ē' ht hRest hm, hHole⟩
      | .selA p q l =>
        simp only [EvalCtx.fill, AnsCtx.fill] at hM
        obtain ⟨hp, hq, hm⟩ := lem_inv_sel F D Θ Γ p q l (rest.fill M) τ ē hM
        simp only [EvalCtx.boundVariables, EvalCtx.boundHandlers]
        obtain ⟨Θ', τ', ē', hRest, hHole⟩ := ih Θ Γ τ ē hm
        exact ⟨Θ', τ', ē', TypedEC.selA Θ Γ rest Θ' p q l τ' τ ē ē' hp hq hRest, hHole⟩


-- ─── Effect erasure lemmas ───────────────────────────────────────────────────

-- lem_typeEffectErase
-- If T = eraseEffTy F(p̄) T, then T does not mention F(p̄) in its effect rows.
-- Formally: eraseEffTy is idempotent.
theorem lem_typeEffectErase
    (eff : Effect) (τ : Ty) :
    eraseEffTy eff (eraseEffTy eff τ) = eraseEffTy eff τ := by
  induction τ with
  | baseat α p => rfl
  | arrow t1 ps ē t2 ih1 ih2 =>
      simp only [eraseEffTy, ih1, ih2]
      -- Need: (ē.filter (· ≠ eff)).filter (· ≠ eff) = ē.filter (· ≠ eff)
      -- This holds because filtering by the same predicate is idempotent.
      congr 1
      rw [List.filter_filter]
      simp [Bool.and_self]

-- lem_effectErase (Effect Erasure)
-- If Θ ; Γ ⊢ M : τ | ē  and  eff ∈ ē,  then
--   Θ ; Γ ⊢ M : eraseEffTy eff τ | eraseEffRow eff ē.
--
-- Note: the formal statement does not require eff ∈ ē; the result holds vacuously when eff ∉ ē.
theorem lem_effectErase
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (M : Choreo) (τ : Ty) (ē : List Effect) (eff : Effect)
    (hM  : TypedC F D Θ Γ M τ ē) :
    TypedC F D Θ Γ M (eraseEffTy eff τ) (eraseEffRow eff ē) := by
  -- Proof: Structural induction on hM (mutual induction on TypedC/TypedH needed).
  cases hM <;> sorry

-- ─── Preservation ────────────────────────────────────────────────────────────

-- lem_preservationSmall_byRed (Small Step Preservation, by induction on the reduction step)
-- If Θ ; Γ ⊢ M : τ | ē  and  F D ⊢ M ↦^lbl M',
-- then Θ ; Γ ⊢ M' : τ | ē.
-- NOTE: The sub cases are all sorry here because induction on hRed gives no IH on hInner.
-- See lem_preservationSmall (below) for the restructured proof by induction on hM.
private theorem lem_preservationSmall_byRed
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (M M' : Choreo) (τ : Ty) (ē : List Effect) (lbl : CLabel)
    (hM  : TypedC F D Θ Γ M τ ē)
    (hRed : ChoreoRed D Γ M lbl M') :
    TypedC F D Θ Γ M' τ ē := by
    -- Proof: By induction on the reduction step.
  induction hRed with
  | com p q c => cases hM with
    | app Γ m1 m2 t t' ps ē hm1 hm2 =>
      cases hm2 with
      | const _ c _ α _ =>
        cases hm1 with
        | com _ _ q α _ hq =>
          exact .const Θ Γ c q α hq
        | sub _ _ t₁_m1 _ ē₁_m1 _ hm1Inner hTySub1 hEffSub1 =>
          -- TODO: hm1Inner types (.val (.com p q)) with a smaller type.
          -- TySub only maps arrow→arrow, so t₁_m1 is also an arrow.
          -- Need to invert hm1Inner with | com to extract q's membership,
          -- then reconstruct the result. Requires inversion lemma on sub-wrapped com typings.
          sorry
      | sub _ _ t₁_m2 _ ē₁_m2 _ hm2Inner hTySub2 hEffSub2 =>
        -- TODO: hm2Inner types (.val (.const c p)) with a smaller type.
        -- TySub on baseat is identity, so we can invert hm2Inner with | const,
        -- then continue with cases hm1 as in the non-sub case.
        sorry
    | sub _ _ t₁ _ ē₁ _ hInner hTySub hEffSub =>
      -- Proof strategy: apply lem_preservationSmall to hInner with (ChoreoRed.com p q c),
      -- then wrap with TypedC.sub. Blocked: TypedC is Prop-valued so sizeOf is 0 for all
      -- terms; Lean cannot verify termination of the recursive call on hInner.
      -- Fix: restructure the whole proof to use induction on hM (not hRed), so the sub
      -- case gives an IH on hInner and can call preservation on the inner derivation.
      sorry
  | select p q l m => cases hM with
    | sel _ _ _ _ _ t ē hp hq hm => exact hm
    | sub _ _ t₁ _ ē₁ _ hInner hTySub hEffSub =>
      -- Same as com sub case: apply lem_preservationSmall to hInner with (ChoreoRed.select p q l m),
      -- then wrap with TypedC.sub. Blocked by the same termination issue.
      sorry
  | app t m1 m2 => cases hM with
    | app _ _ _ t' _ ps _ hm1 hm2 =>
      cases hm1 with
      | abs _ t _ _ _ _ hBody hPn =>
        -- TODO: beta reduction preservation; abs now produces [] effects so ē = [] here
        sorry
      | sub _ _ t₁_m1 _ ē₁_m1 _ hm1Inner hTySub1 hEffSub1 =>
        -- TODO: hm1Inner types (.val (.lam t body)) with a smaller arrow type.
        -- TySub only maps arrow→arrow, so t₁_m1 is also an arrow with smaller input/output.
        -- Need to invert hm1Inner with | abs to extract the body's typing,
        -- then apply letIn with compatible types. Requires inversion + sub propagation.
        sorry
    | sub _ _ t₁ _ ē₁ _ hInner hTySub hEffSub =>
      -- Apply lem_preservationSmall to hInner with (ChoreoRed.app t m1 m2), then wrap.
      -- Blocked by termination issue (same as com sub case).
      sorry
  | letVal ty v m => cases hM with
    | letIn _ _ _ _ _ _ _ hv hm =>
      exact lem_varSub_choreo F D Θ Γ m v τ ty ē ē hm hv
    | sub _ _ t₁ _ ē₁ _ hInner hTySub hEffSub =>
      -- Apply lem_preservationSmall to hInner with (ChoreoRed.letVal ty v m), then wrap.
      sorry
  | ifTrue p_b mt me => cases hM with
    | ite _ _ _ _ p t ē hp hm hmt hme => exact hmt
    | sub _ _ t₁ _ ē₁ _ hInner hTySub hEffSub =>
      -- Apply lem_preservationSmall to hInner with (ChoreoRed.ifTrue p_b mt me), then wrap.
      sorry
  | ifFalse p_b mt me => cases hM with
    | ite _ _ _ _ p t ē hp hm hmt hme => exact hme
    | sub _ _ t₁ _ ē₁ _ hInner hTySub hEffSub =>
      -- Apply lem_preservationSmall to hInner with (ChoreoRed.ifFalse p_b mt me), then wrap.
      sorry
  | def_ f ps qs t ē body hDef hLen hNodup => cases hM with
    | call _ _ ps qs' t' ē' body' hDef' hLen' hNodup' =>
      -- TODO: well-typedness of definitions D needs to be added.
      -- For now we simply assume the body of f is well-typed with the appropriate type.
      have hBody : TypedC F D qs [] body t ē := by sorry
      have hQsNodup : qs.Nodup := by sorry
      -- TODO: Define a suitable lem_procs_sub.
      have hBodySub : TypedC F D Θ Γ (substPNamesChoreo qs ps body) (substPNamesTy qs ps t) (substPNamesEffRow qs ps ē) := by sorry
      have h := lem_procsub_choreo F D [] body t ē qs ps hLen hNodup hQsNodup hBody
      simp [List.map] at h
      simp [substPNamesEffRow]
      sorry
    | sub _ _ t₁ _ ē₁ _ hInner hTySub hEffSub =>
      -- Apply lem_preservationSmall to hInner with (ChoreoRed.def_ ...), then wrap.
      sorry
  | handle ps ctx h v hStep hNoBoundHdl => cases hM with
    | handle Γ _ h _ ē qs rs sig hSig hName hSigPs hLen hNodup hIn hT1 hTk hTkPn hPn hEff hRet hm =>
      have hv : TypedC F D Θ Γ (.val v) h.effVarTy ē := by sorry
      let k := (Val.lam h.retVarTy (((shiftEvalCtx 0 1 ctx).fill (Choreo.val (Val.var ctx.depth))).handle h))
      have hk : TypedC F D Θ (h.effVarTy :: Γ) (.val k) h.contVarTy ē := by sorry
      have hkSub := lem_varSub_choreo F D Θ (h.effVarTy :: Γ) h.effBody k τ h.contVarTy ē ē hEff hk
      exact lem_varSub_choreo F D Θ Γ (substChoreo 0 k h.effBody) v τ h.effVarTy ē ē hkSub hv
    | sub _ _ t₁ _ ē₁ _ hInner hTySub hEffSub =>
      -- Apply lem_preservationSmall to hInner with (ChoreoRed.handle ...), then wrap.
      sorry
  | return_ ps h v => cases hM with
    | handle Γ _ h _ ē qs rs sig hSig hName hSigPs hLen hNodup hIn hT1 hTk hTkPn hPn hEff hRet hm =>
      -- have hv : TypedC F D Θ Γ (.val v) t' (h.eff :: ē) := lem_pctx_extend F D h.eff.params Θ Γ (.val v) t' (h.eff :: ē) hm hIn
      -- exact lem_varSub_choreo F D Θ Γ h.retBody v τ t' ē (h.eff :: ē) hRet hv
      sorry
    | sub _ _ t₁ _ ē₁ _ hInner hTySub hEffSub =>
      -- Apply lem_preservationSmall to hInner with (ChoreoRed.return_ ps h v), then wrap.
      sorry
  | commute f a m =>
    -- TODO: case work on all possible commuting redexes.
    -- match f, a with
    sorry

-- lem_preservationSmall (Small Step Preservation)
-- If Θ ; Γ ⊢ M : τ | ē  and  F D ⊢ M ↦^lbl M',
-- then Θ ; Γ ⊢ M' : τ | ē.
-- Proof: By induction on the typing derivation hM, so that the sub case gets a usable IH.
theorem lem_preservationSmall
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (M M' : Choreo) (τ : Ty) (ē : List Effect) (lbl : CLabel)
    (hM  : TypedC F D Θ Γ M τ ē)
    (hRed : ChoreoRed D Γ M lbl M') :
    TypedC F D Θ Γ M' τ ē := by
  revert M' lbl hRed
  induction hM with
  | sub Γ m t t' ē1 ē2 hInner hTyPn hEffPn hTySub hEffSub ih =>
    -- KEY CASE: The IH on hInner gives
    --   ih : ∀ M' lbl, ChoreoRed D Γ m lbl M' → TypedC F D Θ Γ M' t ē1
    -- Apply it and wrap with TypedC.sub.
    intro M' lbl hRed
    exact TypedC.sub Θ Γ M' t t' ē1 ē2 (ih M' lbl hRed) hTyPn hEffPn hTySub hEffSub
  -- ── Generalize helper macro ───────────────────────────────────────────────────
  -- To case-split on hRed when M is a concrete term, we generalize M to a free
  -- variable M_gen, record the equation h : concrete_M = M_gen, intro hRed, then
  -- cases hRed works because M_gen is free. In each branch M_gen is substituted
  -- with the constructor's LHS, turning h into a contradiction or equality.
  --
  -- For commute: h : concrete_M = f.fill (a.fill m). Cases on f; each branch
  -- makes f.fill concrete (.app/.ite/.letIn/.handle), and simp_all [Frame.fill]
  -- closes impossible branches. The matching frame case (if any) is sorry'd below.
  -- ── Value cases ──────────────────────────────────────────────────────────────
  -- Values .val v cannot head-reduce: Frame.fill always produces app/ite/letIn/handle,
  -- never .val, so both direct constructors and commute are impossible.
  | com Γ p q α hpΘ hqΘ =>
    generalize h : Choreo.val (Val.com p q) = M_gen
    intro M' lbl hRed
    cases hRed with
    | commute f a m _ => cases f <;> simp_all [Frame.fill]
    | _ => simp_all
  | var Γ x t hLookup hPn =>
    generalize h : Choreo.val (Val.var x) = M_gen
    intro M' lbl hRed
    cases hRed with
    | commute f a m _ => cases f <;> simp_all [Frame.fill]
    | _ => simp_all
  | const Γ c p α hpΘ =>
    generalize h : Choreo.val (Val.const c p) = M_gen
    intro M' lbl hRed
    cases hRed with
    | commute f a m _ => cases f <;> simp_all [Frame.fill]
    | _ => simp_all
  | abs Γ t t' ps ē body hBody hPn hPnEq =>
    generalize h : Choreo.val (Val.lam t body) = M_gen
    intro M' lbl hRed
    cases hRed with
    | commute f a m _ => cases f <;> simp_all [Frame.fill]
    | _ => simp_all
  | raise Γ ps qs t1 t2 sig eff hSig hIn hName hSigPs hEffPs hLen hNodup hT1 hT2 =>
    generalize h : Choreo.val (Val.raise eff) = M_gen
    intro M' lbl hRed
    cases hRed with
    | commute f a m _ => cases f <;> simp_all [Frame.fill]
    | _ => simp_all
  -- ── sel case ─────────────────────────────────────────────────────────────────
  -- Only ChoreoRed.select applies; commute is impossible since Frame.fill never
  -- produces .select. The reduction is .select p q l m → m; return hm.
  | sel Γ p q l m τ ē hp hq hm ih =>
    generalize h : Choreo.select p q l m = M_gen
    intro M' lbl hRed
    cases hRed with
    | select p' q' l' m' =>
      -- h : .select p q l m = .select p' q' l' m', so m = m', return hm
      simp only [Choreo.select.injEq] at h
      exact h.2.2.2 ▸ hm
    | commute f a m' _ => cases f <;> simp_all [Frame.fill]
    | _ => simp_all
  -- ── app case ─────────────────────────────────────────────────────────────────
  -- Applicable ChoreoRed rules: app (β-reduction), com (communication), commute.
  -- commute with f = .appL or .appR is possible; left as sorry.
  | app Γ m1 m2 t t' ps ē hm1 hm2 ihm1 ihm2 =>
    generalize h : Choreo.app m1 m2 = M_gen
    intro M' lbl hRed
    cases hRed with
    | app ty body m' =>
      -- h : .app m1 m2 = .app (.val (.lam ty body)) m'
      -- → m1 = .val (.lam ty body), m2 = m'
      -- Reduction: (.app (.val (.lam ty body)) m') → (.letIn ty m' body)
      simp only [Choreo.app.injEq] at h
      have hm1_eq := h.1; have hm2_eq := h.2
      subst hm1_eq; subst hm2_eq
      -- hm1 : TypedC ... (.val (.lam ty body)) (.arrow t ps ē t') ē
      -- lem_inv_lam gives: TySub t ty, body typed under ty :: Γ at t' | ē
      obtain ⟨t_a, t'_a, ps_a, ē_a, hτ, hPn, hSub, hBody⟩ :=
        lem_inv_lam F D Θ Γ ty body (.arrow t ps ē t') ē hm1
      simp only [Ty.arrow.injEq] at hτ
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hτ
      -- Now: hSub : TySub t ty, hBody : TypedC ... (ty :: Γ) body t' ē
      -- subst hm2_eq substituted m' := m2, so use m2 here
      have hm2' := TypedC.sub Θ Γ m2 t ty ē ē hm2 hPn
        (lem_pn_in_pctx F D Θ (ty :: Γ) body t' ē hBody).2.2
        hSub (List.Subset.refl _)
      exact TypedC.letIn Θ Γ ty t' m2 body ē hPn hm2' hBody
    | com p q c =>
      -- h : .app m1 m2 = .app (.val (.com p q)) (.val (.const c p))
      -- Reduction: (.app (.val (.com p q)) (.val (.const c p))) → (.val (.const c q))
      simp only [Choreo.app.injEq] at h
      have hm1_eq := h.1; have hm2_eq := h.2
      subst hm1_eq; subst hm2_eq
      -- hm1 : TypedC ... (.val (.com p q)) (.arrow t ps ē t') ē
      -- lem_inv_com gives: t = .baseat α p, t' = .baseat α q, q ∈ Θ
      obtain ⟨α, ps_c, ē_c, hpΘ, hqΘ, hτ⟩ :=
        lem_inv_com F D Θ Γ p q (.arrow t ps ē t') ē hm1
      simp only [Ty.arrow.injEq] at hτ
      obtain ⟨_, _, _, ht'⟩ := hτ
      -- ht' : t' = .baseat α q; goal is TypedC ... (.val (.const c q)) t' ē
      subst ht'
      have hm1Pn := lem_pn_in_pctx F D Θ Γ (.val (.com p q)) (.arrow t ps ē (.baseat α q)) ē hm1
      simp [pnTy] at hm1Pn
      exact TypedC.sub Θ Γ _ (.baseat α q) (.baseat α q) [] ē
        (TypedC.const Θ Γ c q α hqΘ) (by simp [pnTy]; exact hm1Pn.2.1.2.2.1) hm1Pn.2.2 (TySub.refl _) (List.nil_subset _)
    | commute f a m' _ =>
      cases f with
      | appL _ =>
        -- .app (a.fill m') m2_f -> a.fill (.app m' m2_f)
        obtain ⟨rfl⟩ := h
        cases a with
        | letA t_a m2_a =>
          -- .app (letIn t_a m2_a m') m2 -> letIn t_a m2_a (.app m' m2)
          simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill]
          obtain ⟨ht_a, hm_a, hm'⟩ := lem_inv_letIn F D Θ Γ t_a m2_a m' (t.arrow ps ē t') ē hm1
          have hApp := TypedC.app Θ (t_a :: Γ) m' (shiftChoreo 0 1 m2) t t' ps ē hm' (lem_weakening_choreo F D Θ Γ [t_a] m2 t ē hm2)
          exact TypedC.letIn Θ Γ t_a t' m2_a (.app m' (shiftChoreo 0 1 m2)) ē ht_a hm_a hApp
        | selA p q l =>
          -- .app (selA p q l m') m2 -> selA p q l (.app m' m2)
          simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill, shiftChoreo_zero]
          obtain ⟨hp, hq, hm'⟩ := lem_inv_sel F D Θ Γ p q l m' (t.arrow ps ē t') ē hm1
          have hApp := TypedC.app Θ Γ m' m2 t t' ps ē hm' hm2
          exact TypedC.sel Θ Γ _ _ _ _ _ _ hp hq hApp
      | appR v  =>
        obtain ⟨rfl⟩ := h
        -- .app (val v) (a.fill m') -> a.fill (.app (val v) m')
        cases a with
        | letA t_a m2_a =>
          -- .app (val v) (letIn t_a m2_a m') -> letIn t_a m2_a (.app (val v) m')
          simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill]
          obtain ⟨ht_a, hm_a, hm'⟩ := lem_inv_letIn F D Θ Γ t_a m2_a m' t ē hm2
          have hApp := TypedC.app Θ (t_a :: Γ) (.val (shiftVal 0 1 v)) m' t t' ps ē (lem_weakening_val F D Θ Γ [t_a] v (t.arrow ps ē t') ē hm1) hm'
          exact TypedC.letIn Θ Γ t_a t' m2_a (.app (.val (shiftVal 0 1 v)) m') ē ht_a hm_a hApp
        | selA p q l =>
          -- .app (val v) (selA p q l m') -> selA p q l (.app (val v) m')
          simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill, shiftVal_zero]
          obtain ⟨hp, hq, hm'⟩ := lem_inv_sel F D Θ Γ p q l m' t ē hm2
          exact TypedC.sel Θ Γ _ _ _ _ _ _ hp hq (TypedC.app Θ Γ (.val v) m' t t' ps ē hm1 hm')
      | _ => simp_all [Frame.fill]
    | _ => simp_all
  -- ── ite case ─────────────────────────────────────────────────────────────────
  -- Applicable rules: ifTrue (→ mt), ifFalse (→ me), commute (with .ite frame).
  | ite Γ m mt me p τ ē hp hm hmt hme ihm ihmt ihme =>
    generalize h : Choreo.ite m mt me = M_gen
    intro M' lbl hRed
    cases hRed with
    | ifTrue p' mt' me' =>
      -- h : .ite m mt me = .ite (.val (.const (.bool true) p')) mt' me'
      -- → mt = mt', M' = mt
      simp only [Choreo.ite.injEq] at h
      exact h.2.1 ▸ hmt
    | ifFalse p' mt' me' =>
      -- → me = me', M' = me
      simp only [Choreo.ite.injEq] at h
      exact h.2.2 ▸ hme
    | commute f a m' _ =>
      cases f with
      | ite mt_f me_f =>
        -- .ite (a.fill m') mt_f me_f -> a.fill (.ite m' mt_f me_f)
        obtain ⟨rfl⟩ := h
        cases a with
        | letA t_a m2_a =>
          -- .ite (letIn t_a m2_a m') mt me -> letIn t_a m2_a (.ite m' mt me)
          simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill]
          obtain ⟨ht_a, hm_a, hm'⟩ := lem_inv_letIn F D Θ Γ t_a m2_a m' (Ty.baseat "Bool" p) ē hm
          have hIte := TypedC.ite Θ (t_a :: Γ) m' (shiftChoreo 0 1 mt) (shiftChoreo 0 1 me) p τ ē hp hm'
            (lem_weakening_choreo F D Θ Γ [t_a] mt τ ē hmt) (lem_weakening_choreo F D Θ Γ [t_a] me τ ē hme)
          exact TypedC.letIn Θ Γ t_a τ m2_a (Choreo.ite m' (shiftChoreo 0 1 mt) (shiftChoreo 0 1 me)) ē ht_a hm_a hIte
        | selA p' q l =>
          -- .ite (selA p q l m') mt me -> selA p q l (.ite m' mt me)
          simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill, shiftChoreo_zero]
          obtain ⟨hp', hq, hm'⟩ := lem_inv_sel F D Θ Γ p' q l m' (Ty.baseat "Bool" p) ē hm
          have hIte := TypedC.ite Θ Γ m' mt me p τ ē hp hm' hmt hme
          exact TypedC.sel Θ Γ _ _ _ _ _ _ hp' hq hIte
      | _ => simp_all [Frame.fill]
    | _ => simp_all
  -- ── letIn case ───────────────────────────────────────────────────────────────
  -- Applicable rules: letVal (substitution), commute (with .letL frame).
  | letIn Γ t1 t2 m1 m2 ē ht hm1 hm2 ihm1 ihm2 =>
    generalize h : Choreo.letIn t1 m1 m2 = M_gen
    intro M' lbl hRed
    cases hRed with
    | letVal ty v m_body =>
      -- h : .letIn t1 m1 m2 = .letIn ty (.val v) m_body
      -- → t1 = ty, m1 = .val v, m2 = m_body
      simp only [Choreo.letIn.injEq] at h
      have ht_eq := h.1; have hm1_eq := h.2.1; have hm2_eq := h.2.2
      subst ht_eq; subst hm1_eq; subst hm2_eq
      exact lem_varSub_choreo F D Θ Γ m2 v t2 t1 ē ē hm2 hm1
    | commute f a m' _ =>
      cases f with
      | letL _ m2_f =>
        -- .letIn t1 (a.fill m') m2 -> a.fill (.letIn t1 m' m2)
        obtain ⟨rfl⟩ := h
        cases a with
        | letA t_a m2_a =>
          -- .letIn t1 (letIn t_a m2_a m') m2 -> letIn t_a m2_a (.letIn t1 m' m2)
          simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill]
          obtain ⟨ht_a, hm_a, hm'⟩ := lem_inv_letIn F D Θ Γ t_a m2_a m' t1 ē hm1
          have hLet := TypedC.letIn Θ (t_a :: Γ) t1 t2 m' (shiftChoreo 1 1 m2) ē ht
            hm' (lem_weakening_general F D Θ Γ [t1] t_a m2 t2 ē hm2)
          exact TypedC.letIn Θ Γ t_a t2 m2_a (.letIn t1 m' (shiftChoreo 1 1 m2)) ē ht_a hm_a hLet
        | selA p q l =>
          -- .letIn t1 (selA p q l m') m2 -> selA p q l (.letIn t1 m' m2)
          simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill, shiftChoreo_zero]
          obtain ⟨hp, hq, hm'⟩ := lem_inv_sel F D Θ Γ p q l m' t1 ē hm1
          have hLet := TypedC.letIn Θ Γ t1 t2 m' m2 ē ht hm' hm2
          exact TypedC.sel Θ Γ _ _ _ _ _ _ hp hq hLet
      | _ => simp_all [Frame.fill]
    | _ => simp_all
  -- ── call case ────────────────────────────────────────────────────────────────
  -- Only ChoreoRed.def_ applies; commute is impossible (.call ∉ Frame.fill range).
  | call Γ f ps qs t ē body hDef hLen hNodup hPs =>
    generalize h : Choreo.call f ps = M_gen
    intro M' lbl hRed
    cases hRed with
    | def_ f' ps' qs' t' ē' body' hDef' hLen' hNodup' =>
      -- TODO: need D well-typedness invariant to type-check substituted body
      -- TODO: well-typedness of definitions D needs to be added.
      -- For now we simply assume the body of f is well-typed with the appropriate type.
      have hBody : TypedC F D qs [] body t ē := by sorry
      have hQsNodup : qs.Nodup := by sorry
      -- TODO: Define a suitable lem_procs_sub.
      have h := lem_procsub_choreo F D [] body t ē qs ps hLen hNodup hQsNodup hBody
      simp [List.map] at h
      simp [substPNamesEffRow]
      have hExt := lem_pctx_extend F D ps Θ [] (substPNamesChoreo qs ps body) (substPNamesTy qs ps t) (List.map (substPNamesEffect qs ps) ē) h hPs
      have hShifted := lem_weakening_choreo F D Θ [] Γ (substPNamesChoreo qs ps body) (substPNamesTy qs ps t) (List.map (substPNamesEffect qs ps) ē) hExt
      -- TODO: Need one more result: if a well-typed expr is closed, then shifting by 0 does not change its typing.
      sorry
    | commute f' a m' _ => cases f' <;> simp_all [Frame.fill]
    | _ => simp_all
  -- ── handle case ──────────────────────────────────────────────────────────────
  -- Applicable rules: handle (effect firing), return_ (return), commute (with .handle frame).
  | handle Γ m h t ē qs rs sig
      hSig hName hSigPs hLen hNodup hIn hT1 hTk hTkPn hPn hEff hRet hm ihm =>
    generalize hEq : Choreo.handle m h = M_gen
    intro M' lbl hRed
    cases hRed with
    | handle ps ctx h_eff v hStep hNotBound =>
      -- effect firing: complex proof obligation
      sorry
    | return_ ps h_ret v =>
      -- hEq : .handle m h = .handle (.val v) h_ret → m = .val v, h = h_ret
      -- M' = substChoreo 0 v h_ret.retBody
      -- hm  : TypedC F D Θ Γ m        t' (h.eff :: ē)
      -- hRet: TypedC F D Θ (t' :: Γ)  h.retBody t ē
      simp only [Choreo.handle.injEq] at hEq
      have hm_eq : m = .val v := hEq.1
      subst hm_eq
      -- Rewrite h_ret → h in goal so it aligns with hRet/hm which mention h
      rw [← hEq.2]
      -- Goal: TypedC F D Θ Γ (substChoreo 0 v h.retBody) t ē
      exact lem_varSub_choreo F D Θ Γ h.retBody v t h.retVarTy ē _ hRet hm
    | commute f a m' hPnCommute =>
      cases f with
      | handle h_f =>
        -- .handle (a.fill m') h_f -> a.fill (.handle m' h_f)
        obtain ⟨rfl⟩ := hEq
        cases a with
        | letA t_a m2_a =>
          -- .handle (letIn t_a m2_a m') h -> letIn t_a m2_a (.handle m' h)
          simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill]
          simp [pnChoreo] at hPn
          obtain ⟨ht_a, hm_a, hm'⟩ := lem_inv_letIn F D Θ Γ t_a m2_a m' h.retVarTy (h.eff :: ē) hm
          have hSameEff : h.eff = (shiftCHandler 0 1 h).eff := by cases h with | mk eff => simp [shiftCHandler, CHandler.eff]
          have hSameEffVarTy : h.effVarTy = (shiftCHandler 0 1 h).effVarTy := by cases h with | mk eff => simp [shiftCHandler, CHandler.effVarTy]
          have hSameContVarTy : h.contVarTy = (shiftCHandler 0 1 h).contVarTy := by cases h with | mk eff => simp [shiftCHandler, CHandler.contVarTy]
          have hSameRetVarTy : h.retVarTy = (shiftCHandler 0 1 h).retVarTy := by cases h with | mk eff retBody => simp [shiftCHandler, CHandler.retVarTy]

          have hEff' : TypedC F D Θ (h.contVarTy :: h.effVarTy :: t_a :: Γ) (shiftCHandler 0 1 h).effBody t ē := by
            have hEffBody : (shiftCHandler 0 1 h).effBody = (shiftChoreo 2 1 h.effBody) := by
              cases h with | mk eff effBody => simp [shiftCHandler, CHandler.effBody]
            rw [hEffBody]
            exact lem_weakening_general F D Θ Γ [h.contVarTy, h.effVarTy] t_a h.effBody t ē hEff

          have hRet' : TypedC F D Θ (h.retVarTy :: t_a :: Γ) (shiftCHandler 0 1 h).retBody t ē := by
            have hRetBody : (shiftCHandler 0 1 h).retBody = (shiftChoreo 1 1 h.retBody) := by
              cases h with | mk eff retBody => simp [shiftCHandler, CHandler.retBody]
            rw [hRetBody]
            exact lem_weakening_general F D Θ Γ [h.retVarTy] t_a h.retBody t ē hRet

          simp [AnsCtx.pn, AnsCtx.binders] at hPnCommute
          have hm_a' : TypedC F D Θ Γ m2_a t_a ē := by
            -- Proof sketch:
            -- 1. We have hPn.2.1 : pnChoreo Γ m2_a ⊆ h.eff.params and hPn.2.2 : pnChoreo (t_a :: Γ) m' ⊆ h.eff.params.
            -- 2. Suppose pnChoreo Γ m2_a = h.eff.params. Then by hPn.2.1, pnChoreo (t_a :: Γ) m' ⊆ pnChoreo Γ m2_a, which contradicts hPnCommute.
            -- 3. Therefore, pnChoreo Γ m2_a ⊂ h.eff.params.
            -- 4. By lem_effectErase, we can erase h.eff from the typing of m2_a.
            sorry

          rw [hSameEff] at hName hLen hNodup hIn hT1 hTk hTkPn hPn hm'
          rw [hSameEffVarTy] at hT1 hEff'
          rw [hSameRetVarTy] at hRet' hm'
          rw [hSameContVarTy] at hTk hTkPn hEff'
          have hHandle := TypedC.handle Θ (t_a :: Γ) m' (shiftCHandler 0 1 h) t ē qs rs sig
            hSig hName hSigPs hLen hNodup hIn hT1 hTk hTkPn hPn.2.2 hEff' hRet' hm'
            -- (lem_weakening_general F D Θ Γ [t'] t_a m2 t1 (h.eff :: ē) hm_a)
          exact TypedC.letIn (F := F) (D := D) Θ Γ t_a t m2_a (.handle m' (shiftCHandler 0 1 h)) ē ht_a hm_a' hHandle
        | selA p q l =>
          -- .handle (selA p q l m') h -> selA p q l (.handle m' h)
          simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill, shiftCHandler_zero]
          simp [pnChoreo] at hPn
          obtain ⟨hp, hq, hm'⟩ := lem_inv_sel F D Θ Γ p q l m' h.retVarTy (h.eff :: ē) hm
          have hHandle := TypedC.handle Θ Γ m' h t ē qs rs sig
            hSig hName hSigPs hLen hNodup hIn hT1 hTk hTkPn hPn.2.2 hEff hRet hm'
          exact TypedC.sel Θ Γ _ _ _ _ _ _ hp hq hHandle
      | _ => simp_all [Frame.fill]
    | _ => simp_all

-- thm_preservation (Preservation)
-- If Θ ; Γ ⊢ M : τ | ē  and  F D ⊢ M --lbl--> M',
-- then Θ ; Γ ⊢ M' : τ | ē.
theorem thm_preservation
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (M M' : Choreo) (τ : Ty) (ē : List Effect) (lbl : EvalLabel)
    (hM   : TypedC F D Θ Γ M τ ē)
    (hStep : ChoreoStep D Γ M lbl M') :
    TypedC F D Θ Γ M' τ ē := by
    -- Proof: Case analysis on the label lbl.
    -- Case com p q:
    -- 1. In this case, M = ctx[M1] and M' = ctx[M2] for some ctx, M1, M2
    --   where M1 -com p q-> M2 and ctx is steppable at p and q.
    -- 2. Use lem_effectsToContexts to get the context typing for ctx and the typing for M1 w.r.t. the inner context.
    -- 3. Use lem_preservationSmall to get the typing for M2 w.r.t. the inner context.
    -- 4. Use lem_contextSub to get the typing for ctx[M2].
    -- Other cases are similar, using the appropriate inversion and typing rules for each label.
  -- Each case: decompose with lem_effectsToContexts, apply lem_preservationSmall to the
  -- inner redex (note: hRed is in Γ but lem_preservationSmall needs ctx.boundVariables ++ Γ),
  -- then reassemble with lem_contextSub.
  cases lbl with
  | com p q =>
    cases hStep with
    | com p q ctx M1 M2 hRed hPStep hQStep =>
      obtain ⟨Θ', τ', ē', hCtx, hHole⟩ := lem_effectsToContexts F D Θ Γ ctx M1 τ ē hM
      have hM2 := lem_preservationSmall F D Θ' (ctx.boundVariables ++ Γ) M1 M2 τ' ē' (.com p q) hHole hRed
      exact lem_contextSub F D Θ Θ' Γ ctx M2 τ' τ ē' ē hCtx hM2
  | sel p q l =>
    cases hStep with
    | sel p q l ctx M1 M2 hRed =>
      obtain ⟨Θ', τ', ē', hCtx, hHole⟩ := lem_effectsToContexts F D Θ Γ ctx M1 τ ē hM
      have hM2 := lem_preservationSmall F D Θ' (ctx.boundVariables ++ Γ) M1 M2 τ' ē' (.sel p q l) hHole hRed
      exact lem_contextSub F D Θ Θ' Γ ctx M2 τ' τ ē' ē hCtx hM2
  | tau =>
    cases hStep with
    | tau p ps ctx M1 M2 hRed hP hPStep =>
      obtain ⟨Θ', τ', ē', hCtx, hHole⟩ := lem_effectsToContexts F D Θ Γ ctx M1 τ ē hM
      have hM2 := lem_preservationSmall F D Θ' (ctx.boundVariables ++ Γ) M1 M2 τ' ē' (.parts ps) hHole hRed
      exact lem_contextSub F D Θ Θ' Γ ctx M2 τ' τ ē' ē hCtx hM2
    | tau_norm p ctx M1 M2 hRed =>
      obtain ⟨Θ', τ', ē', hCtx, hHole⟩ := lem_effectsToContexts F D Θ Γ ctx M1 τ ē hM
      have hM2 := lem_preservationSmall F D Θ' (ctx.boundVariables ++ Γ) M1 M2 τ' ē' (.norm) hHole hRed
      exact lem_contextSub F D Θ Θ' Γ ctx M2 τ' τ ē' ē hCtx hM2

-- ─── Progress ────────────────────────────────────────────────────────────────

-- lem_progressEff (Progress with Effects)
-- If Θ ; [] ⊢ M : τ | ē, then one of the following holds:
--   (1) M is a value,
--   (2) ∃ M' lbl, ChoreoStep D [] M lbl M',
--   (3) M = ℰ[raise eff V] where eff ∈ ē, eff ∉ bh(ℰ), and the parameters of eff are steppable in ℰ.
theorem lem_progressEff
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (M : Choreo) (τ : Ty) (ē : List Effect)
    (hM : TypedC F D Θ [] M τ ē) :
    -- Case 1: M is a value
    (∃ v : Val, M = .val v) ∨
    -- Case 2: M steps
    (∃ (M' : Choreo) (lbl : EvalLabel), ChoreoStep D [] M lbl M') ∨
    -- Case 3: M decomposes as ℰ[raise eff V] with unhandled effect
    (∃ (ctx : EvalCtx) (eff : Effect) (v : Val),
        eff ∈ ē ∧
        SteppableAll eff.params [] ctx ∧
        eff ∉ ctx.boundHandlers ∧
        ctx.fill (.app (.val (.raise eff)) (.val v)) = M) := by
    -- Proof: Structural induction on hM (mutual induction on TypedC/TypedH needed).
  cases hM <;> sorry

-- thm_progress (Progress)
-- If θ ; [] ⊢ M : τ | [], then either M is a value or M steps.
theorem thm_progress
    (F : List CEffSig) (D : List CProcDef)
    (M : Choreo) (τ : Ty)
    (Θ : PCtx) (hM : TypedC F D Θ [] M τ []) :
    (∃ v : Val, M = .val v) ∨
    (∃ (M' : Choreo) (lbl : EvalLabel), ChoreoStep D [] M lbl M') := by
    -- Proof: Apply lem_progressEff and rule out the third case since ē = [].
  have h := lem_progressEff F D Θ M τ [] hM
  rcases h with h1 | h2 | ⟨_, eff, _, hEffMem, _⟩
  · exact Or.inl h1
  · exact Or.inr h2
  · simp at hEffMem

end Choreff.Choreo

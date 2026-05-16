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
  | baseat α p => exact TySub.at α p
  | arrow t1 ps ē t2 ih1 ih2 => exact TySub.arrow ps t1 t1 t2 t2 ē ē ih1 ih2 (List.Subset.refl _)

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
-- TypedEC F D Θ Γ ctx Θ' τ₁ τ₂ ē
-- means: in outer context Θ; Γ, the evaluation context ctx maps a hole of
-- type τ₁ (in inner process context Θ') to result type τ₂, under effects ē.
--
-- Rules [EEmpty], [EAppL], [EAppR], [EIf], [ELetL], [ELetR], [ESelect], [EHandle].

inductive TypedEC (F : List CEffSig) (D : List CProcDef)
    : PCtx → TyCtx → EvalCtx → PCtx → Ty → Ty → List Effect → Prop where

  -- [EEmpty]   Θ ; Γ ⊢ • : Θ | τ → τ | ē
  | empty (Θ : PCtx) (Γ : TyCtx) (τ : Ty) (ē : List Effect) :
      TypedEC F D Θ Γ .nil Θ τ τ ē

  -- [EAppL]   Θ ; Γ ⊢ M : τ₂ | ē   Θ ; Γ ⊢ ℰ : Θ' | τ₁ → (τ₂ →_p̄^ē τ₃) | ē
  --           ─────────────────────────────────────────────────────────────────
  --           Θ ; Γ ⊢ ℰ M : Θ' | τ₁ → τ₃ | ē
  | appL (Θ : PCtx) (Γ : TyCtx) (rest : EvalCtx) (Θ' : PCtx)
         (m₂ : Choreo) (ps : List PName) (τ₁ τ₂ τ₃ : Ty) (ē : List Effect) :
      TypedEC F D Θ Γ rest Θ' τ₁ (.arrow τ₂ ps ē τ₃) ē →
      TypedC F D Θ Γ m₂ τ₂ ē →
      TypedEC F D Θ Γ (.frame (.appL m₂) rest) Θ' τ₁ τ₃ ē

  -- [EAppR]   Θ ; Γ ⊢ V : τ₂ →_p̄^ē τ₃ | ē   Θ ; Γ ⊢ ℰ : Θ' | τ₁ → τ₂ | ē
  --           ─────────────────────────────────────────────────────────────────
  --           Θ ; Γ ⊢ V ℰ : Θ' | τ₁ → τ₃ | ē
  | appR (Θ : PCtx) (Γ : TyCtx) (rest : EvalCtx) (Θ' : PCtx)
         (v : Val) (ps : List PName) (τ₁ τ₂ τ₃ : Ty) (ē : List Effect) :
      TypedEC F D Θ Γ rest Θ' τ₁ τ₂ ē →
      TypedC F D Θ Γ (.val v) (.arrow τ₂ ps ē τ₃) ē →
      TypedEC F D Θ Γ (.frame (.appR v) rest) Θ' τ₁ τ₃ ē

  -- [EIf]   Θ ; Γ ⊢ ℰ : Θ' | τ₁ → Bool@p | ē   Θ ; Γ ⊢ Mₜ : τ₂ | ē   Θ ; Γ ⊢ Mₑ : τ₂ | ē
  --         ──────────────────────────────────────────────────────────────────────────────────
  --         Θ ; Γ ⊢ if ℰ then Mₜ else Mₑ : Θ' | τ₁ → τ₂ | ē
  | ite (Θ : PCtx) (Γ : TyCtx) (rest : EvalCtx) (Θ' : PCtx)
        (p : PName) (ps : List PName) (mt me : Choreo) (τ₁ τ₂ : Ty) (ē : List Effect) :
      p ∈ Θ →
      TypedEC F D Θ Γ rest Θ' τ₁ (.baseat "Bool" p) ē →
      TypedC F D Θ Γ mt τ₂ ē →
      TypedC F D Θ Γ me τ₂ ē →
      TypedEC F D Θ Γ (.frame (.ite mt me) rest) Θ' τ₁ τ₂ ē

  -- [ELetL]   Θ ; Γ, t ⊢ M₂ : τ₂ | ē   Θ ; Γ ⊢ ℰ : Θ' | τ₁ → t | ē
  --           ──────────────────────────────────────────────────────────
  --           Θ ; Γ ⊢ let t = ℰ in M₂ : Θ' | τ₁ → τ₂ | ē
  | letL (Θ : PCtx) (Γ : TyCtx) (rest : EvalCtx) (Θ' : PCtx)
         (m₂ : Choreo) (ps : List PName) (t τ₁ τ₂ : Ty) (ē : List Effect) :
      TypedEC F D Θ Γ rest Θ' τ₁ t ē →
      TypedC F D Θ (t :: Γ) m₂ τ₂ ē →
      TypedEC F D Θ Γ (.frame (.letL t m₂) rest) Θ' τ₁ τ₂ ē

  -- [ELetR]   Θ ; Γ ⊢ M : t | ē   Θ ; Γ, t ⊢ ℰ : Θ' | τ₁ → τ₂ | ē
  --           ──────────────────────────────────────────────────────────
  --           Θ ; Γ ⊢ let t = M in ℰ : Θ' | τ₁ → τ₂ | ē
  --
  -- The hole lives under the let binder, so the recursive premise extends Γ by t.
  | letR (Θ : PCtx) (Γ : TyCtx) (rest : EvalCtx) (Θ' : PCtx)
         (m : Choreo) (t τ₁ τ₂ : Ty) (ē : List Effect) :
      TypedEC F D Θ (t :: Γ) rest Θ' τ₁ τ₂ ē →
      TypedC F D Θ Γ m t ē →
      TypedEC F D Θ Γ (.ans (.letA t m) rest) Θ' τ₁ τ₂ ē

  -- [ESelect]   p, q ∈ Θ   Θ ; Γ ⊢ ℰ : Θ' | τ₁ → τ₂ | ē
  --             ────────────────────────────────────────────
  --             Θ ; Γ ⊢ select_{p,q} l ℰ : Θ' | τ₁ → τ₂ | ē
  | selA (Θ : PCtx) (Γ : TyCtx) (rest : EvalCtx) (Θ' : PCtx)
         (p q : PName) (l : BrLabel) (τ₁ τ₂ : Ty) (ē : List Effect) :
      p ∈ Θ → q ∈ Θ →
      TypedEC F D Θ Γ rest Θ' τ₁ τ₂ ē →
      TypedEC F D Θ Γ (.ans (.selA p q l) rest) Θ' τ₁ τ₂ ē

  -- [EHandle]   Θ ; Γ ⊢ H : F(p̄) | t → τ₂ | ē   p̄ ; Γ ⊢ ℰ : Θ' | τ₁ → t | (F(p̄) :: ē)
  --             ────────────────────────────────────────────────────────────────────────────
  --             Θ ; Γ ⊢ handle_p̄ ℰ with H : Θ' | τ₁ → τ₂ | ē
  | hdl (Θ : PCtx) (Γ : TyCtx) (rest : EvalCtx) (Θ' : PCtx)
        (h : CHandler) (τ₁ τ₂ t' t1 t2 tk : Ty) (ē : List Effect) (qs rs : List PName) (sig : CEffSig) :
      sig ∈ F →
      sig.name = h.eff.name →
      sig.params = qs →
      h.eff.params.length = qs.length →
      h.eff.params.Nodup →
      h.eff.params ⊆ Θ →
      t1 = substPNamesTy qs h.eff.params sig.argType →
      t2 = substPNamesTy qs h.eff.params sig.retType →
      tk = .arrow t2 rs ē τ₂ →
      pnTy tk = h.eff.params →
      TypedC F D Θ (tk :: t1 :: Γ) h.effBody τ₂ ē →
      TypedC F D Θ (t' :: Γ) h.retBody τ₂ ē →
      TypedEC F D h.eff.params Γ rest Θ' τ₁ t' (h.eff :: ē) →
      TypedEC F D Θ Γ (.frame (.handle h) rest) Θ' τ₁ τ₂ ē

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
    (hM : TypedC F D Θ Γ M τ ē) :
    pnTy τ ⊆ pnChoreo Γ M := by
  sorry
  -- induction hM with
  -- | com Θ Γ p q α hp hq =>
  --   have hVal := lem_pn_subset_val F D Θ Γ (.com p q) ((Ty.baseat α p).arrow [] [] (Ty.baseat α q)) [] (TypedC.com (F := F) (D := D) Θ Γ p q α hp hq)
  --   simp [pnChoreo, hVal]
  -- | sel Θ Γ p q l m t ē hp hq hm ihm => sorry
  -- | var Θ Γ x t hLookup hPn =>
  --   have hVal := lem_pn_subset_val F D Θ Γ (.var x) t [] (TypedC.var (F := F) (D := D) Θ Γ x t hLookup hPn)
  --   simp [pnChoreo, hVal]
  -- | const Θ Γ c p α hp =>
  --   have hVal := lem_pn_subset_val F D Θ Γ (.const c p) (Ty.baseat α p) [] (TypedC.const (F := F) (D := D) Θ Γ c p α hp)
  --   simp [pnChoreo, hVal]
  -- | abs Θ Θ' Γ t t' ps ē body hSub hPn hBody ihBody =>
  --   have hVal := lem_pn_subset_val F D Θ Γ (.lam t body) (.arrow t ps ē t') [] (TypedC.abs (F := F) (D := D) Θ Θ' Γ t t' ps ē body hSub hPn hBody)
  --   simp [pnChoreo, hVal]
  -- | app Θ Γ m1 m2 t t' ps ē hm1 hm2 ihm1 ihm2 => sorry
  -- | ite Θ Γ m m1 m2 p t ē hp hm hm1 hm2 ihm ihm1 ihm2 => sorry
  -- | letIn Θ Γ t1 t2 m1 m2 ē hm1 hm2 ihm1 ihm2 => sorry
  -- | call Θ Γ f ps qs t ē body hDef hLen hNodup => sorry
  -- | handle Θ ps Γ m h t t1 t2 tk ē qs rs sig
  --     hSig hName hSigPs hLen hNodup hIn hT1 hT2 hTk hPn hEff hRet hm ihEff ihRet ihm => sorry
  -- | raise Θ Γ ps qs rs t1 t2 sig eff
  --     hSig hName hSigPs hEffPs hLen hNodup ht1 ht2 hPn => sorry
  -- | sub Θ Γ m t1 t2 ē1 ē2 hInner hTySub hEffSub ihInner => sorry

end

-- lem_val_any_effect (Values can be typed with any effects)
-- If Θ ; Γ ⊢ V : τ | ē  (V a choreographic value),  then Θ ; Γ ⊢ V : τ | ē' for all ē'.
theorem lem_varEffectFree
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (V : Val) (τ : Ty) (ē ē' : List Effect)
    (h : TypedC F D Θ Γ (.val V) τ ē) :
    TypedC F D Θ Γ (.val V) τ ē' := by
  generalize h' : (Choreo.val V) = v at h
  induction h generalizing V with
  | com Θ Γ p q α hp hq =>
    simpa [h'] using TypedC.sub _ _ _ _ _ _ _
      (TypedC.com (F := F) (D := D) Θ Γ p q α hp hq) (TySub.refl _) (List.nil_subset _)
  | sel Θ Γ p q l m t ē hp hq hm ihm => cases h'
  | var Θ Γ x t ē hLookup hPn =>
    simpa [h'] using (TypedC.var (F := F) (D := D) Θ Γ x t ē' hLookup hPn)
  | const Θ Γ c p α ē hp =>
    simpa [h'] using (TypedC.const (F := F) (D := D) Θ Γ c p α ē' hp)
  | abs Θ Γ t t' ps ē body hBody hPn ihBody =>
    simpa [h'] using TypedC.sub _ _ _ _ _ _ _
      (TypedC.abs (F := F) (D := D) Θ Γ t t' ps ē body hBody hPn) (TySub.refl _) (List.nil_subset _)
  | app Θ Γ m1 m2 t t' ps ē hm1 hm2 ihm1 ihm2 => cases h'
  | ite Θ Γ m m1 m2 p t ē hp hm hm1 hm2 ihm ihm1 ihm2 => cases h'
  | letIn Θ Γ t1 t2 m1 m2 ē hm1 hm2 ihm1 ihm2 => cases h'
  | call Θ Γ f ps qs t ē body hDef hLen hNodup => cases h'
  | handle Θ Γ m h t t' t1 t2 tk ē qs rs sig hSig hName hSigPs hLen hNodup hIn hT1 hT2 hTk hPn hEff hRet hm ihEff ihRet ihm => cases h'
  | raise Θ Γ ps qs t1 t2 sig eff hSig hName hSigPs hEffPs hLen hNodup ht1 ht2 =>
    simpa [h'] using TypedC.sub _ _ _ _ _ _ _
      (TypedC.raise (F := F) (D := D) Θ Γ ps qs t1 t2 sig eff hSig hName hSigPs hEffPs hLen hNodup ht1 ht2)
      (TySub.refl _) (List.nil_subset _)
  | sub Θ Γ m t₁ t₂ ē₁ ē₂ hInner hTySub hEffSub ihInner =>
    exact TypedC.sub _ _ _ _ _ _ _ (ihInner V h') hTySub (List.Subset.refl _)


-- lem_varSub_choreo (Variable Substitution)
-- If Θ ; τ₂ :: Γ ⊢ M : τ | ē  and  Θ ; Γ ⊢ V : τ₂ | ē₂, then Θ ; Γ ⊢ M[V/x] : τ | ē.
theorem lem_varSub_choreo
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (M : Choreo) (V : Val) (τ τ₂ : Ty) (ē ē₂: List Effect)
    (hM : TypedC F D Θ (τ₂ :: Γ) M τ ē)
    (hV : TypedC F D Θ Γ (.val V) τ₂ ē₂) :
    TypedC F D Θ Γ (substChoreo 0 V M) τ ē := by
    -- Proof: Structural induction on hM (mutual induction on TypedC/TypedH needed).
    generalize h' : τ₂ :: Γ = Γ' at hM
    induction hM generalizing Γ with
    | com Θ _ p q α hp hq =>
      exact TypedC.com (F := F) (D := D) Θ Γ p q α hp hq
    | sel Θ Γ' p q l m t ē hp hq hm ihm =>
      exact TypedC.sel (F := F) (D := D) Θ Γ p q l (substChoreo 0 V m) t ē hp hq (ihm Γ hV h')
    | var Θ Γ' x t ē' hx hpn =>
      by_cases hVarSub : x = 0
      · simp [hVarSub, substChoreo, substVal]
        have ht : τ₂ = t := by
          simp [hVarSub] at hx
          rw [<-h'] at hx
          simp at hx
          exact hx
        simp [hVarSub] at hx
        have hShift : shiftVal 0 0 V = V := by sorry
        simp [hShift]
        rw [ht] at hV
        exact lem_varEffectFree F D Θ Γ V t ē₂ ē' hV
      · simp [substChoreo, substVal, hVarSub]
        have hLookup' : Γ[x - 1]? = some t := by
          rw [<-h'] at hx
          -- TODO: hVarSub implies x > 0, and hence Γ[x - 1]? = (τ₂ :: Γ)[x]? = some t.
          -- May be better to set x to x' + 1 and use x'.
          sorry
        exact TypedC.var (F := F) (D := D) Θ Γ (x - 1) t ē' hLookup' hpn
    | const Θ Γ' c p α ē' hp =>
      exact TypedC.const (F := F) (D := D) Θ Γ c p α ē' hp
    | abs Θ Γ' t t' ps ē body hBody hPn ihBody =>
      -- Substituting into the body under the lambda binder requires shifting V by 1.
      -- Leave as sorry; the new abs rule requires a weakening argument for the shifted context.
      sorry
    | app Θ Γ' m1 m2 t t' ps ē hm1 hm2 ihm1 ihm2 =>
      exact TypedC.app (F := F) (D := D) Θ Γ (substChoreo 0 V m1) (substChoreo 0 V m2) t t' ps ē (ihm1 Γ hV h') (ihm2 Γ hV h')
    | ite Θ Γ' m m1 m2 p t ē hp hm hm1 hm2 ihm ihm1 ihm2 =>
      exact TypedC.ite (F := F) (D := D) Θ Γ (substChoreo 0 V m) (substChoreo 0 V m1) (substChoreo 0 V m2) p t ē hp (ihm Γ hV h') (ihm1 Γ hV h') (ihm2 Γ hV h')
    | letIn Θ Γ' t1 t2 m1 m2 ē hm1 hm2 ihm1 ihm2 =>
      -- exact TypedC.letIn (F := F) (D := D) Θ Γ t1 t2 (substChoreo 0 V m1) (substChoreo 0 V m2) ē (ihm1 Γ hV h') (ihm2 Γ hV h')
      sorry
    | call Θ Γ f ps' qs' t ē body hDef hLen hNodup =>
      exact TypedC.call (F := F) (D := D) Θ Γ f ps' qs' t ē body hDef hLen hNodup
    | handle Θ Γ' m h t t' t1 t2 tk ē qs rs sig hSig hName hSigPs hLen hNodup hIn hT1 hT2 hTk hPn hEff hRet hm ihEff ihRet ihm =>
      -- Variable substitution into the handle body requires careful context threading.
      sorry
    | raise Θ Γ ps qs t1 t2 sig eff hSig hName hSigPs hEffPs hLen hNodup ht1 ht2 =>
      exact TypedC.raise (F := F) (D := D) Θ Γ ps qs t1 t2 sig eff hSig hName hSigPs hEffPs hLen hNodup ht1 ht2
    | sub Θ Γ' m t₁ t₂ ē₁ ē₂ hInner hTySub hEffSub ihInner =>
      exact TypedC.sub _ _ _ _ _ _ _ (ihInner Γ hV h') hTySub hEffSub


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
    (Θ : PCtx) (Γ : TyCtx) (M : Choreo) (τ : Ty) (ē : List Effect)
    (qs ps : List PName) :
    ps.length = qs.length →
    ps.Nodup →
    -- qs.Nodup →
    (hM : TypedC F D Θ Γ M τ ē) →
    (hQs: qs = List.eraseDups Θ) →
    TypedC F D ps (Γ.map (substPNamesTy qs ps)) (substPNamesChoreo qs ps M) (substPNamesTy qs ps τ) (ē.map (substPNamesEffect qs ps)) := by
  sorry
  -- intros hLen hPsNodup hM hQs
  -- have hContain : Θ ⊆ qs := by
  --   rw [hQs]
  -- induction hM generalizing ps with
  -- | com Θ Γ p q α hp hq =>
  --   have hp' : substPName qs ps p ∈ ps := lem_procsub_in_p qs ps p hp hLen
  --   have hq' : substPName qs ps q ∈ ps := lem_procsub_in_p qs ps q hq hLen
  --   exact .com (F := F) (D := D) ps (Γ.map (substPNamesTy qs ps)) (substPName qs ps p) (substPName qs ps q) α hp' hq'
  -- | sel qs Γ p q l m t ē hp hq hm ihm =>
  --   have hp' : substPName qs ps p ∈ ps := lem_procsub_in_p qs ps p hp hLen
  --   have hq' : substPName qs ps q ∈ ps := lem_procsub_in_p qs ps q hq hLen
  --   .exact .sel (F := F) (D := D) ps (Γ.map (substPNamesTy qs ps)) (substPName qs ps p) (substPName qs ps q) l (substPNamesChoreo qs ps m) (substPNamesTy qs ps t) (ē.map (substPNamesEffect qs ps)) hp' hq'
  --     (ihm ps hLen hPsNodup)
  -- | var qs Γ x t hx hPn =>
  --   have hLookup' : (Γ.map (substPNamesTy qs ps))[x]? = some (substPNamesTy qs ps t) := by
  --     simp [List.getElem?_map, hx]
  --   have hPn' : pnTy (substPNamesTy qs ps t) ⊆ ps := lem_procsub_in_ty qs ps t hLen hPn
  --   .exact .var (F := F) (D := D) ps (Γ.map (substPNamesTy qs ps)) x (substPNamesTy qs ps t) hLookup' hPn'
  -- | const qs Γ c p α hp =>
  --   have hp' : substPName qs ps p ∈ ps := lem_procsub_in_p qs ps p hp hLen
  --   .exact .const (F := F) (D := D) ps (Γ.map (substPNamesTy qs ps)) c (substPName qs ps p) α hp'
  -- | abs qs Θ' Γ t t' ps' ē body hSub hPn hBody ihBody =>
  --   have hSub' : TySub (substPNamesTy qs ps t) (substPNamesTy qs ps t') := by sorry
  --   have hPn' : pnTy (substPNamesTy qs ps t) ⊆ ps := by
  --     have hPnQs : pnTy t ⊆ qs := by
  --       simp [pnTy] at hPn
  --       have hSubset : ps' ++ (pnTy t ++ (pnTy t' ++ List.flatMap pnEff ē)) ⊆ Θ' := by
  --         rw [hPn]
  --         exact List.Subset.refl Θ'
  --       simp [List.append_subset] at hSubset
  --       rcases hSubset with ⟨_, hPnTy, _⟩
  --       exact List.Subset.trans hPnTy hSub
  --     exact lem_procsub_in_ty qs ps t hLen hPnQs
  --   have hSubset : List.map (substPName qs ps) Θ' ⊆ ps := by sorry
  --   have hPnTy : pnTy ((substPNamesTy qs ps t).arrow (List.map (substPName qs ps) ps') (List.map (substPNamesEffect qs ps) ē) (substPNamesTy qs ps t')) = List.map (substPName qs ps) Θ' := by sorry
  --   have hNodup' : (List.map (substPName qs ps) Θ').Nodup := by sorry
  --   have hSubstTCtx : List.map (substPNamesTy Θ' (List.map (substPName qs ps) Θ')) (t :: Γ) = List.map (substPNamesTy qs ps) (t :: Γ) := by sorry
  --   have hSubstBody : substPNamesChoreo Θ' (List.map (substPName qs ps) Θ') body = substPNamesChoreo qs ps body:= by sorry
  --   have hSubstT' :  substPNamesTy Θ' (List.map (substPName qs ps) Θ') t' = substPNamesTy qs ps t' := by sorry
  --   have hSubstEff : List.map (substPNamesEffect Θ' (List.map (substPName qs ps) Θ')) ē = ē.map (substPNamesEffect qs ps) := by sorry
  --   have ihBody' := ihBody (List.map (substPName qs ps) Θ') (by simp [List.length_map]) hNodup'
  --   rw [hSubstTCtx, hSubstBody, hSubstT', hSubstEff] at ihBody'
  --   -- sorry
  --   .exact .abs (F := F) (D := D) ps (Θ'.map (substPName qs ps)) (Γ.map (substPNamesTy qs ps)) (substPNamesTy qs ps t) (substPNamesTy qs ps t') (ps'.map (substPName qs ps)) (ē.map (substPNamesEffect qs ps))
  --     (substPNamesChoreo qs ps body) hSubset hPnTy
  --     ihBody'
  -- | app qs Γ m1 m2 t t' ps' ē hm1 hm2 ihm1 ihm2 =>
  --   .exact .app (F := F) (D := D) ps (Γ.map (substPNamesTy qs ps)) (substPNamesChoreo qs ps m1) (substPNamesChoreo qs ps m2) (substPNamesTy qs ps t) (substPNamesTy qs ps t') (ps'.map (substPName qs ps)) (ē.map (substPNamesEffect qs ps))
  --     (ihm1 ps hLen hPsNodup) (ihm2 ps hLen hPsNodup)
  -- | ite qs Γ m m1 m2 p t ē hp hm hm1 hm2 ihm ihm1 ihm2 =>
  --   have hp' : substPName qs ps p ∈ ps := lem_procsub_in_p qs ps p hp hLen
  --   .exact .ite (F := F) (D := D) ps (Γ.map (substPNamesTy qs ps)) (substPNamesChoreo qs ps m) (substPNamesChoreo qs ps m1) (substPNamesChoreo qs ps m2) (substPName qs ps p) (substPNamesTy qs ps t) (ē.map (substPNamesEffect qs ps)) hp'
  --     (ihm ps hLen hPsNodup) (ihm1 ps hLen hPsNodup) (ihm2 ps hLen hPsNodup)
  -- | letIn qs Γ t1 t2 m1 m2 ē hm1 hm2 ihm1 ihm2 =>
  --   .exact .letIn (F := F) (D := D) ps (Γ.map (substPNamesTy qs ps)) (substPNamesTy qs ps t1) (substPNamesTy qs ps t2) (substPNamesChoreo qs ps m1) (substPNamesChoreo qs ps m2) (ē.map (substPNamesEffect qs ps)) (ihm1 ps hLen hPsNodup) (ihm2 ps hLen hPsNodup)
  -- | call qs Γ f ps' qs' t ē body hDef hLen' hNodup =>
  --   have hLen'' : (List.map (substPName qs ps) ps').length = qs'.length := by
  --     simp [List.length_map, hLen']
  --   have hNodup' : (List.map (substPName qs ps) ps').Nodup := by sorry
  --   simp [substPNamesChoreo]
  --   have hSubstTy : substPNamesTy qs ps (substPNamesTy qs' ps' t) = substPNamesTy qs' (List.map (substPName qs ps) ps') t := by sorry
  --   have hSubstEff : List.map (substPNamesEffect qs ps) (substPNamesEffRow qs' ps' ē) = substPNamesEffRow qs' (List.map (substPName qs ps) ps') ē := by sorry
  --   rw [hSubstTy, hSubstEff]
  --   .exact .call (F := F) (D := D) ps (Γ.map (substPNamesTy qs ps)) f (List.map (substPName qs ps) ps') qs' t ē body hDef hLen'' hNodup'
  -- | handle qs ps Γ m h t t1 t2 tk ē qs' rs sig hSig hName hSigPs hLen hNodup hIn hT1 hT2 hTk hPn hEff hRet hm ihEff ihRet ihm => sorry
  -- | raise qs Γ ps' qs' rs t1 t2 sig eff hSig hName hSigPs hEffPs hLen' hNodup ht1 ht2 hPn =>
  --   have hNodup' : (List.map (substPName qs ps) ps').Nodup := by sorry
  --   have hSubstT1 : substPNamesTy qs ps t1 = substPNamesTy qs' (List.map (substPName qs ps) ps') sig.argType := by sorry
  --   have hSubstT2 : substPNamesTy qs ps t2 = substPNamesTy qs' (List.map (substPName qs ps) ps') sig.retType := by sorry
  --   have hPn' : pnTy ((substPNamesTy qs ps t1).arrow (List.map (substPName qs ps) rs) [substPNamesEffect qs ps eff] (substPNamesTy qs ps t2)) ⊆ ps := by sorry
  --   .exact .raise (F := F) (D := D) ps (Γ.map (substPNamesTy qs ps))
  --     (List.map (substPName qs ps) ps') qs' (List.map (substPName qs ps) rs) (substPNamesTy qs ps t1) (substPNamesTy qs ps t2) sig (substPNamesEffect qs ps eff)
  --     hSig hName hSigPs (by simp [substPNamesEffect, hEffPs]) (by simp [List.length_map, hLen']) hNodup' hSubstT1 hSubstT2 hPn'
  -- | sub qs Γ m t1 t2 ē1 ē2 hInner hTySub hEffSub ihInner => sorry

-- lem_pctx_extend (Process Context Extension)
-- If Θ ; Γ ⊢ M : τ | ē and Θ ⊆ Θ', then Θ' ; Γ ⊢ M : τ | ē.
theorem lem_pctx_extend
    (F : List CEffSig) (D : List CProcDef)
    (Θ Θ' : PCtx) (Γ : TyCtx) (M : Choreo) (τ : Ty) (ē : List Effect)
    (h : TypedC F D Θ Γ M τ ē) (hSubset : Θ ⊆ Θ') :
    TypedC F D Θ' Γ M τ ē := by
  induction h generalizing Θ' with
  | com Θ Γ p q α hp hq =>
    exact .com (F := F) (D := D) Θ' Γ p q α (hSubset hp) (hSubset hq)
  | sel Θ Γ p q l m t ē hp hq hm ihm =>
    exact .sel (F := F) (D := D) Θ' Γ p q l m t ē (hSubset hp) (hSubset hq) (ihm Θ' hSubset)
  | var Θ Γ x t ē hLookup hPn =>
    exact .var (F := F) (D := D) Θ' Γ x t ē hLookup (List.Subset.trans hPn hSubset)
  | const Θ Γ c p α ē hp =>
    exact .const (F := F) (D := D) Θ' Γ c p α ē (hSubset hp)
  | abs Θ Γ t t' ps ē body hBody hPn ihBody =>
    -- Body is typed in Θ; extend to Θ' via the IH for the body.
    exact .abs (F := F) (D := D) Θ' Γ t t' ps ē body (ihBody Θ' hSubset) hPn
  | app Θ Γ m1 m2 t t' ps ē hm1 hm2 ihm1 ihm2 =>
    exact .app (F := F) (D := D) Θ' Γ m1 m2 t t' ps ē (ihm1 Θ' hSubset) (ihm2 Θ' hSubset)
  | ite Θ Γ m m1 m2 p t ē hp hm hm1 hm2 ihm ihm1 ihm2 =>
    exact .ite (F := F) (D := D) Θ' Γ m m1 m2 p t ē (hSubset hp) (ihm Θ' hSubset) (ihm1 Θ' hSubset) (ihm2 Θ' hSubset)
  | letIn Θ Γ t1 t2 m1 m2 ē hm1 hm2 ihm1 ihm2 =>
    exact .letIn (F := F) (D := D) Θ' Γ t1 t2 m1 m2 ē (ihm1 Θ' hSubset) (ihm2 Θ' hSubset)
  | call Θ Γ f ps qs t ē body hDef hLen hNodup =>
    exact .call (F := F) (D := D) Θ' Γ f ps qs t ē body hDef hLen hNodup
  | handle Θ Γ m h t t' t1 t2 tk ē qs rs sig hSig hName hSigPs hLen hNodup hIn hT1 hT2 hTk hPn hEff hRet hm ihEff ihRet ihm =>
    exact .handle (F := F) (D := D) Θ' Γ m h t t' t1 t2 tk ē qs rs sig hSig hName hSigPs hLen hNodup (List.Subset.trans hIn hSubset)
      hT1 hT2 hTk hPn (ihEff Θ' hSubset) (ihRet Θ' hSubset) hm
  | raise Θ Γ ps qs t1 t2 sig eff hSig hName hSigPs hEffPs hLen hNodup ht1 ht2 =>
    -- raise conclusion does not involve Θ; just re-apply the rule with Θ'.
    exact .raise (F := F) (D := D) Θ' Γ ps qs t1 t2 sig eff hSig hName hSigPs hEffPs hLen hNodup ht1 ht2
  | sub Θ Γ m t₁ t₂ ē₁ ē₂ hInner hTySub hEffSub ihInner =>
    exact .sub _ _ _ _ _ _ _ (ihInner Θ' hSubset) hTySub hEffSub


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
      | app Θ Γ m1' m2' t t' ps ē hm1 hm2 =>
        -- We induct on the typing derivation for m1.
        -- TODO
        generalize ht : (t.arrow ps ē τ) = t' at hm1
        generalize hΓ : [] = Γ at hm1
        induction hm1 with
        | com Θ Γ p q α hp hq => sorry
        | sel Θ Γ p q l m t ē hp hq hm ihm => sorry
        | var Θ Γ x t hLookup hPn => sorry
        | const Θ Γ c p α hp => sorry
        | abs Θ Γ t t' ps ē body hBody hPn ihBody => sorry
        | app Θ Γ m1 m2 t t' ps ē hm1 hm2 ihm1 ihm2 => sorry
        | ite Θ Γ m m1 m2 p t ē hp hm hm1 hm2 ihm ihm1 ihm2 => sorry
        | letIn Θ Γ t1 t2 m1 m2 ē hm1 hm2 ihm1 ihm2 => sorry
        | call Θ Γ f ps qs t ē body hDef hLen hNodup => sorry
        | handle Θ Γ m h t t' t1 t2 tk ē qs rs sig hSig hName hSigPs hLen hNodup hIn hT1 hT2 hTk hPn hEff hRet hm ihEff ihRet ihm => sorry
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
-- If  Θ ; Γ ⊢ ℰ : Θ' | τ₁ → τ₂ | ē
-- and Θ' ; bv(ℰ) ++ Γ ⊢ M : τ₁ | bh(ℰ) ++ ē,
-- then Θ ; Γ ⊢ ℰ[M] : τ₂ | ē.
theorem lem_contextSub
    (F : List CEffSig) (D : List CProcDef)
    (Θ Θ' : PCtx) (Γ : TyCtx) (ctx : EvalCtx) (M : Choreo) (τ₁ τ₂ : Ty) (ē : List Effect)
    (hCtx : TypedEC F D Θ Γ ctx Θ' τ₁ τ₂ ē)
    (hM   : TypedC F D Θ' (ctx.boundVariables ++ Γ) M τ₁ (ctx.boundHandlers ++ ē)) :
    TypedC F D Θ Γ (ctx.fill M) τ₂ ē := by
    -- Proof: Structural induction on ctx. Each case looks like:
    -- 1. Using the inversion of the context typing judgment.
    -- 2. Use the definitions for bound variables and handlers to show the typing for M w.r.t. the sub-ctx.
    -- 3. Applying the induction hypothesis to sub-ctx[M].
    -- 4. Use the typing rules to construct ℰ[M].
  induction ctx generalizing Θ Γ τ₂ ē with
  | nil =>
      cases hCtx with
      | empty Θ Γ τ ē =>
          simp [EvalCtx.fill, EvalCtx.boundVariables, EvalCtx.boundHandlers] at hM ⊢
          exact hM
  | frame f rest ih =>
    have hBoundVars : (EvalCtx.boundVariables (.frame f rest)) = (EvalCtx.boundVariables rest) := by simp [EvalCtx.boundVariables]
    cases f with
    | appL m₂ =>
      cases hCtx with
      | appL Θ Γ rest Θ' m₂ ps _ t₁ t₂ ē hRest hm =>
        have hBoundHandlers : (EvalCtx.boundHandlers (.frame (.appL m₂) rest)) = (EvalCtx.boundHandlers rest) := by simp [EvalCtx.boundHandlers]
        simp [hBoundVars, hBoundHandlers] at hM
        have hSub : TypedC F D Θ Γ (EvalCtx.fill rest M) (t₁.arrow ps ē τ₂) ē := ih Θ Γ (t₁.arrow ps ē τ₂) ē hRest hM
        exact TypedC.app (F := F) (D := D) Θ Γ (EvalCtx.fill rest M) m₂ t₁ τ₂ ps ē hSub hm
    | appR v =>
      cases hCtx with
      | appR Θ Γ rest Θ' v ps _ t₁ t₂ ē hRest hv =>
        have hBoundHandlers : (EvalCtx.boundHandlers (.frame (.appR v) rest)) = (EvalCtx.boundHandlers rest) := by simp [EvalCtx.boundHandlers]
        simp [hBoundVars, hBoundHandlers] at hM
        have hSub : TypedC F D Θ Γ (EvalCtx.fill rest M) t₁ ē := ih Θ Γ t₁ ē hRest hM
        exact TypedC.app (F := F) (D := D) Θ Γ (.val v) (EvalCtx.fill rest M) t₁ τ₂ ps ē hv hSub
    | ite mt me =>
      cases hCtx with
      | ite Θ Γ rest Θ' p ps mt me _ t ē hp hRest hmt hme =>
        have hBoundHandlers : (EvalCtx.boundHandlers (.frame (.ite mt me) rest)) = (EvalCtx.boundHandlers rest) := by simp [EvalCtx.boundHandlers]
        simp [hBoundVars, hBoundHandlers] at hM
        have hSub : TypedC F D Θ Γ (EvalCtx.fill rest M) (Ty.baseat "Bool" p) ē := ih Θ Γ (Ty.baseat "Bool" p) ē hRest hM
        exact TypedC.ite (F := F) (D := D) Θ Γ (EvalCtx.fill rest M) mt me p τ₂ ē hp hSub hmt hme
    | letL t m₁ =>
      cases hCtx with
      | letL Θ Γ rest Θ' m₂ ps t t₁ t₂ ē hRest hm₂ =>
        have hBoundHandlers : (EvalCtx.boundHandlers (.frame (.letL t m₁) rest)) = (EvalCtx.boundHandlers rest) := by simp [EvalCtx.boundHandlers]
        simp [hBoundVars, hBoundHandlers] at hM
        have hSub : TypedC F D Θ Γ (EvalCtx.fill rest M) t ē := ih Θ Γ t ē hRest hM
        exact TypedC.letIn (F := F) (D := D) Θ Γ t τ₂ (EvalCtx.fill rest M) m₁ ē hSub hm₂
    | handle h =>
      cases hCtx with
      | hdl Θ Γ rest Θ' h τ₁ τ₂ t' t1 t2 tk ē qs rs sig
          hSig hName hSigPs hLen hNodup hIn hT1 hT2 hTk hPnTk hEffBody hRetBody hRest =>
        have hBoundHandlers : (EvalCtx.boundHandlers (.frame (.handle h) rest)) = (EvalCtx.boundHandlers rest ++ [h.eff]) := by simp [EvalCtx.boundHandlers]
        simp [hBoundVars, hBoundHandlers] at hM
        have hSub : TypedC F D h.eff.params Γ (EvalCtx.fill rest M) t' (h.eff :: ē) := ih h.eff.params Γ t' (h.eff :: ē) hRest hM
        exact TypedC.handle (F := F) (D := D) Θ Γ (EvalCtx.fill rest M) h τ₂ t' t1 t2 tk ē qs rs sig hSig hName hSigPs hLen hNodup hIn hT1 hT2 hTk hPnTk hEffBody hRetBody hSub
  | ans a rest ih =>
    have hBoundHandlers : (EvalCtx.boundHandlers (.ans a rest)) = (EvalCtx.boundHandlers rest) := match a with
      | .letA t m => by simp [EvalCtx.boundHandlers]
      | .selA p q l => by simp [EvalCtx.boundHandlers]
    cases a with
    | letA t m =>
      cases hCtx with
      | letR Θ Γ rest Θ' m t _ _ _ hRest hm =>
        have hBoundVars : (EvalCtx.boundVariables (.ans (.letA t m) rest)) = (EvalCtx.boundVariables rest ++ [t]) := by simp [EvalCtx.boundVariables]
        simp [hBoundVars, hBoundHandlers] at hM
        have hSub : TypedC F D Θ (t :: Γ) (EvalCtx.fill rest M) τ₂ ē := ih Θ (t :: Γ) τ₂ ē hRest hM
        exact TypedC.letIn (F := F) (D := D) Θ Γ t τ₂ m (EvalCtx.fill rest M) ē hm hSub
    | selA p q l =>
        cases hCtx with
        | selA Θ Γ rest Θ' p q l _ _ _ hp hq hRest =>
          have hBoundVars : (EvalCtx.boundVariables (.ans (.selA p q l) rest)) = (EvalCtx.boundVariables rest) := by simp [EvalCtx.boundVariables]
          simp [hBoundVars, hBoundHandlers] at hM
          have hSub : TypedC F D Θ Γ (EvalCtx.fill rest M) τ₂ ē := ih Θ Γ τ₂ ē hRest hM
          exact TypedC.sel (F := F) (D := D) Θ Γ p q l (EvalCtx.fill rest M) τ₂ ē hp hq hSub

-- lem_effectsToContexts (Effects to Contexts)
-- If Θ ; Γ ⊢ ℰ[M] : τ | ē, then there exists θ',τ' such that
--   Θ ; Γ ⊢ ℰ : Θ' | τ' → τ | ē   and   Θ' ; bv(ℰ) ++ Γ ⊢ M : τ' | bh(ℰ) ++ ē.
theorem lem_effectsToContexts
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (ctx : EvalCtx) (M : Choreo) (τ : Ty) (ē : List Effect)
    (hM : TypedC F D Θ Γ (ctx.fill M) τ ē) :
    ∃ (Θ' : PCtx) (τ' : Ty),
      TypedEC F D Θ Γ ctx Θ' τ' τ ē ∧
      TypedC F D Θ' (ctx.boundVariables ++ Γ) M τ' (ē ++ ctx.boundHandlers) := by
    -- Proof: Structural induction on ctx. Each case looks like:
    -- 1. Using the inversion of the typing judgment.
    -- 2. Applying the induction hypothesis to the sub-ctx.
    -- 3. Use the context typing rules to construct the TypedEC for the whole ctx.
    -- 4. Use the definitions for bound variables and handlers to show the typing for M.
  induction ctx with
  | nil =>
      simp [EvalCtx.fill, EvalCtx.boundVariables, EvalCtx.boundHandlers] at hM ⊢
      exact ⟨Θ, τ, TypedEC.empty Θ Γ τ ē, hM⟩
  | frame f rest ih =>
      match f with
      | .appL m₂ => sorry
      | .appR v  => sorry
      | .ite mt me => sorry
      | .letL t m₂ => sorry
      | .handle h => sorry
  | ans a rest ih =>
      match a with
      | .letA t m => sorry
      | .selA p q l => sorry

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

-- lem_preservationSmall (Small Step Preservation)
-- If Θ ; Γ ⊢ M : τ | ē  and  F D ⊢ M ↦^lbl M',
-- then Θ ; Γ ⊢ M' : τ | ē.
theorem lem_preservationSmall
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (M M' : Choreo) (τ : Ty) (ē : List Effect) (lbl : CLabel)
    (hM  : TypedC F D Θ Γ M τ ē)
    (hRed : ChoreoRed D Γ M lbl M') :
    TypedC F D Θ Γ M' τ ē := by
    -- Proof: By induction on the reduction step.
  induction hRed with
  | com p q c => cases hM with
    | app Θ Γ m1 m2 t t' ps ē hm1 hm2 =>
      cases hm2 with
      | const _ _ c _ α _ _ =>
        cases hm1 with
        | com _ _ _ q α _ hq =>
          exact .const Θ Γ c q α [] hq
        | sub _ _ _ _ _ _ _ _ _ _ => sorry
      | sub _ _ _ _ _ _ _ _ _ _ => sorry
    | sub _ _ _ _ _ _ _ _ _ _ => sorry
  | select p q l m => cases hM with
    | sel _ _ _ _ _ _ t ē hp hq hm => exact hm
    | sub _ _ _ _ _ _ _ _ _ _ => sorry
  | app t m1 m2 => cases hM with
    | app _ _ _ _ t' _ ps _ hm1 hm2 =>
      cases hm1 with
      | abs _ _ t _ _ _ _ hBody hPn =>
        -- TODO: beta reduction preservation; abs now produces [] effects so ē = [] here
        sorry
      | sub _ _ _ _ _ _ _ _ _ _ => sorry
    | sub _ _ _ _ _ _ _ _ _ _ => sorry
  | letVal ty v m => cases hM with
    | letIn _ _ _ _ _ _ _ hv hm =>
      exact lem_varSub_choreo F D Θ Γ m v τ ty ē ē hm hv
    | sub _ _ _ _ _ _ _ _ _ _ => sorry
  | ifTrue => cases hM with
    | ite _ _ _ _ _ p t ē hp hm hmt hme => exact hmt
    | sub _ _ _ _ _ _ _ _ _ _ => sorry
  | ifFalse => cases hM with
    | ite _ _ _ _ _ p t ē hp hm hmt hme => exact hme
    | sub _ _ _ _ _ _ _ _ _ _ => sorry
  | def_ f ps qs t ē body hDef hLen hNodup => cases hM with
    | call _ _ _ _ qs t ē body hDef hLen hNodup =>
      -- TODO: well-typedness of definitions D needs to be added.
      -- For now we simply assume the body of f is well-typed with the appropriate type.
      have hBody : TypedC F D Θ Γ body t ē := by sorry
      -- TODO: Define a suitable lem_procs_sub.
      have hBodySub : TypedC F D Θ Γ (substPNamesChoreo qs ps body) (substPNamesTy qs ps t) (substPNamesEffRow qs ps ē) := by sorry
      sorry
    | sub _ _ _ _ _ _ _ _ _ _ => sorry
  | handle ps ctx h v hStep hNoBoundHdl => cases hM with
    | handle _ Γ _ h _ t' t1 t2 tk ē qs rs sig hSig hName hSigPs hLen hNodup hIn hT1 hT2 hTk hPn hEff hRet hm =>
      have hv : TypedC F D Θ Γ (.val v) t1 ē := by sorry
      let k := (Val.lam h.retVarTy (((shiftEvalCtx 0 1 ctx).fill (Choreo.val (Val.var ctx.depth))).handle h))
      have hk : TypedC F D Θ (t1 :: Γ) (.val k) tk ē := by sorry
      have hkSub := lem_varSub_choreo F D Θ (t1 :: Γ) h.effBody k τ tk ē ē hEff hk
      exact lem_varSub_choreo F D Θ Γ (substChoreo 0 k h.effBody) v τ t1 ē ē hkSub hv
    | sub _ _ _ _ _ _ _ _ _ _ => sorry
  | return_ ps h v => cases hM with
    | handle _ Γ _ h _ t' t1 t2 tk ē qs rs sig hSig hName hSigPs hLen hNodup hIn hT1 hT2 hTk hPn hEff hRet hm =>
      have hv : TypedC F D Θ Γ (.val v) t' (h.eff :: ē) := lem_pctx_extend F D h.eff.params Θ Γ (.val v) t' (h.eff :: ē) hm hIn
      exact lem_varSub_choreo F D Θ Γ h.retBody v τ t' ē (h.eff :: ē) hRet hv
    | sub _ _ _ _ _ _ _ _ _ _ => sorry
  | commute f a m =>
    -- TODO: case work on all possible commuting redexes.
    -- match f, a with
    sorry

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
  cases hStep <;> sorry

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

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
  | arrow t1 ps ē t2 ih1 ih2 => exact TySub.arrow t1 t2 t1 t2 ps ps ē ē ih1 ih2 (Finset.Subset.refl _) (List.Subset.refl _)

-- ─── TySub transitivity ───────────────────────────────────────────────────────

def Ty.depth : Ty → Nat
  | .baseat _ _ => 0
  | .arrow t1 _ _ t2 => 1 + t1.depth + t2.depth

theorem TySub.trans : ∀ (t₁ t₂ t₃ : Ty), TySub t₁ t₂ → TySub t₂ t₃ → TySub t₁ t₃ := by
  suffices h : ∀ n (t₁ t₂ t₃ : Ty), t₁.depth + t₂.depth + t₃.depth ≤ n →
      TySub t₁ t₂ → TySub t₂ t₃ → TySub t₁ t₃ from
    fun t₁ t₂ t₃ h12 h23 => h _ t₁ t₂ t₃ (Nat.le_refl _) h12 h23
  intro n
  induction n with
  | zero =>
    intro t₁ t₂ t₃ hd h12 _
    cases h12 with
    | baseat => assumption
    | arrow => simp [Ty.depth] at hd
  | succ n ih =>
    intro t₁ t₂ t₃ hd h12 h23
    cases h12 with
    | baseat => exact h23
    | arrow t1 t1' t2 t2' ps12 ps12' e12 e12' hd12 ho12 hps12 he12 =>
      cases h23 with
      | arrow _ _ t3 t3' _ ps3 _ e3 hd23 ho23 hps23 he23 =>
        have hd1 : t3.depth + t2.depth + t1.depth ≤ n := by simp [Ty.depth] at hd; omega
        have hd2 : t1'.depth + t2'.depth + t3'.depth ≤ n := by simp [Ty.depth] at hd; omega
        exact .arrow t1 t1' t3 t3' ps12 ps3 e12 e3
          (ih t3 t2 t1 hd1 hd23 hd12)
          (ih t1' t2' t3' hd2 ho12 ho23)
          (Finset.Subset.trans hps12 hps23)
          (List.Subset.trans he12 he23)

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
      h.eff.params.toFinset ⊆ Θ →
      h.effVarTy = substPNamesTy qs h.eff.params sig.argType →
      h.contVarTy = .arrow (substPNamesTy qs h.eff.params sig.retType) rs ē τ₂ →
      pnTy h.contVarTy = h.eff.params.toFinset →
      EvalCtx.pn Γ rest ⊆ h.eff.params.toFinset →
      TypedC F D Θ (h.contVarTy :: h.effVarTy :: Γ) h.effBody τ₂ ē →
      TypedC F D Θ (h.retVarTy :: Γ) h.retBody τ₂ ē →
      TypedEC F D h.eff.params.toFinset Γ rest Θ' τ₁ h.retVarTy ē' (h.eff :: ē) →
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

def normalForm (F : List CEffSig) (D : List CProcDef) (Γ : TyCtx) (M : Choreo) : Prop :=
  ∀ (ctx: EvalCtx) (Δ: Choreo),
    M = ctx.fill Δ →
    -- Δ is not a (commute) or (app) redex
    ¬ (∃ M', ChoreoRed F D Γ Δ .norm M')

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

def redexAt (F: List CEffSig) (D: List CProcDef) (Γ : TyCtx) (Δ : Choreo) (p : PName) : Prop :=
  ∃ (Δ' : Choreo), ChoreoNormRed F D Γ Δ Δ'
  ∨ ∃ (Δ' : Choreo) (ps: Finset PName), ChoreoRed F D Γ Δ (.parts ps) Δ' ∧ p ∈ ps
  ∨ ∃ (q: PName) (M: Choreo), Δ = .app (.val (.com q p)) M                -- Might not need this case; could be deleted later
  ∨ ∃ (M M1 M2: Choreo), Δ = .ite M M1 M2 ∧ p ∈ (pnChoreo Γ M1 ∪ pnChoreo Γ M2) \ pnChoreo Γ M
  ∨ ∃ (M: Choreo) (H: CHandler), Δ = .handle M H ∧ p ∈ pnCHandler Γ H \ pnChoreo Γ M


-- ─── Lemmas and Theorems ─────────────────────────────────────────────────────

-- lem_pn_subset_pn_sub (Mentioned Processes of a Subtype)
-- If τ' <: τ, then pn(τ') ⊆ pn(τ).

theorem lem_pn_subset_ty_sub
    (t1 t2 : Ty) (hSub : TySub t1 t2) :
    pnTy t1 ⊆ pnTy t2 := by
  induction hSub with
  | baseat α p => simp [pnTy]
  | arrow t1 t1' t2 t2' ps ps' e1 e2 h12 h12' hps he ih12 ih12' => exact hps

-- lem_pn_subset_val (Mentioned Processes of a Value)
-- If V is a value and Θ ; Γ ⊢ V : τ | ē, then pn(V) ⊆ pnTy τ.
theorem lem_pn_subset_val
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (V : Val) (τ : Ty) (ē : List Effect)
    (hV : TypedC F D Θ Γ (.val V) τ ē) :
          pnVal Γ V ⊆ pnTy τ := by
  generalize h' : (Choreo.val V) = M at hV
  induction hV with
  | com Θ Γ p q α hp hq => simp [pnTy]; aesop
  | const Θ Γ c p α hp => simp [pnTy]; aesop
  | abs Θ Γ t t' ps ē body hBody hPn hPnTy ihBody =>
    rw [Choreo.val.injEq] at h'
    rw [h']
    simp [pnTy] at hPnTy
    simp [pnTy, hPnTy]
  | raise Θ Γ ps qs t1 t2 sig eff
      hSig hPs hName hSigPs hEffPs hLen hNodup ht1 ht2 =>
    rw [Choreo.val.injEq] at h'
    rw [h']
    simp [pnTy, pnVal, pnEffRow]
    sorry
  | var Θ Γ x t hLookup hPn =>
    rw [Choreo.val.injEq] at h'
    rw [h']
    simp [pnVal, hLookup]
  | sub Θ Γ m t1 t2 ē1 ē2 hInner hTyPn hEffPn hTySub hEffSub ihInner =>
    exact Finset.Subset.trans (ihInner h') (lem_pn_subset_ty_sub t1 t2 hTySub)
  | _ => cases h'


-- Note: The following theorem is false because of subtyping.
-- We will decide later whether to fix the theorem statement or the typing rules.

-- lem_pn_subset_choreo (Mentioned Processes of a Choreography)
-- If Θ ; Γ ⊢ M : τ | ē, then pn(type(M)) ⊆ pn(M).
theorem lem_pn_subset_choreo
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (M : Choreo) (τ : Ty) (ē : List Effect)
    (hM : TypedC F D Θ Γ M τ ē)
    (hNoSub: ¬ ∃τ' ē', TypedC F D Θ Γ M τ' ē' ∧ τ' ≠ τ ∧ TySub τ' τ) :
    pnTy τ ⊆ pnChoreo Γ M := by
  induction hM with
  | com Θ Γ p q α hp hq =>
    simp [pnChoreo, pnVal, pnTy, pnEffRow]; aesop
  | sel Θ Γ p q l m t ē hp hq hm ihm =>
    simp only [pnChoreo]
    have hNoSub' : ¬∃ τ' ē', TypedC F D Θ Γ m τ' ē' ∧ τ' ≠ t ∧ TySub τ' t := by
      intro hSub
      rcases hSub with ⟨τ', ē', ⟨hTyped, hNeq, hTySub⟩⟩
      have hSel := TypedC.sel (F := F) (D := D) Θ Γ p q l m τ' ē' hp hq hTyped
      exact hNoSub ⟨τ', ē', by simp [hNeq, hTySub, hSel]⟩
    exact (ihm hNoSub').trans Finset.subset_union_right
  | var Θ Γ x t hLookup hPn =>
    simp [pnChoreo, pnVal, hLookup]
  | const Θ Γ c p α hp =>
    simp [pnChoreo, pnVal, pnTy]
  | abs Θ Γ t t' ps ē body hPn hBody ihBody =>
    simp only [pnChoreo, pnVal, pnTy]
    sorry
  | app Θ Γ m1 m2 t t' ps ē hm1 hm2 ihm1 ihm2 => sorry
  | ite Θ Γ m m1 m2 p t ē hp hm hm1 hm2 ihm ihm1 ihm2 => sorry
  | letIn Θ Γ t1 t2 m1 m2 ē hm1 hm2 ihm1 ihm2 => sorry
  | call Θ Γ f ps qs t ē body hDef hLen hNodup => sorry
  | handle Θ Γ m h t ē qs rs sig
      hSig hName hSigPs hLen hNodup hT1 hTk hTkPn hPn hEff hRet hm ihEff ihRet ihm => sorry
  | raise Θ Γ ps qs t1 t2 sig eff
      hSig hPs hName hSigPs hEffPs hLen hNodup ht1 ht2 =>
    simp [pnChoreo, pnVal, pnTy, pnEff]
    sorry
  | sub Θ Γ m t1 t2 ē1 ē2 hInner hTyPn hEffPn hTySub hEffSub ihInner =>
    by_cases hEq : t1 = t2
    · rw [hEq] at ihInner
      exact ihInner hNoSub
    · have hContra : ∃ τ' ē', TypedC F D Θ Γ m τ' ē' ∧ τ' ≠ t2 ∧ TySub τ' t2 := by
        exists t1, ē1
      contradiction

theorem lem_equiv_pn_shift_val
    (Γ : TyCtx) (V : Val) (c d: ℕ) :
    pnChoreo Γ (shiftChoreo c d (.val V)) = pnVal Γ (shiftVal c d V) := by
  cases V <;> simp_all [shiftChoreo, shiftVal, pnChoreo, pnVal]

mutual

theorem lem_weakening_pn_choreo
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ Δ Γ' : TyCtx) (M : Choreo) :
    pnChoreo (Γ' ++ Γ) M = pnChoreo (Γ' ++ Δ ++ Γ) (shiftChoreo Γ'.length Δ.length M) := by
  cases M with
  | val V => exact lem_weakening_pn_val F D Θ Γ Δ Γ' V
  | app m1 m2 =>
    have hPnM1 := lem_weakening_pn_choreo F D Θ Γ Δ Γ' m1
    have hPnM2 := lem_weakening_pn_choreo F D Θ Γ Δ Γ' m2
    simp only [shiftChoreo, pnChoreo, hPnM1, hPnM2]
  | ite m m1 m2 =>
    have hPnM := lem_weakening_pn_choreo F D Θ Γ Δ Γ' m
    have hPnM1 := lem_weakening_pn_choreo F D Θ Γ Δ Γ' m1
    have hPnM2 := lem_weakening_pn_choreo F D Θ Γ Δ Γ' m2
    simp only [shiftChoreo, pnChoreo, hPnM, hPnM1, hPnM2]
  | letIn t m1 m2 =>
    have hPnM1 := lem_weakening_pn_choreo F D Θ Γ Δ Γ' m1
    have hPnM2 := lem_weakening_pn_choreo F D Θ Γ Δ (t :: Γ') m2
    simp at hPnM2
    simp [shiftChoreo, pnChoreo, hPnM1, hPnM2]
  | select p q l m =>
    have hPnM := lem_weakening_pn_choreo F D Θ Γ Δ Γ' m
    simp only [shiftChoreo, pnChoreo, hPnM]
  | handle m h =>
    cases h with
    | mk eff effVarTy contVarTy effBody retVarTy retBody =>
      have hPnM := lem_weakening_pn_choreo F D Θ Γ Δ Γ' m
      have hPnEffBody := lem_weakening_pn_choreo F D Θ Γ Δ (contVarTy :: effVarTy :: Γ') effBody
      have hPnRetBody := lem_weakening_pn_choreo F D Θ Γ Δ (retVarTy :: Γ') retBody
      simp at hPnEffBody hPnRetBody
      simp [pnChoreo, pnCHandler, shiftChoreo, shiftCHandler, hPnM, hPnEffBody, hPnRetBody]
  | call f ps => simp [shiftChoreo, pnChoreo]

theorem lem_weakening_pn_val
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ Δ Γ' : TyCtx) (V : Val) :
    pnVal (Γ' ++ Γ) V = pnVal (Γ' ++ Δ ++ Γ) (shiftVal Γ'.length Δ.length V) := by
  cases V with
  | const c p => simp [pnVal, shiftVal]
  | com p q => simp [pnVal, shiftVal]
  | raise eff => simp [pnVal, shiftVal]
  | lam t m =>
    have hPnM := lem_weakening_pn_choreo F D Θ Γ Δ (t :: Γ') m
    simp at hPnM
    simp [pnVal, shiftVal, hPnM]
  | var x =>
    simp [pnVal, shiftVal]
    by_cases hLen : x < Γ'.length
    · simp [hLen]
      rw [List.getElem?_append_left hLen]
      rw [List.getElem?_append_left hLen]
    · simp [hLen]
      rw [List.getElem?_append, if_neg hLen]
      have hKey : (Γ' ++ (Δ ++ Γ))[x + List.length Δ]? = Γ[x - List.length Γ']? := by
        rw [List.getElem?_append, if_neg (by omega), List.getElem?_append, if_neg (by omega)]
        congr 1; omega
      simp only [hKey]

end

theorem lem_weakening_general
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ Δ Γ' : TyCtx) (M : Choreo) (τ : Ty) (ē : List Effect)
    (h : TypedC F D Θ (Γ' ++ Γ) M τ ē) :
    TypedC F D Θ (Γ' ++ Δ ++ Γ) (shiftChoreo Γ'.length Δ.length M) τ ē := by
  generalize hΓ : (Γ' ++ Γ) = Γ'' at h
  induction h generalizing Γ' with
  | com Θ _ p q α hp hq =>
    simp only [shiftChoreo, shiftVal]
    exact TypedC.com Θ (Γ' ++ Δ ++ Γ) p q α hp hq
  | sel Θ _ p q l m τ ē hp hq hm ihm =>
    simp only [shiftChoreo]
    exact TypedC.sel Θ (Γ' ++ Δ ++ Γ) p q l (shiftChoreo Γ'.length Δ.length m) τ ē hp hq (ihm Γ' hΓ)
  | var Θ Γ'' x t' hLookup hPn =>
    simp only [shiftChoreo, shiftVal]
    by_cases hLen : x < List.length Γ'
    · simp only [hLen]
      have hLookup' : (Γ' ++ Δ ++ Γ)[x]? = some t' := by
        rw [← hΓ] at hLookup
        rw [List.getElem?_append_left hLen] at hLookup
        rw [List.getElem?_append_left (show x < (Γ' ++ Δ).length from by simp [List.length_append]; omega)]
        rw [List.getElem?_append_left hLen]
        exact hLookup
      exact TypedC.var Θ (Γ' ++ Δ ++ Γ) x t' hLookup' hPn
    · simp only [hLen]
      have hLookup' : (Γ' ++ Δ ++ Γ)[x + Δ.length]? = some t' := by
        rw [← hΓ] at hLookup
        simp only [List.getElem?_append, if_neg hLen] at hLookup
        simp only [List.getElem?_append, List.length_append,
          show ¬ x + Δ.length < Γ'.length + Δ.length from by omega, ↓reduceIte]
        rw [show x + Δ.length - (Γ'.length + Δ.length) = x - Γ'.length from by omega]
        exact hLookup
      exact TypedC.var Θ (Γ' ++ Δ ++ Γ) (x + Δ.length) t' hLookup' hPn
  | const Θ _ c p α hp =>
    simp only [shiftChoreo, shiftVal]
    exact TypedC.const Θ (Γ' ++ Δ ++ Γ) c p α hp
  | abs Θ Γ'' t1 t2 ps ē body hBody hPnT hPn ihBody =>
    simp only [shiftChoreo, shiftVal]
    have hPn' : pnTy (t1.arrow ps ē t2) = pnVal (Γ' ++ Δ ++ Γ) (Val.lam t1 (shiftChoreo (Γ'.length + 1) Δ.length body)) := by
      rw [hPn, ←hΓ]
      rw [←hΓ] at hBody
      have hPnBody := lem_weakening_pn_choreo F D Θ Γ Δ (t1 :: Γ') body
      simp at hPnBody
      simp [pnVal, hPnBody]
    exact TypedC.abs Θ (Γ' ++ Δ ++ Γ) t1 t2 ps ē (shiftChoreo (Γ'.length + 1) Δ.length body) (ihBody (t1 :: Γ') (by simp [hΓ])) hPnT hPn'
  | app Θ Γ'' m1 m2 t1 t2 ps ē hm1 hm2 ihm1 ihm2 =>
    simp only [shiftChoreo]
    exact TypedC.app Θ (Γ' ++ Δ ++ Γ) (shiftChoreo Γ'.length Δ.length m1) (shiftChoreo Γ'.length Δ.length m2) t1 t2 ps ē (ihm1 Γ' hΓ) (ihm2 Γ' hΓ)
  | ite Θ Γ'' m m1 m2 p t ē hp hm hm1 hm2 ihm ihm1 ihm2 =>
    simp only [shiftChoreo]
    exact TypedC.ite Θ (Γ' ++ Δ ++ Γ) (shiftChoreo Γ'.length Δ.length m) (shiftChoreo Γ'.length Δ.length m1) (shiftChoreo Γ'.length Δ.length m2) p t ē hp (ihm Γ' hΓ) (ihm1 Γ' hΓ) (ihm2 Γ' hΓ)
  | letIn Θ Γ'' t1 t2 m1 m2 ē hpn hm1 hm2 ihm1 ihm2 =>
    simp only [shiftChoreo]
    exact TypedC.letIn Θ (Γ' ++ Δ ++ Γ) t1 t2 (shiftChoreo Γ'.length Δ.length m1) (shiftChoreo (Γ'.length + 1) Δ.length m2) ē hpn (ihm1 Γ' hΓ) (ihm2 (t1 :: Γ') (by simp [hΓ]))
  | call Θ Γ'' f ps qs t ē body hDef hLen hNodup hPn =>
    simp only [shiftChoreo]
    exact TypedC.call Θ (Γ' ++ Δ ++ Γ) f ps qs t ē body hDef hLen hNodup hPn
  | handle Θ Γ'' m h t ē qs rs sig
      hSig hName hSigPs hLen hNodup hT1 hTk hTkPn hPn hEff hRet hm ihEff ihRet ihm =>
    simp only [shiftChoreo]
    cases h with
    | mk eff tx tk body_eff tr body_ret =>
      exact TypedC.handle Θ (Γ' ++ Δ ++ Γ) (shiftChoreo Γ'.length Δ.length m)
        (shiftCHandler Γ'.length Δ.length (.mk _ _ _ _ _ _))
        t ē qs rs sig hSig hName hSigPs hLen hNodup hT1 hTk hTkPn hPn
        (ihEff (tk :: tx :: Γ') (by simp [hΓ, CHandler.contVarTy, CHandler.effVarTy]))
        (ihRet (tr :: Γ') (by simp [hΓ, CHandler.retVarTy])) (ihm Γ' hΓ)
  | raise Θ Γ'' ps qs t1 t2 sig eff
      hSig hPs hName hSigPs hEffPs hLen hNodup ht1 ht2 =>
    simp only [shiftChoreo]
    exact TypedC.raise Θ (Γ' ++ Δ ++ Γ) ps qs t1 t2 sig eff hSig hPs hName hSigPs hEffPs hLen hNodup ht1 ht2
  | sub Θ Γ'' m t1 t2 ē1 ē2 hInner hTyPn hEffPn hTySub hEffSub ihInner =>
    exact TypedC.sub Θ (Γ' ++ Δ ++ Γ) _ t1 t2 ē1 ē2 (ihInner Γ' hΓ) hTyPn hEffPn hTySub hEffSub

theorem lem_weakening_choreo
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ Γ' : TyCtx) (M : Choreo) (τ : Ty) (ē : List Effect)
    (h : TypedC F D Θ Γ M τ ē) :
    TypedC F D Θ (Γ' ++ Γ) (shiftChoreo 0 Γ'.length M) τ ē := by
  exact lem_weakening_general F D Θ Γ Γ' [] M τ ē (by simp; exact h)


theorem lem_weakening_val
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ Γ' : TyCtx) (V : Val) (τ : Ty) (ē : List Effect)
    (h : TypedC F D Θ Γ (.val V) τ ē) :
    TypedC F D Θ (Γ' ++ Γ) (.val (shiftVal 0 Γ'.length V)) τ ē := by
  have hChoreo := lem_weakening_choreo F D Θ Γ Γ' (.val V) τ ē h
  simp [shiftChoreo] at hChoreo
  exact hChoreo

theorem lem_weakening_ctx_pn
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ Δ Γ' : TyCtx) (ctx : EvalCtx) (Θ' : PCtx) (τ₁ τ₂ : Ty) (ē₁ ē₂ : List Effect)
    (h : TypedEC F D Θ (Γ' ++ Γ) ctx Θ' τ₁ τ₂ ē₁ ē₂) :
    EvalCtx.pn (Γ' ++ Γ) ctx = EvalCtx.pn (Γ' ++ Δ ++ Γ) (shiftEvalCtx Γ'.length Δ.length ctx) := by
  generalize hΓ : (Γ' ++ Γ) = Γ'' at h
  induction h generalizing Γ' with
  | empty Θ Γ'' τ ē => simp [shiftEvalCtx, EvalCtx.pn]
  | appL Θ Γ'' rest Θ' m₂ ps τ₁ τ₂ τ₃ ē ē' hEC hC ihRest =>
    rw [←hΓ] at hC
    simp [shiftEvalCtx, EvalCtx.pn, ihRest Γ' hΓ, shiftFrame, Frame.pn]
    rw [←hΓ]
    simp [lem_weakening_pn_choreo F D Θ Γ Δ Γ' m₂]
  | appR Θ Γ'' rest Θ' v ps τ₁ τ₂ τ₃ ē ē' hEC hC ihRest =>
    rw [←hΓ] at hC
    simp [shiftEvalCtx, EvalCtx.pn, ihRest Γ' hΓ, shiftFrame, Frame.pn]
    rw [←hΓ]
    have hPnVal := lem_weakening_pn_val F D Θ Γ Δ Γ' v
    simp [hPnVal]
  | ite Θ Γ'' rest Θ' p ps mt me τ₁ τ₂ ē ē' hp hEC hmt hme ihRest =>
    rw [←hΓ] at hmt hme
    have hPnMt := lem_weakening_pn_choreo F D Θ Γ Δ Γ' mt
    have hPnMe := lem_weakening_pn_choreo F D Θ Γ Δ Γ' me
    simp at hPnMt hPnMe
    rw [hΓ] at hPnMt hPnMe
    simp [Frame.pn, EvalCtx.pn, shiftEvalCtx, shiftFrame, hPnMt, hPnMe, ihRest Γ' hΓ]
  | letL Θ Γ'' rest Θ' m₂ ps t τ₁ τ₂ ē ē' hpn hEC hm₂ ihRest =>
    rw [←hΓ] at hm₂
    have hPnChoreo := lem_weakening_pn_choreo F D Θ Γ Δ (t :: Γ') m₂
    simp at hPnChoreo
    rw [hΓ] at hPnChoreo
    simp [Frame.pn, EvalCtx.pn, shiftEvalCtx, shiftFrame, hPnChoreo, ihRest Γ' hΓ]
  | letR Θ Γ'' rest Θ' m t τ₁ τ₂ ē ē' hpn hEC hm ihRest =>
    rw [←hΓ] at hm
    have hPnChoreo := lem_weakening_pn_choreo F D Θ Γ Δ Γ' m
    simp at hPnChoreo
    rw [hΓ] at hPnChoreo
    simp [AnsCtx.pn, EvalCtx.pn, shiftEvalCtx, shiftAnsCtx, hPnChoreo, AnsCtx.binders, AnsCtx.binderCount, ihRest (t :: Γ') (by simp [hΓ])]
  | selA Θ Γ'' rest Θ' p q l τ₁ τ₂ ē ē' hp hq hEC ihRest =>
    simp [AnsCtx.pn, EvalCtx.pn, shiftEvalCtx, shiftAnsCtx, AnsCtx.binders, AnsCtx.binderCount, ihRest Γ' hΓ]
  | hdl Θ Γ'' rest Θ' h τ₁ τ₂ ē ē' qs rs sig
      hSig hName hSigPs hLen hNodup hIn hT1 hTk hTkPn hPn hEff hRet hEC ihRest =>
    rw [←hΓ] at hEff hRet
    cases h with
    | mk eff tx tk body_eff tr body_ret =>
      have hPnBodyEff := lem_weakening_pn_choreo F D Θ Γ Δ (tk :: tx :: Γ') body_eff
      have hPnBodyRet := lem_weakening_pn_choreo F D Θ Γ Δ (tr :: Γ') body_ret
      simp at hPnBodyEff hPnBodyRet
      rw [hΓ] at hPnBodyEff hPnBodyRet
      simp [Frame.pn, EvalCtx.pn, shiftEvalCtx, shiftFrame,
        shiftCHandler, pnCHandler, hPnBodyEff, hPnBodyRet, ihRest Γ' hΓ]
  | sub Θ Γ'' rest Θ' t1 t2 t1' t2' ē1 ē2 ē1' ē2' hPnT1 hPnT2 hPnEff1 hPnEff2 hT1Sub hT2Sub hEff1Sub hEff2Sub hRest ihRest =>
    exact ihRest Γ' hΓ

theorem lem_weakening_ctx_general
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ Δ Γ' : TyCtx) (ctx : EvalCtx) (Θ' : PCtx) (τ₁ τ₂ : Ty) (ē₁ ē₂ : List Effect)
    (h : TypedEC F D Θ (Γ' ++ Γ) ctx Θ' τ₁ τ₂ ē₁ ē₂) :
    TypedEC F D Θ (Γ' ++ Δ ++ Γ) (shiftEvalCtx Γ'.length Δ.length ctx) Θ' τ₁ τ₂ ē₁ ē₂ := by
  generalize hΓ : (Γ' ++ Γ) = Γ'' at h
  induction h generalizing Γ' with
  | empty Θ Γ'' τ ē => exact TypedEC.empty Θ (Γ' ++ Δ ++ Γ) τ ē
  | appL Θ Γ'' rest Θ' m₂ ps τ₁ τ₂ τ₃ ē ē' hEC hC ihRest =>
    rw [←hΓ] at hC
    exact TypedEC.appL Θ (Γ' ++ Δ ++ Γ) _ Θ' _ ps τ₁ τ₂ τ₃ ē ē'
      (ihRest Γ' hΓ)
      (lem_weakening_general F D Θ Γ Δ Γ' m₂ τ₂ ē hC)
  | appR Θ Γ'' rest Θ' v ps τ₁ τ₂ τ₃ ē ē' hEC hC ihRest =>
    rw [←hΓ] at hC
    exact TypedEC.appR Θ (Γ' ++ Δ ++ Γ) _ Θ' _ ps τ₁ τ₂ τ₃ ē ē'
      (ihRest Γ' hΓ)
      (lem_weakening_general F D Θ Γ Δ Γ' (.val v) _ [] hC)
  | ite Θ Γ'' rest Θ' p ps mt me τ₁ τ₂ ē ē' hp hEC hmt hme ihRest =>
    rw [←hΓ] at hmt hme
    exact TypedEC.ite Θ (Γ' ++ Δ ++ Γ) _ Θ' p ps _ _ τ₁ τ₂ ē ē' hp
      (ihRest Γ' hΓ)
      (lem_weakening_general F D Θ Γ Δ Γ' mt τ₂ ē hmt)
      (lem_weakening_general F D Θ Γ Δ Γ' me τ₂ ē hme)
  | letL Θ Γ'' rest Θ' m₂ ps t τ₁ τ₂ ē ē' hpn hEC hm₂ ihRest =>
    rw [←hΓ] at hm₂
    exact TypedEC.letL Θ (Γ' ++ Δ ++ Γ) _ Θ' _ ps t τ₁ τ₂ ē ē' hpn
      (ihRest Γ' hΓ)
      (lem_weakening_general F D Θ Γ Δ (t :: Γ') m₂ τ₂ ē hm₂)
  | letR Θ Γ'' rest Θ' m t τ₁ τ₂ ē ē' hpn hEC hm ihRest =>
    rw [←hΓ] at hm
    exact TypedEC.letR Θ (Γ' ++ Δ ++ Γ) _ Θ' _ t τ₁ τ₂ ē ē' hpn
      (ihRest (t :: Γ') (by simp [hΓ]))
      (lem_weakening_general F D Θ Γ Δ Γ' m t ē hm)
  | selA Θ Γ'' rest Θ' p q l τ₁ τ₂ ē ē' hp hq hEC ihRest =>
    exact TypedEC.selA Θ (Γ' ++ Δ ++ Γ) _ Θ' p q l τ₁ τ₂ ē ē' hp hq (ihRest Γ' hΓ)
  | hdl Θ Γ'' rest Θ' h τ₁ τ₂ ē ē' qs rs sig
      hSig hName hSigPs hLen hNodup hIn hT1 hTk hTkPn hPn hEff hRet hEC ihRest =>
    rw [←hΓ] at hEff hRet
    cases h with
    | mk eff tx tk body_eff tr body_ret =>
      refine TypedEC.hdl Θ (Γ' ++ Δ ++ Γ) _ Θ'
        (CHandler.mk eff tx tk (shiftChoreo (Γ'.length + 2) Δ.length body_eff)
          tr (shiftChoreo (Γ'.length + 1) Δ.length body_ret))
        τ₁ τ₂ ē ē' qs rs sig
        hSig hName hSigPs hLen hNodup hIn hT1 hTk hTkPn ?hPn'
        (lem_weakening_general F D Θ Γ Δ (tk :: tx :: Γ') body_eff τ₂ ē hEff)
        (lem_weakening_general F D Θ Γ Δ (tr :: Γ') body_ret τ₂ ē hRet)
        (ihRest Γ' hΓ)
      case hPn' =>
        have hlem : EvalCtx.pn (Γ' ++ Γ) rest = EvalCtx.pn (Γ' ++ Δ ++ Γ) (shiftEvalCtx (List.length Γ') (List.length Δ) rest) := by
          rw [←hΓ] at hEC
          simp [CHandler.eff, CHandler.retVarTy] at hEC
          exact lem_weakening_ctx_pn F D _ Γ Δ Γ' rest Θ' _ _ _ _ hEC
        rw [←hlem, hΓ]
        simp [CHandler.eff]
        simp [CHandler.eff] at hPn
        exact hPn
  | sub Θ Γ'' ℰ Θ' τ₁ τ₂ τ₁' τ₂' ē₁ ē₂ ē₁' ē₂' h1 h2 h3 h4 h5 h6 h7 h8 hEC ihEC =>
    exact TypedEC.sub Θ (Γ' ++ Δ ++ Γ) _ Θ' τ₁ τ₂ τ₁' τ₂' ē₁ ē₂ ē₁' ē₂'
      h1 h2 h3 h4 h5 h6 h7 h8 (ihEC Γ' hΓ)

theorem lem_weakening_ctx
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ Γ' : TyCtx) (ctx : EvalCtx) (Θ' : PCtx) (τ₁ τ₂ : Ty) (ē₁ ē₂ : List Effect)
    (h : TypedEC F D Θ Γ ctx Θ' τ₁ τ₂ ē₁ ē₂) :
    TypedEC F D Θ (Γ' ++ Γ) (shiftEvalCtx 0 Γ'.length ctx) Θ' τ₁ τ₂ ē₁ ē₂ := by
  exact lem_weakening_ctx_general F D Θ Γ Γ' [] ctx Θ' τ₁ τ₂ ē₁ ē₂ h

-- ─── Process-name substitution monotonicity ──────────────────────────────────
-- These lemmas are needed in lem_pn_in_pctx and placed here to be in scope.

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

private lemma foldl_union_mem {α β : Type*} [DecidableEq α]
    (init : Finset α) (l : List β) (f : β → Finset α) (p : α) :
    p ∈ l.foldl (fun acc e => acc ∪ f e) init ↔ p ∈ init ∨ ∃ e ∈ l, p ∈ f e := by
  induction l generalizing init with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl, ih, Finset.mem_union, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨e', he', hp⟩)
      · exact Or.inl h
      · exact Or.inr ⟨e, Or.inl rfl, h⟩
      · exact Or.inr ⟨e', Or.inr he', hp⟩
    · rintro (h | ⟨e', (rfl | he'), hp⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr hp)
      · exact Or.inr ⟨e', he', hp⟩

private lemma pnEffRow_mem_iff (ē : List Effect) (p : PName) :
    p ∈ pnEffRow ē ↔ ∃ e ∈ ē, p ∈ pnEff e := by
  unfold pnEffRow
  rw [foldl_union_mem]
  simp

theorem lem_procsub_in_effrow
    (qs ps : List PName) (ē : List Effect) :
    ps.length = qs.length →
    pnEffRow ē ⊆ qs.toFinset →
    pnEffRow (substPNamesEffRow qs ps ē) ⊆ ps.toFinset := by
  intro hLen hPnContain p hp
  rw [pnEffRow_mem_iff] at hp
  obtain ⟨e', he'mem, hp'⟩ := hp
  simp only [substPNamesEffRow, List.mem_map] at he'mem
  obtain ⟨e, hemem, rfl⟩ := he'mem
  simp only [pnEff, substPNamesEffect, List.mem_toFinset, List.mem_map] at hp'
  obtain ⟨q, hqmem, rfl⟩ := hp'
  apply List.mem_toFinset.mpr
  apply lem_procsub_in_p qs ps q _ hLen
  apply List.mem_toFinset.mp
  apply hPnContain
  exact (pnEffRow_mem_iff ē q).mpr ⟨e, hemem, by simp [pnEff, List.mem_toFinset, hqmem]⟩

theorem lem_procsub_in_ty
    (qs ps : List PName) (t: Ty) :
    ps.length = qs.length →
    pnTy t ⊆ qs.toFinset →
    pnTy (substPNamesTy qs ps t) ⊆ ps.toFinset := by
  intro hLen hPnContain
  induction t with
  | baseat α p =>
    simp [pnTy, substPNamesTy]
    simp [pnTy] at hPnContain
    exact lem_procsub_in_p qs ps p hPnContain hLen
  | arrow t1 ps' ē t2 iht1 iht2 =>
    simp only [pnTy, substPNamesTy]
    simp only [pnTy] at hPnContain
    have hPs'Contain : ps'.toFinset ⊆ qs.toFinset :=
      Finset.Subset.trans
        (Finset.Subset.trans
          (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
          Finset.subset_union_left) hPnContain
    have ht1Contain : pnTy t1 ⊆ qs.toFinset :=
      Finset.Subset.trans
        (Finset.Subset.trans
          (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
          Finset.subset_union_left) hPnContain
    have ht2Contain : pnTy t2 ⊆ qs.toFinset :=
      Finset.Subset.trans
        (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left) hPnContain
    have hParams : pnEffRow ē ⊆ qs.toFinset :=
      Finset.Subset.trans Finset.subset_union_right hPnContain
    have hPs' : (ps'.map (substPName qs ps)).toFinset ⊆ ps.toFinset := by
      intro x hx
      simp only [List.mem_toFinset, List.mem_map] at hx
      obtain ⟨p', hp'mem, rfl⟩ := hx
      exact List.mem_toFinset.mpr
        (lem_procsub_in_p qs ps p'
          (List.mem_toFinset.mp (hPs'Contain (List.mem_toFinset.mpr hp'mem))) hLen)
    exact Finset.union_subset
      (Finset.union_subset
        (Finset.union_subset hPs' (iht1 ht1Contain))
        (iht2 ht2Contain))
      (lem_procsub_in_effrow qs ps ē hLen hParams)

theorem lem_procsub_in_choreo
    (F : List CEffSig) (D : List CProcDef)
    (Γ : TyCtx) (M : Choreo) (τ : Ty) (ē : List Effect)
    (qs ps : List PName) :
    ps.length = qs.length →
    ps.Nodup →
    qs.Nodup →
    (hM : TypedC F D qs.toFinset Γ M τ ē) →
    TypedC F D ps.toFinset (Γ.map (substPNamesTy qs ps)) (substPNamesChoreo qs ps M) (substPNamesTy qs ps τ) (ē.map (substPNamesEffect qs ps)) := by
  intros hLen hPsNodup hQsNodup hM
  generalize hΘ : qs.toFinset = Θ at hM
  induction hM generalizing ps with
  | com Ψ Γ p q α hp hq =>
    have hp' : substPName qs ps p ∈ ps.toFinset :=
      List.mem_toFinset.mpr (lem_procsub_in_p qs ps p
        (List.mem_toFinset.mp (hΘ.symm ▸ hp)) hLen)
    have hq' : substPName qs ps q ∈ ps.toFinset :=
      List.mem_toFinset.mpr (lem_procsub_in_p qs ps q
        (List.mem_toFinset.mp (hΘ.symm ▸ hq)) hLen)
    exact .com (F := F) (D := D) ps.toFinset (Γ.map (substPNamesTy qs ps))
      (substPName qs ps p) (substPName qs ps q) α hp' hq'
  | sel Ψ Γ p q l m t ē hp hq hm ihm =>
    have hp' : substPName qs ps p ∈ ps.toFinset :=
      List.mem_toFinset.mpr (lem_procsub_in_p qs ps p
        (List.mem_toFinset.mp (hΘ.symm ▸ hp)) hLen)
    have hq' : substPName qs ps q ∈ ps.toFinset :=
      List.mem_toFinset.mpr (lem_procsub_in_p qs ps q
        (List.mem_toFinset.mp (hΘ.symm ▸ hq)) hLen)
    exact .sel (F := F) (D := D) ps.toFinset (Γ.map (substPNamesTy qs ps))
      (substPName qs ps p) (substPName qs ps q) l (substPNamesChoreo qs ps m)
      (substPNamesTy qs ps t) (ē.map (substPNamesEffect qs ps)) hp' hq'
      (ihm ps hLen hPsNodup hΘ)
  | var Ψ Γ x t hx hPn =>
    have hLookup' : (Γ.map (substPNamesTy qs ps))[x]? = some (substPNamesTy qs ps t) := by
      simp [List.getElem?_map, hx]
    have hPn' : pnTy (substPNamesTy qs ps t) ⊆ ps.toFinset :=
      lem_procsub_in_ty qs ps t hLen (hΘ.symm ▸ hPn)
    exact .var (F := F) (D := D) ps.toFinset (Γ.map (substPNamesTy qs ps))
      x (substPNamesTy qs ps t) hLookup' hPn'
  | const Ψ Γ c p α hp =>
    have hp' : substPName qs ps p ∈ ps.toFinset :=
      List.mem_toFinset.mpr (lem_procsub_in_p qs ps p
        (List.mem_toFinset.mp (hΘ.symm ▸ hp)) hLen)
    exact .const (F := F) (D := D) ps.toFinset (Γ.map (substPNamesTy qs ps))
      c (substPName qs ps p) α hp'
  | abs Ψ Γ t t' ps' ē body hBody ht hPnT ihBody =>
    have hBody' : TypedC F D ps.toFinset
        (substPNamesTy qs ps t :: List.map (substPNamesTy qs ps) Γ)
        (substPNamesChoreo qs ps body)
        (substPNamesTy qs ps t') (List.map (substPNamesEffect qs ps) ē) := by
      have h := ihBody ps hLen hPsNodup hΘ
      simp [List.map_cons] at h
      exact h
    have hPnT' : pnTy
        ((substPNamesTy qs ps t).arrow (List.map (substPName qs ps) ps')
          (List.map (substPNamesEffect qs ps) ē) (substPNamesTy qs ps t')) =
        pnVal (List.map (substPNamesTy qs ps) Γ)
          (Val.lam (substPNamesTy qs ps t) (substPNamesChoreo qs ps body)) := by
      simp [pnTy, pnVal]
      simp [pnTy, pnVal] at hPnT
      -- TODO: Maybe we want a lemma stating s1 ∪ s2 = s1[qs := ps] ∪ s2[qs := ps].
      -- Using that, then lem_procsub_in_ty and lem_procsub_in_effrow,
      -- the conclusion follows from hPnT.
      sorry
    exact TypedC.abs (F := F) (D := D) ps.toFinset (Γ.map (substPNamesTy qs ps))
      (substPNamesTy qs ps t) (substPNamesTy qs ps t') (ps'.map (substPName qs ps))
      (ē.map (substPNamesEffect qs ps)) (substPNamesChoreo qs ps body)
      hBody' (lem_procsub_in_ty qs ps t hLen (hΘ.symm ▸ ht)) hPnT'
  | app Ψ Γ m1 m2 t t' ps' ē hm1 hm2 ihm1 ihm2 =>
    exact .app (F := F) (D := D) ps.toFinset (Γ.map (substPNamesTy qs ps))
      (substPNamesChoreo qs ps m1) (substPNamesChoreo qs ps m2)
      (substPNamesTy qs ps t) (substPNamesTy qs ps t')
      (ps'.map (substPName qs ps)) (ē.map (substPNamesEffect qs ps))
      (ihm1 ps hLen hPsNodup hΘ) (ihm2 ps hLen hPsNodup hΘ)
  | ite Ψ Γ m m1 m2 p t ē hp hm hm1 hm2 ihm ihm1 ihm2 =>
    have hp' : substPName qs ps p ∈ ps.toFinset :=
      List.mem_toFinset.mpr (lem_procsub_in_p qs ps p
        (List.mem_toFinset.mp (hΘ.symm ▸ hp)) hLen)
    exact .ite (F := F) (D := D) ps.toFinset (Γ.map (substPNamesTy qs ps))
      (substPNamesChoreo qs ps m) (substPNamesChoreo qs ps m1) (substPNamesChoreo qs ps m2)
      (substPName qs ps p) (substPNamesTy qs ps t) (ē.map (substPNamesEffect qs ps)) hp'
      (ihm ps hLen hPsNodup hΘ) (ihm1 ps hLen hPsNodup hΘ)
      (ihm2 ps hLen hPsNodup hΘ)
  | letIn Ψ Γ t1 t2 m1 m2 ē ht hm1 hm2 ihm1 ihm2 =>
    exact .letIn (F := F) (D := D) ps.toFinset (Γ.map (substPNamesTy qs ps))
      (substPNamesTy qs ps t1) (substPNamesTy qs ps t2)
      (substPNamesChoreo qs ps m1) (substPNamesChoreo qs ps m2)
      (ē.map (substPNamesEffect qs ps))
      (lem_procsub_in_ty qs ps t1 hLen (hΘ.symm ▸ ht))
      (ihm1 ps hLen hPsNodup hΘ) (ihm2 ps hLen hPsNodup hΘ)
  | call Ψ Γ f ps' qs' t ē body hDef hLen' hNodup hPn =>
    -- TODO : requires well-formedness of the procedure definitions
    have hNodup' : (List.map (substPName qs ps) ps').Nodup := by
      -- Proof sketch:
      -- 1. Procedure well-formedness implies qs.Nodup.
      -- 2. Along with hPsNodup, this implies (substPName qs ps) is injective.
      -- 3. Furthermore, hPn : ps' ⊆ qs implies that every p' ∈ ps' is substituted with some p ∈ ps.
      -- 4. Finally, hNodup : ps'.Nodup implies that the substituted list (List.map (substPName qs ps) ps') is also Nodup.
      sorry
    simp [substPNamesChoreo]
    have hSubstTy : substPNamesTy qs ps (substPNamesTy qs' ps' t) =
        substPNamesTy qs' (List.map (substPName qs ps) ps') t := by sorry
    have hSubstEff : List.map (substPNamesEffect qs ps) (substPNamesEffRow qs' ps' ē) =
        substPNamesEffRow qs' (List.map (substPName qs ps) ps') ē := by sorry
    have hPn' : (List.map (substPName qs ps) ps').toFinset ⊆ ps.toFinset := by
      intro x hx
      simp only [List.mem_toFinset, List.mem_map] at hx
      obtain ⟨p', hp'mem, rfl⟩ := hx
      exact List.mem_toFinset.mpr (lem_procsub_in_p qs ps p'
        (List.mem_toFinset.mp (hΘ.symm ▸ hPn (List.mem_toFinset.mpr hp'mem))) hLen)
    rw [hSubstTy, hSubstEff]
    exact .call (F := F) (D := D) ps.toFinset (Γ.map (substPNamesTy qs ps))
      f (List.map (substPName qs ps) ps') qs' t ē body hDef
      (by simp [List.length_map, hLen']) hNodup' hPn'
  | handle Ψ ps' Γ m h t ē qs' rs sig hSig hName hSigPs hLen' hNodup hT1 hTk hPn hEff hRet hm ihEff ihRet ihm => sorry
  | raise Ψ Γ ps' qs' t1 t2 sig eff hSig hPs hName hSigPs hEffPs hLen' hNodup ht1 ht2 =>
    have hNodup' : (List.map (substPName qs ps) ps').Nodup := by
      -- Proof sketch: Similar as above, except that we need effect definition well-formedness to get qs.Nodup.
      sorry
    have hSubstT1 : substPNamesTy qs ps t1 =
        substPNamesTy qs' (List.map (substPName qs ps) ps') sig.argType := by sorry
    have hSubstT2 : substPNamesTy qs ps t2 =
        substPNamesTy qs' (List.map (substPName qs ps) ps') sig.retType := by sorry
    have hPs' : (List.map (substPName qs ps) ps').toFinset ⊆ ps.toFinset := by
      intro x hx
      simp only [List.mem_toFinset, List.mem_map] at hx
      obtain ⟨p', hp'mem, rfl⟩ := hx
      exact List.mem_toFinset.mpr (lem_procsub_in_p qs ps p'
        (List.mem_toFinset.mp (hΘ.symm ▸ hPs (List.mem_toFinset.mpr hp'mem))) hLen)
    have hPn' : pnTy ((substPNamesTy qs ps t1).arrow (List.map (substPName qs ps) [])
        [substPNamesEffect qs ps eff] (substPNamesTy qs ps t2)) ⊆ ps.toFinset := by sorry
    exact .raise (F := F) (D := D) ps.toFinset (Γ.map (substPNamesTy qs ps))
      (List.map (substPName qs ps) ps') qs'
      (substPNamesTy qs ps t1) (substPNamesTy qs ps t2) sig (substPNamesEffect qs ps eff)
      hSig hPs' hName hSigPs (by simp [substPNamesEffect, hEffPs])
      (by simp [List.length_map, hLen']) hNodup' hSubstT1 hSubstT2
  | sub Ψ Γ m t1 t2 ē1 ē2 hInner hTyPn hEffPn hTySub hEffSub ihInner =>
    have hInner' : TypedC F D ps.toFinset (Γ.map (substPNamesTy qs ps))
        (substPNamesChoreo qs ps m) (substPNamesTy qs ps t1)
        (ē1.map (substPNamesEffect qs ps)) := ihInner ps hLen hPsNodup hΘ
    have hTyPn' : pnTy (substPNamesTy qs ps t2) ⊆ ps.toFinset :=
      lem_procsub_in_ty qs ps t2 hLen (hΘ.symm ▸ hTyPn)
    have hEffPn' : pnEffRow (ē2.map (substPNamesEffect qs ps)) ⊆ ps.toFinset :=
      lem_procsub_in_effrow qs ps ē2 hLen (hΘ.symm ▸ hEffPn)
    have hTySub' : TySub (substPNamesTy qs ps t1) (substPNamesTy qs ps t2) := by sorry
    have hEffSub' : (ē1.map (substPNamesEffect qs ps)) ⊆ (ē2.map (substPNamesEffect qs ps)) := by
      intros e he
      simp [List.mem_map] at he
      rcases he with ⟨e', he'mem, rfl⟩
      exact List.mem_map_of_mem (hEffSub he'mem)
    exact .sub (F := F) (D := D) ps.toFinset (Γ.map (substPNamesTy qs ps))
      (substPNamesChoreo qs ps m) (substPNamesTy qs ps t1) (substPNamesTy qs ps t2)
      (ē1.map (substPNamesEffect qs ps)) (ē2.map (substPNamesEffect qs ps))
      hInner' hTyPn' hEffPn' hTySub' hEffSub'

theorem lem_pn_in_pctx (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (M : Choreo) (T : Ty) (ē : List Effect)
    (hM : TypedC F D Θ Γ M T ē) :
    pnChoreo Γ M ⊆ Θ ∧ pnTy T ⊆ Θ ∧ (pnEffRow ē) ⊆ Θ := by
    induction hM with
    | com Θ Γ p q α hp hq =>
      simp only [pnChoreo, pnVal, pnTy, pnEffRow, List.foldl, List.toFinset_nil]
      refine ⟨?_, ?_, by simp⟩ <;>
      · intro x hx; simp at hx; rcases hx with (rfl | rfl) <;> assumption
    | sel Θ Γ p q l m t ē hp hq hM ih =>
      simp only [pnChoreo]
      exact ⟨Finset.union_subset (by simp [Finset.insert_subset_iff, hp, hq]) ih.1,
             ih.2.1, ih.2.2⟩
    | var Θ Γ x t hΓ hp =>
      simp only [pnChoreo, pnVal, hΓ, pnEffRow, List.foldl]
      exact ⟨hp, hp, by simp⟩
    | const Θ Γ c p α hp =>
      simp only [pnChoreo, pnVal, pnTy, pnEffRow, List.foldl]
      exact ⟨by simp [hp], by simp [hp], by simp⟩
    | abs Θ Γ t t' ps ē body hM hPnT hPn ih =>
      simp only [pnTy, pnVal] at hPn
      have hPs : ps.toFinset ⊆ Θ := by
        -- From hPn: ps.toFinset ∪ (pnTy t ∪ pnTy t' ∪ pnEffRow ē) = pnTy t ∪ pnChoreo (t :: Γ) body
        -- so ps.toFinset ⊆ pnTy t ∪ pnChoreo (t :: Γ) body ⊆ Θ
        sorry
      simp only [pnChoreo, pnVal, pnEffRow]
      refine ⟨Finset.union_subset hPnT ih.1, ?_, by simp⟩
      simp only [pnTy]
      exact Finset.union_subset (Finset.union_subset (Finset.union_subset hPs hPnT) ih.2.1) ih.2.2
    | app Θ Γ m1 m2 t t' ps ē hm1 hm2 ihm1 ihm2 =>
      have ht' : pnTy t' ⊆ Θ := by
        have h := ihm1.2.1
        simp only [pnTy] at h
        exact Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left) h
      exact ⟨Finset.union_subset ihm1.1 ihm2.1, ht', ihm1.2.2⟩
    | ite Θ Γ m m1 m2 p t ē hp hm hm1 hm2 ihm ihm1 ihm2 =>
      simp only [pnChoreo]
      exact ⟨Finset.union_subset (Finset.union_subset ihm.1 ihm1.1) ihm2.1, ihm1.2.1, ihm.2.2⟩
    | letIn Θ Γ t1 t2 m1 m2 ē ht hm1 hm2 ihm1 ihm2 =>
      simp only [pnChoreo]
      exact ⟨Finset.union_subset (Finset.union_subset ht ihm1.1) ihm2.1, ihm2.2.1, ihm1.2.2⟩
    | call Θ Γ f ps qs t ē body hDef hLen hNodup hPn =>
      have hwf := hWFD.2 ⟨f, qs, t, ē, body⟩ hDef
      simp only [WFProcDef] at hwf
      obtain ⟨_, _, hPnT, hPnE⟩ := hwf
      refine ⟨?_, ?_, ?_⟩
      · simp only [pnChoreo]; exact hPn
      · exact Finset.Subset.trans (lem_procsub_in_ty qs ps t hLen hPnT) hPn
      · exact Finset.Subset.trans (lem_procsub_in_effrow qs ps ē hLen hPnE) hPn
    | handle Θ Γ m h t ē qs rs sig hSig hName hSigPs hLen hNodup hIn hT1 hTk hTkPn hEffBody hRetBody hRest ihEffBody ihRetBody ihm =>
      cases h with
      | mk eff tx tk body_eff tr body_ret =>
        simp [CHandler.eff] at hIn hT1 ihRetBody ihm
        simp [CHandler.effVarTy] at hT1 ihEffBody
        simp [CHandler.retVarTy, CHandler.retBody] at ihRetBody ihm
        simp [CHandler.contVarTy, CHandler.eff] at hTk hTkPn ihEffBody
        simp [CHandler.effBody] at ihEffBody
        obtain ⟨_, hArgPn, hRetPn⟩ : sig.params.Nodup ∧ pnTy sig.argType ⊆ sig.params.toFinset ∧
            pnTy sig.retType ⊆ sig.params.toFinset := hWFF.2 sig hSig
        have hTxSub : pnTy tx ⊆ Θ := hT1 ▸
          Finset.Subset.trans (lem_procsub_in_ty qs eff.params sig.argType hLen (hSigPs ▸ hArgPn)) hIn
        have hTkSub : pnTy tk ⊆ Θ := by rw [hTkPn]; simp [hIn]
        simp only [pnChoreo, pnCHandler, pnEff]
        refine ⟨Finset.union_subset (Finset.Subset.trans ihm.1 hIn) ?_, ihEffBody.2.1, ihEffBody.2.2⟩
        exact Finset.union_subset
          (Finset.union_subset
            (Finset.union_subset
              (Finset.union_subset
                (Finset.union_subset hIn hTxSub)
                hTkSub)
              ihEffBody.1)
            (Finset.Subset.trans ihm.2.1 hIn))
          ihRetBody.1
    | raise Θ Γ ps qs t1 t2 sig eff hSig hPs hName hSigPs hEffPs hLen hNodup ht1 ht2 =>
      obtain ⟨_, hArgPn, hRetPn⟩ : sig.params.Nodup ∧ pnTy sig.argType ⊆ sig.params.toFinset ∧
          pnTy sig.retType ⊆ sig.params.toFinset := hWFF.2 sig hSig
      have hT1sub : pnTy t1 ⊆ Θ := ht1 ▸
        Finset.Subset.trans (lem_procsub_in_ty qs ps sig.argType hLen (hSigPs ▸ hArgPn)) hPs
      have hT2sub : pnTy t2 ⊆ Θ := ht2 ▸
        Finset.Subset.trans (lem_procsub_in_ty qs ps sig.retType hLen (hSigPs ▸ hRetPn)) hPs
      refine ⟨?_, ?_, by simp [pnEffRow]⟩
      · simp only [pnChoreo, pnVal, pnEff, hEffPs]; exact hPs
      · simp only [pnTy, pnEff, pnEffRow, hEffPs, List.foldl, List.toFinset_nil]
        refine Finset.union_subset (Finset.union_subset (Finset.union_subset ?_ hT1sub) hT2sub) (Finset.union_subset ?_ hPs) <;> simp
    | sub Θ Γ m t1 t2 ē1 ē2 hInner hTyPn hEffPn hTySub hEffSub ihInner =>
      exact ⟨ihInner.1, hTyPn, hEffPn⟩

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
  | var Θ Γ x t hLookup hPn =>
    exact .var (F := F) (D := D) Θ' Γ x t hLookup (Finset.Subset.trans hPn hSubset)
  | const Θ Γ c p α hp =>
    exact .const (F := F) (D := D) Θ' Γ c p α (hSubset hp)
  | abs Θ Γ t t' ps ē body hBody hPnT hPn ihBody =>
    -- Body is typed in Θ; extend to Θ' via the IH for the body.
    exact .abs (F := F) (D := D) Θ' Γ t t' ps ē body (ihBody Θ' hSubset) (Finset.Subset.trans hPnT hSubset) hPn
  | app Θ Γ m1 m2 t t' ps ē hm1 hm2 ihm1 ihm2 =>
    exact .app (F := F) (D := D) Θ' Γ m1 m2 t t' ps ē (ihm1 Θ' hSubset) (ihm2 Θ' hSubset)
  | ite Θ Γ m m1 m2 p t ē hp hm hm1 hm2 ihm ihm1 ihm2 =>
    exact .ite (F := F) (D := D) Θ' Γ m m1 m2 p t ē (hSubset hp) (ihm Θ' hSubset) (ihm1 Θ' hSubset) (ihm2 Θ' hSubset)
  | letIn Θ Γ t1 t2 m1 m2 ē ht hm1 hm2 ihm1 ihm2 =>
    exact .letIn (F := F) (D := D) Θ' Γ t1 t2 m1 m2 ē (Finset.Subset.trans ht hSubset) (ihm1 Θ' hSubset) (ihm2 Θ' hSubset)
  | call Θ Γ f ps qs t ē body hDef hLen hNodup hPn =>
    exact .call (F := F) (D := D) Θ' Γ f ps qs t ē body hDef hLen hNodup (Finset.Subset.trans hPn hSubset)
  | handle Θ Γ m h t ē qs rs sig hSig hName hSigPs hLen hNodup hIn hT1 hTk hTkPn hEff hRet hm ihEff ihRet ihm =>
    exact .handle (F := F) (D := D) Θ' Γ m h t ē qs rs sig hSig hName hSigPs hLen hNodup (Finset.Subset.trans hIn hSubset)
      hT1 hTk hTkPn (ihEff Θ' hSubset) (ihRet Θ' hSubset) (ihm h.eff.params.toFinset (Finset.Subset.refl _))
  | raise Θ Γ ps qs t1 t2 sig eff hSig hPs hName hSigPs hEffPs hLen hNodup ht1 ht2 =>
    -- raise conclusion does not involve Θ; just re-apply the rule with Θ'.
    exact .raise (F := F) (D := D) Θ' Γ ps qs t1 t2 sig eff hSig (Finset.Subset.trans hPs hSubset) hName hSigPs hEffPs hLen hNodup ht1 ht2
  | sub Θ Γ m t₁ t₂ ē₁ ē₂ hInner hTyPn hEffPn hTySub hEffSub ihInner =>
    exact .sub _ _ _ _ _ _ _ (ihInner Θ' hSubset) (Finset.Subset.trans hTyPn hSubset) (Finset.Subset.trans hEffPn hSubset) hTySub hEffSub

-- ─── Inversion lemmas (chase through TypedC.sub wrappers) ────────────────────
--
-- Each lemma inverts a specific term constructor, threading through any number
-- of TypedC.sub layers by inducting on the derivation rather than using cases.
-- The sub case applies TypedC.sub to upgrade inner types/effects to the outer ones.

-- lem_inv_app: invert TypedC for an application.
-- Returns: ∃ t ps, m1 : (t →_ps^ē τ) | ē  ∧  m2 : t | ē
private theorem lem_inv_app
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (m1 m2 : Choreo) (τ : Ty) (ē : List Effect)
    (hM : TypedC F D Θ Γ (.app m1 m2) τ ē) :
    ∃ t ps, TypedC F D Θ Γ m1 (.arrow t ps ē τ) ē ∧ TypedC F D Θ Γ m2 t ē := by
  generalize h : (Choreo.app m1 m2) = M at hM
  induction hM generalizing m1 m2 with
  | app _ _ _ _ t _ ps _ hm1 hm2 =>
    simp only [Choreo.app.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨t, ps, hm1, hm2⟩
  | sub Θ Γ _ t₁ t₂ ē₁ ē₂ _ hTyPn hEffPn hTySub hEffSub ihInner =>
    obtain ⟨t', ps', hm1', hm2'⟩ := ihInner m1 m2 h
    have hm1Pn := lem_pn_in_pctx F D hWFF hWFD Θ Γ m1 _ _ hm1'
    simp only [pnTy] at hm1Pn
    have hPs'Θ : ps'.toFinset ⊆ Θ :=
      Finset.Subset.trans (Finset.Subset.trans
        (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
        Finset.subset_union_left) hm1Pn.2.1
    have hT'Θ : pnTy t' ⊆ Θ :=
      Finset.Subset.trans (Finset.Subset.trans
        (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
        Finset.subset_union_left) hm1Pn.2.1
    have hArrowPn : pnTy (.arrow t' ps' ē₂ t₂) ⊆ Θ := by
      simp only [pnTy]
      exact Finset.union_subset
        (Finset.union_subset (Finset.union_subset hPs'Θ hT'Θ) hTyPn) hEffPn
    have hPnSub : pnTy (t'.arrow ps' ē₁ t₁) ⊆ pnTy (t'.arrow ps' ē₂ t₂) := by
      simp only [pnTy]
      -- TODO: use hEffSub and lem_pn_subset_ty_sub on hTySub
      sorry
    exact ⟨t', ps',
      TypedC.sub _ _ _ _ _ _ _ hm1' hArrowPn hEffPn
        (TySub.arrow t' t₁ t' t₂ ps' ps' ē₁ ē₂ (TySub.refl _) hTySub hPnSub hEffSub)
        hEffSub,
      TypedC.sub _ _ _ _ _ _ _ hm2' hT'Θ hEffPn (TySub.refl _) hEffSub⟩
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
  | ite _ _ _ _ _ p _ _ hp hm hmt hme =>
    simp only [Choreo.ite.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨p, hp, hm, hmt, hme⟩
  | sub _ _ _ t₁ t₂ ē₁ ē₂ _ hTyPn hEffPn hTySub hEffSub ihInner =>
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
  | letIn _ _ _ _ _ _ _ ht hm1 hm2 =>
    simp only [Choreo.letIn.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨ht, hm1, hm2⟩
  | sub _ _ _ t₁ t₂ ē₁ ē₂ _ hTyPn hEffPn hTySub hEffSub ihInner =>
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
  | sel _ _ _ _ _ _ _ _ hp hq hm =>
    simp only [Choreo.select.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨hp, hq, hm⟩
  | sub _ _ _ _ t₂ ē₁ ē₂ _ hTyPn hEffPn hTySub hEffSub ihInner =>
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
      h.eff.params.length = qs.length ∧ h.eff.params.Nodup ∧ h.eff.params.toFinset ⊆ Θ ∧
      h.effVarTy = substPNamesTy qs h.eff.params sig.argType ∧
      h.contVarTy = .arrow (substPNamesTy qs h.eff.params sig.retType) rs ē₀ t ∧ pnTy h.contVarTy = h.eff.params.toFinset ∧
      TypedC F D Θ (h.contVarTy :: h.effVarTy :: Γ) h.effBody t ē₀ ∧
      TypedC F D Θ (h.retVarTy :: Γ) h.retBody t ē₀ ∧
      TypedC F D h.eff.params.toFinset Γ m h.retVarTy (h.eff :: ē₀) := by
  generalize heq : (Choreo.handle m h) = M at hM
  induction hM generalizing m h with
  | handle _ _ _ _ t _ qs rs sig
      hSig hName hSigPs hLen hNodup hIn hT1 hTk hTkPn hEff hRet hm =>
    simp only [Choreo.handle.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    exact ⟨t, _, qs, rs, sig,
      TySub.refl _, List.Subset.refl _,
      hSig, hName, hSigPs, hLen, hNodup, hIn, hT1, hTk, hTkPn, hEff, hRet, hm⟩
  | sub _ _ _ t₁ t₂ ē₁ ē₂ _ hTyPn hEffPn hTySub hEffSub ihInner =>
    obtain ⟨t, ē₀, qs, rs, sig,
      hSub, hESub, hSig, hName, hSigPs, hLen, hNodup, hIn, hT1, hTk, hPn,
      hEff, hRet, hm⟩ := ihInner m h heq
    -- Compose the TySub and EffRow.sub witnesses
    exact ⟨t, ē₀, qs, rs, sig,
      -- TySub.trans not yet proved; leave as sorry pending that lemma
      TySub.trans t t₁ t₂ hSub hTySub, List.Subset.trans hESub hEffSub,
      hSig, hName, hSigPs, hLen, hNodup, hIn, hT1, hTk, hPn, hEff, hRet, hm⟩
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
  | abs _ _ ty_abs t'_abs ps_abs ē_abs body_abs hBody_abs hPn_abs _ =>
    simp only [Choreo.val.injEq, Val.lam.injEq] at h
    obtain ⟨rfl, rfl⟩ := h  -- ty_abs := ty, body_abs := body
    exact ⟨ty, t'_abs, ps_abs, ē_abs, rfl, hPn_abs, TySub.refl _, hBody_abs⟩
  | sub _ _ _ t_mid _ ē_mid _ _ hTyPn hEffPn hTySub _ ihInner =>
    -- ihInner : h_premise → ∃ ...; apply it to h which is still in scope
    obtain ⟨t_a, t'_a, ps_a, ē_a, hτ, hPn, hSub, hBody⟩ := ihInner h
    subst hτ
    cases hTySub with
    | arrow t1 t1' t2 t2' ps0 ps0' e1 e2 hCont hCo _ hEff =>
      simp [pnTy] at hTyPn
      -- hTyPn : ps0'.toFinset ∪ (pnTy t2 ∪ (pnTy t2' ∪ pnEffRow e2)) ⊆ Θ  (right-assoc)
      have hT2'Θ : pnTy t2' ⊆ _ :=
        Finset.Subset.trans
          (Finset.Subset.trans
            (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right)
            Finset.subset_union_right) hTyPn
      have hE2Θ : pnEffRow e2 ⊆ _ :=
        Finset.Subset.trans
          (Finset.Subset.trans
            (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right)
            Finset.subset_union_right) hTyPn
      exact ⟨t2, t2', ps0', e2, rfl, hPn,
             TySub.trans t2 t_a ty hCont hSub,
             TypedC.sub _ _ _ _ _ _ _ hBody hT2'Θ hE2Θ hCo hEff⟩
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
  | com _ _ p0 q0 α hp0 hq0 =>
    simp only [Choreo.val.injEq, Val.com.injEq] at h
    obtain ⟨rfl, rfl⟩ := h  -- p0 := p, q0 := q
    exact ⟨α, [], [], hp0, hq0, rfl⟩
  | sub _ _ _ t_mid _ ē_mid _ _ _ _ hTySub _ ihInner =>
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
      exact ⟨α, ps0', e2, hp, hq, rfl⟩
  | _ => simp at h

-- ─── lem_inv_raise ───────────────────────────────────────────────────────────
-- Inversion for a raise value typed at an arrow type.
-- raise_{eff} has base type (t1 →^[eff] t2) for some sig-derived t1, t2;
-- subtyping preserves the arrow shape and ensures eff ∈ the effect row.
private theorem lem_inv_raise
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (eff : Effect)
    (τ : Ty) (ē_outer : List Effect)
    (hM : TypedC F D Θ Γ (.val (.raise eff)) τ ē_outer) :
    ∃ (ps qs : List PName) (sig : CEffSig) (ps' : List PName) (ē : List Effect) (t1 t2 : Ty),
      sig ∈ F ∧
      ps.toFinset ⊆ Θ ∧
      sig.name = eff.name ∧
      sig.params = qs ∧
      eff.params = ps ∧
      ps.length = qs.length ∧
      eff ∈ ē ∧
      TySub t1 (substPNamesTy qs ps sig.argType) ∧
      TySub (substPNamesTy qs ps sig.retType) t2 ∧
      τ = .arrow t1 ps' ē t2 := by
  generalize h : (Choreo.val (Val.raise eff)) = M at hM
  induction hM with
  | raise _ _ ps qs t1 t2 sig eff0 hSig hIn hName hSigPs hEffPs hLen hNodup hT1 hT2 =>
    simp only [Choreo.val.injEq, Val.raise.injEq] at h
    subst h
    exact ⟨ps, qs, sig, [], [eff], t1, t2, hSig, hIn, hName, hSigPs, hEffPs, hLen, by simp, by rw [hT1]; exact TySub.refl _, by rw [hT2]; exact TySub.refl _, rfl⟩
  | sub _ _ _ t_mid _ _ _ _ _ _ hTySub _ ihInner =>
    obtain ⟨ps, qs, sig, ps', ē', t1, t2, hSig, hIn, hName, hSigPs, hEffPs, hLen,
            hEffMem, hT1Sub, hT2Sub, hτ⟩ := ihInner h
    subst hτ
    cases hTySub with
    | arrow _ _ t2_a t2'_a _ ps0' _ e2 hSub2_a1 hSub12_a _ hEff =>
      exact ⟨ps, qs, sig, ps0', e2, t2_a, t2'_a, hSig, hIn, hName, hSigPs, hEffPs, hLen,
             hEff hEffMem, TySub.trans _ _ _ hSub2_a1 hT1Sub, TySub.trans _ _ _ hT2Sub hSub12_a, rfl⟩
  | _ => simp at h


-- lem_val_EffectFree (Values are Effect-Free)
-- If Θ ; Γ ⊢ V : τ | ē  (V a choreographic value),  then Θ ; Γ ⊢ V : τ | [].
theorem lem_val_EffectFree
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (V : Val) (τ : Ty) (ē : List Effect)
    (h : TypedC F D Θ Γ (.val V) τ ē) :
    TypedC F D Θ Γ (.val V) τ [] := by
  generalize h' : (Choreo.val V) = v at h
  induction h generalizing V with
  | com Θ Γ p q α hp hq =>
    simpa [h'] using TypedC.sub _ _ _ _ _ _ _
      (TypedC.com (F := F) (D := D) Θ Γ p q α hp hq)
      (by simp only [pnTy, pnEffRow, List.foldl, List.toFinset_nil]
          intro x hx; simp at hx; rcases hx with (rfl | rfl) <;> assumption)
      (by simp [pnEffRow]) (TySub.refl _) (List.nil_subset _)
  | sel Θ Γ p q l m t ē hp hq hm ihm => cases h'
  | var Θ Γ x t hLookup hPn =>
    simpa [h'] using (TypedC.var (F := F) (D := D) Θ Γ x t hLookup hPn)
  | const Θ Γ c p α hp =>
    simpa [h'] using (TypedC.const (F := F) (D := D) Θ Γ c p α hp)
  | abs Θ Γ t t' ps ē body hBody hPnT hPn ihBody =>
    simpa [h'] using TypedC.sub _ _ _ _ _ _ _
      (TypedC.abs (F := F) (D := D) Θ Γ t t' ps ē body hBody hPnT hPn)
      (by rw [hPn]; simp only [pnVal]; exact Finset.union_subset hPnT (lem_pn_in_pctx F D hWFF hWFD Θ (t :: Γ) body t' ē hBody).1)
      (by simp [pnEffRow]) (TySub.refl _) (List.nil_subset _)
  | app => cases h'
  | ite => cases h'
  | letIn => cases h'
  | call => cases h'
  | handle => cases h'
  | raise Θ Γ ps qs t1 t2 sig eff hSig hPs hName hSigPs hEffPs hLen hNodup ht1 ht2 =>
    obtain ⟨_, hArgPn, hRetPn⟩ : sig.params.Nodup ∧ pnTy sig.argType ⊆ sig.params.toFinset ∧
        pnTy sig.retType ⊆ sig.params.toFinset := hWFF.2 sig hSig
    have hT1sub : pnTy t1 ⊆ Θ := ht1 ▸
      Finset.Subset.trans (lem_procsub_in_ty qs ps sig.argType hLen (hSigPs ▸ hArgPn)) hPs
    have hT2sub : pnTy t2 ⊆ Θ := ht2 ▸
      Finset.Subset.trans (lem_procsub_in_ty qs ps sig.retType hLen (hSigPs ▸ hRetPn)) hPs
    simpa [h'] using TypedC.sub _ _ _ _ _ _ _
      (TypedC.raise (F := F) (D := D) Θ Γ ps qs t1 t2 sig eff hSig hPs hName hSigPs hEffPs hLen hNodup ht1 ht2)
      (by simp only [pnTy, pnEff, pnEffRow, hEffPs, List.foldl, List.toFinset_nil]
          refine Finset.union_subset (Finset.union_subset (Finset.union_subset ?_ hT1sub) hT2sub) (Finset.union_subset ?_ hPs) <;> simp)
      (by simp [pnEffRow])
      (TySub.refl _) (List.nil_subset _)
  | sub Θ Γ m t₁ t₂ ē₁ ē₂ hInner hTyPn hEffPn hTySub hEffSub ihInner =>
    exact TypedC.sub _ _ _ _ _ _ _ (ihInner V h') hTyPn (by simp [pnEffRow]) hTySub (List.Subset.refl _)

-- lem_sub_to_smaller_pn: If Θ ; Γ ⊢ M : τ₁ | ē₁ and Θ ; Γ ⊢ V : τ₂ | [] and pnChoreo Γ M ⊂ pnTy τ₂,
-- then substituting V for the variable in M does not change M (i.e., substChoreo c V M = M).

-- mutual

-- theorem lem_sub_to_smaller_pn_choreo
--     (F : List CEffSig) (D : List CProcDef)
--     (Γ Γ': TyCtx) (M : Choreo) (V : Val) (τ : Ty)
--     (hPn : ¬pnTy τ ⊆ pnChoreo (Γ' ++ τ :: Γ) M):
--     substChoreo Γ'.length V M = M := by
--   cases M with
--   | val => simp [substChoreo]; sorry
--   | app m1 m2 =>
--     simp [substChoreo]
--     simp [pnChoreo] at hPn
--     have hPnM1 : ¬pnTy τ ⊆ pnChoreo (Γ' ++ τ :: Γ) m1 := by sorry
--     have hPnM2 : ¬pnTy τ ⊆ pnChoreo (Γ' ++ τ :: Γ) m2 := by sorry
--     exact ⟨lem_sub_to_smaller_pn_choreo F D Γ Γ' m1 V τ hPnM1, lem_sub_to_smaller_pn_choreo F D Γ Γ' m2 V τ hPnM2⟩
--   | letIn t m1 m2 =>
--     simp [substChoreo]
--     simp [pnChoreo] at hPn
--     have hPnM1 : ¬pnTy τ ⊆ pnChoreo (Γ' ++ τ :: Γ) m1 := by sorry
--     have hPnM2 : ¬pnTy τ ⊆ pnChoreo (t :: Γ' ++ τ :: Γ) m2 := by sorry
--     exact ⟨lem_sub_to_smaller_pn_choreo F D Γ Γ' m1 V τ hPnM1, lem_sub_to_smaller_pn_choreo F D Γ (t :: Γ') m2 V τ hPnM2⟩
--   | ite m m1 m2 =>
--     simp [substChoreo]
--     simp [pnChoreo] at hPn
--     have hPnM : ¬pnTy τ ⊆ pnChoreo (Γ' ++ τ :: Γ) m := by sorry
--     have hPnM1 : ¬pnTy τ ⊆ pnChoreo (Γ' ++ τ :: Γ) m1 := by sorry
--     have hPnM2 : ¬pnTy τ ⊆ pnChoreo (Γ' ++ τ :: Γ) m2 := by sorry
--     exact ⟨lem_sub_to_smaller_pn_choreo F D Γ Γ' m V τ hPnM,
--       lem_sub_to_smaller_pn_choreo F D Γ Γ' m1 V τ hPnM1,
--       lem_sub_to_smaller_pn_choreo F D Γ Γ' m2 V τ hPnM2⟩
--   | select p q l m =>
--     simp [substChoreo]
--     simp [pnChoreo] at hPn
--     have hPnM : ¬pnTy τ ⊆ pnChoreo (Γ' ++ τ :: Γ) m := by sorry
--     exact lem_sub_to_smaller_pn_choreo F D Γ Γ' m V τ hPnM
--   | handle m h =>
--     simp [substChoreo]
--     simp [pnChoreo] at hPn
--     have hPnM : ¬pnTy τ ⊆ pnChoreo (Γ' ++ τ :: Γ) m := by sorry
--     have hPnH : ¬pnTy τ ⊆ pnCHandler (Γ' ++ τ :: Γ) h := by sorry
--     exact ⟨lem_sub_to_smaller_pn_choreo F D Γ Γ' m V τ hPnM, by sorry⟩
--   | call f ps => simp [substChoreo]

-- theorem lem_sub_to_smaller_pn_val
--     (F : List CEffSig) (D : List CProcDef)
--     (Γ Γ': TyCtx) (V v : Val) (τ : Ty)
--     (hPn : ¬pnTy τ ⊆ pnVal (Γ' ++ τ :: Γ) V):
--     substVal Γ'.length v V = V := by
--   cases V with
--   | var x =>
--     simp [substVal]
--     simp [pnVal] at hPn
--     by_cases hVarSub : x = Γ'.length
--     · simp [hVarSub]
--       rw [hVarSub] at hPn
--       simp at hPn
--     · simp [hVarSub]
--       by_cases hVar : x < Γ'.length
--       · simp [hVar]
--       · simp []
--         obtain ⟨m, hm⟩ : ∃ m, x - List.length Γ' = m + 1 := ⟨x - List.length Γ' - 1, by omega⟩
--         rw [List.getElem?_append_right hm]
--         rw [List.getElem?_append_right hm]
--   | const c => simp [substVal]

-- end

mutual

-- TODO: Every sorries can be discharged by straightforward set reasoning.
theorem lem_varSub_choreo_ty
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ₁ Γ : TyCtx) (M : Choreo) (V : Val) (τ : Ty)
    (hV : TypedC F D Θ Γ (.val V) τ []) :
    pnTy τ ∪ pnChoreo (Γ₁ ++ τ :: Γ) M = pnTy τ ∪ pnChoreo (Γ₁ ++ Γ) (substChoreo Γ₁.length V M) := by
  cases M with
  | val V' =>
    have hPnV' := lem_varSub_choreo_ty_val F D Θ Γ₁ Γ V' V τ hV
    simp [pnChoreo, substChoreo, hPnV']
  | app m1 m2 =>
    simp [substChoreo, pnChoreo]
    have hPnM1 := lem_varSub_choreo_ty F D Θ Γ₁ Γ m1 V τ hV
    have hPnM2 := lem_varSub_choreo_ty F D Θ Γ₁ Γ m2 V τ hV
    sorry
  | letIn t m1 m2 =>
    simp [substChoreo, pnChoreo]
    have hPnM1 := lem_varSub_choreo_ty F D Θ Γ₁ Γ m1 V τ hV
    have hPnM2 := lem_varSub_choreo_ty F D Θ (t :: Γ₁) Γ m2 V τ hV
    sorry
  | ite m m1 m2 =>
    simp [substChoreo, pnChoreo]
    have hPnM := lem_varSub_choreo_ty F D Θ Γ₁ Γ m V τ hV
    have hPnM1 := lem_varSub_choreo_ty F D Θ Γ₁ Γ m1 V τ hV
    have hPnM2 := lem_varSub_choreo_ty F D Θ Γ₁ Γ m2 V τ hV
    sorry
  | select p q l m =>
    simp [substChoreo, pnChoreo]
    have hPnM := lem_varSub_choreo_ty F D Θ Γ₁ Γ m V τ hV
    sorry
  | handle m h =>
    simp [substChoreo, pnChoreo]
    cases h with
    | mk eff tx tk body_eff tr body_ret =>
      simp [pnCHandler, substCHandler]
      have hPnM := lem_varSub_choreo_ty F D Θ Γ₁ Γ m V τ hV
      have hPnEff := lem_varSub_choreo_ty F D Θ (tk :: tx :: Γ₁) Γ body_eff V τ hV
      have hPnRet := lem_varSub_choreo_ty F D Θ (tr :: Γ₁) Γ body_ret V τ hV
      sorry
  | call f ps => simp [substChoreo, pnChoreo]

theorem lem_varSub_choreo_ty_val
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ₁ Γ : TyCtx) (V v : Val) (τ : Ty)
    (hv : TypedC F D Θ Γ (.val v) τ []) :
    pnTy τ ∪ pnVal (Γ₁ ++ τ :: Γ) V = pnTy τ ∪ pnVal (Γ₁ ++ Γ) (substVal Γ₁.length v V) := by
  cases V with
  | const c p => simp [substVal, pnVal]
  | com p q => simp [substVal, pnVal]
  | raise eff => simp [substVal, pnVal]
  | lam t m =>
    simp [substVal, pnVal]
    have hPnM := lem_varSub_choreo_ty F D Θ (t :: Γ₁) Γ m v τ hv
    -- TODO: set reasoning
    sorry
  | var x =>
    simp [substVal, pnVal]
    by_cases hVarSub : x = Γ₁.length
    · simp [hVarSub]
      have hShift := lem_weakening_pn_val F D Θ Γ Γ₁ [] v
      simp at hShift
      rw [←hShift]
      exact (lem_pn_subset_val F D _ _ _ _ _ hv)
    · simp [hVarSub]
      by_cases hVar : x < Γ₁.length
      · simp [hVar, pnVal, List.getElem?_append_left]
      · simp [hVar, pnVal]
        -- TODO: list index reasoning
        sorry

end

-- lem_varSub_choreo_generalized (Generalized Variable Substitution)
-- If Θ ; Γ₁ ++ τ₂ :: Γ ⊢ M : τ | ē  and  Θ ; Γ ⊢ V : τ₂ | ē₂, then Θ ; Γ₁ ++ Γ ⊢ M[V/x] : τ | ē.
theorem lem_varSub_choreo_generalized
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ₁ Γ : TyCtx) (M : Choreo) (V : Val) (τ τ₂ : Ty) (ē ē₂: List Effect)
    (hM : TypedC F D Θ (Γ₁ ++ τ₂ :: Γ) M τ ē)
    (hV : TypedC F D Θ Γ (.val V) τ₂ ē₂) :
    TypedC F D Θ (Γ₁ ++ Γ) (substChoreo Γ₁.length V M) τ ē := by
    -- Proof: Structural induction on hM (mutual induction on TypedC/TypedH needed).
    generalize h' : Γ₁ ++ τ₂ :: Γ = Γ' at hM
    induction hM generalizing Γ Γ₁ with
    | com Θ _ p q α hp hq =>
      exact TypedC.com (F := F) (D := D) Θ (Γ₁ ++ Γ) p q α hp hq
    | sel Θ Γ' p q l m t ē hp hq hm ihm =>
      exact TypedC.sel (F := F) (D := D) Θ (Γ₁ ++ Γ) p q l (substChoreo Γ₁.length V m) t ē hp hq (ihm Γ₁ Γ hV h')
    | var Θ Γ' x t hx hpn =>
      by_cases hVarSub : x = Γ₁.length
      · simp [hVarSub, substChoreo, substVal]
        have ht : τ₂ = t := by
          simp [hVarSub] at hx
          rw [<-h'] at hx
          simp at hx
          exact hx
        simp [hVarSub] at hx
        rw [ht] at hV
        exact lem_val_EffectFree F D hWFF hWFD Θ (Γ₁ ++ Γ) (shiftVal 0 Γ₁.length V) t ē₂ (lem_weakening_val F D Θ Γ Γ₁ V t ē₂ hV)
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
    | const Θ Γ' c p α hp =>
      exact TypedC.const (F := F) (D := D) Θ (Γ₁ ++ Γ) c p α hp
    | abs Θ Γ' t t' ps ē body hBody hPnT hPn ihBody =>
      have hΓ : t :: Γ₁ ++ τ₂ :: Γ = t :: Γ' := by exact congrArg (t :: ·) h'
      have hPn' : pnTy (t.arrow ps ē t') = pnVal (Γ₁ ++ Γ) (Val.lam t (substChoreo (t :: Γ₁).length V body)) := by
        rw [hPn, <-h']
        -- have hPnBody := lem_weakening_pn_choreo F D Θ Γ [τ₂] (t :: Γ₁) body _ _ hBody
        -- simp [pnVal, lem_weakening_pn_choreo F D _ Γ [τ₂] (t :: Γ₁) body]
        -- TODO: Need a result relating pnChoreo before/after substitution
        simp [pnVal]
        -- exact lem_varSub_choreo_ty F D Θ (t :: Γ₁) Γ body V τ₂ (lem_val_EffectFree F D hWFF hWFD Θ Γ V τ₂ ē₂ hV)
        sorry
      exact TypedC.abs (F := F) (D := D) Θ (Γ₁ ++ Γ) t t' ps ē (substChoreo (t :: Γ₁).length V body) (ihBody (t :: Γ₁) Γ hV hΓ) hPnT hPn'
    | app Θ Γ' m1 m2 t t' ps ē hm1 hm2 ihm1 ihm2 =>
      exact TypedC.app (F := F) (D := D) Θ (Γ₁ ++ Γ) (substChoreo Γ₁.length V m1) (substChoreo Γ₁.length V m2) t t' ps ē (ihm1 Γ₁ Γ hV h') (ihm2 Γ₁ Γ hV h')
    | ite Θ Γ' m m1 m2 p t ē hp hm hm1 hm2 ihm ihm1 ihm2 =>
      exact TypedC.ite (F := F) (D := D) Θ (Γ₁ ++ Γ) (substChoreo Γ₁.length V m) (substChoreo Γ₁.length V m1) (substChoreo Γ₁.length V m2) p t ē hp (ihm Γ₁ Γ hV h') (ihm1 Γ₁ Γ hV h') (ihm2 Γ₁ Γ hV h')
    | letIn Θ Γ' t1 t2 m1 m2 ē ht hm1 hm2 ihm1 ihm2 =>
      have hΓ : t1 :: Γ₁ ++ τ₂ :: Γ = t1 :: Γ' := by exact congrArg (t1 :: ·) h'
      exact TypedC.letIn (F := F) (D := D) Θ (Γ₁ ++ Γ) t1 t2 (substChoreo Γ₁.length V m1) (substChoreo (Γ₁.length + 1) V m2) ē ht (ihm1 Γ₁ Γ hV h') (ihm2 (t1 :: Γ₁) Γ hV hΓ)
    | call Θ _ f ps' qs' t ē body hDef hLen hNodup hPn =>
      exact TypedC.call (F := F) (D := D) Θ (Γ₁ ++ Γ) f ps' qs' t ē body hDef hLen hNodup hPn
    | handle Θ Γ' m h t ē qs rs sig hSig hName hSigPs hLen hNodup hT1 hT2 hTk hPn hEff hRet hm ihEff ihRet ihm =>
      let tk := h.contVarTy
      let t' := h.retVarTy
      let t1 := h.effVarTy
      have h1' : tk :: t1 :: Γ₁ ++ τ₂ :: Γ = tk :: t1 :: Γ' := by exact congrArg (tk :: ·) (congrArg (t1 :: ·) h')
      have h2' : t' :: Γ₁ ++ τ₂ :: Γ = t' :: Γ' := by exact congrArg (t' :: ·) h'
      cases h with
      | mk eff tx tk' body_eff tr body_ret =>
        -- `ihm` needs TypedC F D eff.params Γ (.val V) τ₂ ē₂, but hV has Θ.
        -- Case split: if pnVal Γ V ⊆ eff.params, narrow hV; otherwise var Γ₁.length
        -- cannot appear in m (its type τ₂ would have processes outside eff.params,
        -- violating the var rule in context eff.params), so a "variable unused" lemma applies.
        by_cases hPnSub : pnVal Γ V ⊆ eff.params.toFinset
        ·
          exact TypedC.handle (F := F) (D := D) Θ (Γ₁ ++ Γ) (substChoreo Γ₁.length V m) (substCHandler Γ₁.length V (.mk eff _ _ _ _ _)) t ē qs rs sig hSig
            hName hSigPs hLen hNodup hT1 hT2 hTk hPn
            (ihEff (tk :: t1 :: Γ₁) Γ hV h1') (ihRet (t' :: Γ₁) Γ hV h2')
            (ihm Γ₁ Γ
              (by sorry)
              -- (lem_pctx_narrow_val F D Θ eff.params Γ V τ₂ ē₂ hV hIn hPnSub)
              h')
        · -- pnVal Γ V ⊄ eff.params: var Γ₁.length is unused in m, so substitution still
          -- preserves typing; a formal proof needs a "variable unused" lemma.
          -- have hMUnchanged : substChoreo (List.length Γ₁) V m = m := by sorry
          -- simp [CHandler.eff, CHandler.retVarTy] at hm
          -- simp [substChoreo, substCHandler]
          -- rw [hMUnchanged]
          -- have hm' := ihm Γ₁ Γ
          -- exact TypedC.handle (F := F) (D := D) Θ (Γ₁ ++ Γ) m (.mk eff _ _ _ _ _) t ē qs rs sig hSig
          --   hName hSigPs hLen hNodup hT1 hT2 hTk hPn
          --   (ihEff (tk :: t1 :: Γ₁) Γ hV h1') (ihRet (t' :: Γ₁) Γ hV h2')
          --   (by simp [CHandler.eff, CHandler.retVarTy]; exact hm)
          sorry

    | raise Θ Γ' ps qs t1 t2 sig eff hSig hPs hName hSigPs hEffPs hLen hNodup ht1 ht2 =>
      exact TypedC.raise (F := F) (D := D) Θ (Γ₁ ++ Γ) ps qs t1 t2 sig eff hSig hPs hName hSigPs hEffPs hLen hNodup ht1 ht2
    | sub Θ Γ' m t₁ t₂ ē₁ ē₂ hInner hTyPn hEffPn hTySub hEffSub ihInner =>
      exact TypedC.sub _ _ _ _ _ _ _ (ihInner Γ₁ Γ hV h') hTyPn hEffPn hTySub hEffSub

-- lem_varSub_choreo (Variable Substitution)
-- If Θ ; τ₂ :: Γ ⊢ M : τ | ē  and  Θ ; Γ ⊢ V : τ₂ | ē₂, then Θ ; Γ ⊢ M[V/x] : τ | ē.
theorem lem_varSub_choreo
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (M : Choreo) (V : Val) (τ τ₂ : Ty) (ē: List Effect)
    (hM : TypedC F D Θ (τ₂ :: Γ) M τ ē)
    (hV : TypedC F D Θ Γ (.val V) τ₂ []) :
    TypedC F D Θ Γ (substChoreo 0 V M) τ ē := by
  exact lem_varSub_choreo_generalized F D hWFF hWFD Θ [] Γ M V τ τ₂ ē [] hM hV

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
    ∃ (M_r : Choreo), normalForm F D [] M_r ∧ ChoreoNormRed F D [] M M_r := by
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
        redexAt F D [] Δ p ∧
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
        redexAt F D [] Δ p ∧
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
        redexAt F D [] Δ p ∧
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
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ Θ' : PCtx) (Γ : TyCtx) (ctx : EvalCtx) (M : Choreo) (τ₁ τ₂ : Ty) (ē₁ ē₂ : List Effect)
    (hCtx : TypedEC F D Θ Γ ctx Θ' τ₁ τ₂ ē₁ ē₂)
    (hM   : TypedC F D Θ' (ctx.boundVariables ++ Γ) M τ₁ ē₁) :
    TypedC F D Θ Γ (ctx.fill M) τ₂ ē₂ := by
  induction hCtx generalizing M with
  | empty Θ Γ τ ē =>
      simp [EvalCtx.fill, EvalCtx.boundVariables] at hM ⊢
      exact hM
  | appL Θ Γ rest Θ' m₂ ps τ₁ τ₂ τ₃ ē ē' hRest hm₂ ih =>
      -- ctx.bv = rest.bv
      simp [EvalCtx.boundVariables] at hM
      exact TypedC.app (F := F) (D := D) Θ Γ (rest.fill M) m₂ τ₂ τ₃ ps ē (ih M hM) hm₂
  | appR Θ Γ rest Θ' v ps τ₁ τ₂ τ₃ ē ē' hRest hv ih =>
      -- ctx.bv = rest.bv
      simp [EvalCtx.boundVariables] at hM
      have hPn := lem_pn_in_pctx F D hWFF hWFD Θ Γ (Choreo.val v) (τ₂.arrow ps ē τ₃) [] hv
      have ihPn := lem_pn_in_pctx F D hWFF hWFD Θ Γ (rest.fill M) τ₂ ē (ih M hM)
      exact TypedC.app (F := F) (D := D) Θ Γ (.val v) (rest.fill M) τ₂ τ₃ ps ē
        (TypedC.sub Θ Γ (Choreo.val v) _ _ [] ē hv hPn.2.1 ihPn.2.2 (TySub.refl _) (by simp [EffRow.sub])) (ih M hM)
  | ite Θ Γ rest Θ' p ps mt me τ₁ τ₂ ē ē' hp hRest hmt hme ih =>
      -- ctx.bv = rest.bv
      simp [EvalCtx.boundVariables] at hM
      exact TypedC.ite (F := F) (D := D) Θ Γ (rest.fill M) mt me p τ₂ ē hp (ih M hM) hmt hme
  | letL Θ Γ rest Θ' m₂ _ t τ₁ τ₂ ē ē' hPn hRest hm₂ ih =>
      -- ctx.bv = rest.bv
      simp [EvalCtx.boundVariables] at hM
      exact TypedC.letIn (F := F) (D := D) Θ Γ t τ₂ (rest.fill M) m₂ ē hPn (ih M hM) hm₂
  | letR Θ Γ rest Θ' m t τ₁ τ₂ ē ē' hPn hRest hm ih =>
      -- ctx = .ans (.letA t m) rest
      -- ctx.bv = rest.bv ++ [t]
      -- After simp: hM : TypedC F D Θ' (rest.bv ++ t :: Γ) M τ₁ (rest.bh ++ ē')
      simp [EvalCtx.boundVariables] at hM
      exact TypedC.letIn (F := F) (D := D) Θ Γ t τ₂ m (rest.fill M) ē hPn hm (ih M hM)
  | selA Θ Γ rest Θ' p q l τ₁ τ₂ ē ē' hp hq hRest ih =>
      -- ctx = .ans (.selA p q l) rest
      -- ctx.bv = rest.bv
      simp [EvalCtx.boundVariables] at hM
      exact TypedC.sel (F := F) (D := D) Θ Γ p q l (rest.fill M) τ₂ ē hp hq (ih M hM)
  | hdl Θ Γ rest Θ' h τ₁ τ₂ ē ē' qs rs sig
        hSig hName hSigPs hLen hNodup hIn hT1 hTk hTkPn hRestPn hEffBody hRetBody hRest ih =>
      -- ctx = .frame (.handle h) rest
      -- ctx.bv = rest.bv
      -- After simp: hM : TypedC F D Θ' (rest.bv ++ Γ) M τ₁ ē'
      simp [EvalCtx.boundVariables] at hM
      -- TODO: use well-formedness of ctx. No need to fill this in yet.
      have hΘ' : Θ' ⊆ h.eff.params.toFinset := by sorry
      have hPn : pnChoreo Γ (rest.fill M) ⊆ h.eff.params.toFinset := by
        have hPn' := (evalCtx_fill_pn Γ rest M).1
        have hPnM := lem_pn_in_pctx F D hWFF hWFD Θ' (rest.boundVariables ++ Γ) M τ₁ ē' hM
        exact Finset.Subset.trans hPn'
          (Finset.union_subset hRestPn (Finset.Subset.trans hPnM.1 hΘ'))
      -- Cannot apply ih directly due to effects mismatch (see above).

      exact TypedC.handle (F := F) (D := D) Θ Γ (rest.fill M) h τ₂ ē qs rs sig
        hSig hName hSigPs hLen hNodup hIn hT1 hTk hTkPn hEffBody hRetBody
        (ih M hM)
  | sub Θ Γ ℰ Θ' τ₁ τ₂ τ₁' τ₂' ē₁ ē₂ ē₁' ē₂'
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

-- lem_effectsToContexts (Effects to Contexts)
-- If Θ ; Γ ⊢ ℰ[M] : τ | ē, then there exists θ',τ',ē' such that
--   Θ ; Γ ⊢ ℰ : Θ' ; τ' | ē' → τ | ē   and   Θ' ; bv(ℰ) ++ Γ ⊢ M : τ' | ē'.
theorem lem_effectsToContexts
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (ctx : EvalCtx) (M : Choreo) (τ : Ty) (ē : List Effect)
    (hM : TypedC F D Θ Γ (ctx.fill M) τ ē) :
    ∃ (Θ' : PCtx) (τ' : Ty) (ē' : List Effect),
      TypedEC F D Θ Γ ctx Θ' τ' τ ē' ē ∧
      TypedC F D Θ' (ctx.boundVariables ++ Γ) M τ' ē' := by
  -- Generalise Θ, Γ, ē so the letA ans case can extend Γ to t :: Γ via the IH.
  induction ctx generalizing Θ Γ τ ē with
  | nil =>
      simp [EvalCtx.fill, EvalCtx.boundVariables] at hM ⊢
      exact ⟨Θ, τ, ē, TypedEC.empty Θ Γ τ ē, hM⟩
  | frame f rest ih =>
      match f with
      | .appL m₂ =>
        simp only [EvalCtx.fill, Frame.fill] at hM
        obtain ⟨t, ps, hm1, hm2⟩ := lem_inv_app F D hWFF hWFD Θ Γ (rest.fill M) m₂ τ ē hM
        simp only [EvalCtx.boundVariables]
        obtain ⟨Θ', τ', ē', hRest, hHole⟩ := ih Θ Γ (.arrow t ps ē τ) ē hm1
        exact ⟨Θ', τ', ē', TypedEC.appL Θ Γ rest Θ' m₂ ps τ' t τ ē ē' hRest hm2, hHole⟩
      | .appR v =>
        simp only [EvalCtx.fill, Frame.fill] at hM
        obtain ⟨t, ps, hv, hm⟩ := lem_inv_app F D hWFF hWFD Θ Γ (.val v) (rest.fill M) τ ē hM
        simp only [EvalCtx.boundVariables]
        obtain ⟨Θ', τ', ē', hRest, hHole⟩ := ih Θ Γ t ē hm
        exact ⟨Θ', τ', ē', TypedEC.appR Θ Γ rest Θ' v ps τ' t τ ē ē' hRest (lem_val_EffectFree F D hWFF hWFD Θ Γ v _ ē hv), hHole⟩
      | .ite mt me =>
        simp only [EvalCtx.fill, Frame.fill] at hM
        obtain ⟨p, hpΘ, hm, hmt, hme⟩ := lem_inv_ite F D Θ Γ (rest.fill M) mt me τ ē hM
        simp only [EvalCtx.boundVariables]
        obtain ⟨Θ', τ', ē', hRest, hHole⟩ := ih Θ Γ (.baseat "Bool" p) ē hm
        exact ⟨Θ', τ', ē', TypedEC.ite Θ Γ rest Θ' p [] mt me τ' τ ē ē' hpΘ hRest hmt hme, hHole⟩
      | .letL t m₂ =>
        simp only [EvalCtx.fill, Frame.fill] at hM
        obtain ⟨ht, hm1, hm2⟩ := lem_inv_letIn F D Θ Γ t (rest.fill M) m₂ τ ē hM
        simp only [EvalCtx.boundVariables]
        obtain ⟨Θ', τ', ē', hRest, hHole⟩ := ih Θ Γ t ē hm1
        exact ⟨Θ', τ', ē', TypedEC.letL Θ Γ rest Θ' m₂ [] t τ' τ ē ē' ht hRest hm2, hHole⟩
      | .handle h =>
        simp only [EvalCtx.fill, Frame.fill] at hM
        obtain ⟨t, ē₀, qs, rs, sig,
          hSub, hESub, hSig, hName, hSigPs, hLen, hNodup, hIn, hT1, hTk, hTkPn,
          hEffBody, hRetBody, hRest'⟩ := lem_inv_handle F D Θ Γ (rest.fill M) h τ ē hM
        simp only [EvalCtx.boundVariables]
        obtain ⟨Θ', τ', ē', hRest, hHole⟩ := ih h.eff.params.toFinset Γ h.retVarTy (h.eff :: ē₀) hRest'
        have hPn' : EvalCtx.pn Γ rest ⊆ h.eff.params.toFinset := by
          have hPnRest := lem_pn_in_pctx F D hWFF hWFD h.eff.params.toFinset Γ _ _ _ hRest'
          exact Finset.Subset.trans (evalCtx_fill_pn Γ rest M).2.1 hPnRest.1
        -- TODO: require a well-formedness lemma of evaluation contexts
        have hΘ : Θ' ⊆ h.eff.params.toFinset := by sorry
        have hHdl := TypedEC.hdl Θ Γ rest Θ' h τ' t ē₀ ē' qs rs sig hSig hName hSigPs hLen hNodup hIn hT1 hTk hTkPn hPn' hEffBody hRetBody hRest
        have hPnHole := lem_pn_in_pctx F D hWFF hWFD Θ' (rest.boundVariables ++ Γ) M τ' ē' hHole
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
        simp only [EvalCtx.boundVariables]
        exact ⟨Θ', τ', ē', TypedEC.letR Θ Γ rest Θ' m t τ' τ ē ē' ht hRest hm, hHole⟩
      | .selA p q l =>
        simp only [EvalCtx.fill, AnsCtx.fill] at hM
        obtain ⟨hp, hq, hm⟩ := lem_inv_sel F D Θ Γ p q l (rest.fill M) τ ē hM
        simp only [EvalCtx.boundVariables]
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
-- If Θ ; Γ ⊢ M : τ | ē  and  pnChoreo Γ M ⊊ eff.params,  then
--   Θ ; Γ ⊢ M : eraseEffTy eff τ | eraseEffRow eff ē.
--
-- Note: the formal statement does not require eff ∈ ē; the result holds vacuously when eff ∉ ē.
theorem lem_effectErase
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (M : Choreo) (τ : Ty) (ē : List Effect) (eff : Effect)
    (hM  : TypedC F D Θ Γ M τ ē)
    (hPn : pnChoreo Γ M ⊆ eff.params.toFinset ∧ pnChoreo Γ M ≠ eff.params.toFinset) :
    TypedC F D Θ Γ M τ (eraseEffRow eff ē) := by
  -- sorry
  by_cases hEff : eff ∈ ē
  · sorry
  · have hSame : eraseEffRow eff ē = ē := by
      simp [eraseEffRow]
      intro a ha
      by_cases hEq : a = eff
      · rw [hEq] at ha; contradiction
      · exact hEq
    rw [hSame]
    exact hM
  -- Proof: Structural induction on hM (mutual induction on TypedC/TypedH needed).
  -- induction hM with
  -- | com Γ p q c hp hq =>
  --   simp [eraseEffRow]
  --   exact TypedC.com (F := F) (D := D) Θ Γ p q c hp hq
  -- | var Γ x t hIn hPn' =>
  --   simp [eraseEffRow]
  --   exact TypedC.var Θ Γ x t hIn hPn'
  -- | sel Γ p q l m t ē hp hq hm ihm =>
  --   simp [pnChoreo] at hPn
  --   exact TypedC.sel Θ Γ p q l m t (eraseEffRow eff ē) hp hq (ihm ⟨hPn.1.2.2, by sorry⟩)
  -- | abs Γ t t' ps ē body hBody hPn' hPnTy ihBody =>
  --   simp [pnChoreo, pnVal] at hPn
  --   have hTySub : TySub (t.arrow ps (eraseEffRow eff ē) t') (t.arrow ps ē t') := by sorry
  --   have habs := TypedC.abs Θ Γ t t' ps (eraseEffRow eff ē) body (ihBody ⟨hPn.1.2, by sorry⟩) hPn' (by rw [hErase] at hPnTy; exact hPnTy)
  --   -- rw [←hErase] at habs
  --   have hPnBody := lem_pn_in_pctx F D Θ (t :: Γ) body t' ē hBody
  --   have hPnabs := lem_pn_in_pctx _ _ _ _ _ _ _ habs
  --   exact TypedC.sub Θ Γ _ (t.arrow ps (eraseEffRow eff ē) t') (t.arrow ps ē t') [] [] habs hPnabs.2.1 (by simp [pnEffRow]) (TySub.refl _) (by simp [EffRow.sub])
  -- | app Γ m1 m2 t t' ps ē hm1 hm2 ihm1 ihm2 =>
  --   simp [pnChoreo] at hPn
  --   have hErase : t.arrow ps ē t' = t.arrow ps (eraseEffRow eff ē) t' := by sorry
  --   have happ := TypedC.app Θ Γ m1 m2 t t' ps (eraseEffRow eff ē) (ihm1 ⟨hPn.1.1, by sorry⟩) (ihm2 ⟨hPn.1.2.2, by sorry⟩)
  --   rw [←hErase] at happ
  --   exact happ
  -- | letIn Γ t m1 m2 t' ē₁ ē₂ hm1 hm2 ihm1 ihm2 =>
  --   simp [pnChoreo] at hPn


-- ─── Preservation ────────────────────────────────────────────────────────────

private theorem lem_steppable_ctx_empty_binders
    (F : List CEffSig) (D : List CProcDef)
    (ps : List PName)
    (Θ' : PCtx) (Γ : TyCtx) (ctx : EvalCtx)
    (τ₁ τ₂ : Ty) (ē₁ ē₂ : List Effect)
    (hEC : TypedEC F D ps.toFinset Γ ctx Θ' τ₁ τ₂ ē₁ ē₂)
    (hSteppable : SteppableAll ps Γ ctx) :
    ctx.boundVariables = [] := by
  -- induction ctx with
  -- | nil => rfl
  -- | frame f rest ih =>
  --   have hSteppable' : SteppableAll ps Γ rest := by
  --     intro p hp
  --     cases hSteppable p hp with
  --     | frame f _ hRest' => exact hRest'
  --   simp [EvalCtx.boundVariables]
  --   cases hEC with
  --   | sub Θ Γ _ Θ' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hInner =>
  --     exact ih hSteppable' hEC
  generalize hΘ : ps.toFinset = Θ at hEC
  induction hEC generalizing ps with
  | empty Γ τ ē => simp [EvalCtx.boundVariables]
  | appL Θ Γ rest Θ' m₂ ps' τ₁ τ₂ τ₃ ē ē' hRest hm₂ ih =>
    simp [EvalCtx.boundVariables]
    have hSteppable' : SteppableAll ps Γ rest := by
      intro p hp
      cases hSteppable p hp with
      | frame f _ hRest' => exact hRest'
    exact ih ps hSteppable' hΘ
  | appR Θ Γ rest Θ' v ps' τ₁ τ₂ τ₃ ē ē' hRest hv ih =>
    simp [EvalCtx.boundVariables]
    have hSteppable' : SteppableAll ps Γ rest := by
      intro p hp
      cases hSteppable p hp with
      | frame f _ hRest' => exact hRest'
    exact ih ps hSteppable' hΘ
  | ite Θ Γ rest Θ' p ps' mt me τ₁ τ₂ ē ē' hp hRest hmt hme ih =>
    simp [EvalCtx.boundVariables]
    have hSteppable' : SteppableAll ps Γ rest := by
      intro p hp
      cases hSteppable p hp with
      | frame f _ hRest' => exact hRest'
    exact ih ps hSteppable' hΘ
  | letL Θ Γ rest Θ' m₂ _ t τ₁ τ₂ ē ē' hPn hRest hm₂ ih =>
    simp [EvalCtx.boundVariables]
    have hSteppable' : SteppableAll ps Γ rest := by
      intro p hp
      cases hSteppable p hp with
      | frame f _ hRest' => exact hRest'
    exact ih ps hSteppable' hΘ
  | letR Θ Γ rest Θ' m t τ₁ τ₂ ē ē' hPn hRest hm ih =>
    simp [SteppableAll] at hSteppable
    -- TODO: pnTy t is not empty
    have hpInt : ∃ p, p ∈ pnTy t := by sorry
    rcases hpInt with ⟨p, hp⟩
    rw [←hΘ] at hPn
    -- TODO: show p ∈ ps using hp and hPn
    cases hSteppable p (by sorry) with
    | ans a _ hPn' hRest' => simp [AnsCtx.pn] at hPn'; obtain ⟨hp', _⟩ := hPn'; contradiction
  | selA Θ Γ rest Θ' p q l τ₁ τ₂ ē ē' hp hq hRest ih =>
    simp [SteppableAll] at hSteppable
    -- TODO: show p ∈ ps using hp and hΘ
    cases hSteppable p (by sorry) with
    | ans a _ hPn' hRest' => simp [AnsCtx.pn] at hPn'
  | hdl Θ Γ rest Θ' h τ₁ τ₂ ē ē' qs rs sig
        hSig hName hSigPs hLen hNodup hIn hT1 hTk hTkPn hRestPn hEffBody hRetBody hRest ih =>
    simp [EvalCtx.boundVariables]
    have hSteppable' : SteppableAll h.eff.params Γ rest := by
      intro p hp
      -- TODO: show p ∈ h.eff.params.toFinset using hp, hIn, and hΘ
      cases hSteppable p (by sorry) with
      | frame f _ hRest' => exact hRest'
    exact ih h.eff.params hSteppable' (by simp)
  | sub Θ Γ ℰ Θ' τ₁ τ₂ τ₁' τ₂' ē₁ ē₂ ē₁' ē₂'
        hPnτ₁' hPnτ₂' hPnē₁' hPnē₂' hτ₁Sub hτ₂Sub hē₁Sub hē₂Sub hInner ih =>
    exact ih ps hSteppable hΘ

-- lem_preservationSmall (Small Step Preservation)
-- If Θ ; Γ ⊢ M : τ | ē  and  F D ⊢ M ↦^lbl M',
-- then Θ ; Γ ⊢ M' : τ | ē.
-- Proof: By induction on the typing derivation hM, so that the sub case gets a usable IH.
theorem lem_preservationSmall
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (M M' : Choreo) (τ : Ty) (ē : List Effect) (lbl : CLabel)
    (hM  : TypedC F D Θ Γ M τ ē)
    (hRed : ChoreoRed F D Γ M lbl M') :
    TypedC F D Θ Γ M' τ ē := by
  revert M' lbl hRed
  induction hM with
  | sub Θ Γ m t t' ē1 ē2 hInner hTyPn hEffPn hTySub hEffSub ih =>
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
  | com Θ Γ p q α hpΘ hqΘ =>
    generalize h : Choreo.val (Val.com p q) = M_gen
    intro M' lbl hRed
    cases hRed with
    | commute f a m _ => cases f <;> simp_all [Frame.fill]
    | _ => simp_all
  | var Θ Γ x t hLookup hPn =>
    generalize h : Choreo.val (Val.var x) = M_gen
    intro M' lbl hRed
    cases hRed with
    | commute f a m _ => cases f <;> simp_all [Frame.fill]
    | _ => simp_all
  | const Θ Γ c p α hpΘ =>
    generalize h : Choreo.val (Val.const c p) = M_gen
    intro M' lbl hRed
    cases hRed with
    | commute f a m _ => cases f <;> simp_all [Frame.fill]
    | _ => simp_all
  | abs Θ Γ t t' ps ē body hBody hPn hPnEq =>
    generalize h : Choreo.val (Val.lam t body) = M_gen
    intro M' lbl hRed
    cases hRed with
    | commute f a m _ => cases f <;> simp_all [Frame.fill]
    | _ => simp_all
  | raise Θ Γ ps qs t1 t2 sig eff hSig hIn hName hSigPs hEffPs hLen hNodup hT1 hT2 =>
    generalize h : Choreo.val (Val.raise eff) = M_gen
    intro M' lbl hRed
    cases hRed with
    | commute f a m _ => cases f <;> simp_all [Frame.fill]
    | _ => simp_all
  -- ── sel case ─────────────────────────────────────────────────────────────────
  -- Only ChoreoRed.select applies; commute is impossible since Frame.fill never
  -- produces .select. The reduction is .select p q l m → m; return hm.
  | sel Θ Γ p q l m τ ē hp hq hm ih =>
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
  | app Θ Γ m1 m2 t t' ps ē hm1 hm2 ihm1 ihm2 =>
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
        (lem_pn_in_pctx F D hWFF hWFD Θ (ty :: Γ) body t' ē hBody).2.2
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
      have hm1Pn := lem_pn_in_pctx F D hWFF hWFD Θ Γ (.val (.com p q)) (.arrow t ps ē (.baseat α q)) ē hm1
      simp [pnTy] at hm1Pn
      exact TypedC.sub Θ Γ _ (.baseat α q) (.baseat α q) [] ē
        (TypedC.const Θ Γ c q α hqΘ) (by simp only [pnTy]; intro a ha; simp at ha; subst ha; exact hqΘ) hm1Pn.2.2 (TySub.refl _) (List.nil_subset _)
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
  | ite Θ Γ m mt me p τ ē hp hm hmt hme ihm ihmt ihme =>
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
  | letIn Θ Γ t1 t2 m1 m2 ē ht hm1 hm2 ihm1 ihm2 =>
    generalize h : Choreo.letIn t1 m1 m2 = M_gen
    intro M' lbl hRed
    cases hRed with
    | letVal ty v m_body =>
      -- h : .letIn t1 m1 m2 = .letIn ty (.val v) m_body
      -- → t1 = ty, m1 = .val v, m2 = m_body
      simp only [Choreo.letIn.injEq] at h
      have ht_eq := h.1; have hm1_eq := h.2.1; have hm2_eq := h.2.2
      subst ht_eq; subst hm1_eq; subst hm2_eq
      exact lem_varSub_choreo F D hWFF hWFD Θ Γ m2 v t2 t1 ē hm2 (lem_val_EffectFree F D hWFF hWFD Θ Γ v t1 ē hm1)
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
            hm' (lem_weakening_general F D Θ Γ [t_a] [t1] m2 t2 ē hm2)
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
  | call Θ Γ f ps qs t ē body hDef hLen hNodup hPs =>
    generalize h : Choreo.call f ps = M_gen
    intro M' lbl hRed
    cases hRed with
    | def_ f' ps' qs' t' ē' body' hDef' hLen' hNodup' =>
      -- Use hWFD and hDef, hDef' to show f = f', ps = ps', qs = qs', t = t', ē = ē', body = body'.
      -- Then, hWFD also implies TypedC F D ps.toFinset ... body t ē.
      -- Finish using lem_procsub_in_choreo.
      sorry
    | commute f' a m' _ => cases f' <;> simp_all [Frame.fill]
    | _ => simp_all
  -- ── handle case ──────────────────────────────────────────────────────────────
  -- Applicable rules: handle (effect firing), return_ (return), commute (with .handle frame).
  | handle Θ Γ m h t ē qs rs sig
      hSig hName hSigPs hLen hNodup hIn hT1 hTk hTkPn hEff hRet hm ihm ihEff ihRet =>
    generalize hEq : Choreo.handle m h = M_gen
    intro M' lbl hRed
    cases hRed with
    | handle sig' ctx h_eff v hStep hSig hNotBound =>
      -- effect firing: complex proof obligation
      simp only [Choreo.handle.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      obtain ⟨Θ', τ', ē', hCtx, hHole⟩ := lem_effectsToContexts F D hWFF hWFD h.eff.params.toFinset Γ ctx _ h.retVarTy _ hm
      obtain ⟨t', ps', hRaise, hv⟩ := lem_inv_app F D hWFF hWFD _ _ _ _ _ _ hHole
      obtain ⟨_, _, sig'', ps'', ē'', t1, t2, hSig', hPs, hName', hSigPs', hEffPs', hLen', hEffMem, hT1Sub, hT2Sub, hT⟩ := lem_inv_raise F D _ _ _ _ _ hRaise
      have hSigEq : sig' = sig'' := by sorry -- TODO: use hWFF.1
      subst hSigEq
      have hSigEq' : sig = sig' := by sorry -- TODO: use hWFF.1
      subst hSigEq'
      obtain ⟨rfl⟩ := hSigPs.symm.trans hSigPs'
      subst hEffPs'

      simp only [Ty.arrow.injEq] at hT
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hT

      have hCtxEmpty := by exact lem_steppable_ctx_empty_binders F D h.eff.params Θ' Γ ctx _ _ _ _ hCtx hStep
      rw [hCtxEmpty] at hv

      obtain ⟨hPnM, hPnτ', hPnē'⟩ := lem_pn_in_pctx F D hWFF hWFD _ _ _ _ _ hHole

      have hPnT1 : pnTy (substPNamesTy qs h.eff.params sig.argType) ⊆ h.eff.params.toFinset := by
        simp [WFEffSigs, WFEffSig] at hWFF
        have hPnArgType := (hWFF.2 sig hSig).2.1
        rw [hSigPs] at hPnArgType
        -- TODO: because pnTy sig.argType ⊆ qs, everything is substituted to something in h.eff.params, hence the conclusion
        sorry
      have hPnT2 : pnTy (substPNamesTy qs h.eff.params sig.retType) ⊆ Θ' := by
        simp [WFEffSigs, WFEffSig] at hWFF
        have hPnRetType := (hWFF.2 sig hSig).2.2
        rw [hSigPs] at hPnRetType
        -- TODO: similar to above case
        sorry

      -- Θ ; Γ, T₂[qs/h.eff.params] ⊢ v : T₂[qs/h.eff.params] | ē
      have hy :=
        TypedC.sub _ _ _ (substPNamesTy qs h.eff.params sig.retType) (substPNamesTy qs h.eff.params sig.retType) _ ē'
        (TypedC.var (D := D) (F := F) Θ' (ctx.boundVariables ++ (substPNamesTy qs h.eff.params sig.retType) :: Γ) ctx.boundVariables.length _ (by simp) hPnT2)
        hPnT2 hPnē' (TySub.refl _) (by simp [EffRow.sub])

      have hCtx' : TypedEC F D h.eff.params.toFinset ((substPNamesTy qs h.eff.params sig.retType) :: Γ) (shiftEvalCtx 0 1 ctx) Θ' (substPNamesTy qs h.eff.params sig.retType) h.retVarTy ē' (h.eff :: ē) := by
        have hCtxSub := TypedEC.sub _ _ ctx _ _ _ _ _ ē' (h.eff :: ē) ē' (h.eff :: ē)
          hPnT2
          (Finset.Subset.trans (lem_pn_in_pctx F D hWFF hWFD _ _ _ _ _ hm).2.1 (by sorry))
          hPnē'
          -- TODO: combine
          (by sorry)
          hT2Sub (TySub.refl _) (by simp [EffRow.sub]) (by simp [EffRow.sub]) hCtx
        exact lem_weakening_ctx F D _ _ [substPNamesTy qs h.eff.params sig.retType] ctx _ _ _ _ _ hCtxSub

      have hCtxbv : (shiftEvalCtx 0 1 ctx).boundVariables = ctx.boundVariables := by sorry
      have hSub := lem_contextSub F D hWFF hWFD h.eff.params.toFinset Θ' _ _ (Choreo.val (Val.var (List.length ctx.boundVariables))) _ _ _ _ hCtx'
        (by rw [hCtxbv]; exact hy)

      -- Θ ; Γ, T₂[qs/h.eff.params] ⊢ handle (ctx.fill (var ctx.depth)) h : t | ē
      have hHandle : TypedC F D Θ (substPNamesTy qs h.eff.params sig.retType :: Γ) (((shiftEvalCtx 0 1 ctx).fill (Choreo.val (Val.var (ctx.boundVariables.length)))).handle (shiftCHandler 0 1 h)) t ē := by
        cases h with
        | mk eff tx tk body_eff tr body_ret =>
          simp [shiftCHandler, CHandler.eff]
          exact TypedC.handle Θ _ _ _ _ _ _ _ sig hSig hName hSigPs hLen hNodup hIn hT1 hTk hTkPn
            (by simp [CHandler.effVarTy, CHandler.effBody, CHandler.contVarTy]; simp [CHandler.effVarTy, CHandler.effBody, CHandler.contVarTy] at hEff; exact lem_weakening_general F D _ Γ [substPNamesTy qs eff.params sig.retType] [tk, tx] _ _ _ hEff)
            (by simp [CHandler.retVarTy, CHandler.retBody]; simp [CHandler.retVarTy, CHandler.retBody] at hRet; exact lem_weakening_general F D _ Γ [substPNamesTy qs eff.params sig.retType] [tr] _ _ _ hRet)
            (by simp [CHandler.eff, CHandler.retVarTy]; simp [CHandler.eff, CHandler.retVarTy] at hSub; exact hSub)

      have hPnAbs : pnTy ((substPNamesTy qs h.eff.params sig.retType).arrow rs ē t) =
        pnVal Γ (Val.lam (substPNamesTy qs h.eff.params sig.retType)
          (((shiftEvalCtx 0 1 ctx).fill (Choreo.val (Val.var (List.length ctx.boundVariables)))).handle (shiftCHandler 0 1 h))) := by
          simp only [pnTy, pnVal, pnChoreo]
          sorry

      -- Θ ; Γ ⊢ λ T₂[qs/h.eff.params] . handle (ctx.fill (var ctx.depth)) h : T₂[qs/h.eff.params] → t | []
      have hk : TypedC F D Θ Γ
        (Choreo.val (Val.lam (substPNamesTy qs h.eff.params sig.retType) (((shiftEvalCtx 0 1 ctx).fill (Choreo.val (Val.var (ctx.boundVariables.length)))).handle (shiftCHandler 0 1 h)))) h.contVarTy [] := by
        rw [hTk]
        exact TypedC.abs Θ _ _ _ _ _ _ hHandle (Finset.Subset.trans hPnT2 (Finset.Subset.trans (by sorry) hIn))
          hPnAbs

      -- Θ ; Γ ⊢ v : T₁[qs/h.eff.params] | ē
      have hv' : TypedC F D Θ Γ (Choreo.val v) (substPNamesTy qs h.eff.params sig.argType) [] := by
        have hEffFree := lem_val_EffectFree F D hWFF hWFD _ _ _ _ _ hv
        have hPCtxExt := lem_pctx_extend F D Θ' Θ _ _ _ _ hEffFree (Finset.Subset.trans (by sorry) hIn)
        exact TypedC.sub  _ _ _ _ _ _ _ hPCtxExt
          (Finset.Subset.trans hPnT1 hIn)
          (by simp [pnEffRow]) hT1Sub (by simp [EffRow.sub])

      have hSubv : TypedC F D Θ (h.contVarTy :: Γ) (substChoreo 1 v h.effBody) t ē := by
        rw [←hT1] at hv'
        exact lem_varSub_choreo_generalized F D hWFF hWFD Θ [h.contVarTy] Γ _ _ _ _ _ _ hEff hv'

      rw [hSigPs]

      -- Θ ; Γ ⊢ h.effbody[λ T₂[qs/h.eff.params]. ... /k][T₁[qs/h.eff.params] / x] : t | ē
      exact lem_varSub_choreo F D hWFF hWFD Θ Γ _ _ t _ ē hSubv hk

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
      exact lem_varSub_choreo F D hWFF hWFD Θ Γ h.retBody v t h.retVarTy ē hRet (lem_pctx_extend _ _ _ _ _ _ _ _ (lem_val_EffectFree F D hWFF hWFD _ _ _ _ _ hm) hIn)
    | commute f a m' hPnCommute =>
      cases f with
      | handle h_f =>
        -- .handle (a.fill m') h_f -> a.fill (.handle m' h_f)
        obtain ⟨rfl⟩ := hEq
        cases a with
        | letA t_a m2_a =>
          -- .handle (letIn t_a m2_a m') h -> letIn t_a m2_a (.handle m' h)
          simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill]
          -- simp [pnChoreo] at hPn
          obtain ⟨ht_a, hm_a, hm'⟩ := lem_inv_letIn F D h.eff.params.toFinset Γ t_a m2_a m' h.retVarTy (h.eff :: ē) hm
          have hSameEff : h.eff = (shiftCHandler 0 1 h).eff := by cases h with | mk eff => simp [shiftCHandler, CHandler.eff]
          have hSameEffVarTy : h.effVarTy = (shiftCHandler 0 1 h).effVarTy := by cases h with | mk eff => simp [shiftCHandler, CHandler.effVarTy]
          have hSameContVarTy : h.contVarTy = (shiftCHandler 0 1 h).contVarTy := by cases h with | mk eff => simp [shiftCHandler, CHandler.contVarTy]
          have hSameRetVarTy : h.retVarTy = (shiftCHandler 0 1 h).retVarTy := by cases h with | mk eff retBody => simp [shiftCHandler, CHandler.retVarTy]

          have hEff' : TypedC F D Θ (h.contVarTy :: h.effVarTy :: t_a :: Γ) (shiftCHandler 0 1 h).effBody t ē := by
            have hEffBody : (shiftCHandler 0 1 h).effBody = (shiftChoreo 2 1 h.effBody) := by
              cases h with | mk eff effBody => simp [shiftCHandler, CHandler.effBody]
            rw [hEffBody]
            exact lem_weakening_general F D Θ Γ [t_a] [h.contVarTy, h.effVarTy] h.effBody t ē hEff

          have hRet' : TypedC F D Θ (h.retVarTy :: t_a :: Γ) (shiftCHandler 0 1 h).retBody t ē := by
            have hRetBody : (shiftCHandler 0 1 h).retBody = (shiftChoreo 1 1 h.retBody) := by
              cases h with | mk eff retBody => simp [shiftCHandler, CHandler.retBody]
            rw [hRetBody]
            exact lem_weakening_general F D Θ Γ [t_a] [h.retVarTy] h.retBody t ē hRet

          simp [AnsCtx.pn, AnsCtx.binders] at hPnCommute
          have hm_a' : TypedC F D Θ Γ m2_a t_a ē := by
            -- Proof sketch:
            -- 1. We have hPn.2.1 : pnChoreo Γ m2_a ⊆ h.eff.params and hPn.2.2 : pnChoreo (t_a :: Γ) m' ⊆ h.eff.params.
            -- 2. Suppose pnChoreo Γ m2_a = h.eff.params. Then by hPn.2.1, pnChoreo (t_a :: Γ) m' ⊆ pnChoreo Γ m2_a, which contradicts hPnCommute.
            -- 3. Therefore, pnChoreo Γ m2_a ⊂ h.eff.params.
            -- 4. By lem_effectErase, we can erase h.eff from the typing of m2_a.
            sorry

          rw [hSameEff] at hName hLen hNodup hT1 hTk hTkPn hm'
          rw [hSameEffVarTy] at hT1 hEff'
          rw [hSameRetVarTy] at hRet' hm'
          rw [hSameContVarTy] at hTk hTkPn hEff'
          have hHandle := TypedC.handle Θ (t_a :: Γ) m' (shiftCHandler 0 1 h) t ē qs rs sig
            hSig hName hSigPs hLen hNodup (by rw [hSameEff] at hIn; exact hIn) hT1 hTk hTkPn hEff' hRet' hm'
            -- (lem_weakening_general F D Θ Γ [t'] t_a m2 t1 (h.eff :: ē) hm_a)
          exact TypedC.letIn (F := F) (D := D) Θ Γ t_a t m2_a (.handle m' (shiftCHandler 0 1 h)) ē (Finset.Subset.trans ht_a hIn) hm_a' hHandle
        | selA p q l =>
          -- .handle (selA p q l m') h -> selA p q l (.handle m' h)
          simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill, shiftCHandler_zero]
          -- simp [pnChoreo] at hPn
          obtain ⟨hp, hq, hm'⟩ := lem_inv_sel F D h.eff.params.toFinset Γ p q l m' h.retVarTy (h.eff :: ē) hm
          have hHandle := TypedC.handle Θ Γ m' h t ē qs rs sig
            hSig hName hSigPs hLen hNodup hIn hT1 hTk hTkPn hEff hRet hm'
          exact TypedC.sel Θ Γ _ _ _ _ _ _ (hIn hp) (hIn hq) hHandle
      | _ => simp_all [Frame.fill]
    | _ => simp_all

-- thm_preservation (Preservation)
-- If Θ ; Γ ⊢ M : τ | ē  and  F D ⊢ M --lbl--> M',
-- then Θ ; Γ ⊢ M' : τ | ē.
theorem thm_preservation
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (M M' : Choreo) (τ : Ty) (ē : List Effect) (lbl : EvalLabel)
    (hM   : TypedC F D Θ Γ M τ ē)
    (hStep : ChoreoStep F D Γ M lbl M') :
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
      obtain ⟨Θ', τ', ē', hCtx, hHole⟩ := lem_effectsToContexts F D hWFF hWFD Θ Γ ctx M1 τ ē hM
      have hM2 := lem_preservationSmall F D hWFF hWFD Θ' (ctx.boundVariables ++ Γ) M1 M2 τ' ē' (.com p q) hHole hRed
      exact lem_contextSub F D hWFF hWFD Θ Θ' Γ ctx M2 τ' τ ē' ē hCtx hM2
  | sel p q l =>
    cases hStep with
    | sel p q l ctx M1 M2 hRed =>
      obtain ⟨Θ', τ', ē', hCtx, hHole⟩ := lem_effectsToContexts F D hWFF hWFD Θ Γ ctx M1 τ ē hM
      have hM2 := lem_preservationSmall F D hWFF hWFD Θ' (ctx.boundVariables ++ Γ) M1 M2 τ' ē' (.sel p q l) hHole hRed
      exact lem_contextSub F D hWFF hWFD Θ Θ' Γ ctx M2 τ' τ ē' ē hCtx hM2
  | tau =>
    cases hStep with
    | tau p ps ctx M1 M2 hRed hP hPStep =>
      obtain ⟨Θ', τ', ē', hCtx, hHole⟩ := lem_effectsToContexts F D hWFF hWFD Θ Γ ctx M1 τ ē hM
      have hM2 := lem_preservationSmall F D hWFF hWFD Θ' (ctx.boundVariables ++ Γ) M1 M2 τ' ē' (.parts ps) hHole hRed
      exact lem_contextSub F D hWFF hWFD Θ Θ' Γ ctx M2 τ' τ ē' ē hCtx hM2
    | tau_norm p ctx M1 M2 hRed =>
      obtain ⟨Θ', τ', ē', hCtx, hHole⟩ := lem_effectsToContexts F D hWFF hWFD Θ Γ ctx M1 τ ē hM
      have hM2 := lem_preservationSmall F D hWFF hWFD Θ' (ctx.boundVariables ++ Γ) M1 M2 τ' ē' (.norm) hHole hRed
      exact lem_contextSub F D hWFF hWFD Θ Θ' Γ ctx M2 τ' τ ē' ē hCtx hM2

-- ─── Progress ────────────────────────────────────────────────────────────────

-- lem_progressEff (Progress with Effects)
-- If Θ ; [] ⊢ M : τ | ē, then one of the following holds:
--   (1) M is a value,
--   (2) ∃ M' lbl, ChoreoStep D [] M lbl M',
--   (3) M = ℰ[raise eff V] where eff ∈ ē, eff ∉ bh(ℰ), and the parameters of eff are steppable in ℰ.
theorem lem_progressEff
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (M : Choreo) (τ : Ty) (ē : List Effect)
    (hM : TypedC F D Θ [] M τ ē) :
    -- Case 1: M is a value
    (∃ v : Val, M = .val v) ∨
    -- Case 2: M steps
    (∃ (M' : Choreo) (lbl : EvalLabel), ChoreoStep F D [] M lbl M') ∨
    -- Case 3: M decomposes as ℰ[raise eff V] with unhandled effect
    (∃ (ctx : EvalCtx) (eff : Effect) (v : Val),
        eff ∈ ē ∧
        SteppableAll eff.params [] ctx ∧
        eff ∉ ctx.boundHandlers ∧
        ctx.fill (.app (.val (.raise eff)) (.val v)) = M) := by
  generalize hΓ : [] = Γ at hM
  induction hM with
  | com Θ Γ p q α hpΘ hqΘ => exact Or.inl ⟨Val.com p q, by simp⟩
  | var Θ Γ x t hLookup hPn => exact Or.inl ⟨Val.var x, by simp⟩
  | const Θ Γ c p α hpΘ => exact Or.inl ⟨Val.const c p, by simp⟩
  | abs Θ Γ t t' ps ē body hBody hPn hPnEq => exact Or.inl ⟨Val.lam t body, by simp⟩
  | raise Θ Γ ps qs t1 t2 sig eff hSig hIn hName hSigPs hEffPs hLen hNodup hT1 hT2 =>
    exact Or.inl ⟨Val.raise eff, by simp⟩
  | sel Θ Γ p q l m τ ē hp hq hm ih =>
      exact Or.inr (Or.inl ⟨m, .sel p q l,
        ChoreoStep.sel p q l EvalCtx.nil _ _ (ChoreoRed.select p q l m) (Steppable.hole p Γ) (Steppable.hole q Γ)⟩)
  | app Θ Γ m1 m2 t t' ps ē hm1 hm2 ihm1 ihm2 =>
    match ihm1 hΓ with
    | Or.inl ⟨v, hVal⟩ =>
      cases m1 with
      | val v =>
        simp [Choreo.val.injEq] at hVal
        subst hVal
        cases hm1 with
        | com Θ' Γ' p q α hpΘ' hqΘ' => sorry
        | abs Θ' Γ' t1 t2 ps' ē' body hBody hPn hPnEq =>
          -- TODO: show that pnVal Γ v is never empty
          have hP : ∃p, p ∈ pnVal Γ (.lam t body) := by sorry
          rcases hP with ⟨p, hp⟩
          exact Or.inr (Or.inl ⟨_, _, ChoreoStep.tau_norm p EvalCtx.nil _ _ (ChoreoRed.app t body m2) (Steppable.hole p Γ)⟩)
        | var _ _ _ _ hLookup => rw [←hΓ] at hLookup; cases hLookup
        | sub _ _ _ _ _ _ _ hInner hPnTy hPnEff hTySub hEffSub =>
          -- TODO: a better inversion lemma for values.
          -- Note that the raise case should be covered in this case.
          sorry
      | _ => cases hVal
    | Or.inr (Or.inl ⟨M', lbl, hStep⟩) =>
      -- TODO: case work on hStep, or an auxiliary lemma
      exact Or.inr (Or.inl ⟨M', lbl, by sorry⟩)
    | Or.inr (Or.inr ⟨ctx, eff, v, hEffIn, hSteppable, hUnbound, hDecomp⟩) =>
      have hSteppable' : SteppableAll eff.params Γ (EvalCtx.frame (Frame.appL m2) ctx) := by
        simp [SteppableAll]
        intro p hp
        exact Steppable.frame p Γ (Frame.appL m2) ctx (hSteppable p hp)
      have hDecomp' : (EvalCtx.frame (Frame.appL m2) ctx).fill ((Choreo.val (Val.raise eff)).app (Choreo.val v)) = m1.app m2 := by
        simp [EvalCtx.fill, Frame.fill]
        rw [hDecomp]
      exact Or.inr (Or.inr ⟨_, eff, v, hEffIn, hSteppable', hUnbound, hDecomp'⟩)
  | ite Θ Γ m mt me p τ ē hp hm hmt hme ihm ihmt ihme =>
    match ihm hΓ with
    | Or.inl ⟨v, hVal⟩ =>
      -- v is a value of type Bool, so it must be either true or false
      have hBool : ∃b, v = Val.const (.bool b) p := by sorry
      rcases hBool with ⟨b, hb⟩
      rw [hb] at hVal
      cases b with
      | true => rw [hVal]; exact Or.inr (Or.inl ⟨_, _, ChoreoStep.tau p {p} EvalCtx.nil _ _ (ChoreoRed.ifTrue p mt me) (Finset.mem_singleton_self p) (Steppable.hole p Γ)⟩)
      | false => rw [hVal]; exact Or.inr (Or.inl ⟨_, _, ChoreoStep.tau p {p} EvalCtx.nil _ _ (ChoreoRed.ifFalse p mt me) (Finset.mem_singleton_self p) (Steppable.hole p Γ)⟩)
    | Or.inr (Or.inl ⟨M', lbl, hStep⟩) =>
      -- TODO: case work on hStep, or an auxiliary lemma
      exact Or.inr (Or.inl ⟨M', lbl, by sorry⟩)
    | Or.inr (Or.inr ⟨ctx, eff, v, hEffIn, hSteppable, hUnbound, hDecomp⟩) =>
      have hSteppable' : SteppableAll eff.params Γ (EvalCtx.frame (Frame.ite mt me) ctx) := by
        simp [SteppableAll]
        intro p hp
        exact Steppable.frame p Γ (Frame.ite mt me) ctx (hSteppable p hp)
      have hDecomp' : (EvalCtx.frame (Frame.ite mt me) ctx).fill ((Choreo.val (Val.raise eff)).app (Choreo.val v)) = Choreo.ite m mt me := by
        simp [EvalCtx.fill, Frame.fill]
        rw [hDecomp]
      exact Or.inr (Or.inr ⟨_, eff, v, hEffIn, hSteppable', hUnbound, hDecomp'⟩)
  | letIn Θ Γ t1 t2 m1 m2 ē ht hm1 hm2 ihm1 ihm2 =>
    match ihm1 hΓ with
    | Or.inl ⟨v, hVal⟩ =>
      -- TODO: show that pnVal Γ v is never empty
      have hP : ∃p, p ∈ pnVal Γ v := by sorry
      rcases hP with ⟨p, hp⟩
      rw [hVal]
      exact Or.inr (Or.inl ⟨_, .tau, ChoreoStep.tau p _ EvalCtx.nil _ _ (ChoreoRed.letVal t1 v m2) hp (Steppable.hole p Γ)⟩)
    | Or.inr (Or.inl ⟨M', lbl, hStep⟩) =>
      -- TODO: case work on hStep, or an auxiliary lemma
      exact Or.inr (Or.inl ⟨M', lbl, by sorry⟩)
    | Or.inr (Or.inr ⟨ctx, eff, v, hEffIn, hSteppable, hUnbound, hDecomp⟩) =>
      have hSteppable' : SteppableAll eff.params Γ (EvalCtx.frame (Frame.letL t1 m2) ctx) := by
        simp [SteppableAll]
        intro p hp
        exact Steppable.frame p Γ (Frame.letL t1 m2) ctx (hSteppable p hp)
      have hDecomp' : (EvalCtx.frame (Frame.letL t1 m2) ctx).fill ((Choreo.val (Val.raise eff)).app (Choreo.val v)) = Choreo.letIn t1 m1 m2 := by
        simp [EvalCtx.fill, Frame.fill]
        rw [hDecomp]
      exact Or.inr (Or.inr ⟨_, eff, v, hEffIn, hSteppable', hUnbound, hDecomp'⟩)
  | call Θ Γ f ps qs t ē body hDef hLen hNodup hPs =>
    -- TODO: show ps is non-empty, and replace f with p ∈ ps
    exact Or.inr (Or.inl ⟨_, .tau, ChoreoStep.tau f ps.toFinset EvalCtx.nil _ _ (ChoreoRed.def_ f ps qs t ē body hDef hLen hNodup) (by sorry) (Steppable.hole f Γ)⟩)
  | handle Θ Γ m h t ē qs rs sig
      hSig hName hSigPs hLen hNodup hIn hT1 hTk hTkPn hEff hRet hm _ _ ihm=>
    match ihm hΓ with
    | Or.inl ⟨v, hVal⟩ =>
      -- TODO: show that pnVal Γ v is never empty
      have hP : ∃p, p ∈ pnVal Γ v := by sorry
      rcases hP with ⟨p, hp⟩
      rw [hVal]
      exact Or.inr (Or.inl ⟨_, .tau, ChoreoStep.tau p {p} EvalCtx.nil _ _ (ChoreoRed.return_ [p] h v) (Finset.mem_singleton_self p) (Steppable.hole p Γ)⟩)
    | Or.inr (Or.inl ⟨M', lbl, hStep⟩) =>
      -- TODO: case work on hStep, or an auxiliary lemma
      exact Or.inr (Or.inl ⟨M', lbl, by sorry⟩)
    | Or.inr (Or.inr ⟨ctx, eff, v, hEffIn, hSteppable, hUnbound, hDecomp⟩) =>
      by_cases hEffInHandler : eff = h.eff
      · -- The effect is handled by this handler, so it can take a step by the return_ rule.
        -- TODO: eff.params is non-empty
        have hP : ∃p, p ∈ eff.params := by sorry
        rcases hP with ⟨p, hp⟩
        rw [hEffInHandler] at hUnbound hSteppable hp
        rw [←hDecomp, hEffInHandler]
        exact Or.inr (Or.inl ⟨_, .tau, ChoreoStep.tau p h.eff.params.toFinset EvalCtx.nil _ _ (ChoreoRed.handle sig ctx h v hSteppable hSig hUnbound) (List.mem_toFinset.mpr hp) (Steppable.hole p Γ)⟩)
      · have hSteppable' : SteppableAll eff.params Γ (EvalCtx.frame (Frame.handle h) ctx) := by
          simp [SteppableAll]
          intro p hp
          exact Steppable.frame p Γ (Frame.handle h) ctx (hSteppable p hp)
        have hDecomp' : (EvalCtx.frame (Frame.handle h) ctx).fill ((Choreo.val (Val.raise eff)).app (Choreo.val v)) = Choreo.handle m h := by
          simp [EvalCtx.fill, Frame.fill]
          rw [hDecomp]
        exact Or.inr (Or.inr ⟨_, eff, v, (by simp [hEffInHandler] at hEffIn; exact hEffIn), hSteppable', (by simp [EvalCtx.boundHandlers, hUnbound, hEffInHandler]), hDecomp'⟩)
  | sub Θ Γ m t1 t2 ē1 ē2 hInner hTyPn hEffPn hTySub hEffSub ih =>
    match ih hΓ with
    | Or.inl ⟨v, hVal⟩ => exact Or.inl ⟨v, hVal⟩
    | Or.inr (Or.inl ⟨M', lbl, hStep⟩) => exact Or.inr (Or.inl ⟨M', lbl, hStep⟩)
    | Or.inr (Or.inr ⟨ctx, eff, v, hEffIn, hSteppable, hUnbound, hDecomp⟩) =>
      exact Or.inr (Or.inr ⟨ctx, eff, v, hEffSub hEffIn, hSteppable, hUnbound, hDecomp⟩)


-- thm_progress (Progress)
-- If θ ; [] ⊢ M : τ | [], then either M is a value or M steps.
theorem thm_progress
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (M : Choreo) (τ : Ty)
    (Θ : PCtx) (hM : TypedC F D Θ [] M τ []) :
    (∃ v : Val, M = .val v) ∨
    (∃ (M' : Choreo) (lbl : EvalLabel), ChoreoStep F D [] M lbl M') := by
    -- Proof: Apply lem_progressEff and rule out the third case since ē = [].
  have h := lem_progressEff F D hWFF hWFD Θ M τ [] hM
  rcases h with h1 | h2 | ⟨_, eff, _, hEffMem, _⟩
  · exact Or.inl h1
  · exact Or.inr h2
  · simp at hEffMem

end Choreff.Choreo

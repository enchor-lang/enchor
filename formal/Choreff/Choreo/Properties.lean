import Choreff.Choreo.Typing
import Choreff.Choreo.Semantics
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Dedup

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

def eraseEffRow (eff : Effect) (ē : List Effect) : List Effect :=
  ē.filter (· ≠ eff)

-- erase_{F(p̄)}(T): remove effect F(p̄) from all effect rows in T.
-- When F(p̄) ∈ ē for an arrow type, we compensate the pnTy loss by migrating
-- eff.params into the ps field, so that pnTy (eraseEffTy eff τ) = pnTy τ always.
def eraseEffTy (eff : Effect) : Ty → Ty
  | .baseat α p       => .baseat α p
  | .arrow t1 ps ē t2 =>
      .arrow (eraseEffTy eff t1)
             (if eff ∈ ē then ps ++ eff.params else ps)
             (eraseEffRow eff ē)
             (eraseEffTy eff t2)

-- ─── TySub reflexivity ───────────────────────────────────────────────────────

theorem TySub.refl {Θ : PCtx} : ∀ (t : Ty), pnTy t ⊆ Θ → TyEffNodup t → TySub Θ t t := by
  intro t hPn hNodup
  induction t with
  | baseat α p =>
    simp only [pnTy, Finset.singleton_subset_iff] at hPn
    exact TySub.baseat α p hPn
  | arrow t1 ps ē t2 ih1 ih2 =>
    have hPn' := hPn
    simp only [pnTy, Finset.union_subset_iff] at hPn
    obtain ⟨⟨⟨hPs, hT1⟩, hT2⟩, hE⟩ := hPn
    simp [TyEffNodup] at hNodup
    exact TySub.arrow t1 t2 t1 t2 ps ps ē ē (ih1 hT1 hNodup.2.1) (ih2 hT2 hNodup.2.2)
      (Finset.Subset.refl _) hPn' ⟨hE, List.Subset.refl _, hNodup.1⟩ (Finset.Subset.refl _)

-- ─── TySub transitivity ───────────────────────────────────────────────────────

def Ty.depth : Ty → Nat
  | .baseat _ _ => 0
  | .arrow t1 _ _ t2 => 1 + t1.depth + t2.depth

theorem TySub.trans {Θ : PCtx} : ∀ (t₁ t₂ t₃ : Ty), TySub Θ t₁ t₂ → TySub Θ t₂ t₃ → TySub Θ t₁ t₃ := by
  suffices h : ∀ n (t₁ t₂ t₃ : Ty), t₁.depth + t₂.depth + t₃.depth ≤ n →
      TySub Θ t₁ t₂ → TySub Θ t₂ t₃ → TySub Θ t₁ t₃ from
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
    | arrow t1 t1' t2 t2' ps12 ps12' e12 e12' hd12 ho12 hps12 hTheta12 he12 hpt12 =>
      cases h23 with
      | arrow _ _ t3 t3' _ ps3 _ e3 hd23 ho23 hps23 hTheta23 he23 hpt23 =>
        have hd1 : t3.depth + t2.depth + t1.depth ≤ n := by simp [Ty.depth] at hd; omega
        have hd2 : t1'.depth + t2'.depth + t3'.depth ≤ n := by simp [Ty.depth] at hd; omega
        exact .arrow t1 t1' t3 t3' ps12 ps3 e12 e3
          (ih t3 t2 t1 hd1 hd23 hd12)
          (ih t1' t2' t3' hd2 ho12 ho23)
          (Finset.Subset.trans hps12 hps23)
          hTheta23
          ⟨he23.1, List.Subset.trans he12.2.1 he23.2.1, he23.2.2⟩
          (hpt23.trans hpt12)

-- ─── pnEffRow membership ─────────────────────────────────────────────────────

private lemma foldl_union_mem' {α β : Type*} [DecidableEq α]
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

-- (public: also used by `Prophecy/Projection.lean`)
lemma pnEffRow_mem_iff' (ē : List Effect) (p : PName) :
    p ∈ pnEffRow ē ↔ ∃ e ∈ ē, p ∈ pnEff e := by
  unfold pnEffRow; rw [foldl_union_mem']; simp

-- ─── TySub: extract right-side process-name bound ────────────────────────────

private theorem TySub_pnTy_right_subset {Θ : PCtx} {t1 t2 : Ty} (h : TySub Θ t1 t2) : pnTy t2 ⊆ Θ := by
  cases h with
  | baseat α p hp => simp only [pnTy, Finset.singleton_subset_iff]; exact hp
  | arrow _ _ _ _ _ _ _ _ _ _ _ hTheta _ _ => exact hTheta

-- pn-tight: subtyping preserves the participants of a type.
theorem TySub.pnTy_eq {Θ : PCtx} {t1 t2 : Ty} (h : TySub Θ t1 t2) : pnTy t1 = pnTy t2 := by
  cases h with
  | baseat => rfl
  | arrow _ _ _ _ _ _ _ _ _ _ hpn _ _ hpt => exact Finset.Subset.antisymm hpn hpt

private theorem EffRow_sub_pnEffRow_left {Θ : PCtx} {ē1 ē2 : List Effect} (h : EffRow.sub Θ ē1 ē2) :
    pnEffRow ē1 ⊆ Θ := fun p hp => by
  obtain ⟨e, he, hpe⟩ := (pnEffRow_mem_iff' ē1 p).mp hp
  exact h.1 ((pnEffRow_mem_iff' ē2 p).mpr ⟨e, h.2.1 he, hpe⟩)

private theorem EffRow_sub_pnEffRow_right {Θ : PCtx} {ē1 ē2 : List Effect} (h : EffRow.sub Θ ē1 ē2) :
    pnEffRow ē2 ⊆ Θ := h.1

private theorem EffRow_sub_mono {Θ Θ' : PCtx} (hSub : Θ ⊆ Θ') {ē1 ē2 : List Effect}
    (h : EffRow.sub Θ ē1 ē2) : EffRow.sub Θ' ē1 ē2 :=
  ⟨Finset.Subset.trans h.1 hSub, h.2⟩

private theorem TySub_mono {Θ Θ' : PCtx} (hSub : Θ ⊆ Θ') {t1 t2 : Ty}
    (h : TySub Θ t1 t2) : TySub Θ' t1 t2 := by
  induction h with
  | baseat α p hp => exact TySub.baseat α p (hSub hp)
  | arrow t1 t1' t2 t2' ps ps' e1 e2 _ _ hpn hTheta he hpt ih1 ih2 =>
    exact TySub.arrow t1 t1' t2 t2' ps ps' e1 e2 ih1 ih2 hpn
      (Finset.Subset.trans hTheta hSub) (EffRow_sub_mono hSub he) hpt

-- Given TySub Θ t1 t2, we can retract the context to pnTy t2 (the minimal context for t2).
private theorem TySub_self_ctx {Θ : PCtx} {t1 t2 : Ty} (h : TySub Θ t1 t2) :
    TySub (pnTy t2) t1 t2 := by
  induction h with
  | baseat α p _ => exact TySub.baseat α p (by simp [pnTy])
  | arrow t1 t1' t2 t2' ps ps' e1 e2 _ _ hpn _ he hpt ih_d ih_o =>
    apply TySub.arrow
    · -- need TySub (pnTy (.arrow t2 ps' e2 t2')) t2 t1; have ih_d : TySub (pnTy t1) t2 t1
      -- pnTy t1 ⊆ pnTy (.arrow t1 ps e1 t1') ⊆ pnTy (.arrow t2 ps' e2 t2')
      apply TySub_mono _ ih_d
      exact Finset.Subset.trans
        (Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
          Finset.subset_union_left)
        hpn
    · -- need TySub (pnTy (.arrow t2 ps' e2 t2')) t1' t2'; have ih_o : TySub (pnTy t2') t1' t2'
      -- pnTy t2' ⊆ pnTy (.arrow t2 ps' e2 t2')
      apply TySub_mono _ ih_o
      simp only [pnTy]
      exact Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
    · exact hpn
    · exact Finset.Subset.refl _
    · exact ⟨Finset.subset_union_right, he.2⟩
    · exact hpt

-- ─── Commute-only reduction ───────────────────────────────────────────────────
--
-- A single commute step: ℱ[𝒜[M]] → 𝒜[shift(ℱ)[M]] when the condition holds.
-- Condition mirrors ChoreoRed.commute: non-handle frame, OR pn(inner) ⊄ pn(𝒜).
def IsChoreoCommuteStep (Γ : TyCtx) (m m' : Choreo) : Prop :=
  ∃ (f : Frame) (a : AnsCtx) (inner : Choreo),
    m  = f.fill (a.fill inner) ∧
    m' = a.fill ((shiftFrame 0 a.binderCount f).fill inner) ∧
    (¬(∃ H, f = Frame.handle H ∧ H.eff.params.toFinset ⊆ a.blk Γ))

-- Reflexive-transitive closure of commute steps, closed under evaluation contexts.
inductive ChoreoCommuteRed (D : List CProcDef) : TyCtx → Choreo → Choreo → Prop where
  | base (Γ : TyCtx) (m : Choreo) :
      ChoreoCommuteRed D Γ m m
  | step (Γ : TyCtx) (m m'' m' : Choreo) :
      IsChoreoCommuteStep Γ m m'' →
      ChoreoCommuteRed D Γ m'' m' →
      ChoreoCommuteRed D Γ m m'
  | lift (Γ : TyCtx) (ctx : EvalCtx) (m m' : Choreo) :
      ChoreoCommuteRed D (ctx.boundVariables ++ Γ) m m' →
      ChoreoCommuteRed D Γ (ctx.fill m) (ctx.fill m')
  | trans (Γ : TyCtx) (m1 m2 m3 : Choreo) :
      ChoreoCommuteRed D Γ m1 m2 →
      ChoreoCommuteRed D Γ m2 m3 →
      ChoreoCommuteRed D Γ m1 m3

-- ─── Evaluation context typing ────────────────────────────────────────────────
--
-- TypedEC F D Θ Γ ctx Θ' τ₁ τ₂ ē₁ ē₂
-- means: in outer context Θ; Γ, the evaluation context ctx maps a hole of
-- type τ₁ (in inner process context Θ') to result type τ₂, under effects ē.
--
-- Rules [EEmpty], [EAppL], [EAppR], [EIf], [ELetL], [ELetR], [ESelect], [EHandle].

inductive TypedEC (F : List CEffSig) (D : List CProcDef)
    : PCtx → TyCtx → EvalCtx → PCtx → Ty → Ty → List Effect → List Effect → Prop where

  -- [EEmpty]  pnTy τ ⊆ Θ     pnEffRow ē ⊆ Θ
  --           ─────────────────────────────────────────────────────────────────
  --           Θ ; Γ ⊢ • : Θ ; τ ∣ ē → τ | ē
  | empty (Θ : PCtx) (Γ : TyCtx) (τ : Ty) (ē : List Effect) :
      pnTy τ ⊆ Θ →
      pnEffRow ē ⊆ Θ →
      TypedEC F D Θ Γ .nil Θ τ τ ē ē

  -- [EAppL]   Θ ; Γ ⊢ M : τ₂ | ē   Θ ; Γ ⊢ ℰ : Θ' ; τ₁ ∣ ē' → (τ₂ →_p̄^ē τ₃) | ē
  --           ─────────────────────────────────────────────────────────────────
  --           Θ ; Γ ⊢ ℰ M : Θ' ; τ₁ ∣ ē' → τ₃ | ē
  -- | appL (Θ : PCtx) (Γ : TyCtx) (rest : EvalCtx) (Θ' : PCtx)
  --        (m₂ : Choreo) (ps : List PName) (τ₁ τ₂ τ₃ : Ty) (ē ē' : List Effect) :
  --     TypedEC F D Θ Γ rest Θ' τ₁ (.arrow τ₂ ps ē τ₃) ē' ē →
  --     TypedC F D Θ Γ m₂ τ₂ ē →
  --     TypedEC F D Θ Γ (.frame (.appL m₂) rest) Θ' τ₁ τ₃ ē' ē

  -- [EAppR]   Θ ; Γ ⊢ V : τ₂ →_p̄^ē τ₃   Θ ; Γ ⊢ ℰ : Θ' ; τ₁ ∣ ē' → τ₂ | ē
  --           ─────────────────────────────────────────────────────────────────
  --           Θ ; Γ ⊢ V ℰ : Θ' ; τ₁ ∣ ē' → τ₃ | ē
  | appR (Θ : PCtx) (Γ : TyCtx) (rest : EvalCtx) (Θ' : PCtx)
         (v : Val) (ps : List PName) (τ₁ τ₂ τ₃ : Ty) (ē₁ ē ē' : List Effect) :
      TypedEC F D Θ Γ rest Θ' τ₁ τ₂ ē' ē →
      TypedC F D Θ Γ (.val v) (.arrow τ₂ ps ē₁ τ₃) [] →
      ē₁ ⊆ ē →   -- pn-tight: algorithmic application (see TypedC.app)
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
      TypedEC F D Θ Γ (.frame (.ite p mt me) rest) Θ' τ₁ τ₂ ē' ē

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
      h.effVarTy = substPNamesTy qs h.eff.params sig.argType →
      h.contVarTy = .arrow (substPNamesTy qs h.eff.params sig.retType) rs ē τ₂ →
      h.eff.params.toFinset ⊆ pnTy h.contVarTy →
      pnTy h.contVarTy ⊆ Θ →
      EvalCtx.pn Γ rest ⊆ h.eff.params.toFinset →
      TypedC F D (pnTy h.contVarTy) (h.contVarTy :: h.effVarTy :: Γ) h.effBody τ₂ ē →
      TypedC F D (pnTy h.contVarTy) (h.retVarTy :: Γ) h.retBody τ₂ ē →
      TypedEC F D h.eff.params.toFinset Γ rest Θ' τ₁ h.retVarTy ē' (h.eff :: ē) →
      pnTy h.contVarTy ⊆ h.eff.params.toFinset ∪   -- pn-tight (as in TypedC.handle)
        pnChoreo (h.effVarTy :: h.effVarTy :: Γ) h.effBody ∪ pnChoreo (h.retVarTy :: Γ) h.retBody →
      TypedEC F D Θ Γ (.frame (.handle h) rest) Θ' τ₁ τ₂ ē' ē

  -- [ESub]   Θ ; Γ ⊢ ℰ : Θ' ; τ₁ ∣ ē₁' → τ₂ | ē₁
  --          pnTy τ₁', pnTy τ₂', pnEffRow ē₁', pnEffRow ē₂' ⊆ Θ'
  --          τ₁' <: τ₁   τ₂ <: τ₂'  ē₁' ⊆ ē₁   ē₂ ⊆ ē₂'
  --          ───────────────────────────────────────────────────────────────────────────────
  --          Θ ; Γ ⊢ ℰ : Θ' ; τ₁ ∣ ē₁' → τ₃ | ē₂
  | sub (Θ : PCtx) (Γ : TyCtx) (ℰ : EvalCtx) (Θ' : PCtx)
        (τ₁ τ₂ τ₁' τ₂' : Ty) (ē₁ ē₂ ē₁' ē₂' : List Effect) :
      pnTy τ₁' ⊆ Θ' →
      pnEffRow ē₁' ⊆ Θ' →
      TySub Θ τ₁' τ₁ →
      TySub Θ τ₂ τ₂' →
      EffRow.sub Θ ē₁' ē₁ →
      EffRow.sub Θ ē₂ ē₂' →
      TypedEC F D Θ Γ ℰ Θ' τ₁ τ₂ ē₁ ē₂ →
      TypedEC F D Θ Γ ℰ Θ' τ₁' τ₂' ē₁' ē₂'

-- ─── Section 5.1: Properties of Choreography ─────────────────────────────────

-- ─── Lemmas and Theorems ─────────────────────────────────────────────────────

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
  intros hLen hPsContain x hx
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

-- pnEff/pnTy/pnEffRow commute with substPName (image form).

-- substPName qs ps is injective on qs.toFinset (given qs.Nodup and ps.Nodup).
private theorem lem_substPName_injOn (qs ps : List PName)
    (hPsNodup : ps.Nodup) (hLen : ps.length = qs.length) :
    ∀ p ∈ qs, ∀ q ∈ qs, substPName qs ps p = substPName qs ps q → p = q := by
  intro p hp q hq heq
  simp only [substPName] at heq
  set ip := qs.findIdx (· == p)
  set iq := qs.findIdx (· == q)
  have hip : ip < qs.length := List.findIdx_lt_length.mpr ⟨p, hp, by simp⟩
  have hiq : iq < qs.length := List.findIdx_lt_length.mpr ⟨q, hq, by simp⟩
  have hip' : ip < ps.length := hLen ▸ hip
  have hiq' : iq < ps.length := hLen ▸ hiq
  rw [show ps.getD ip p = ps[ip]'hip' from by simp [List.getD, List.getElem?_eq_getElem hip']] at heq
  rw [show ps.getD iq q = ps[iq]'hiq' from by simp [List.getD, List.getElem?_eq_getElem hiq']] at heq
  have hIdx : ip = iq := by
    have h := (hPsNodup.get_inj_iff (i := ⟨ip, hip'⟩) (j := ⟨iq, hiq'⟩)).mp
      (by simp [List.get_eq_getElem]; exact heq)
    exact congrArg Fin.val h
  have hp_eq : qs[ip]'hip = p :=
    beq_iff_eq.mp (@List.findIdx_getElem _ (· == p) qs hip)
  have hq_eq : qs[iq]'hiq = q :=
    beq_iff_eq.mp (@List.findIdx_getElem _ (· == q) qs hiq)
  have hGetEq : qs[ip]'hip = qs[iq]'hiq := by simp only [hIdx]
  exact hp_eq.symm.trans (hGetEq.trans hq_eq)

theorem lem_pnEff_substPName (qs ps : List PName) (eff : Effect) :
    pnEff (substPNamesEffect qs ps eff) = (pnEff eff).image (substPName qs ps) := by
  simp only [pnEff, substPNamesEffect]
  ext p; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]

theorem lem_pnEffRow_substPNames (qs ps : List PName) (ē : List Effect) :
    pnEffRow (substPNamesEffRow qs ps ē) = (pnEffRow ē).image (substPName qs ps) := by
  ext p
  simp only [Finset.mem_image, pnEffRow_mem_iff, substPNamesEffRow, List.mem_map]
  constructor
  · rintro ⟨_, ⟨e, hmem, rfl⟩, hp⟩
    rw [lem_pnEff_substPName] at hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨q, ⟨e, hmem, hq⟩, rfl⟩
  · rintro ⟨q, ⟨e, hmem, hq⟩, rfl⟩
    exact ⟨substPNamesEffect qs ps e, ⟨e, hmem, rfl⟩,
           lem_pnEff_substPName qs ps e ▸ Finset.mem_image_of_mem _ hq⟩

theorem lem_EffRowNodup_substPNames (qs ps : List PName) (ē : List Effect)
    (hpsNodup : ps.Nodup) (hLen : ps.length = qs.length) (hSub : pnEffRow ē ⊆ qs.toFinset) :
    EffRowNodup ē → EffRowNodup (substPNamesEffRow qs ps ē) := by
  intro hNodup
  simp only [EffRowNodup, substPNamesEffRow]
  induction ē with
  | nil => simp
  | cons e es ih =>
    have heSub : pnEff e ⊆ qs.toFinset := fun x hx =>
      hSub ((pnEffRow_mem_iff (e :: es) x).mpr ⟨e, List.mem_cons_self, hx⟩)
    have hesSub : pnEffRow es ⊆ qs.toFinset := fun x hx =>
      hSub ((pnEffRow_mem_iff (e :: es) x).mpr
        (let ⟨e', he'mem, hpe'⟩ := (pnEffRow_mem_iff es x).mp hx
         ⟨e', List.mem_cons_of_mem e he'mem, hpe'⟩))
    have heNodup : e.params.Nodup := hNodup e List.mem_cons_self
    have hesNodup : EffRowNodup es := fun e' he' => hNodup e' (List.mem_cons_of_mem e he')
    rw [List.map_cons]
    intro e_1 he_1
    rw [List.mem_cons] at he_1
    rcases he_1 with rfl | hmem
    · show (substPNamesEffect qs ps e).params.Nodup
      simp only [substPNamesEffect]
      exact heNodup.map_on (fun x hx y hy hxy =>
        lem_substPName_injOn qs ps hpsNodup hLen x
          (List.mem_toFinset.mp (heSub (List.mem_toFinset.mpr hx))) y
          (List.mem_toFinset.mp (heSub (List.mem_toFinset.mpr hy))) hxy)
    · exact ih hesSub hesNodup e_1 hmem

theorem lem_TyEffNodup_substPNames (qs ps : List PName) (t : Ty)
    (hpsNodup : ps.Nodup) (hLen : ps.length = qs.length) (hSub : pnTy t ⊆ qs.toFinset) :
    TyEffNodup t → TyEffNodup (substPNamesTy qs ps t) := by
  intro hNodup
  induction t with
  | baseat α p => simp [TyEffNodup, substPNamesTy]
  | arrow t1 ps' ē t2 iht1 iht2 =>
    simp only [TyEffNodup, substPNamesTy]
    simp [TyEffNodup] at hNodup
    simp [pnTy] at hSub
    exact ⟨lem_EffRowNodup_substPNames qs ps ē hpsNodup hLen
      (Finset.Subset.trans (Finset.subset_union_right) (Finset.Subset.trans (Finset.subset_union_right) (Finset.Subset.trans (Finset.subset_union_right) hSub)))
      hNodup.1,
      iht1 (Finset.Subset.trans (Finset.subset_union_left) (Finset.Subset.trans (Finset.subset_union_right) hSub)) hNodup.2.1,
      iht2 (Finset.Subset.trans (Finset.subset_union_left) (Finset.Subset.trans (Finset.subset_union_right) (Finset.Subset.trans (Finset.subset_union_right) hSub))) hNodup.2.2⟩
theorem lem_EffRowSub_substPNames (qs ps : List PName) {Θ : PCtx} {ē1 ē2 : List Effect}
    (h : EffRow.sub Θ ē1 ē2) (hpsNodup : ps.Nodup) (hLen : ps.length = qs.length) (hSub : Θ ⊆ qs.toFinset):
    EffRow.sub (Θ.image (substPName qs ps)) (substPNamesEffRow qs ps ē1)
      (substPNamesEffRow qs ps ē2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [lem_pnEffRow_substPNames]
    exact Finset.image_subset_image h.1
  · intro e he
    simp only [substPNamesEffRow, List.mem_map] at he ⊢
    obtain ⟨e', he'mem, rfl⟩ := he
    exact ⟨e', h.2.1 he'mem, rfl⟩
  · exact lem_EffRowNodup_substPNames qs ps ē2 hpsNodup hLen (Finset.Subset.trans h.1 hSub) h.2.2

theorem lem_pnTy_substPNames (qs ps : List PName) (t : Ty)
    -- (hqsNodup : qs.Nodup) (hpsNodup : ps.Nodup) (hLen : ps.length = qs.length)
    :
    pnTy (substPNamesTy qs ps t) = (pnTy t).image (substPName qs ps) := by
  induction t with
  | baseat α p => simp [pnTy, substPNamesTy, Finset.image_singleton]
  | arrow t1 pnames ē t2 ih1 ih2 =>
    simp only [pnTy, substPNamesTy]
    rw [ih1, ih2, lem_pnEffRow_substPNames]
    have hmapFinset : (pnames.map (substPName qs ps)).toFinset = pnames.toFinset.image (substPName qs ps) := by
      ext x; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
    rw [hmapFinset, ← Finset.image_union, ← Finset.image_union, ← Finset.image_union]

-- Process-name substitution preserves TySub.
theorem lem_TySub_substPNames (qs ps : List PName) {Θ : PCtx} {t1 t2 : Ty} (h : TySub Θ t1 t2)
    (hpsNodup : ps.Nodup) (hLen : ps.length = qs.length) (hSub : Θ ⊆ qs.toFinset) :
    TySub (Θ.image (substPName qs ps)) (substPNamesTy qs ps t1) (substPNamesTy qs ps t2) := by
  induction h with
  | baseat α p hp =>
    exact TySub.baseat α (substPName qs ps p) (Finset.mem_image_of_mem _ hp)
  | arrow a a' b b' pa pa' ea eb _ _ hpn hTheta heff hpt ih_d ih_o =>
    simp only [substPNamesTy]
    apply TySub.arrow
    · exact ih_d
    · exact ih_o
    · show pnTy (substPNamesTy qs ps (a.arrow pa ea a')) ⊆ pnTy (substPNamesTy qs ps (b.arrow pa' eb b'))
      rw [lem_pnTy_substPNames, lem_pnTy_substPNames]
      exact Finset.image_subset_image hpn
    · show pnTy (substPNamesTy qs ps (b.arrow pa' eb b')) ⊆ Θ.image (substPName qs ps)
      rw [lem_pnTy_substPNames]
      exact Finset.image_subset_image hTheta
    · refine ⟨?_, ?_, ?_⟩
      · rw [lem_pnEffRow_substPNames]; exact Finset.image_subset_image heff.1
      · intro e he
        simp only [substPNamesEffRow, List.mem_map] at he ⊢
        obtain ⟨e', he'mem, rfl⟩ := he
        exact ⟨e', heff.2.1 he'mem, rfl⟩
      · exact lem_EffRowNodup_substPNames qs ps eb hpsNodup hLen (Finset.Subset.trans heff.1 hSub) heff.2.2
    · show pnTy (substPNamesTy qs ps (b.arrow pa' eb b')) ⊆ pnTy (substPNamesTy qs ps (a.arrow pa ea a'))
      rw [lem_pnTy_substPNames, lem_pnTy_substPNames]
      exact Finset.image_subset_image hpt

-- substPName qs ps commutes with a further substitution when the argument is in qs'.
private theorem lem_substPName_comm (qs ps qs' ps' : List PName)
    (hLen' : ps'.length = qs'.length) {p : PName} (hp : p ∈ qs') :
    substPName qs ps (substPName qs' ps' p) = substPName qs' (ps'.map (substPName qs ps)) p := by
  unfold substPName
  have hi : qs'.findIdx (· == p) < qs'.length := List.findIdx_lt_length.mpr ⟨p, hp, by simp⟩
  have hi' : qs'.findIdx (· == p) < ps'.length := hLen' ▸ hi
  rw [show ps'.getD (qs'.findIdx (· == p)) p = ps'[qs'.findIdx (· == p)]'hi' from
    by simp [List.getD, List.getElem?_eq_getElem hi']]
  simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hi']

-- substPNamesEffect commutes: applying outer qs/ps after inner qs'/ps' equals
-- applying qs'/ps'' where ps'' = ps'.map (substPName qs ps), when pnEff e ⊆ qs'.toFinset.
private theorem lem_substPNamesEffect_comm (qs ps qs' ps' : List PName)
    (hLen' : ps'.length = qs'.length) (e : Effect)
    (hpnEff : pnEff e ⊆ qs'.toFinset) :
    substPNamesEffect qs ps (substPNamesEffect qs' ps' e) =
    substPNamesEffect qs' (ps'.map (substPName qs ps)) e := by
  simp only [substPNamesEffect, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hpmem
  apply lem_substPName_comm _ _ _ _ hLen'
  exact List.mem_toFinset.mp (hpnEff (by simp [pnEff, List.mem_toFinset, hpmem]))

-- substPNamesEffRow commutes when pnEffRow ē ⊆ qs'.toFinset.
private theorem lem_substPNamesEffRow_comm (qs ps qs' ps' : List PName)
    (hLen' : ps'.length = qs'.length) (ē : List Effect)
    (hpnEffRow : pnEffRow ē ⊆ qs'.toFinset) :
    substPNamesEffRow qs ps (substPNamesEffRow qs' ps' ē) =
    substPNamesEffRow qs' (ps'.map (substPName qs ps)) ē := by
  simp only [substPNamesEffRow, List.map_map]
  apply List.map_congr_left
  intro e hemem
  apply lem_substPNamesEffect_comm _ _ _ _ hLen'
  intro p hp
  exact hpnEffRow ((pnEffRow_mem_iff ē p).mpr ⟨e, hemem, hp⟩)

-- substPNamesTy commutes when pnTy t ⊆ qs'.toFinset.
private theorem lem_substPNamesTy_comm (qs ps qs' ps' : List PName)
    (hLen' : ps'.length = qs'.length) (t : Ty)
    (hpnTy : pnTy t ⊆ qs'.toFinset) :
    substPNamesTy qs ps (substPNamesTy qs' ps' t) =
    substPNamesTy qs' (ps'.map (substPName qs ps)) t := by
  induction t with
  | baseat α p =>
    simp only [pnTy, Finset.singleton_subset_iff] at hpnTy
    simp only [substPNamesTy]
    congr 1
    exact lem_substPName_comm qs ps qs' ps' hLen' (List.mem_toFinset.mp hpnTy)
  | arrow t1 pnames ē t2 ih1 ih2 =>
    simp only [pnTy, Finset.union_subset_iff] at hpnTy
    obtain ⟨⟨⟨hPnames, ht1⟩, ht2⟩, hEffRow⟩ := hpnTy
    simp only [substPNamesTy]
    rw [Ty.arrow.injEq]
    refine ⟨ih1 ht1, ?_, ?_, ih2 ht2⟩
    · simp only [List.map_map]
      apply List.map_congr_left
      intro p hpmem
      exact lem_substPName_comm qs ps qs' ps' hLen'
        (List.mem_toFinset.mp (hPnames (List.mem_toFinset.mpr hpmem)))
    · exact lem_substPNamesEffRow_comm qs ps qs' ps' hLen' ē hEffRow

-- ─── `pn` commutes with renaming ─────────────────────────────────────────────

mutual

theorem pnVal_substPNames (qs ps : List PName) :
    ∀ (Γ : TyCtx) (v : Val),
      pnVal (Γ.map (substPNamesTy qs ps)) (substPNamesVal qs ps v)
        = (pnVal Γ v).image (substPName qs ps)
  | Γ, .var i => by
      simp only [substPNamesVal, pnVal, List.getElem?_map]
      cases Γ[i]? <;> simp [lem_pnTy_substPNames]
  | Γ, .lam t b => by
      simp only [substPNamesVal, pnVal, Finset.image_union, lem_pnTy_substPNames]
      rw [← List.map_cons, pnChoreo_substPNames qs ps (t :: Γ) b]
  | Γ, .com p q => by simp [substPNamesVal, pnVal, Finset.image_insert]
  | Γ, .const c p => by simp [substPNamesVal, pnVal]

theorem pnChoreo_substPNames (qs ps : List PName) :
    ∀ (Γ : TyCtx) (M : Choreo),
      pnChoreo (Γ.map (substPNamesTy qs ps)) (substPNamesChoreo qs ps M)
        = (pnChoreo Γ M).image (substPName qs ps)
  | Γ, .val v => by simp only [substPNamesChoreo, pnChoreo, pnVal_substPNames]
  | Γ, .app v m => by
      simp only [substPNamesChoreo, pnChoreo, Finset.image_union, pnVal_substPNames,
        pnChoreo_substPNames qs ps Γ m]
  | Γ, .letIn t m1 m2 => by
      simp only [substPNamesChoreo, pnChoreo, Finset.image_union, lem_pnTy_substPNames,
        pnChoreo_substPNames qs ps Γ m1]
      rw [← List.map_cons, pnChoreo_substPNames qs ps (t :: Γ) m2]
  | Γ, .ite p m m1 m2 => by
      simp only [substPNamesChoreo, pnChoreo, Finset.image_union, Finset.image_singleton,
        pnChoreo_substPNames qs ps Γ m, pnChoreo_substPNames qs ps Γ m1,
        pnChoreo_substPNames qs ps Γ m2]
  | Γ, .select p q l m => by
      simp only [substPNamesChoreo, pnChoreo, Finset.image_union, Finset.image_insert,
        Finset.image_singleton, pnChoreo_substPNames qs ps Γ m]
  | Γ, .handle m h => by
      simp only [substPNamesChoreo, pnChoreo, Finset.image_union,
        pnChoreo_substPNames qs ps Γ m, pnCHandler_substPNames qs ps Γ h]
  | Γ, .raise e v => by
      simp only [substPNamesChoreo, pnChoreo, Finset.image_union, lem_pnEff_substPName,
        pnVal_substPNames]
  | Γ, .call f ps' => by
      simp only [substPNamesChoreo, pnChoreo]
      ext x; simp [List.mem_map]

theorem pnCHandler_substPNames (qs ps : List PName) :
    ∀ (Γ : TyCtx) (h : CHandler),
      pnCHandler (Γ.map (substPNamesTy qs ps)) (substPNamesCHandler qs ps h)
        = (pnCHandler Γ h).image (substPName qs ps)
  | Γ, .mk eff tx tk be tr br => by
      simp only [substPNamesCHandler, pnCHandler, Finset.image_union, lem_pnEff_substPName,
        lem_pnTy_substPNames]
      rw [← List.map_cons, ← List.map_cons, pnChoreo_substPNames qs ps (tk :: tx :: Γ) be,
        ← List.map_cons, pnChoreo_substPNames qs ps (tr :: Γ) br]

end


-- ─── pn-tight: the continuation annotation of a handler has no slack ─────────
--
-- `TkTight Γ h` is `THandle`'s pn-tight premise: every process of `tk` is a parameter
-- or occurs in a clause, the effect clause measured with `k` at `tx` (as in `HSlack`).
-- Being a statement about `pn`, it is stable under renaming, weakening and (tight)
-- substitution, because all three leave `pn` alone (up to the renaming's image).

def TkTight (Γ : TyCtx) (h : CHandler) : Prop :=
  pnTy h.contVarTy ⊆ h.eff.params.toFinset ∪
    pnChoreo (h.effVarTy :: h.effVarTy :: Γ) h.effBody ∪ pnChoreo (h.retVarTy :: Γ) h.retBody

theorem TkTight.rename {Γ : TyCtx} {h : CHandler} (qs ps : List PName) (hT : TkTight Γ h) :
    TkTight (Γ.map (substPNamesTy qs ps)) (substPNamesCHandler qs ps h) := by
  cases h with
  | mk eff tx tk be tr br =>
    simp only [TkTight, substPNamesCHandler, CHandler.contVarTy, CHandler.eff, CHandler.effVarTy,
      CHandler.effBody, CHandler.retVarTy, CHandler.retBody] at hT ⊢
    rw [← List.map_cons, ← List.map_cons, pnChoreo_substPNames, ← List.map_cons,
      pnChoreo_substPNames, lem_pnTy_substPNames]
    have hmap : (eff.params.map (substPName qs ps)).toFinset =
        eff.params.toFinset.image (substPName qs ps) := by
      ext x; simp [List.mem_toFinset, Finset.mem_image, List.mem_map]
    simp only [substPNamesEffect]
    rw [hmap, ← Finset.image_union, ← Finset.image_union]
    exact Finset.image_subset_image hT


theorem lem_procsub_in_choreo
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (M : Choreo) (τ : Ty) (ē : List Effect)
    (qs ps : List PName) :
    ps.length = qs.length →
    ps.Nodup →
    qs.Nodup →
    Θ ⊆ qs.toFinset →
    (hM : TypedC F D Θ Γ M τ ē) →
    TypedC F D (Θ.image (substPName qs ps)) (Γ.map (substPNamesTy qs ps)) (substPNamesChoreo qs ps M) (substPNamesTy qs ps τ) (ē.map (substPNamesEffect qs ps)) := by
  intros hLen hPsNodup hQsNodup hΘ hM
  -- generalize hΘ : qs.toFinset = Θ at hM
  induction hM with
  | com Θ Γ p q α hp hq =>
    have hp' := Finset.mem_image_of_mem (substPName qs ps) hp
    have hq' := Finset.mem_image_of_mem (substPName qs ps) hq
    exact .com (F := F) (D := D) _ (Γ.map (substPNamesTy qs ps))
      (substPName qs ps p) (substPName qs ps q) α hp' hq'
  | sel Θ Γ p q l m t ē hp hq hm ihm =>
    have hp' := Finset.mem_image_of_mem (substPName qs ps) hp
    have hq' := Finset.mem_image_of_mem (substPName qs ps) hq
    exact .sel (F := F) (D := D) _ (Γ.map (substPNamesTy qs ps))
      (substPName qs ps p) (substPName qs ps q) l (substPNamesChoreo qs ps m)
      (substPNamesTy qs ps t) (ē.map (substPNamesEffect qs ps)) hp' hq'
      (ihm hΘ)
  | var Θ Γ x t hx hPn =>
    have hLookup' : (Γ.map (substPNamesTy qs ps))[x]? = some (substPNamesTy qs ps t) := by
      simp [List.getElem?_map, hx]
    have hPn' : pnTy (substPNamesTy qs ps t) ⊆ (Θ.image (substPName qs ps)) := by
      rw [lem_pnTy_substPNames]
      exact Finset.image_subset_image hPn
    exact .var (F := F) (D := D) _ (Γ.map (substPNamesTy qs ps))
      x (substPNamesTy qs ps t) hLookup' hPn'
  | const Ψ Γ c p hp =>
    have hp' := Finset.mem_image_of_mem (substPName qs ps) hp
    exact .const (F := F) (D := D) _ (Γ.map (substPNamesTy qs ps))
      c (substPName qs ps p) hp'
  | abs Θ Γ t t' ps' ē body hBody htNodup hPn hTP ihBody =>
    have hTP' : (ps'.map (substPName qs ps)).toFinset ∪ pnEffRow (ē.map (substPNamesEffect qs ps))
        ⊆ pnTy (substPNamesTy qs ps t) ∪
          pnChoreo (substPNamesTy qs ps t :: Γ.map (substPNamesTy qs ps)) (substPNamesChoreo qs ps body) := by
      have hmapFinset : (ps'.map (substPName qs ps)).toFinset = ps'.toFinset.image (substPName qs ps) := by
        ext x; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
      change _ ∪ pnEffRow (substPNamesEffRow qs ps ē) ⊆ _
      rw [← List.map_cons, pnChoreo_substPNames, lem_pnTy_substPNames, ← Finset.image_union,
        hmapFinset, lem_pnEffRow_substPNames, ← Finset.image_union]
      exact Finset.image_subset_image hTP
    have hBody' : TypedC F D (pnTy (substPNamesTy qs ps (t.arrow ps' ē t')))
      (List.map (substPNamesTy qs ps) (t :: Γ)) (substPNamesChoreo qs ps body) (substPNamesTy qs ps t')
      (List.map (substPNamesEffect qs ps) ē) := by
      have h' := ihBody (Finset.Subset.trans hPn hΘ)
      rw [←lem_pnTy_substPNames] at h'
      exact h'
    have hPn' : pnTy (substPNamesTy qs ps (t.arrow ps' ē t')) ⊆ Finset.image (substPName qs ps) Θ := by
      rw [lem_pnTy_substPNames]
      exact Finset.image_subset_image hPn
    simp [substPNamesChoreo]
    simp [pnTy] at hPn
    have hPnt := Finset.Subset.trans (Finset.subset_union_left) (Finset.Subset.trans (Finset.subset_union_right) hPn)
    exact TypedC.abs (F := F) (D := D) _ (Γ.map (substPNamesTy qs ps))
      (substPNamesTy qs ps t) (substPNamesTy qs ps t') (ps'.map (substPName qs ps))
      (ē.map (substPNamesEffect qs ps)) (substPNamesChoreo qs ps body)
      hBody' (lem_TyEffNodup_substPNames qs ps t hPsNodup hLen
        (Finset.Subset.trans hPnt hΘ) htNodup) hPn' hTP'
  | app Θ Γ v m t t' ps' ē₁ ē hm1 hē₁ hm2 ihm1 ihm2 =>
    exact .app (F := F) (D := D) _ (Γ.map (substPNamesTy qs ps))
      (substPNamesVal qs ps v) (substPNamesChoreo qs ps m)
      (substPNamesTy qs ps t) (substPNamesTy qs ps t')
      (ps'.map (substPName qs ps)) (ē₁.map (substPNamesEffect qs ps)) (ē.map (substPNamesEffect qs ps))
      (ihm1 hΘ) (List.map_subset _ hē₁) (ihm2 hΘ)
  | ite Θ Γ m m1 m2 p t ē hp hm hm1 hm2 ihm ihm1 ihm2 =>
    have hp' := Finset.mem_image_of_mem (substPName qs ps) hp
    exact .ite (F := F) (D := D) _ (Γ.map (substPNamesTy qs ps))
      (substPNamesChoreo qs ps m) (substPNamesChoreo qs ps m1) (substPNamesChoreo qs ps m2)
      (substPName qs ps p) (substPNamesTy qs ps t) (ē.map (substPNamesEffect qs ps)) hp'
      (ihm hΘ) (ihm1 hΘ) (ihm2 hΘ)
  | letIn Θ Γ t1 t2 m1 m2 ē ht hm1 hm2 ihm1 ihm2 =>
    have hPn' : pnTy (substPNamesTy qs ps t1) ⊆ Finset.image (substPName qs ps) Θ := by
      rw [lem_pnTy_substPNames]; exact Finset.image_subset_image ht
    exact .letIn (F := F) (D := D) _ (Γ.map (substPNamesTy qs ps))
      (substPNamesTy qs ps t1) (substPNamesTy qs ps t2)
      (substPNamesChoreo qs ps m1) (substPNamesChoreo qs ps m2)
      (ē.map (substPNamesEffect qs ps))
      hPn'
      (ihm1 hΘ) (ihm2 hΘ)
  | call Θ Γ f ps' qs' t ē body hDef hLen' hNodup hPn =>
    have hNodup' : (List.map (substPName qs ps) ps').Nodup := by
      rw [List.nodup_map_iff_inj_on hNodup]
      intro x hx y hy heq
      exact lem_substPName_injOn qs ps hPsNodup hLen x
        (List.mem_toFinset.mp (hΘ (hPn (List.mem_toFinset.mpr hx)))) y
        (List.mem_toFinset.mp (hΘ (hPn (List.mem_toFinset.mpr hy))))
        heq
    simp [substPNamesChoreo]
    have hwfD := hWFD.2 ⟨f, qs', t, ē, body⟩ hDef
    simp only [WFProcDef] at hwfD
    obtain ⟨_, _, _, hPnT, hPnE⟩ := hwfD
    have hSubstTy : substPNamesTy qs ps (substPNamesTy qs' ps' t) =
        substPNamesTy qs' (List.map (substPName qs ps) ps') t :=
      lem_substPNamesTy_comm qs ps qs' ps' hLen' t hPnT
    have hSubstEff : List.map (substPNamesEffect qs ps) (substPNamesEffRow qs' ps' ē) =
        substPNamesEffRow qs' (List.map (substPName qs ps) ps') ē :=
      lem_substPNamesEffRow_comm qs ps qs' ps' hLen' ē hPnE.1
    have hPn' : (List.map (substPName qs ps) ps').toFinset ⊆ Finset.image (substPName qs ps) Θ := by
      intro x hx
      simp only [List.mem_toFinset, List.mem_map] at hx
      obtain ⟨p', hp'mem, rfl⟩ := hx
      exact Finset.mem_image_of_mem _ (hPn (List.mem_toFinset.mpr hp'mem))
    rw [hSubstTy, hSubstEff]
    exact .call (F := F) (D := D) _ (Γ.map (substPNamesTy qs ps))
      f (List.map (substPName qs ps) ps') qs' t ē body hDef
      (by simp [List.length_map, hLen']) hNodup' hPn'
  | handle Θ Γ m h t ē qs' rs sig hSig hName hSigPs hLen' hNodup hT1 hTk hIn hTkPn hEff hRet hm hTT ihEff ihRet ihm =>
    obtain ⟨_, hArgPn, hRetPn⟩ := hWFF.2 sig hSig
    have hTTr := TkTight.rename qs ps hTT
    obtain ⟨eff, var, cont, body, ret, body_ret⟩ := h
    simp only [CHandler.eff, CHandler.effVarTy, CHandler.contVarTy, CHandler.effBody,
               CHandler.retVarTy, CHandler.retBody] at *
    have hNodup' : (eff.params.map (substPName qs ps)).Nodup := by
      rw [List.nodup_map_iff_inj_on hNodup]
      intro x hx y hy heq
      exact lem_substPName_injOn qs ps hPsNodup hLen x
        (List.mem_toFinset.mp (hΘ ((Finset.Subset.trans hIn hTkPn) (List.mem_toFinset.mpr hx)))) y
        (List.mem_toFinset.mp (hΘ ((Finset.Subset.trans hIn hTkPn) (List.mem_toFinset.mpr hy)))) heq
    have hmap : (eff.params.map (substPName qs ps)).toFinset =
        eff.params.toFinset.image (substPName qs ps) := by
      ext x; simp [List.mem_toFinset, Finset.mem_image, List.mem_map]
    have hIn' : (eff.params.map (substPName qs ps)).toFinset ⊆ pnTy (substPNamesTy qs ps cont) :=
      hmap ▸ (lem_pnTy_substPNames qs ps cont) ▸ Finset.image_subset_image hIn
    have hT1' : substPNamesTy qs ps var =
        substPNamesTy qs' (eff.params.map (substPName qs ps)) sig.argType :=
      hT1 ▸ lem_substPNamesTy_comm qs ps qs' eff.params hLen' sig.argType (hSigPs ▸ hArgPn)
    have hTk' : substPNamesTy qs ps cont =
        (substPNamesTy qs' (eff.params.map (substPName qs ps)) sig.retType).arrow
        (rs.map (substPName qs ps)) (ē.map (substPNamesEffect qs ps)) (substPNamesTy qs ps t) := by
      rw [hTk]; simp only [substPNamesTy, substPNamesEffRow]
      rw [lem_substPNamesTy_comm qs ps qs' eff.params hLen' sig.retType (hSigPs ▸ hRetPn.1)]
    have hTkPn' : pnTy (substPNamesTy qs ps cont) ⊆ Finset.image (substPName qs ps) Θ :=
      lem_pnTy_substPNames qs ps cont ▸ Finset.image_subset_image hTkPn
    have hEff' : TypedC F D (pnTy (substPNamesTy qs ps cont))
        (substPNamesTy qs ps cont :: substPNamesTy qs ps var :: Γ.map (substPNamesTy qs ps))
        (substPNamesChoreo qs ps body) (substPNamesTy qs ps t) (ē.map (substPNamesEffect qs ps)) :=
      lem_pnTy_substPNames qs ps cont ▸ ihEff (Finset.Subset.trans hTkPn hΘ)
    have hRet' : TypedC F D (pnTy (substPNamesTy qs ps cont))
        (substPNamesTy qs ps ret :: Γ.map (substPNamesTy qs ps))
        (substPNamesChoreo qs ps body_ret) (substPNamesTy qs ps t) (ē.map (substPNamesEffect qs ps)) :=
      lem_pnTy_substPNames qs ps cont ▸ ihRet (Finset.Subset.trans hTkPn hΘ)
    have hm' : TypedC F D (eff.params.toFinset.image (substPName qs ps))
        (Γ.map (substPNamesTy qs ps)) (substPNamesChoreo qs ps m)
        (substPNamesTy qs ps ret) (substPNamesEffect qs ps eff :: ē.map (substPNamesEffect qs ps)) :=
      ihm (Finset.Subset.trans hIn (Finset.Subset.trans hTkPn hΘ))
    exact .handle _ _ _ _ _ _ _ _ sig hSig
      (by simp [substPNamesCHandler, substPNamesEffect, CHandler.eff, hName])
      hSigPs
      (by simp [substPNamesCHandler, substPNamesEffect, CHandler.eff, List.length_map, hLen'])
      (by simp [substPNamesCHandler, substPNamesEffect, CHandler.eff, hNodup'])
      (by simp only [substPNamesCHandler, substPNamesEffect, CHandler.effVarTy]; exact hT1')
      (by simp only [substPNamesCHandler, substPNamesEffect, CHandler.contVarTy]; exact hTk')
      (by simp only [substPNamesCHandler, substPNamesEffect, CHandler.eff]; exact hIn')
      (by simp only [substPNamesCHandler, CHandler.contVarTy]; exact hTkPn')
      (by simp only [substPNamesCHandler, CHandler.contVarTy, CHandler.effVarTy, CHandler.effBody]; exact hEff')
      (by simp only [substPNamesCHandler, CHandler.contVarTy, CHandler.retVarTy, CHandler.retBody]; exact hRet')
      (by simp only [substPNamesCHandler, substPNamesEffect, CHandler.eff, CHandler.retVarTy]; rw [hmap]; exact hm')
      hTTr

  | raise Θ Γ sig eff v hSig hName hLen' hNodup hPs hV ihV =>
    have hNodup' : (List.map (substPName qs ps) eff.params).Nodup := by
      rw [List.nodup_map_iff_inj_on hNodup]
      intro x hx y hy heq
      exact lem_substPName_injOn qs ps hPsNodup hLen x
        (List.mem_toFinset.mp (hΘ (hPs (List.mem_toFinset.mpr hx)))) y
        (List.mem_toFinset.mp (hΘ (hPs (List.mem_toFinset.mpr hy))))
        heq
    obtain ⟨_, hArgPn, hRetPn⟩ := hWFF.2 sig hSig
    have hSubstT1 : substPNamesTy qs ps (substPNamesTy sig.params eff.params sig.argType) =
        substPNamesTy sig.params (List.map (substPName qs ps) eff.params) sig.argType :=
      lem_substPNamesTy_comm qs ps sig.params eff.params hLen'.symm sig.argType hArgPn
    have hSubstT2 : substPNamesTy qs ps (substPNamesTy sig.params eff.params sig.retType) =
        substPNamesTy sig.params (List.map (substPName qs ps) eff.params) sig.retType :=
      lem_substPNamesTy_comm qs ps sig.params eff.params hLen'.symm sig.retType hRetPn.1
    have hPs' : (List.map (substPName qs ps) eff.params).toFinset ⊆ Finset.image (substPName qs ps) Θ := by
      intro x hx
      simp only [List.mem_toFinset, List.mem_map] at hx
      obtain ⟨p', hp'mem, rfl⟩ := hx
      exact Finset.mem_image_of_mem _ (hPs (List.mem_toFinset.mpr hp'mem))
    have hV' := ihV hΘ
    simp only [substPNamesChoreo, List.map_nil, hSubstT1] at hV'
    simp only [substPNamesChoreo, List.map_cons, List.map_nil, hSubstT2]
    exact .raise (F := F) (D := D) _ (Γ.map (substPNamesTy qs ps)) sig
      (substPNamesEffect qs ps eff) (substPNamesVal qs ps v)
      hSig (by simp [substPNamesEffect, hName])
      (by simp [substPNamesEffect, hLen'])
      (by simpa [substPNamesEffect] using hNodup')
      (by simpa [substPNamesEffect] using hPs')
      (by simpa [substPNamesEffect] using hV')
  | sub Θ Γ m t1 t2 ē1 ē2 hInner hTySub hEffSub ihInner =>
    have hTySub' : TySub (Θ.image (substPName qs ps)) (substPNamesTy qs ps t1) (substPNamesTy qs ps t2) :=
      lem_TySub_substPNames qs ps hTySub hPsNodup hLen hΘ
    have hEffSub' : EffRow.sub (Θ.image (substPName qs ps))
        (ē1.map (substPNamesEffect qs ps)) (ē2.map (substPNamesEffect qs ps)) := by
      refine ⟨?_, ?_, ?_⟩
      · change pnEffRow (substPNamesEffRow qs ps ē2) ⊆ _
        rw [lem_pnEffRow_substPNames]; exact Finset.image_subset_image hEffSub.1
      · intros e he
        simp [List.mem_map] at he
        rcases he with ⟨e', he'mem, rfl⟩
        exact List.mem_map_of_mem (hEffSub.2.1 he'mem)
      · exact lem_EffRowNodup_substPNames qs ps ē2 hPsNodup hLen (Finset.Subset.trans hEffSub.1 hΘ) hEffSub.2.2
    exact .sub (F := F) (D := D) _ (Γ.map (substPNamesTy qs ps))
      (substPNamesChoreo qs ps m) (substPNamesTy qs ps t1) (substPNamesTy qs ps t2)
      (ē1.map (substPNamesEffect qs ps)) (ē2.map (substPNamesEffect qs ps))
      (ihInner hΘ) hTySub' hEffSub'

lemma lem_well_typed_TyEffNodup_EffRowNodup
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (hM : TypedC F D Θ Γ M T ē) (hΓ : ∀ t ∈ Γ, TyEffNodup t):
    TyEffNodup T ∧ EffRowNodup ē := by
  induction hM with
  | com Θ Γ p q α hp hq => simp [TyEffNodup, EffRowNodup]
  | sel Θ Γ p q l m t ē hp hq hm ih => exact ih hΓ
  | var Θ Γ x t hLookup hp =>
    have htInΓ : t ∈ Γ := List.mem_of_getElem? hLookup
    exact ⟨hΓ _ htInΓ, by simp [EffRowNodup]⟩
  | const Θ Γ c p hp => simp [TyEffNodup, EffRowNodup]
  | abs Θ Γ t t' ps ē body hM hNodup hPn _ ih =>
    simp [TyEffNodup, EffRowNodup] at *
    have ih := ih hNodup hΓ
    exact ⟨ih.2, hNodup, ih.1⟩
  | app Θ Γ v1 m2 t t' ps ē₁ ē hm1 _ hm2 ihm1 ihm2 =>
    have ihm1 := ihm1 hΓ
    simp [TyEffNodup] at ihm1
    exact ⟨ihm1.1.2.2, ihm1.2⟩
  | ite Θ Γ m m1 m2 p t ē hp hm hm1 hm2 ihm ihm1 ihm2 => exact ihm1 hΓ
  | letIn Θ Γ t1 t2 m1 m2 ē ht hm1 hm2 ihm1 ihm2 => exact ihm2 (by simp; exact ⟨(ihm1 hΓ).1, hΓ⟩)
  | call Θ Γ f ps qs t ē body hDef hLen hNodup hPn =>
    have hwf := hWFD.2 _ hDef
    simp [WFProcDef] at hwf
    exact ⟨lem_TyEffNodup_substPNames qs ps _ hNodup hLen hwf.2.2.2.1 hwf.2.2.2.2.2.1,
      lem_EffRowNodup_substPNames qs ps _ hNodup hLen hwf.2.2.2.2.1 hwf.2.2.2.2.2.2⟩
  | handle Θ Γ m h t ē qs rs sig hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn hEffBody hRetBody hRest hTT ihEffBody ihRetBody ihm =>
    have ihm := ihm hΓ
    exact ihRetBody (by simp; exact ⟨ihm.1, hΓ⟩)
  | raise Θ Γ sig eff v hSig hName hLen hNodup hPs hV ihV =>
    have hwf := hWFF.2 sig hSig
    simp only [WFEffSig] at hwf
    refine ⟨lem_TyEffNodup_substPNames sig.params eff.params _ hNodup hLen.symm
      hwf.2.2.1 hwf.2.2.2.2, ?_⟩
    simp only [EffRowNodup, List.mem_singleton]
    rintro e rfl
    exact hNodup
  | sub Θ Γ m t1 t2 ē1 ē2 hInner hTySub hEffSub ihInner =>
    have ihInner := ihInner hΓ
    exact ⟨TyEffNodup.trans _ hTySub ihInner.1, hEffSub.2.2⟩

theorem lem_pn_in_pctx
    -- (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    -- (Θ : PCtx) (Γ : TyCtx) (M : Choreo) (T : Ty) (ē : List Effect)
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
    | const Θ Γ c p hp =>
      simp only [pnChoreo, pnVal, pnTy, pnEffRow, List.foldl]
      exact ⟨by simp [hp], by simp [hp], by simp⟩
    | abs Θ Γ t t' ps ē body hM hNodup hPn _ ih =>
      simp [pnChoreo, pnVal, pnEffRow]
      -- TODO: set reasoning
      exact ⟨Finset.union_subset
          (by simp [pnTy] at hPn
              exact Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right) hPn)
          (Finset.Subset.trans ih.1 hPn), hPn⟩
    | app Θ Γ m1 m2 t t' ps ē₁ ē hm1 _ hm2 ihm1 ihm2 =>
      have ht' : pnTy t' ⊆ Θ := by
        have h := ihm1.2.1
        simp only [pnTy] at h
        exact Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left) h
      exact ⟨Finset.union_subset ihm1.1 ihm2.1, ht', ihm1.2.2⟩
    | ite Θ Γ m m1 m2 p t ē hp hm hm1 hm2 ihm ihm1 ihm2 =>
      simp only [pnChoreo]
      exact ⟨Finset.union_subset (Finset.union_subset (Finset.union_subset
        (Finset.singleton_subset_iff.mpr hp) ihm.1) ihm1.1) ihm2.1, ihm1.2.1, ihm.2.2⟩
    | letIn Θ Γ t1 t2 m1 m2 ē ht hm1 hm2 ihm1 ihm2 =>
      simp only [pnChoreo]
      exact ⟨Finset.union_subset (Finset.union_subset ht ihm1.1) ihm2.1, ihm2.2.1, ihm1.2.2⟩
    | call Θ Γ f ps qs t ē body hDef hLen hNodup hPn =>
      have hwf := hWFD.2 ⟨f, qs, t, ē, body⟩ hDef
      simp only [WFProcDef] at hwf
      obtain ⟨_, _, _, hPnT, hPnE⟩ := hwf
      refine ⟨?_, ?_, ?_⟩
      · simp only [pnChoreo]; exact hPn
      · exact Finset.Subset.trans (lem_procsub_in_ty qs ps t hLen hPnT) hPn
      · exact Finset.Subset.trans (lem_procsub_in_effrow qs ps ē hLen hPnE.1) hPn
    | handle Θ Γ m h t ē qs rs sig hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn hEffBody hRetBody hRest hTT ihEffBody ihRetBody ihm =>
      cases h with
      | mk eff tx tk body_eff tr body_ret =>
        simp [CHandler.eff] at hIn hT1 ihRetBody ihm
        simp [CHandler.effVarTy] at hT1 ihEffBody
        simp [CHandler.retVarTy, CHandler.retBody] at ihRetBody ihm
        simp [CHandler.contVarTy, CHandler.eff] at hTk ihEffBody hTkPn ihRetBody
        simp [CHandler.effBody] at ihEffBody
        obtain ⟨_, hArgPn, hRetPn⟩ := hWFF.2 sig hSig
        have hTxSub : pnTy tx ⊆ Θ := hT1 ▸
          Finset.Subset.trans (lem_procsub_in_ty qs eff.params sig.argType hLen (hSigPs ▸ hArgPn)) (Finset.Subset.trans hIn hTkPn)
        simp only [pnChoreo, pnCHandler, pnEff]
        refine ⟨Finset.union_subset (Finset.Subset.trans ihm.1 (Finset.Subset.trans hIn hTkPn)) ?_, (Finset.Subset.trans ihEffBody.2.1 hTkPn), (Finset.Subset.trans ihEffBody.2.2 hTkPn)⟩
        exact Finset.union_subset
          (Finset.union_subset
            (Finset.union_subset
              (Finset.union_subset
                (Finset.union_subset (Finset.Subset.trans hIn hTkPn) hTxSub)
                hTkPn)
              (Finset.Subset.trans ihEffBody.1 hTkPn))
            (Finset.Subset.trans ihm.2.1 (Finset.Subset.trans hIn hTkPn)))
          (Finset.Subset.trans ihRetBody.1 hTkPn)
    | raise Θ Γ sig eff v hSig hName hLen hNodup hPs hV ihV =>
      obtain ⟨_, hArgPn, hRetPn⟩ := hWFF.2 sig hSig
      refine ⟨?_, ?_, ?_⟩
      · simp only [pnChoreo, pnEff]
        exact Finset.union_subset hPs (by simpa only [pnChoreo] using ihV.1)
      · exact Finset.Subset.trans
          (lem_procsub_in_ty sig.params eff.params sig.retType hLen.symm hRetPn.1) hPs
      · simpa only [pnEffRow, List.foldl, pnEff, Finset.empty_union] using hPs
    | sub Θ Γ m t1 t2 ē1 ē2 hInner hTySub hEffSub ihInner =>
      exact ⟨ihInner.1, TySub_pnTy_right_subset hTySub, EffRow_sub_pnEffRow_right hEffSub⟩

-- lem_handler_pn_tight: a handler's clauses (and annotations) only involve the
-- participants of its continuation type.  This is what makes the continuation
-- `λ y. handle ℰ[y] with H` built by the handle rule satisfy TAbs's tightness side
-- condition; it follows from THandle's premises (the clauses are typed at
-- `Θ = pnTy H.contVarTy`), so THandle itself needs no new premise.
theorem lem_handler_pn_tight
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    {h : CHandler} {sig : CEffSig} {qs : List PName} {m : Choreo} {t : Ty} {ē ē' : List Effect}
    (hSig : sig ∈ F) (hSigPs : sig.params = qs) (hLen : h.eff.params.length = qs.length)
    (hT1 : h.effVarTy = substPNamesTy qs h.eff.params sig.argType)
    (hIn : h.eff.params.toFinset ⊆ pnTy h.contVarTy)
    (hEff : TypedC F D (pnTy h.contVarTy) (h.contVarTy :: h.effVarTy :: Γ) h.effBody t ē)
    (hRet : TypedC F D (pnTy h.contVarTy) (h.retVarTy :: Γ) h.retBody t ē)
    (hm : TypedC F D h.eff.params.toFinset Γ m h.retVarTy (h.eff :: ē')) :
    pnCHandler Γ h ⊆ pnTy h.contVarTy := by
  cases h with
  | mk eff tx tk be tr br =>
    simp only [CHandler.eff, CHandler.effVarTy, CHandler.contVarTy, CHandler.effBody,
      CHandler.retVarTy, CHandler.retBody] at *
    have hTx : pnTy tx ⊆ pnTy tk := hT1 ▸
      (lem_procsub_in_ty qs eff.params sig.argType hLen (hSigPs ▸ (hWFF.2 sig hSig).2.1)).trans hIn
    have hTr : pnTy tr ⊆ pnTy tk := (lem_pn_in_pctx hWFF hWFD hm).2.1.trans hIn
    simp only [pnCHandler, pnEff]
    exact Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset
      (Finset.union_subset hIn hTx) (Finset.Subset.refl _)) (lem_pn_in_pctx hWFF hWFD hEff).1) hTr)
      (lem_pn_in_pctx hWFF hWFD hRet).1

-- lem_pn_subset_pn_sub (Mentioned Processes of a Subtype)
-- If τ' <: τ, then pn(τ') ⊆ pn(τ).

theorem lem_pn_subset_ty_sub
    {Θ : PCtx} (t1 t2 : Ty) (hSub : TySub Θ t1 t2) :
    pnTy t1 ⊆ pnTy t2 := by
  induction hSub with
  | baseat α p hp => simp [pnTy]
  | arrow t1 t1' t2 t2' ps ps' e1 e2 h12 h12' hps hTheta he ih12 ih12' => exact hps

-- lem_pn_subset_val (Mentioned Processes of a Value)
-- If V is a value and Θ ; Γ ⊢ V : τ | ē, then pn(V) ⊆ pnTy τ.
theorem lem_pn_subset_val
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (V : Val) (τ : Ty) (ē : List Effect)
    (hV : TypedC F D Θ Γ (.val V) τ ē) :
          pnVal Γ V ⊆ pnTy τ := by
  generalize h' : (Choreo.val V) = M at hV
  induction hV with
  | com Θ Γ p q α hp hq => simp [pnTy]; aesop
  | const Θ Γ c p hp => simp [pnTy]; aesop
  | abs Θ Γ t t' ps ē body hBody hPnTy ihBody =>
    rw [Choreo.val.injEq] at h'
    rw [h']
    simp only [pnVal]
    have hPnBody := lem_pn_in_pctx hWFF hWFD hBody
    -- TODO: set reasoning
    exact Finset.union_subset
        (by simp [pnTy]
            exact Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right)
        hPnBody.1
  | var Θ Γ x t hLookup hPn =>
    rw [Choreo.val.injEq] at h'
    rw [h']
    simp [pnVal, hLookup]
  | sub Θ Γ m t1 t2 ē1 ē2 hInner hTySub hEffSub ihInner =>
    exact Finset.Subset.trans (ihInner h') (lem_pn_subset_ty_sub t1 t2 hTySub)
  | _ => cases h'

-- ─── pn-tight: the type of a term never mentions a participant the term lacks ──
--
-- lem_pnTy_sub_pnChoreo: if Θ ; Γ ⊢ M : τ | ē then pn(τ) ⊆ pn(M).
-- Together with lem_pn_subset_val this gives pn(V) = pn(τ) for values.
theorem lem_pnTy_sub_pnChoreo
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (hM : TypedC F D Θ Γ M T ē) :
    pnTy T ⊆ pnChoreo Γ M := by
  induction hM with
  | com Θ Γ p q α hp hq =>
    intro x hx; simp [pnTy, pnEffRow] at hx; simp [pnChoreo, pnVal]; tauto
  | sel Θ Γ p q l m t ē hp hq hm ih =>
    exact ih.trans (by simp only [pnChoreo]; exact Finset.subset_union_right)
  | var Θ Γ x t hLookup hp => simp [pnChoreo, pnVal, hLookup]
  | const Θ Γ c p hp => simp [pnChoreo, pnVal, pnTy]
  | abs Θ Γ t t' ps ē body hBody hNodup hPn hTP ih =>
    simp only [pnChoreo, pnVal]
    intro x hx
    simp only [pnTy, Finset.mem_union] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · exact hTP (Finset.mem_union_left _ hx)
    · exact Finset.mem_union_left _ hx
    · exact Finset.mem_union_right _ (ih hx)
    · exact hTP (Finset.mem_union_right _ hx)
  | app Θ Γ v m t t' ps ē₁ ē hv _ hm ihv ihm =>
    simp only [pnChoreo] at ihv ⊢
    refine Finset.Subset.trans ?_ (ihv.trans Finset.subset_union_left)
    simp only [pnTy]
    exact Finset.subset_union_right.trans Finset.subset_union_left
  | ite Θ Γ m m1 m2 p t ē hp hm hm1 hm2 ihm ihm1 ihm2 =>
    simp only [pnChoreo]
    exact ihm1.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  | letIn Θ Γ t1 t2 m1 m2 ē ht hm1 hm2 ihm1 ihm2 =>
    simp only [pnChoreo]; exact ihm2.trans Finset.subset_union_right
  | call Θ Γ f ps qs t ē body hDef hLen hNodup hPn =>
    have hwf := hWFD.2 ⟨f, qs, t, ē, body⟩ hDef
    simp only [WFProcDef] at hwf
    simp only [pnChoreo]
    exact lem_procsub_in_ty qs ps t hLen hwf.2.2.2.1
  | handle Θ Γ m h t ē qs rs sig hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn hEff hRet hm hTT ihEff ihRet ihm =>
    cases h with
    | mk eff tx tk be tr br =>
      simp only [pnChoreo, pnCHandler]
      simp only [CHandler.retVarTy, CHandler.retBody] at ihRet
      exact ihRet.trans Finset.subset_union_right |>.trans Finset.subset_union_right
  | raise Θ Γ sig eff v hSig hName hLen hNodup hPs hV ihV =>
    obtain ⟨_, _, hRetPn⟩ := hWFF.2 sig hSig
    simp only [pnChoreo, pnEff]
    exact (lem_procsub_in_ty sig.params eff.params sig.retType hLen.symm hRetPn.1).trans
      Finset.subset_union_left
  | sub Θ Γ m t1 t2 ē1 ē2 hInner hTySub hEffSub ih =>
    rw [← hTySub.pnTy_eq]; exact ih

-- lem_pn_eq_val: a value mentions exactly the participants of its type.
theorem lem_pn_eq_val
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (hV : TypedC F D Θ Γ (.val V) τ ē) :
    pnVal Γ V = pnTy τ :=
  Finset.Subset.antisymm (lem_pn_subset_val F D hWFF hWFD _ _ _ _ _ hV)
    (by simpa only [pnChoreo] using lem_pnTy_sub_pnChoreo hWFF hWFD hV)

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
  | app v m =>
    have hPnM1 := lem_weakening_pn_val F D Θ Γ Δ Γ' v
    have hPnM2 := lem_weakening_pn_choreo F D Θ Γ Δ Γ' m
    simp only [shiftChoreo, pnChoreo, hPnM1, hPnM2]
  | ite p m m1 m2 =>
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
  | raise eff v =>
    have hPnV := lem_weakening_pn_val F D Θ Γ Δ Γ' v
    simp only [shiftChoreo, pnChoreo, hPnV]
  | call f ps => simp [shiftChoreo, pnChoreo]

theorem lem_weakening_pn_val
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ Δ Γ' : TyCtx) (V : Val) :
    pnVal (Γ' ++ Γ) V = pnVal (Γ' ++ Δ ++ Γ) (shiftVal Γ'.length Δ.length V) := by
  cases V with
  | const c p => simp [pnVal, shiftVal]
  | com p q => simp [pnVal, shiftVal]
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

theorem lem_weakening_pn_handler
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ Δ Γ' : TyCtx) (h : CHandler) :
    pnCHandler (Γ' ++ Γ) h = pnCHandler (Γ' ++ Δ ++ Γ) (shiftCHandler Γ'.length Δ.length h) := by
  cases h with
  | mk eff effVarTy contVarTy effBody retVarTy retBody =>
    have hPnEffBody := lem_weakening_pn_choreo F D Θ Γ Δ (contVarTy :: effVarTy :: Γ') effBody
    have hPnRetBody := lem_weakening_pn_choreo F D Θ Γ Δ (retVarTy :: Γ') retBody
    simp at hPnEffBody hPnRetBody
    simp [pnCHandler, shiftCHandler, hPnEffBody, hPnRetBody]

theorem TkTight.shift (F : List CEffSig) (D : List CProcDef) (Θ : PCtx)
    {Γ Δ Γ' : TyCtx} {h : CHandler} (hT : TkTight (Γ' ++ Γ) h) :
    TkTight (Γ' ++ Δ ++ Γ) (shiftCHandler Γ'.length Δ.length h) := by
  cases h with
  | mk eff tx tk be tr br =>
    have h1 := lem_weakening_pn_choreo F D Θ Γ Δ (tx :: tx :: Γ') be
    have h2 := lem_weakening_pn_choreo F D Θ Γ Δ (tr :: Γ') br
    simp only [List.cons_append, List.length_cons] at h1 h2
    simp only [TkTight, shiftCHandler, CHandler.contVarTy, CHandler.eff, CHandler.effVarTy,
      CHandler.effBody, CHandler.retVarTy, CHandler.retBody] at hT ⊢
    rw [← h1, ← h2]; exact hT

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
  | const Θ _ c p hp =>
    simp only [shiftChoreo, shiftVal]
    exact TypedC.const Θ (Γ' ++ Δ ++ Γ) c p hp
  | abs Θ Γ'' t1 t2 ps ē body hBody hNodup hPn hTP ihBody =>
    simp only [shiftChoreo, shiftVal]
    subst hΓ
    have hpn := lem_weakening_pn_choreo F D Θ Γ Δ (t1 :: Γ') body
    simp only [List.cons_append, List.length_cons] at hpn
    exact TypedC.abs Θ (Γ' ++ Δ ++ Γ) t1 t2 ps ē (shiftChoreo (Γ'.length + 1) Δ.length body)
      (ihBody (t1 :: Γ') (by simp)) hNodup hPn (hpn ▸ hTP)
  | app Θ Γ'' v m t1 t2 ps ē₁ ē hm1 hē₁ hm2 ihm1 ihm2 =>
    simp only [shiftChoreo]
    exact TypedC.app Θ (Γ' ++ Δ ++ Γ) (shiftVal Γ'.length Δ.length v) (shiftChoreo Γ'.length Δ.length m) t1 t2 ps ē₁ ē (ihm1 Γ' hΓ) hē₁ (ihm2 Γ' hΓ)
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
      hSig hName hSigPs hLen hNodup hT1 hTk hTkPn hPn hEff hRet hm hTT ihEff ihRet ihm =>
    simp only [shiftChoreo]
    cases h with
    | mk eff tx tk body_eff tr body_ret =>
      exact TypedC.handle Θ (Γ' ++ Δ ++ Γ) (shiftChoreo Γ'.length Δ.length m)
        (shiftCHandler Γ'.length Δ.length (.mk _ _ _ _ _ _))
        t ē qs rs sig hSig hName hSigPs hLen hNodup hT1 hTk hTkPn hPn
        (ihEff (tk :: tx :: Γ') (by simp [hΓ, CHandler.contVarTy, CHandler.effVarTy]))
        (ihRet (tr :: Γ') (by simp [hΓ, CHandler.retVarTy])) (ihm Γ' hΓ)
        (by subst hΓ; exact TkTight.shift F D Θ hTT)
  | raise Θ Γ'' sig eff v hSig hName hLenPs hNodup hPs hV ihV =>
    simp only [shiftChoreo]
    exact TypedC.raise Θ (Γ' ++ Δ ++ Γ) sig eff (shiftVal Γ'.length Δ.length v)
      hSig hName hLenPs hNodup hPs (by simpa only [shiftChoreo] using ihV Γ' hΓ)
  | sub Θ Γ'' m t1 t2 ē1 ē2 hInner hTySub hEffSub ihInner =>
    exact TypedC.sub Θ (Γ' ++ Δ ++ Γ) _ t1 t2 ē1 ē2 (ihInner Γ' hΓ) hTySub hEffSub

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

-- lem_typed_shiftfree
-- A term typed under Γ has all free variable indices below |Γ|,
-- so shifting from |Γ| upwards is a no-op.
theorem lem_typed_shiftfree
    {F : List CEffSig} {D : List CProcDef}
    {Θ : PCtx} {Γ : TyCtx} {M : Choreo} {τ : Ty} {ē : List Effect} (n : Nat)
    (h : TypedC F D Θ Γ M τ ē) :
    shiftChoreo Γ.length n M = M := by
  induction h with
  | com Θ Γ p q α _ _ => rfl
  | sel Θ Γ p q l m t ē _ _ _ ih => simp [shiftChoreo, ih]
  | var Θ Γ x t hLookup _ =>
      simp only [shiftChoreo, shiftVal]
      have hx : x < Γ.length := (List.getElem?_eq_some_iff.mp hLookup).1
      simp only [if_pos hx]
  | const Θ Γ c p _ => rfl
  | abs Θ Γ t t' ps ē body _ _ _ _ ihBody =>
      simp only [List.length_cons] at ihBody
      simp [shiftChoreo, shiftVal, ihBody]
  | app Θ Γ v m t t' ps ē₁ ē _ _ _ ih1 ih2 => simp [shiftChoreo] at ih1; simp [shiftChoreo, ih1, ih2]
  | ite Θ Γ m m1 m2 p t ē _ _ _ _ ihM ih1 ih2 => simp [shiftChoreo, ihM, ih1, ih2]
  | letIn Θ Γ t1 t2 m1 m2 ē _ _ _ ih1 ih2 =>
      simp only [List.length_cons] at ih2
      simp [shiftChoreo, ih1, ih2]
  | call Θ Γ f ps qs t ē body _ _ _ _ => rfl
  | handle Θ Γ m h t ē qs rs sig _ _ _ _ _ _ _ _ _ _ _ _ _ ihEff ihRet ihm =>
      cases h with | mk eff tx tk body_eff tr body_ret =>
        simp only [shiftChoreo, shiftCHandler, CHandler.contVarTy, CHandler.effVarTy,
                   CHandler.effBody, CHandler.retVarTy, CHandler.retBody, List.length_cons] at *
        rw [show List.length Γ + 1 + 1 = List.length Γ + 2 from by omega] at ihEff
        rw [ihm, ihEff, ihRet]
  | raise Θ Γ sig eff v _ _ _ _ _ _ ihV =>
      simp only [shiftChoreo] at ihV
      injection ihV with hv
      simp [shiftChoreo, hv]
  | sub Θ Γ m t t' ē1 ē2 _ _ _ ih => exact ih

-- lem_closed_typed_any_ctx
-- A term typeable under the empty term context is typeable under any term context.
theorem lem_closed_typed_any_ctx
    {F : List CEffSig} {D : List CProcDef}
    {Θ : PCtx} (Γ : TyCtx) {M : Choreo} {τ : Ty} {ē : List Effect}
    (h : TypedC F D Θ [] M τ ē) :
    TypedC F D Θ Γ M τ ē := by
  have hW := lem_weakening_choreo F D Θ [] Γ M τ ē h
  -- hW : TypedC F D Θ (Γ ++ []) (shiftChoreo 0 Γ.length M) τ ē,
  -- with Γ ++ [] reduced; need shiftChoreo 0 Γ.length M = M.
  have hFree : shiftChoreo 0 Γ.length M = M := by
    have := lem_typed_shiftfree Γ.length h   -- shiftChoreo [].length Γ.length M = M
    simpa using this
  simpa [hFree] using hW

theorem lem_pnTy_nonempty : ∀ t, ∃ p, p ∈ pnTy t := by
  intro t
  induction t with
  | baseat _ p => simp [pnTy]
  | arrow t1 ps ē t2 iht1 =>
    rcases iht1 with ⟨p, hp⟩
    simp [pnTy];
    exact ⟨p, Or.inr (Or.inl hp)⟩

theorem lem_pnChoreo_nonempty
    {F : List CEffSig} {D : List CProcDef} {ē : List Effect}
    {Θ : PCtx}
    {hWFF : WFEffSigs F} {hWFD : WFProcDefs F D}
    {t : Ty} {Γ : TyCtx} {m : Choreo}
    (hm : TypedC F D Θ Γ m t ē) :
  ∃ p, p ∈ pnChoreo Γ m := by
  induction hm with
  | com Θ Γ p q α hp hq => simp [pnChoreo, pnVal]
  | sel Θ Γ p q l m t ē hp hq hm ih => simp [pnChoreo]
  | var Θ Γ x t hLookup hPn => simp [pnChoreo, pnVal, hLookup]; exact lem_pnTy_nonempty t
  | const Θ Γ c p hp => simp [pnChoreo, pnVal]
  | abs Θ Γ t t' ps ē body hBody _ _ _ _ =>
    simp [pnChoreo, pnVal]
    rcases (lem_pnTy_nonempty t) with ⟨p, hp⟩
    exact ⟨p, Or.inl hp⟩
  | app Θ Γ m1 m2 t t' ps ē₁ ē hM1 _ hM2 ihM1 ihM2 =>
    simp [pnChoreo]
    rcases ihM1 with ⟨p, hp⟩
    exact ⟨p, Or.inl hp⟩
  | ite Θ Γ m m1 m2 p t ē hp hM hM1 hM2 ihM ihM1 ihM2 =>
    exact ⟨p, by simp [pnChoreo]⟩
  | letIn Θ Γ t1 t2 m1 m2 ē hPnT1 hM1 hM2 ihM1 ihM2 =>
    simp [pnChoreo]
    rcases ihM1 with ⟨p, hp⟩
    exact ⟨p, Or.inr (Or.inl hp)⟩
  | call Θ Γ f ps qs t ē body hLookup hLen hNodup hSubset =>
    simp [pnChoreo]
    simp [WFProcDefs] at hWFD
    rcases hWFD.2 _ hLookup with ⟨hNotEmpty, _⟩
    have hQsNE : qs ≠ [] := by intro h; simp [h] at hNotEmpty
    have hPsNE : ps ≠ [] := by intro h; simp [h] at hLen; exact hQsNE (List.eq_nil_of_length_eq_zero hLen.symm)
    exact ⟨ps.head hPsNE, List.head_mem hPsNE⟩
  | handle Θ Γ m h t ē qs rs sig hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn hEff hRet hm hTT ihEff ihRet ihm =>
    simp [pnChoreo]
    rcases ihm with ⟨p, hp⟩
    exact ⟨p, Or.inl hp⟩
  | raise Θ Γ sig eff v hSig hName hLen hNodup hPs hV ihV =>
    simp only [pnChoreo, pnEff, Finset.mem_union]
    simp [WFEffSigs] at hWFF
    rcases hWFF.2 _ hSig with ⟨_, hArgType, hRetType⟩
    rcases lem_pnTy_nonempty sig.argType with ⟨p, hp⟩
    have hQsNE : sig.params ≠ [] := List.ne_nil_of_mem (List.mem_toFinset.mp (hArgType hp))
    have hPsNE : eff.params ≠ [] := by
      intro h
      rw [h, List.length_nil, List.length_eq_zero_iff] at hLen
      exact hQsNE hLen
    exact ⟨eff.params.head hPsNE, Or.inl (List.mem_toFinset.mpr (List.head_mem hPsNE))⟩
  | sub Θ Γ m t t' ē₁ ē₂ hM hTSub hESub ih => exact ih

theorem lem_pnVal_nonempty
    {F : List CEffSig} {D : List CProcDef}
    {Θ : PCtx}
    {hWFF : WFEffSigs F} {hWFD : WFProcDefs F D}
    {t : Ty} {Γ : TyCtx} {V : Val}
    (hV : TypedC F D Θ Γ (Choreo.val V) t []) :
  ∃ p, p ∈ pnVal Γ V := by
  exact lem_pnChoreo_nonempty (hWFF := hWFF) (hWFD := hWFD) hV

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
  | const Θ Γ c p hp =>
    exact .const (F := F) (D := D) Θ' Γ c p (hSubset hp)
  | abs Θ Γ t t' ps ē body hBody hNodup hPn hTP ihBody =>
    -- Body is typed in Θ; extend to Θ' via the IH for the body.
    exact .abs (F := F) (D := D) Θ' Γ t t' ps ē body (ihBody _ (Finset.Subset.refl _)) hNodup (Finset.Subset.trans hPn hSubset) hTP
  | app Θ Γ m1 m2 t t' ps ē₁ ē hm1 hē₁ hm2 ihm1 ihm2 =>
    exact .app (F := F) (D := D) Θ' Γ m1 m2 t t' ps ē₁ ē (ihm1 Θ' hSubset) hē₁ (ihm2 Θ' hSubset)
  | ite Θ Γ m m1 m2 p t ē hp hm hm1 hm2 ihm ihm1 ihm2 =>
    exact .ite (F := F) (D := D) Θ' Γ m m1 m2 p t ē (hSubset hp) (ihm Θ' hSubset) (ihm1 Θ' hSubset) (ihm2 Θ' hSubset)
  | letIn Θ Γ t1 t2 m1 m2 ē ht hm1 hm2 ihm1 ihm2 =>
    exact .letIn (F := F) (D := D) Θ' Γ t1 t2 m1 m2 ē (Finset.Subset.trans ht hSubset) (ihm1 Θ' hSubset) (ihm2 Θ' hSubset)
  | call Θ Γ f ps qs t ē body hDef hLen hNodup hPn =>
    exact .call (F := F) (D := D) Θ' Γ f ps qs t ē body hDef hLen hNodup (Finset.Subset.trans hPn hSubset)
  | handle Θ Γ m h t ē qs rs sig hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn hEff hRet hm hTT ihEff ihRet ihm =>
    exact .handle (F := F) (D := D) Θ' Γ m h t ē qs rs sig hSig hName hSigPs hLen hNodup
      hT1 hTk hIn (Finset.Subset.trans hTkPn hSubset) (ihEff (pnTy h.contVarTy) (Finset.Subset.refl _)) (ihRet (pnTy h.contVarTy) (Finset.Subset.refl _)) (ihm h.eff.params.toFinset (Finset.Subset.refl _)) hTT
  | raise Θ Γ sig eff v hSig hName hLen hNodup hPs hV ihV =>
    exact .raise (F := F) (D := D) Θ' Γ sig eff v hSig hName hLen hNodup
      (Finset.Subset.trans hPs hSubset) (ihV Θ' hSubset)
  | sub Θ Γ m t₁ t₂ ē₁ ē₂ hInner hTySub hEffSub ihInner =>
    exact .sub _ _ _ _ _ _ _ (ihInner Θ' hSubset) (TySub_mono hSubset hTySub) (EffRow_sub_mono hSubset hEffSub)

theorem lem_pctx_narrow_val
(F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (V : Val) (τ : Ty)
    (hV : TypedC F D Θ Γ (.val V) τ []) :
    TypedC F D (pnTy τ) Γ (.val V) τ [] := by
  generalize h' : (Choreo.val V) = M at hV
  generalize he : [] = ē at hV
  induction hV with
  | com Θ Γ p q α hp hq => exact .com (F := F) (D := D) _ Γ p q α (by simp [pnTy]) (by simp [pnTy])
  | const Θ Γ c p hp => exact .const (F := F) (D := D) _ Γ c p (by simp [pnTy])
  | abs Θ Γ t t' ps ē body hBody hNodup hPnTy hTP ihBody =>
    exact .abs (F := F) (D := D) _ Γ t t' ps ē body hBody hNodup (Finset.Subset.refl _) hTP
  | var Θ Γ x t hLookup hPn => exact .var (F := F) (D := D) _ Γ x t hLookup (Finset.Subset.refl _)
  | sub Θ Γ m t1 t2 ē1 ē2 hInner hTySub hEffSub ihInner =>
    have he1 : [] = ē1 := by
      have : ē1 ⊆ ē2 := hEffSub.2.1
      rw [← he] at this
      exact (List.subset_nil.mp this).symm
    have hm' : TypedC F D (pnTy t2) Γ m t1 [] := by
      have hInner' := ihInner h' he1
      have hInner'' : TypedC F D (pnTy t1) Γ m t1 [] := by rw [he1]; exact hInner'
      exact lem_pctx_extend F D _ (pnTy t2) Γ m t1 [] hInner''
        (lem_pn_subset_ty_sub t1 t2 hTySub)
    have hResult : TypedC F D (pnTy t2) Γ m t2 [] :=
      .sub (F := F) (D := D) _ Γ m t1 t2 [] [] hm'
        (TySub_self_ctx hTySub)
        ⟨by simp [pnEffRow], List.Subset.refl _, by simp [EffRowNodup]⟩
    rw [← he]; exact hResult
  | _ => cases h'

-- theorem lem_pctx_extend_2
--     (F : List CEffSig) (D : List CProcDef)
--     (Θ Θ' : PCtx) (Γ : TyCtx) (M : Choreo) (τ : Ty) (ē : List Effect)
--     (h : TypedC F D Θ Γ M τ ē)
--     (hPnChoreo : pnChoreo Γ M ⊆ Θ') (hPnTy : pnTy τ ⊆ Θ') (hPnEff : pnEffRow ē ⊆ Θ'):
--     TypedC F D Θ' Γ M τ ē := by
--   induction h generalizing Θ' with
--   | com Θ Γ p q α hp hq =>
--     exact .com (F := F) (D := D) Θ' Γ p q α (hSubset hp) (hSubset hq)
--   | sel Θ Γ p q l m t ē hp hq hm ihm =>
--     exact .sel (F := F) (D := D) Θ' Γ p q l m t ē (hSubset hp) (hSubset hq) (ihm Θ' hSubset)
--   | var Θ Γ x t hLookup hPn =>
--     exact .var (F := F) (D := D) Θ' Γ x t hLookup (Finset.Subset.trans hPn hSubset)
--   | const Θ Γ c p α hp =>
--     exact .const (F := F) (D := D) Θ' Γ c p α (hSubset hp)
--   | abs Θ Γ t t' ps ē body hBody hPn ihBody =>
--     -- Body is typed in Θ; extend to Θ' via the IH for the body.
--     exact .abs (F := F) (D := D) Θ' Γ t t' ps ē body (ihBody _ (Finset.Subset.refl _)) (Finset.Subset.trans hPn hSubset)
--   | app Θ Γ m1 m2 t t' ps ē hm1 hm2 ihm1 ihm2 =>
--     exact .app (F := F) (D := D) Θ' Γ m1 m2 t t' ps ē (ihm1 Θ' hSubset) (ihm2 Θ' hSubset)
--   | ite Θ Γ m m1 m2 p t ē hp hm hm1 hm2 ihm ihm1 ihm2 =>
--     exact .ite (F := F) (D := D) Θ' Γ m m1 m2 p t ē (hSubset hp) (ihm Θ' hSubset) (ihm1 Θ' hSubset) (ihm2 Θ' hSubset)
--   | letIn Θ Γ t1 t2 m1 m2 ē ht hm1 hm2 ihm1 ihm2 =>
--     exact .letIn (F := F) (D := D) Θ' Γ t1 t2 m1 m2 ē (Finset.Subset.trans ht hSubset) (ihm1 Θ' hSubset) (ihm2 Θ' hSubset)
--   | call Θ Γ f ps qs t ē body hDef hLen hNodup hPn =>
--     exact .call (F := F) (D := D) Θ' Γ f ps qs t ē body hDef hLen hNodup (Finset.Subset.trans hPn hSubset)
--   | handle Θ Γ m h t ē qs rs sig hSig hName hSigPs hLen hNodup hIn hT1 hTk hTkPn hEff hRet hm hTT ihEff ihRet ihm =>
--     exact .handle (F := F) (D := D) Θ' Γ m h t ē qs rs sig hSig hName hSigPs hLen hNodup (Finset.Subset.trans hIn hSubset)
--       hT1 hTk (Finset.Subset.trans hTkPn hSubset) (ihEff (pnTy h.contVarTy) (Finset.Subset.refl _)) (ihRet (pnTy h.contVarTy) (Finset.Subset.refl _)) (ihm h.eff.params.toFinset (Finset.Subset.refl _))
--   | raise Θ Γ ps qs t1 t2 sig eff hSig hPs hName hSigPs hEffPs hLen hNodup ht1 ht2 =>
--     exact .raise (F := F) (D := D) Θ' Γ ps qs t1 t2 sig eff hSig (Finset.Subset.trans hPs hSubset) hName hSigPs hEffPs hLen hNodup ht1 ht2
--   | sub Θ Γ m t₁ t₂ ē₁ ē₂ hInner hTyPn hEffPn hTySub hEffSub ihInner =>
--     exact .sub _ _ _ _ _ _ _ (ihInner Θ' hSubset) (Finset.Subset.trans hTyPn hSubset) (Finset.Subset.trans hEffPn hSubset) hTySub hEffSub

-- ─── Inversion lemmas (chase through TypedC.sub wrappers) ────────────────────
--
-- Each lemma inverts a specific term constructor, threading through any number
-- of TypedC.sub layers by inducting on the derivation rather than using cases.
-- The sub case applies TypedC.sub to upgrade inner types/effects to the outer ones.

-- lem_inv_app: invert TypedC for an application.
-- Returns: ∃ t ps, m1 : (t →_ps^ē τ) | ē  ∧  m2 : t | ē
theorem lem_inv_app
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) (hΓ : ∀ t ∈ Γ, TyEffNodup t)
    (hM : TypedC F D Θ Γ (.app v m) τ ē) :
    ∃ t ps ē₁, TypedC F D Θ Γ (.val v) (.arrow t ps ē₁ τ) ē ∧ ē₁ ⊆ ē ∧
      TypedC F D Θ Γ m t ē := by
  generalize h : (Choreo.app v m) = M at hM
  induction hM generalizing v m with
  | app _ _ _ _ t _ ps ē₁ _ hv hē₁ hm =>
    simp only [Choreo.app.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨t, ps, ē₁, hv, hē₁, hm⟩
  | sub Θ Γ _ t₁ t₂ ē₁ ē₂ _ hTySub hEffSub ihInner =>
    obtain ⟨t', ps', ēl, hm1', hēl, hm2'⟩ := ihInner hΓ h
    have hm1Pn := lem_pn_in_pctx hWFF hWFD hm1'
    simp only [pnTy] at hm1Pn
    have hTyPn := TySub_pnTy_right_subset hTySub
    have hArrowPn : pnTy (.arrow t' ps' ēl t₂) ⊆ Θ := by
      have h := hm1Pn.2.1
      simp only [pnTy, Finset.union_subset_iff] at h ⊢
      exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩, hTyPn⟩, h.2⟩
    have hPnEq : pnTy (t'.arrow ps' ēl t₁) = pnTy (t'.arrow ps' ēl t₂) := by
      simp only [pnTy]; rw [hTySub.pnTy_eq]
    have hWFm1' := lem_well_typed_TyEffNodup_EffRowNodup hWFF hWFD hm1' hΓ
    have hWFm2' := lem_well_typed_TyEffNodup_EffRowNodup hWFF hWFD hm2' hΓ
    have hT'Θ : pnTy t' ⊆ Θ := (lem_pn_in_pctx hWFF hWFD hm2').2.1
    simp only [TyEffNodup] at hWFm1'
    have hElSub : EffRow.sub Θ ēl ēl := by
      refine ⟨?_, List.Subset.refl _, hWFm1'.1.1⟩
      have h := hm1Pn.2.1
      simp only [Finset.union_subset_iff] at h
      exact h.2
    exact ⟨t', ps', ēl,
      TypedC.sub _ _ _ _ _ _ _ hm1'
        (TySub.arrow t' t₁ t' t₂ ps' ps' ēl ēl (TySub.refl t' hT'Θ hWFm2'.1) hTySub
          hPnEq.subset hArrowPn hElSub hPnEq.symm.subset)
        hEffSub,
      List.Subset.trans hēl hEffSub.2.1,
      TypedC.sub _ _ _ _ _ _ _ hm2' (TySub.refl t' hT'Θ hWFm2'.1) hEffSub⟩
  | _ => simp at h

-- lem_inv_ite: invert TypedC for a conditional.
-- Returns: p_owner ∈ Θ  ∧  cond : Bool@p_owner | ē  ∧  branches : τ | ē
theorem lem_inv_ite
    -- (F : List CEffSig) (D : List CProcDef)
    -- (Θ : PCtx) (Γ : TyCtx) (p_owner : PName) (m mt me : Choreo) (τ : Ty) (ē : List Effect)
    (hM : TypedC F D Θ Γ (.ite p_owner m m1 m2) τ ē) :
    p_owner ∈ Θ ∧ TypedC F D Θ Γ m (.baseat "Bool" p_owner) ē ∧
    TypedC F D Θ Γ m1 τ ē ∧ TypedC F D Θ Γ m2 τ ē := by
  generalize h : (Choreo.ite p_owner m m1 m2) = M at hM
  induction hM generalizing p_owner m m1 m2 with
  | ite _ _ _ _ _ p _ _ hp hm hmt hme =>
    simp only [Choreo.ite.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨hp, hm, hmt, hme⟩
  | sub _ _ _ t₁ t₂ ē₁ ē₂ _ hTySub hEffSub ihInner =>
    obtain ⟨hpΘ, hm', hmt', hme'⟩ := ihInner h
    exact ⟨hpΘ,
      TypedC.sub _ _ _ _ _ _ _ hm' (TySub.baseat "Bool" p_owner hpΘ) hEffSub,
      TypedC.sub _ _ _ _ _ _ _ hmt' hTySub hEffSub,
      TypedC.sub _ _ _ _ _ _ _ hme' hTySub hEffSub⟩
  | _ => simp at h

-- lem_inv_letIn: invert TypedC for a let expression.
-- Returns: m1 : t | ē  ∧  m2 (under t) : τ₂ | ē
-- Note: the type annotation t in .letIn t m1 m2 pins the type of m1 exactly.
theorem lem_inv_letIn
    -- (F : List CEffSig) (D : List CProcDef)
    -- (Θ : PCtx) (Γ : TyCtx) (t : Ty) (m1 m2 : Choreo) (τ₂ : Ty) (ē : List Effect)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) (hΓ : ∀ t ∈ Γ, TyEffNodup t)
    (hM : TypedC F D Θ Γ (.letIn t m1 m2) τ₂ ē) :
    pnTy t ⊆ Θ ∧ TyEffNodup t ∧ TypedC F D Θ Γ m1 t ē ∧ TypedC F D Θ (t :: Γ) m2 τ₂ ē := by
  generalize h : (Choreo.letIn t m1 m2) = M at hM
  induction hM generalizing t m1 m2 with
  | letIn _ _ _ _ _ _ _ ht hm1 hm2 =>
    simp only [Choreo.letIn.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
    have hWFt := lem_well_typed_TyEffNodup_EffRowNodup hWFF hWFD hm1 hΓ
    exact ⟨ht, hWFt.1, hm1, hm2⟩
  | sub _ _ _ t₁ t₂ ē₁ ē₂ _ hTySub hEffSub ihInner =>
    obtain ⟨ht, hWFt, hm1', hm2'⟩ := ihInner hΓ h
    have hWFm1' := lem_well_typed_TyEffNodup_EffRowNodup hWFF hWFD hm1' hΓ
    exact ⟨ht, hWFt,
      TypedC.sub _ _ _ _ _ _ _ hm1' (TySub.refl t ht hWFm1'.1) hEffSub,
      TypedC.sub _ _ _ _ _ _ _ hm2' hTySub hEffSub⟩
  | _ => simp at h

-- lem_letIn_annotation_tight: a `let` annotation mentions only participants of the
-- bound term.  This is what rules out the "let slack" of `SlackSoundness.lean`
-- (an annotation mentioning `p` while `p ∉ pn(M₁)`).
theorem lem_letIn_annotation_tight
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) (hΓ : ∀ t ∈ Γ, TyEffNodup t)
    (hM : TypedC F D Θ Γ (.letIn t m1 m2) τ ē) :
    pnTy t ⊆ pnChoreo Γ m1 :=
  lem_pnTy_sub_pnChoreo hWFF hWFD (lem_inv_letIn hWFF hWFD hΓ hM).2.2.1

-- lem_inv_sel: invert TypedC for a select expression.
-- Returns: p ∈ Θ  ∧  q ∈ Θ  ∧  body : τ | ē
theorem lem_inv_sel
    -- (F : List CEffSig) (D : List CProcDef)
    -- (Θ : PCtx) (Γ : TyCtx) (p q : PName) (l : BrLabel) (m : Choreo) (τ : Ty) (ē : List Effect)
    (hM : TypedC F D Θ Γ (.select p q l m) τ ē) :
    p ∈ Θ ∧ q ∈ Θ ∧ TypedC F D Θ Γ m τ ē := by
  generalize h : (Choreo.select p q l m) = M at hM
  induction hM generalizing p q l m with
  | sel _ _ _ _ _ _ _ _ hp hq hm =>
    simp only [Choreo.select.injEq] at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨hp, hq, hm⟩
  | sub _ _ _ _ t₂ ē₁ ē₂ _ hTySub hEffSub ihInner =>
    obtain ⟨hp, hq, hm'⟩ := ihInner h
    exact ⟨hp, hq, TypedC.sub _ _ _ _ _ _ _ hm' hTySub hEffSub⟩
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
theorem lem_inv_handle
    -- (F : List CEffSig) (D : List CProcDef)
    -- (Θ : PCtx) (Γ : TyCtx) (m : Choreo) (h : CHandler) (τ : Ty) (ē : List Effect)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) (hΓ : ∀ t ∈ Γ, TyEffNodup t)
    (hM : TypedC F D Θ Γ (.handle m h) τ ē) :
    ∃ (t : Ty) (ē₀ : List Effect) (qs rs : List PName) (sig : CEffSig),
      TySub Θ t τ ∧ EffRow.sub Θ ē₀ ē ∧
      TyEffNodup h.effVarTy ∧ TyEffNodup h.retVarTy ∧ TyEffNodup h.contVarTy ∧
      sig ∈ F ∧ sig.name = h.eff.name ∧ sig.params = qs ∧
      h.eff.params.length = qs.length ∧ h.eff.params.Nodup ∧
      h.effVarTy = substPNamesTy qs h.eff.params sig.argType ∧
      h.contVarTy = .arrow (substPNamesTy qs h.eff.params sig.retType) rs ē₀ t ∧ h.eff.params.toFinset ⊆ pnTy h.contVarTy ∧ pnTy h.contVarTy ⊆ Θ ∧
      TypedC F D (pnTy h.contVarTy) (h.contVarTy :: h.effVarTy :: Γ) h.effBody t ē₀ ∧
      TypedC F D (pnTy h.contVarTy) (h.retVarTy :: Γ) h.retBody t ē₀ ∧
      TypedC F D h.eff.params.toFinset Γ m h.retVarTy (h.eff :: ē₀) ∧
      pnCHandler Γ h ⊆ pnTy h.contVarTy ∧ TkTight Γ h := by
  generalize heq : (Choreo.handle m h) = M at hM
  induction hM generalizing m h with
  | handle Θ _ _ _ t ē qs rs sig
      hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn hEff hRet hm hTT =>
    have hTH := lem_handler_pn_tight hWFF hWFD hSig hSigPs hLen hT1 hIn hEff hRet hm
    simp only [Choreo.handle.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    -- Extract pnTy t ⊆ Θ and pnEffRow ē ⊆ Θ from hTkPn and hTk
    have hTPn : pnTy t ⊆ Θ := by
      rw [hTk] at hTkPn; simp only [pnTy] at hTkPn
      exact Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left) hTkPn
    have hEffPn : pnEffRow ē ⊆ Θ := by
      rw [hTk] at hTkPn; simp only [pnTy] at hTkPn
      exact Finset.Subset.trans Finset.subset_union_right hTkPn
    have hWFm := lem_well_typed_TyEffNodup_EffRowNodup hWFF hWFD hm hΓ
    have hWFret := lem_well_typed_TyEffNodup_EffRowNodup hWFF hWFD hRet (by simp; exact ⟨hWFm.1, hΓ⟩)
    have hWFSig := hWFF.2 _ hSig
    have hWFtx : TyEffNodup (substPNamesTy qs h.eff.params sig.argType) := by
      have hWFarg := hWFSig.2.1
      rw [WFEffSig, hSigPs] at hWFSig
      exact lem_TyEffNodup_substPNames _ _ _ hNodup hLen hWFSig.2.1 hWFSig.2.2.2.1
    have hWFtk : TyEffNodup ((substPNamesTy qs h.eff.params sig.retType).arrow rs ē t) := by
      simp [TyEffNodup]
      rw [WFEffSig, hSigPs] at hWFSig
      exact ⟨hWFret.2, lem_TyEffNodup_substPNames _ _ _ hNodup hLen hWFSig.2.2.1 hWFSig.2.2.2.2, hWFret.1⟩
    exact ⟨t, _, qs, rs, sig,
      TySub.refl t hTPn hWFret.1, ⟨hEffPn, List.Subset.refl _, hWFret.2⟩,
      (by rw [hT1]; exact hWFtx), hWFm.1, (by rw [hTk]; exact hWFtk),
      hSig, hName, hSigPs, hLen, hNodup, hT1, hTk, hIn, hTkPn, hEff, hRet, hm, hTH, hTT⟩
  | sub Θ _ _ t₁ t₂ ē₁ ē₂ _ hTySub hEffSub ihInner =>
    obtain ⟨t, ē₀, qs, rs, sig,
      hSub, hESub, hWFtx, hWFtr, hWFtk, hSig, hName, hSigPs, hLen, hNodup, hIn, hT1, hTk, hPn,
      hEff, hRet, hm, hTH⟩ := ihInner hΓ heq
    exact ⟨t, ē₀, qs, rs, sig,
      TySub.trans _ _ _ hSub hTySub,
      ⟨hEffSub.1, List.Subset.trans hESub.2.1 hEffSub.2.1, hEffSub.2.2⟩,
      hWFtx, hWFtr, hWFtk,
      hSig, hName, hSigPs, hLen, hNodup, hIn, hT1, hTk, hPn, hEff, hRet, hm, hTH⟩
  | _ => simp at heq

lemma lem_inv_call
    (hWFD : WFProcDefs F D)
    (hM: TypedC F D Θ Γ (.call f ps) τ ē) :
    ∃ qs M τ' ē',
      { name := f, params := qs, body := M, ty := τ', effs := ē' } ∈ D
      ∧ ps.length = qs.length ∧ ps.Nodup
      ∧ TySub Θ (substPNamesTy qs ps τ') τ ∧ EffRow.sub Θ (substPNamesEffRow qs ps ē') ē := by
  generalize heq : (Choreo.call f ps) = M at hM
  induction hM with
  | call _ _ _ _ qs _ _ _ hDef hLen hNodup hPs =>
    obtain ⟨rfl⟩ := heq
    have hWFDef := hWFD.2 _ hDef
    simp [WFProcDef] at hWFDef
    -- have hpn := lem_pn_in_pctx F D Θ Γ (.call f ps) τ ē hM
    exact ⟨_, _, _, _, hDef, hLen, hNodup, TySub.refl _
      (Finset.Subset.trans (lem_procsub_in_ty _ _ _ hLen hWFDef.2.2.2.1) hPs)
      (lem_TyEffNodup_substPNames _ _ _ hNodup hLen hWFDef.2.2.2.1 hWFDef.2.2.2.2.2.1),
      ⟨Finset.Subset.trans (lem_procsub_in_effrow _ _ _ hLen hWFDef.2.2.2.2.1) hPs, by simp,
      lem_EffRowNodup_substPNames _ _ _ hNodup hLen hWFDef.2.2.2.2.1 hWFDef.2.2.2.2.2.2⟩⟩
  | sub _ _ _ t₁ t₂ ē₁ ē₂ _ hTySub hEffSub ihInner =>
    obtain ⟨qs, M, τ', ē', hDef, hLen, hNodup, hTySub', hEffSub'⟩ := ihInner heq
    exact ⟨qs, M, τ', ē', hDef, hLen, hNodup, TySub.trans _ _ _ hTySub' hTySub, ⟨hEffSub.1, List.Subset.trans hEffSub'.2.1 hEffSub.2.1, hEffSub.2.2⟩⟩
  | _ => simp at heq

lemma lem_inv_var
    (hM: TypedC F D Θ Γ (.val (.var x)) τ ē) (hΓ : ∀ t ∈ Γ, TyEffNodup t):
    ∃ t, Γ[x]? = some t ∧ TyEffNodup t ∧ TySub Θ t τ := by
  generalize heq : (Choreo.val (Val.var x)) = M at hM
  induction hM with
  | var _ Γ _ t hLookup hPn =>
    obtain ⟨rfl⟩ := heq
    have htInΓ : t ∈ Γ := List.mem_of_getElem? hLookup
    exact ⟨_, hLookup, hΓ _ htInΓ, TySub.refl _ (Finset.Subset.trans hPn (Finset.Subset.refl _)) (hΓ _ htInΓ)⟩
  | sub Θ _ _ t₁ t₂ ē₁ ē₂ _ hTySub hEffSub ihInner =>
    obtain ⟨t, hLookup, hNodup, hTySub'⟩ := ihInner hΓ heq
    exact ⟨t, hLookup, hNodup, TySub.trans _ _ _ hTySub' hTySub⟩
  | _ => simp at heq

lemma lem_inv_const
    (hM: TypedC F D Θ Γ (.val (.const c p)) τ ē) :
    τ = .baseat (constTy c) p ∧  p ∈ Θ := by
  generalize heq : (Choreo.val (Val.const c p)) = M at hM
  induction hM with
  | const _ _ _ α hp =>
    obtain ⟨rfl⟩ := heq
    exact ⟨rfl, hp⟩
  | sub Θ _ _ t₁ t₂ ē₁ ē₂ _ hTySub hEffSub ihInner =>
    obtain ⟨hConstTy, hp⟩ := ihInner heq
    cases hTySub with
    | baseat => exact ⟨hConstTy, hp⟩
    | arrow => contradiction
  | _ => simp at heq

-- ─── Helpers: TySub on baseat is reflexive-only ──────────────────────────────

private theorem TySub_baseat_right {Θ : PCtx} {α : BaseTy} {p : PName} {t : Ty}
    (h : TySub Θ t (.baseat α p)) : t = .baseat α p := by
  cases h; rfl

private theorem TySub_baseat_left {Θ : PCtx} {α : BaseTy} {p : PName} {t : Ty}
    (h : TySub Θ (.baseat α p) t) : t = .baseat α p := by
  cases h; rfl

-- ─── lem_inv_lam ─────────────────────────────────────────────────────────────
-- Inversion for a lambda value typed at an arrow type.
-- Uses existential return (instead of fixing arrow components) to allow induction.
theorem lem_inv_lam
    -- (F : List CEffSig) (D : List CProcDef)
    -- (Θ : PCtx) (Γ : TyCtx) (ty : Ty) (body : Choreo)
    -- (τ : Ty) (ē_outer : List Effect)
    (hM : TypedC F D Θ Γ (.val (.lam ty body)) τ ē_outer) :
    ∃ t t' ps ē, τ = .arrow t ps ē t' ∧ TyEffNodup ty ∧
    pnTy (.arrow t ps ē t') ⊆ Θ ∧ TySub Θ t ty ∧ TypedC F D (pnTy τ) (ty :: Γ) body t' ē := by
  generalize h : (Choreo.val (Val.lam ty body)) = M at hM
  -- No generalizing: ihInner is already the existential (not a function).
  induction hM with
  | abs Θ _ ty_abs t'_abs ps_abs ē_abs body_abs hBody_abs hNodup hPn_abs =>
    simp only [Choreo.val.injEq, Val.lam.injEq] at h
    obtain ⟨rfl, rfl⟩ := h  -- ty_abs := ty, body_abs := body
    have hTyPn : pnTy ty ⊆ Θ := by
      simp only [pnTy, Finset.union_subset_iff] at hPn_abs
      exact hPn_abs.1.1.2
    exact ⟨ty, t'_abs, ps_abs, ē_abs, rfl, hNodup, hPn_abs, TySub.refl ty hTyPn hNodup, hBody_abs⟩
  | sub Θ _ _ t_mid _ ē_mid _ _ hTySub hEffSub ihInner =>
    -- ihInner : h_premise → ∃ ...; apply it to h which is still in scope
    obtain ⟨t_a, t'_a, ps_a, ē_a, hτ, hNodup, hPn, hSub, hBody⟩ := ihInner h
    subst hτ
    cases hTySub with
    | arrow _ _ t2 t2' _ ps0' _ e2 hCont hCo hPnSub hTheta0 hEff =>
      have hCo' : TySub (pnTy (t2.arrow ps0' e2 t2')) t'_a t2' := by
        apply TySub_mono _ (TySub_self_ctx hCo)
        simp only [pnTy]
        exact Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
      have hEff' : EffRow.sub (pnTy (t2.arrow ps0' e2 t2')) ē_a e2 := by
        exact ⟨Finset.subset_union_right, hEff.2⟩
      exact ⟨t2, t2', ps0', e2, rfl, hNodup, hTheta0,
             TySub.trans _ _ _ hCont hSub,
             TypedC.sub _ _ _ _ _ _ _ (lem_pctx_extend F D _ _ _ _ _ _ hBody hPnSub) hCo' hEff'⟩
  | _ => simp at h

-- ─── lem_inv_com ─────────────────────────────────────────────────────────────
-- Inversion for a communication value typed at an arrow type.
-- Uses existential return to avoid fixing arrow index components.
theorem lem_inv_com
    -- (F : List CEffSig) (D : List CProcDef)
    -- (Θ : PCtx) (Γ : TyCtx) (p q : PName)
    -- (τ : Ty) (ē_outer : List Effect)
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
  | sub _ _ _ t_mid _ ē_mid _ _ hTySub _ ihInner =>
    obtain ⟨α, ps_c, ē_c, hp, hq, hτ⟩ := ihInner h
    subst hτ
    cases hTySub with
    | arrow t1 t1' t2 t2' ps0 ps0' e1 e2 hCont hCo _ _ hEff =>
      have ht2  : t2  = .baseat α p := TySub_baseat_right hCont
      have ht2' : t2' = .baseat α q := TySub_baseat_left hCo
      subst ht2; subst ht2'
      exact ⟨α, ps0', e2, hp, hq, rfl⟩
  | _ => simp at h

-- ─── lem_inv_raise ───────────────────────────────────────────────────────────
-- Inversion for a raise term.  `raise_{eff} V` has base type
-- sig.retType[sig.params := eff.params] and base effect row [eff]; subtyping
-- can only widen the type upwards and keep eff in the effect row.
theorem lem_inv_raise
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F)
    (Θ : PCtx) (Γ : TyCtx) (eff : Effect) (v : Val)
    (τ : Ty) (ē_outer : List Effect)
    (hM : TypedC F D Θ Γ (.raise eff v) τ ē_outer) :
    ∃ sig : CEffSig,
      sig ∈ F ∧
      sig.name = eff.name ∧
      sig.params.length = eff.params.length ∧
      eff.params.Nodup ∧
      eff.params.toFinset ⊆ Θ ∧
      eff ∈ ē_outer ∧
      TypedC F D Θ Γ (.val v) (substPNamesTy sig.params eff.params sig.argType) [] ∧
      TySub Θ (substPNamesTy sig.params eff.params sig.retType) τ := by
  generalize h : (Choreo.raise eff v) = M at hM
  induction hM with
  | raise Θ _ sig eff0 v0 hSig hName hLen hNodup hPs hV ihV =>
    simp only [Choreo.raise.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    have hWFsig := hWFF.2 sig hSig
    have hRetPn : pnTy (substPNamesTy sig.params eff.params sig.retType) ⊆ Θ :=
      Finset.Subset.trans
        (lem_procsub_in_ty sig.params eff.params sig.retType hLen.symm hWFsig.2.2.1) hPs
    exact ⟨sig, hSig, hName, hLen, hNodup, hPs, by simp, hV,
      TySub.refl _ hRetPn
        (lem_TyEffNodup_substPNames _ _ _ hNodup hLen.symm hWFsig.2.2.1 hWFsig.2.2.2.2)⟩
  | sub _ _ _ _ _ _ _ _ hTySub hEffSub ihInner =>
    obtain ⟨sig, hSig, hName, hLen, hNodup, hPs, hEffMem, hV, hT2Sub⟩ := ihInner h
    exact ⟨sig, hSig, hName, hLen, hNodup, hPs, hEffSub.2.1 hEffMem, hV,
      TySub.trans _ _ _ hT2Sub hTySub⟩
  | _ => simp at h

-- lem_val_EffectFree (Values are Effect-Free)
-- If Θ ; Γ ⊢ V : τ | ē  (V a choreographic value),  then Θ ; Γ ⊢ V : τ | [].
theorem lem_val_EffectFree
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (V : Val) (τ : Ty) (ē : List Effect)
    (h : TypedC F D Θ Γ (.val V) τ ē) :
    TypedC F D Θ Γ (.val V) τ [] := by
  generalize h' : (Choreo.val V) = v at h
  induction h generalizing V with
  | com Θ Γ p q α hp hq =>
    simpa [h'] using TypedC.com (F := F) (D := D) Θ Γ p q α hp hq
  | sel Θ Γ p q l m t ē hp hq hm ihm => cases h'
  | var Θ Γ x t hLookup hPn =>
    simpa [h'] using (TypedC.var (F := F) (D := D) Θ Γ x t hLookup hPn)
  | const Θ Γ c p hp =>
    simpa [h'] using (TypedC.const (F := F) (D := D) Θ Γ c p hp)
  | abs Θ Γ t t' ps ē body hBody hPn hNodup hTP ihBody =>
    simpa [h'] using (TypedC.abs (F := F) (D := D) Θ Γ t t' ps ē body hBody hPn hNodup hTP)
  | app => cases h'
  | ite => cases h'
  | letIn => cases h'
  | call => cases h'
  | handle => cases h'
  | raise => cases h'
  | sub Θ Γ m t₁ t₂ ē₁ ē₂ hInner hTySub hEffSub ihInner =>
    exact TypedC.sub _ _ _ _ _ _ _ (ihInner V h') hTySub
      ⟨by simp [pnEffRow], ⟨List.Subset.refl _, by simp [EffRowNodup]⟩⟩

mutual

theorem lem_varSub_pn_choreo
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ₁ Γ : TyCtx) (M : Choreo) (V : Val) (τ : Ty)
    (hV : TypedC F D Θ Γ (.val V) τ []) :
    pnChoreo (Γ₁ ++ Γ) (substChoreo Γ₁.length V M) ⊆ pnChoreo (Γ₁ ++ τ :: Γ) M := by
  cases M with
  | val V' =>
    have hPnV' := lem_varSub_pn_choreo_val F D hWFF hWFD Θ Γ₁ Γ V' V τ hV
    simp [pnChoreo, substChoreo, hPnV']
  | app v m =>
    simp [substChoreo, pnChoreo]
    have hPnM1 := lem_varSub_pn_choreo_val F D hWFF hWFD Θ Γ₁ Γ v V τ hV
    have hPnM2 := lem_varSub_pn_choreo F D hWFF hWFD Θ Γ₁ Γ m V τ hV
    exact Finset.union_subset
      (Finset.Subset.trans hPnM1 Finset.subset_union_left)
      (Finset.Subset.trans hPnM2 Finset.subset_union_right)
  | letIn t m1 m2 =>
    simp [substChoreo, pnChoreo]
    have hPnM1 := lem_varSub_pn_choreo F D hWFF hWFD Θ Γ₁ Γ m1 V τ hV
    have hPnM2 := lem_varSub_pn_choreo F D hWFF hWFD Θ (t :: Γ₁) Γ m2 V τ hV
    exact Finset.union_subset Finset.subset_union_left
      (Finset.union_subset
        (Finset.Subset.trans hPnM1 (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right))
        (Finset.Subset.trans hPnM2 (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right)))
  | ite p m m1 m2 =>
    simp [substChoreo, pnChoreo]
    have hPnM := lem_varSub_pn_choreo F D hWFF hWFD Θ Γ₁ Γ m V τ hV
    have hPnM1 := lem_varSub_pn_choreo F D hWFF hWFD Θ Γ₁ Γ m1 V τ hV
    have hPnM2 := lem_varSub_pn_choreo F D hWFF hWFD Θ Γ₁ Γ m2 V τ hV
    -- goal after simp: insert p (pn(subst m) ∪ (pn(subst m1) ∪ pn(subst m2)))
    --                ⊆ insert p (pn m ∪ (pn m1 ∪ pn m2))
    exact Finset.insert_subset_insert p
      (Finset.union_subset
        (Finset.Subset.trans hPnM Finset.subset_union_left)
        (Finset.union_subset
          (Finset.Subset.trans hPnM1 (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right))
          (Finset.Subset.trans hPnM2 (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right))))
  | select p q l m =>
    simp [substChoreo, pnChoreo]
    have hPnM := lem_varSub_pn_choreo F D hWFF hWFD Θ Γ₁ Γ m V τ hV
    exact Finset.insert_subset_insert p (Finset.insert_subset_insert q hPnM)
  | handle m h =>
    simp [substChoreo, pnChoreo]
    cases h with
    | mk eff tx tk body_eff tr body_ret =>
      simp [pnCHandler, substCHandler]
      have hPnM := lem_varSub_pn_choreo F D hWFF hWFD Θ Γ₁ Γ m V τ hV
      have hPnEff := lem_varSub_pn_choreo F D hWFF hWFD Θ (tk :: tx :: Γ₁) Γ body_eff V τ hV
      have hPnRet := lem_varSub_pn_choreo F D hWFF hWFD Θ (tr :: Γ₁) Γ body_ret V τ hV
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with (hx | (hx | (hx | (hx | (hx | (hx | hx))))))
      · exact Or.inl (hPnM hx)
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr (Or.inl hx))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hx)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hPnEff hx)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hPnRet hx))))))
  | raise eff v =>
    have hPnV := lem_varSub_pn_choreo_val F D hWFF hWFD Θ Γ₁ Γ v V τ hV
    simp only [substChoreo, pnChoreo]
    exact Finset.union_subset Finset.subset_union_left
      (Finset.Subset.trans hPnV Finset.subset_union_right)
  | call f ps => simp [substChoreo, pnChoreo]

theorem lem_varSub_pn_choreo_val
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ₁ Γ : TyCtx) (V v : Val) (τ : Ty)
    (hv : TypedC F D Θ Γ (.val v) τ []) :
    pnVal (Γ₁ ++ Γ) (substVal Γ₁.length v V) ⊆ pnVal (Γ₁ ++ τ :: Γ) V := by
  cases V with
  | const c p => simp [substVal, pnVal]
  | com p q => simp [substVal, pnVal]
  | lam t m =>
    simp [substVal, pnVal]
    have hPnM := lem_varSub_pn_choreo F D hWFF hWFD Θ (t :: Γ₁) Γ m v τ hv
    exact Finset.union_subset Finset.subset_union_left
      (Finset.Subset.trans hPnM Finset.subset_union_right)
  | var x =>
    simp [substVal, pnVal]
    by_cases hVarSub : x = Γ₁.length
    · simp [hVarSub]
      have hShift := lem_weakening_pn_val F D Θ Γ Γ₁ [] v
      simp at hShift
      rw [←hShift]
      exact (lem_pn_subset_val F D hWFF hWFD _ _ _ _ _ hv)
    · simp [hVarSub]
      by_cases hVar : x < Γ₁.length
      · simp [hVar, pnVal, List.getElem?_append_left]
      · simp [hVar, pnVal]
        have hxLt : Γ₁.length < x := by omega
        have hKey : (Γ₁ ++ Γ)[x - 1]? = (Γ₁ ++ τ :: Γ)[x]? := by
          rw [List.getElem?_append_right (by omega : Γ₁.length ≤ x - 1)]
          rw [List.getElem?_append_right (by omega : Γ₁.length ≤ x)]
          rw [show x - Γ₁.length = (x - Γ₁.length - 1) + 1 from by omega]
          rw [List.getElem?_cons_succ]
          congr 1; omega
        rw [hKey]

end

-- pn-tight: the converse of `lem_varSub_pn_choreo`.  Substituting a value that mentions
-- (at least) the participants of its type does not lose any participant.
mutual

theorem lem_varSub_pn_choreo_sup (Γ : TyCtx) (V : Val) (τ : Ty)
    (hT : pnTy τ ⊆ pnVal Γ V) :
    ∀ (Γ₁ : TyCtx) (M : Choreo),
    pnChoreo (Γ₁ ++ τ :: Γ) M ⊆ pnChoreo (Γ₁ ++ Γ) (substChoreo Γ₁.length V M)
  | Γ₁, .val v => by
      simpa only [pnChoreo, substChoreo] using lem_varSub_pn_val_sup Γ V τ hT Γ₁ v
  | Γ₁, .app v m => by
      simp only [pnChoreo, substChoreo]
      exact Finset.union_subset_union (lem_varSub_pn_val_sup Γ V τ hT Γ₁ v)
        (lem_varSub_pn_choreo_sup Γ V τ hT Γ₁ m)
  | Γ₁, .letIn t m1 m2 => by
      simp only [pnChoreo, substChoreo]
      exact Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _)
        (lem_varSub_pn_choreo_sup Γ V τ hT Γ₁ m1))
        (lem_varSub_pn_choreo_sup Γ V τ hT (t :: Γ₁) m2)
  | Γ₁, .ite p m m1 m2 => by
      simp only [pnChoreo, substChoreo]
      exact Finset.union_subset_union (Finset.union_subset_union (Finset.union_subset_union
        (Finset.Subset.refl _) (lem_varSub_pn_choreo_sup Γ V τ hT Γ₁ m))
        (lem_varSub_pn_choreo_sup Γ V τ hT Γ₁ m1)) (lem_varSub_pn_choreo_sup Γ V τ hT Γ₁ m2)
  | Γ₁, .select p q l m => by
      simp only [pnChoreo, substChoreo]
      exact Finset.union_subset_union (Finset.Subset.refl _)
        (lem_varSub_pn_choreo_sup Γ V τ hT Γ₁ m)
  | Γ₁, .handle m h => by
      simp only [pnChoreo, substChoreo]
      exact Finset.union_subset_union (lem_varSub_pn_choreo_sup Γ V τ hT Γ₁ m)
        (lem_varSub_pn_handler_sup Γ V τ hT Γ₁ h)
  | Γ₁, .raise e v => by
      simp only [pnChoreo, substChoreo]
      exact Finset.union_subset_union (Finset.Subset.refl _) (lem_varSub_pn_val_sup Γ V τ hT Γ₁ v)
  | Γ₁, .call f ps => by simp [pnChoreo, substChoreo]

theorem lem_varSub_pn_val_sup (Γ : TyCtx) (V : Val) (τ : Ty)
    (hT : pnTy τ ⊆ pnVal Γ V) :
    ∀ (Γ₁ : TyCtx) (v : Val),
    pnVal (Γ₁ ++ τ :: Γ) v ⊆ pnVal (Γ₁ ++ Γ) (substVal Γ₁.length V v)
  | Γ₁, .const c p => by simp [substVal, pnVal]
  | Γ₁, .com p q => by simp [substVal, pnVal]
  | Γ₁, .lam t m => by
      simp only [pnVal, substVal]
      exact Finset.union_subset_union (Finset.Subset.refl _)
        (lem_varSub_pn_choreo_sup Γ V τ hT (t :: Γ₁) m)
  | Γ₁, .var x => by
      simp only [substVal]
      by_cases hVarSub : x = Γ₁.length
      · subst hVarSub
        have hShift := lem_weakening_pn_val [] [] ∅ Γ Γ₁ [] V
        simp only [List.nil_append, List.length_nil] at hShift
        simp only [beq_self_eq_true, ↓reduceIte, pnVal, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, ← hShift]
        exact hT
      · have hne : (x == Γ₁.length) = false := beq_false_of_ne hVarSub
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        by_cases hVar : x < Γ₁.length
        · simp [hVar, pnVal, List.getElem?_append_left]
        · simp only [hVar, ↓reduceIte, pnVal]
          have hKey : (Γ₁ ++ Γ)[x - 1]? = (Γ₁ ++ τ :: Γ)[x]? := by
            rw [List.getElem?_append_right (by omega : Γ₁.length ≤ x - 1)]
            rw [List.getElem?_append_right (by omega : Γ₁.length ≤ x)]
            rw [show x - Γ₁.length = (x - Γ₁.length - 1) + 1 from by omega]
            rw [List.getElem?_cons_succ]
            congr 1; omega
          rw [hKey]

theorem lem_varSub_pn_handler_sup (Γ : TyCtx) (V : Val) (τ : Ty)
    (hT : pnTy τ ⊆ pnVal Γ V) :
    ∀ (Γ₁ : TyCtx) (h : CHandler),
    pnCHandler (Γ₁ ++ τ :: Γ) h ⊆ pnCHandler (Γ₁ ++ Γ) (substCHandler Γ₁.length V h)
  | Γ₁, .mk eff tx tk be tr br => by
      have h1 := lem_varSub_pn_choreo_sup Γ V τ hT (tk :: tx :: Γ₁) be
      have h2 := lem_varSub_pn_choreo_sup Γ V τ hT (tr :: Γ₁) br
      simp only [pnCHandler, substCHandler]
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
      · exact Or.inl (Or.inl (Or.inr (h1 hx)))
      · exact Or.inl (Or.inr hx)
      · exact Or.inr (h2 hx)

end

theorem TkTight.subst {Γ₁ Γ : TyCtx} {V : Val} {τ : Ty} (hTV : pnTy τ ⊆ pnVal Γ V)
    {h : CHandler} (hT : TkTight (Γ₁ ++ τ :: Γ) h) :
    TkTight (Γ₁ ++ Γ) (substCHandler Γ₁.length V h) := by
  cases h with
  | mk eff tx tk be tr br =>
    have h1 := lem_varSub_pn_choreo_sup Γ V τ hTV (tx :: tx :: Γ₁) be
    have h2 := lem_varSub_pn_choreo_sup Γ V τ hTV (tr :: Γ₁) br
    simp only [List.cons_append, List.length_cons] at h1 h2
    simp only [TkTight, substCHandler, CHandler.contVarTy, CHandler.eff, CHandler.effVarTy,
      CHandler.effBody, CHandler.retVarTy, CHandler.retBody] at hT ⊢
    exact hT.trans (Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _) h1) h2)

-- lem_varSub_choreo_generalized (Generalized Variable Substitution)
-- If Θ ; Γ₁ ++ τ₂ :: Γ ⊢ M : τ | ē  and  Θ ; Γ ⊢ V : τ₂ | ē₂, then Θ ; Γ₁ ++ Γ ⊢ M[V/x] : τ | ē.
theorem lem_varSub_choreo_generalized
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ Θ': PCtx) (Γ₁ Γ : TyCtx) (M : Choreo) (V : Val) (τ τ₂ : Ty) (ē ē₂: List Effect)
    (hM : TypedC F D Θ (Γ₁ ++ τ₂ :: Γ) M τ ē)
    (hV : TypedC F D Θ' Γ (.val V) τ₂ ē₂) :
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
        have hV' := lem_weakening_val F D Θ' Γ Γ₁ V t ē₂ hV
        have hPn := lem_pn_in_pctx hWFF hWFD hV
        have hVNarrow := lem_pctx_narrow_val F D _ _ _ _ (lem_val_EffectFree F D _ Γ V t ē₂ hV)
        have hVExtend := lem_pctx_extend F D _ Θ Γ _ _ _ hVNarrow hpn
        exact lem_weakening_val F D Θ Γ Γ₁ V t [] hVExtend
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
    | const Θ Γ' c p hp =>
      exact TypedC.const (F := F) (D := D) Θ (Γ₁ ++ Γ) c p hp
    | abs Θ Γ' t t' ps ē body hBody hPn hNodup hTP ihBody =>
      have hΓ : t :: Γ₁ ++ τ₂ :: Γ = t :: Γ' := by exact congrArg (t :: ·) h'
      have hTight : pnTy τ₂ ⊆ pnVal Γ V := (lem_pn_eq_val hWFF hWFD hV).symm.subset
      subst h'
      have hTP' := hTP.trans (Finset.union_subset_union (Finset.Subset.refl _)
        (lem_varSub_pn_choreo_sup Γ V τ₂ hTight (t :: Γ₁) body))
      exact TypedC.abs (F := F) (D := D) Θ (Γ₁ ++ Γ) t t' ps ē (substChoreo (t :: Γ₁).length V body)
        (ihBody _ _ hV hΓ) hPn hNodup hTP'
    | app Θ Γ' v m t t' ps ē₁ ē hm1 hē₁ hm2 ihm1 ihm2 =>
      exact TypedC.app (F := F) (D := D) Θ (Γ₁ ++ Γ) (substVal Γ₁.length V v) (substChoreo Γ₁.length V m) t t' ps ē₁ ē (ihm1 Γ₁ Γ hV h') hē₁ (ihm2 Γ₁ Γ hV h')
    | ite Θ Γ' m m1 m2 p t ē hp hm hm1 hm2 ihm ihm1 ihm2 =>
      exact TypedC.ite (F := F) (D := D) Θ (Γ₁ ++ Γ) (substChoreo Γ₁.length V m) (substChoreo Γ₁.length V m1) (substChoreo Γ₁.length V m2) p t ē hp (ihm Γ₁ Γ hV h') (ihm1 Γ₁ Γ hV h') (ihm2 Γ₁ Γ hV h')
    | letIn Θ Γ' t1 t2 m1 m2 ē ht hm1 hm2 ihm1 ihm2 =>
      have hΓ : t1 :: Γ₁ ++ τ₂ :: Γ = t1 :: Γ' := by exact congrArg (t1 :: ·) h'
      exact TypedC.letIn (F := F) (D := D) Θ (Γ₁ ++ Γ) t1 t2 (substChoreo Γ₁.length V m1) (substChoreo (Γ₁.length + 1) V m2) ē ht (ihm1 Γ₁ Γ hV h') (ihm2 (t1 :: Γ₁) Γ hV hΓ)
    | call Θ _ f ps' qs' t ē body hDef hLen hNodup hPn =>
      exact TypedC.call (F := F) (D := D) Θ (Γ₁ ++ Γ) f ps' qs' t ē body hDef hLen hNodup hPn
    | handle Θ Γ' m h t ē qs rs sig hSig hName hSigPs hLen hNodup hT1 hT2 hTk hPn hEff hRet hm hTT ihEff ihRet ihm =>
      have hTT' := TkTight.subst (lem_pn_eq_val hWFF hWFD hV).symm.subset (h' ▸ hTT)
      let tk := h.contVarTy
      let t' := h.retVarTy
      let t1 := h.effVarTy
      have h1' : tk :: t1 :: Γ₁ ++ τ₂ :: Γ = tk :: t1 :: Γ' := by exact congrArg (tk :: ·) (congrArg (t1 :: ·) h')
      have h2' : t' :: Γ₁ ++ τ₂ :: Γ = t' :: Γ' := by exact congrArg (t' :: ·) h'
      cases h with
      | mk eff tx tk' body_eff tr body_ret =>
        exact TypedC.handle (F := F) (D := D) Θ (Γ₁ ++ Γ) (substChoreo Γ₁.length V m) (substCHandler Γ₁.length V (.mk eff _ _ _ _ _)) t ē qs rs sig hSig
            hName hSigPs hLen hNodup hT1 hT2 hTk hPn
            (ihEff (tk :: t1 :: Γ₁) Γ hV h1') (ihRet (t' :: Γ₁) Γ hV h2')
            (ihm Γ₁ Γ hV h') hTT'
    | raise Θ Γ' sig eff v hSig hName hLen hNodup hPs hv ihv =>
      exact TypedC.raise (F := F) (D := D) Θ (Γ₁ ++ Γ) sig eff (substVal Γ₁.length V v)
        hSig hName hLen hNodup hPs (ihv Γ₁ Γ hV h')
    | sub Θ Γ' m t₁ t₂ ē₁ ē₂ hInner hTySub hEffSub ihInner =>
      exact TypedC.sub _ _ _ _ _ _ _ (ihInner Γ₁ Γ hV h') hTySub hEffSub

-- lem_varSub_choreo (Variable Substitution)
-- If Θ ; τ₂ :: Γ ⊢ M : τ | ē  and  Θ' ; Γ ⊢ V : τ₂ | ē₂, then Θ ; Γ ⊢ M[V/x] : τ | ē.
theorem lem_varSub_choreo
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ Θ' : PCtx) (Γ : TyCtx) (M : Choreo) (V : Val) (τ τ₂ : Ty) (ē: List Effect)
    (hM : TypedC F D Θ (τ₂ :: Γ) M τ ē)
    (hV : TypedC F D Θ' Γ (.val V) τ₂ []) :
    TypedC F D Θ Γ (substChoreo 0 V M) τ ē := by
  exact lem_varSub_choreo_generalized F D hWFF hWFD Θ Θ' [] Γ M V τ τ₂ ē [] hM hV

-- ─── Evaluation Context Lemmas ───────────────────────────────────────────────

lemma lem_context_pctx_monotone
    (F : List CEffSig) (D : List CProcDef)
    (Θ Θ' : PCtx) (Γ : TyCtx) (ctx : EvalCtx) (τ₁ τ₂ : Ty) (ē₁ ē₂ : List Effect)
    (hCtx : TypedEC F D Θ Γ ctx Θ' τ₁ τ₂ ē₁ ē₂) :
    Θ' ⊆ Θ := by
  induction hCtx with
  | empty Θ Γ τ ē => simp
  -- | appL Θ Γ rest Θ' m₂ ps τ₁ τ₂ τ₃ ē ē' hRest hm₂ ih => exact ih
  | appR Θ Γ rest Θ' v ps τ₁ τ₂ τ₃ ē₁ ē ē' hRest hv hē₁ ih => exact ih
  | ite Θ Γ rest Θ' p ps mt me τ₁ τ₂ ē ē' hp hRest hmt hme ih => exact ih
  | letL Θ Γ rest Θ' m₂ _ t τ₁ τ₂ ē ē' hPn hRest hm₂ ih => exact ih
  | letR Θ Γ rest Θ' m t τ₁ τ₂ ē ē' hPn hRest hm ih => exact ih
  | selA Θ Γ rest Θ' p q l τ₁ τ₂ ē ē' hp hq hRest ih => exact ih
  | hdl Θ Γ rest Θ' h τ₁ τ₂ ē ē' qs rs sig
        hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn hRestPn hEffBody hRetBody hRest hTT ih =>
    exact Finset.Subset.trans ih (Finset.Subset.trans hIn hTkPn)
  | sub Θ Γ ctx Θ' _ _ _ _ _ _ _ _ _ _ _ _ _ _ hInner ih => exact ih

lemma lem_pn_in_pctx_context
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ Θ' : PCtx) (Γ : TyCtx) (ctx : EvalCtx) (τ₁ τ₂ : Ty) (ē₁ ē₂ : List Effect)
    (hCtx : TypedEC F D Θ Γ ctx Θ' τ₁ τ₂ ē₁ ē₂) :
    pnTy τ₁ ⊆ Θ' ∧ pnEffRow ē₁ ⊆ Θ' ∧ pnTy τ₂ ⊆ Θ ∧ pnEffRow ē₂ ⊆ Θ := by
  induction hCtx with
  | empty Θ Γ τ ē hPnτ hPnē => exact ⟨hPnτ, hPnē, hPnτ, hPnē⟩
  -- | appL Θ Γ rest Θ' m₂ ps τ₁ τ₂ τ₃ ē ē' hRest hm₂ ih =>
  --   have hPnτ₃ : pnTy τ₃ ⊆ Θ := by
  --     have ih' := ih.2.2.1
  --     simp [pnTy] at ih'
  --     exact Finset.Subset.trans (Finset.Subset.trans (Finset.Subset.trans
  --       Finset.subset_union_left Finset.subset_union_right) Finset.subset_union_right) ih'
  --   exact ⟨ih.1, ih.2.1, hPnτ₃, ih.2.2.2⟩
  | appR Θ Γ rest Θ' v ps τ₁ τ₂ τ₃ ē₁ ē ē' hRest hv hē₁ ih =>
    have hPnV := lem_pn_in_pctx hWFF hWFD hv
    have hPnτ₃ : pnTy τ₃ ⊆ Θ := by
      have h' := hPnV.2.1
      simp [pnTy] at h'
      exact Finset.Subset.trans (Finset.Subset.trans (Finset.Subset.trans
        Finset.subset_union_left Finset.subset_union_right) Finset.subset_union_right) h'
    exact ⟨ih.1, ih.2.1, hPnτ₃, ih.2.2.2⟩
  | ite Θ Γ rest Θ' p ps mt me τ₁ τ₂ ē ē' hp hRest hmt hme ih =>
    have hPnMt := lem_pn_in_pctx hWFF hWFD hmt
    exact ⟨ih.1, ih.2.1, hPnMt.2.1, ih.2.2.2⟩
  | letL Θ Γ rest Θ' m₂ _ t τ₁ τ₂ ē ē' hPn hRest hm₂ ih =>
    have hPnm₂ := lem_pn_in_pctx hWFF hWFD hm₂
    exact ⟨ih.1, ih.2.1, hPnm₂.2.1, ih.2.2.2⟩
  | letR Θ Γ rest Θ' m t τ₁ τ₂ ē ē' hPn hRest hm ih => exact ih
  | selA Θ Γ rest Θ' p q l τ₁ τ₂ ē ē' hp hq hRest ih => exact ih
  | hdl Θ Γ rest Θ' h τ₁ τ₂ ē ē' qs rs sig
        hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn hRestPn hEffBody hRetBody hRest hTT ih =>
      have hPnEffBody := lem_pn_in_pctx hWFF hWFD hEffBody
      exact ⟨ih.1, ih.2.1, Finset.Subset.trans hPnEffBody.2.1 hTkPn, Finset.Subset.trans hPnEffBody.2.2 hTkPn⟩
  | sub Θ Γ ctx Θ' τ₁ τ₂ τ₁' τ₂' ē₁ ē₂ ē₁' ē₂' hPnτ₁' hPnē₁' hτ₁Sub hτ₂Sub hē₁Sub hē₂Sub hInner ih =>
    -- NOTE: pnEffRow ē₁' ⊆ Θ' requires a pnEffRow monotonicity lemma (ē₁' ⊆ ē₁ → pnEffRow ē₁' ⊆ pnEffRow ē₁).
    -- Until that lemma is added, sorry this case.
    exact ⟨Finset.Subset.trans (lem_pn_subset_ty_sub _ _ hτ₁Sub) ih.1,
           hPnē₁',
           TySub_pnTy_right_subset hτ₂Sub,
           hē₂Sub.1⟩


theorem lem_contextSub
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) (hΓ : ∀ t ∈ ctx.boundVariables ++ Γ, TyEffNodup t)
    (hCtx : TypedEC F D Θ Γ ctx Θ' τ₁ τ₂ ē₁ ē₂)
    (hM   : TypedC F D Θ' (ctx.boundVariables ++ Γ) M τ₁ ē₁) :
    TypedC F D Θ Γ (ctx.fill M) τ₂ ē₂ := by
  induction hCtx generalizing M with
  | empty Θ Γ τ ē =>
      simp [EvalCtx.fill, EvalCtx.boundVariables] at hM ⊢
      exact hM
  -- | appL Θ Γ rest Θ' m₂ ps τ₁ τ₂ τ₃ ē ē' hRest hm₂ ih =>
  --     -- ctx.bv = rest.bv
  --     simp [EvalCtx.boundVariables] at hM
  --     exact TypedC.app (F := F) (D := D) Θ Γ (rest.fill M) m₂ τ₂ τ₃ ps ē (ih hΓ hM) hm₂
  | appR Θ Γ rest Θ' v ps τ₁ τ₂ τ₃ ē₁ ē ē' hRest hv hē₁ ih =>
      -- ctx.bv = rest.bv
      simp [EvalCtx.boundVariables] at hM
      have hPn := lem_pn_in_pctx hWFF hWFD hv
      have ihPn := lem_pn_in_pctx hWFF hWFD (ih hΓ hM)
      have hWFv := lem_well_typed_TyEffNodup_EffRowNodup hWFF hWFD hv (by simp at hΓ; intro t ht; exact hΓ t (Or.inr ht))
      have hWFih := lem_well_typed_TyEffNodup_EffRowNodup hWFF hWFD (ih hΓ hM) (by simp at hΓ; intro t ht; exact hΓ t (Or.inr ht))
      exact TypedC.app (F := F) (D := D) Θ Γ v (rest.fill M) τ₂ τ₃ ps ē₁ ē
        (TypedC.sub Θ Γ (Choreo.val v) _ _ [] ē hv
          (TySub.refl _ hPn.2.1 hWFv.1)
          ⟨ihPn.2.2, List.nil_subset _, hWFih.2⟩) hē₁ (ih hΓ hM)
  | ite Θ Γ rest Θ' p ps mt me τ₁ τ₂ ē ē' hp hRest hmt hme ih =>
      -- ctx.bv = rest.bv
      simp [EvalCtx.boundVariables] at hM
      exact TypedC.ite (F := F) (D := D) Θ Γ (rest.fill M) mt me p τ₂ ē hp (ih hΓ hM) hmt hme
  | letL Θ Γ rest Θ' m₂ _ t τ₁ τ₂ ē ē' hPn hRest hm₂ ih =>
      -- ctx.bv = rest.bv
      simp [EvalCtx.boundVariables] at hM
      exact TypedC.letIn (F := F) (D := D) Θ Γ t τ₂ (rest.fill M) m₂ ē hPn (ih hΓ hM) hm₂
  | letR Θ Γ rest Θ' m t τ₁ τ₂ ē ē' hPn hRest hm ih =>
      -- ctx = .ans (.letA t m) rest
      -- ctx.bv = rest.bv ++ [t]
      -- After simp: hM : TypedC F D Θ' (rest.bv ++ t :: Γ) M τ₁ (rest.bh ++ ē')
      simp [EvalCtx.boundVariables] at hM hΓ
      have hWm := lem_well_typed_TyEffNodup_EffRowNodup hWFF hWFD hM (by simp; exact hΓ)
      exact TypedC.letIn (F := F) (D := D) Θ Γ t τ₂ m (rest.fill M) ē hPn hm (ih (by simp; exact hΓ) hM)
  | selA Θ Γ rest Θ' p q l τ₁ τ₂ ē ē' hp hq hRest ih =>
      -- ctx = .ans (.selA p q l) rest
      -- ctx.bv = rest.bv
      simp [EvalCtx.boundVariables] at hM
      exact TypedC.sel (F := F) (D := D) Θ Γ p q l (rest.fill M) τ₂ ē hp hq (ih hΓ hM)
  | hdl Θ Γ rest Θ' h τ₁ τ₂ ē ē' qs rs sig
        hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn hRestPn hEffBody hRetBody hRest hTT ih =>
      -- ctx = .frame (.handle h) rest
      -- ctx.bv = rest.bv
      -- After simp: hM : TypedC F D Θ' (rest.bv ++ Γ) M τ₁ ē'
      simp [EvalCtx.boundVariables] at hM
      have hΘ' : Θ' ⊆ h.eff.params.toFinset := lem_context_pctx_monotone F D _ _ _ _ _ _ _ _ hRest
      have hPn : pnChoreo Γ (rest.fill M) ⊆ h.eff.params.toFinset := by
        have hPn' := (evalCtx_fill_pn Γ rest M).1
        have hPnM := lem_pn_in_pctx hWFF hWFD hM
        exact Finset.Subset.trans hPn'
          (Finset.union_subset hRestPn (Finset.Subset.trans hPnM.1 hΘ'))

      exact TypedC.handle (F := F) (D := D) Θ Γ (rest.fill M) h τ₂ ē qs rs sig
        hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn hEffBody hRetBody
        (ih hΓ hM) hTT
  | sub Θ Γ ℰ Θ' τ₁ τ₂ τ₁' τ₂' ē₁ ē₂ ē₁' ē₂' hPnτ₁' hPnē₁' hτ₁Sub hτ₂Sub hē₁Sub hē₂Sub hInner ih =>
      -- NOTE: To apply TypedC.sub to hM (typed at Θ'), we need TySub Θ' τ₁' τ₁,
      -- but hτ₁Sub : TySub Θ τ₁' τ₁.  TypedEC.sub uses the outer Θ for subtyping,
      -- while the hole term hM uses the inner Θ'.  Requires TySub_mono with Θ ⊆ Θ',
      -- but lem_context_pctx_monotone gives Θ' ⊆ Θ (wrong direction).
      -- This case needs a redesign of TypedEC.sub or a new lemma.
      have hΘ := lem_context_pctx_monotone F D _ _ _ _ _ _ _ _ hInner
      have hPn := lem_pn_in_pctx_context F D hWFF hWFD _ _ _ _ _ _ _ _ hInner
      have hτ₁SubΘ' : TySub Θ' τ₁' τ₁ := TySub_mono hPn.1 (TySub_self_ctx hτ₁Sub)
      have hē₁SubΘ' : EffRow.sub Θ' ē₁' ē₁ := ⟨hPn.2.1, hē₁Sub.2⟩
      have hM' := TypedC.sub _ _ _ _ _ _ ē₁ hM hτ₁SubΘ' hē₁SubΘ'
      have hM'' := ih hΓ hM'
      -- -- have hΘ' := lem_context_pctx_monotone F D _ _ _ _ _ _ _ _ hInner
      exact TypedC.sub _ _ _ _ _ _  ē₂' hM'' hτ₂Sub hē₂Sub

-- lem_effectsToContexts (Effects to Contexts)
-- If Θ ; Γ ⊢ ℰ[M] : τ | ē, then there exists θ',τ',ē' such that
--   Θ ; Γ ⊢ ℰ : Θ' ; τ' | ē' → τ | ē   and   Θ' ; bv(ℰ) ++ Γ ⊢ M : τ' | ē'.
theorem lem_effectsToContexts
    -- (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) (hΓ : ∀ t ∈ Γ, TyEffNodup t)
    -- (Θ : PCtx) (Γ : TyCtx) (ctx : EvalCtx) (M : Choreo) (τ : Ty) (ē : List Effect)
    (hM : TypedC F D Θ Γ (ctx.fill M) τ ē) :
    ∃ (Θ' : PCtx) (τ' : Ty) (ē' : List Effect),
      TypedEC F D Θ Γ ctx Θ' τ' τ ē' ē ∧
      TypedC F D Θ' (ctx.boundVariables ++ Γ) M τ' ē'
      ∧ ∀ t ∈ ctx.boundVariables, TyEffNodup t := by
  -- Generalise Θ, Γ, ē so the letA ans case can extend Γ to t :: Γ via the IH.
  induction ctx generalizing Θ Γ τ ē with
  | nil =>
      simp [EvalCtx.fill, EvalCtx.boundVariables] at hM ⊢
      have hPn := lem_pn_in_pctx hWFF hWFD hM
      exact ⟨Θ, τ, ē, TypedEC.empty Θ Γ τ ē hPn.2.1 hPn.2.2, hM⟩
  | frame f rest ih =>
      match f with
      -- | .appL m₂ =>
      --   simp only [EvalCtx.fill, Frame.fill] at hM
      --   obtain ⟨t, ps, hm1, hm2⟩ := lem_inv_app hWFF hWFD hΓ hM
      --   simp only [EvalCtx.boundVariables]
      --   obtain ⟨Θ', τ', ē', hRest, hHole⟩ := ih hΓ hm1
      --   exact ⟨Θ', τ', ē', TypedEC.appL Θ Γ rest Θ' m₂ ps τ' t τ ē ē' hRest hm2, hHole⟩
      | .appR v =>
        simp only [EvalCtx.fill, Frame.fill] at hM
        obtain ⟨t, ps, ē₁, hv, hē₁, hm⟩ := lem_inv_app hWFF hWFD hΓ hM
        simp only [EvalCtx.boundVariables]
        obtain ⟨Θ', τ', ē', hRest, hHole⟩ := ih hΓ hm
        exact ⟨Θ', τ', ē', TypedEC.appR Θ Γ rest Θ' v ps τ' t τ ē₁ ē ē' hRest (lem_val_EffectFree F D Θ Γ v _ ē hv) hē₁, hHole⟩
      | .ite p mt me =>
        simp only [EvalCtx.fill, Frame.fill] at hM
        obtain ⟨hpΘ, hm, hmt, hme⟩ := lem_inv_ite hM
        simp only [EvalCtx.boundVariables]
        obtain ⟨Θ', τ', ē', hRest, hHole⟩ := ih hΓ hm
        exact ⟨Θ', τ', ē', TypedEC.ite Θ Γ rest Θ' p [] mt me τ' τ ē ē' hpΘ hRest hmt hme, hHole⟩
      | .letL t m₂ =>
        simp only [EvalCtx.fill, Frame.fill] at hM
        obtain ⟨ht, _, hm1, hm2⟩ := lem_inv_letIn hWFF hWFD hΓ hM
        simp only [EvalCtx.boundVariables]
        obtain ⟨Θ', τ', ē', hRest, hHole⟩ := ih hΓ hm1
        exact ⟨Θ', τ', ē', TypedEC.letL Θ Γ rest Θ' m₂ [] t τ' τ ē ē' ht hRest hm2, hHole⟩
      | .handle h =>
        simp only [EvalCtx.fill, Frame.fill] at hM
        obtain ⟨t, ē₀, qs, rs, sig, hSub, hESub,
          hWFtx, hWFtr, hWFtk, hSig, hName, hSigPs, hLen, hNodup, hT1, hTk, hIn, hTkPn,
          hEffBody, hRetBody, hRest', -, hTT⟩ := lem_inv_handle hWFF hWFD hΓ hM
        simp only [EvalCtx.boundVariables]
        obtain ⟨Θ', τ', ē', hRest, hHole, hBv⟩ := ih hΓ hRest'
        have hPn' : EvalCtx.pn Γ rest ⊆ h.eff.params.toFinset := by
          have hPnRest := lem_pn_in_pctx hWFF hWFD hRest'
          exact Finset.Subset.trans (evalCtx_fill_pn Γ rest M).2.1 hPnRest.1
        have hΘ : Θ' ⊆ h.eff.params.toFinset := lem_context_pctx_monotone F D _ _ _ _ _ _ _ _ hRest
        have hHdl := TypedEC.hdl Θ Γ rest Θ' h τ' t ē₀ ē' qs rs sig hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn hPn' hEffBody hRetBody hRest hTT
        have hPnHole := lem_pn_in_pctx hWFF hWFD hHole
        have hPnM := lem_pn_in_pctx hWFF hWFD hM
        have hΘ'Θ : Θ' ⊆ Θ :=
          Finset.Subset.trans hΘ (Finset.Subset.trans hIn hTkPn)
        have hPnτ'Θ : pnTy τ' ⊆ Θ := Finset.Subset.trans hPnHole.2.1 hΘ'Θ
        have hPnē'Θ : pnEffRow ē' ⊆ Θ := Finset.Subset.trans hPnHole.2.2 hΘ'Θ
        have hWFTys : ∀ (t : Ty), t ∈ rest.boundVariables ++ Γ → TyEffNodup t := by
          intro t ht
          simp at ht
          by_cases ht' : t ∈ rest.boundVariables
          · exact hBv t ht'
          · simp [ht'] at ht; exact hΓ t ht
        have hWFhole := lem_well_typed_TyEffNodup_EffRowNodup hWFF hWFD hHole hWFTys
        have hHdlSub := TypedEC.sub _ _ (EvalCtx.frame (Frame.handle h) rest) Θ' τ' t τ' τ ē' ē₀ ē' ē
          hPnHole.2.1 hPnHole.2.2 (TySub.refl τ' hPnτ'Θ hWFhole.1) hSub ⟨hPnē'Θ, List.Subset.refl _, hWFhole.2⟩ hESub hHdl
        exact ⟨Θ', τ', ē',
          hHdlSub,
          hHole, hBv⟩
  | ans a rest ih =>
      match a with
      | .letA t m =>
        simp only [EvalCtx.fill, AnsCtx.fill] at hM
        obtain ⟨ht, hWFt, hm, hbody⟩ := lem_inv_letIn hWFF hWFD hΓ hM
        obtain ⟨Θ', τ', ē', hRest, hHole, hBv⟩ := ih (by simp; exact ⟨hWFt, hΓ⟩) hbody
        rw [show rest.boundVariables ++ (t :: Γ) = (rest.boundVariables ++ [t]) ++ Γ by
              simp [List.append_assoc]] at hHole
        simp only [EvalCtx.boundVariables]
        have hWFrest : ∀ t1 ∈ rest.boundVariables ++ [t], TyEffNodup t1 := by
          intro t1 ht1
          simp at ht1
          by_cases ht : t1 = t
          · subst ht; exact hWFt
          · simp [ht] at ht1; exact hBv t1 ht1
        exact ⟨Θ', τ', ē', TypedEC.letR Θ Γ rest Θ' m t τ' τ ē ē' ht hRest hm, hHole, hWFrest⟩
      | .selA p q l =>
        simp only [EvalCtx.fill, AnsCtx.fill] at hM
        obtain ⟨hp, hq, hm⟩ := lem_inv_sel hM
        simp only [EvalCtx.boundVariables]
        obtain ⟨Θ', τ', ē', hRest, hHole⟩ := ih hΓ hm
        exact ⟨Θ', τ', ē', TypedEC.selA Θ Γ rest Θ' p q l τ' τ ē ē' hp hq hRest, hHole⟩

theorem lem_weakening_ctx_pn
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ Δ Γ' : TyCtx) (ctx : EvalCtx) (Θ' : PCtx) (τ₁ τ₂ : Ty) (ē₁ ē₂ : List Effect)
    (h : TypedEC F D Θ (Γ' ++ Γ) ctx Θ' τ₁ τ₂ ē₁ ē₂) :
    EvalCtx.pn (Γ' ++ Γ) ctx = EvalCtx.pn (Γ' ++ Δ ++ Γ) (shiftEvalCtx Γ'.length Δ.length ctx) := by
  generalize hΓ : (Γ' ++ Γ) = Γ'' at h
  induction h generalizing Γ' with
  | empty Θ Γ'' τ ē => simp [shiftEvalCtx, EvalCtx.pn]
  -- | appL Θ Γ'' rest Θ' m₂ ps τ₁ τ₂ τ₃ ē ē' hEC hC ihRest =>
  --   rw [←hΓ] at hC
  --   simp [shiftEvalCtx, EvalCtx.pn, ihRest Γ' hΓ, shiftFrame, Frame.pn]
  --   rw [←hΓ]
  --   simp [lem_weakening_pn_choreo F D Θ Γ Δ Γ' m₂]
  | appR Θ Γ'' rest Θ' v ps τ₁ τ₂ τ₃ ē₁ ē ē' hEC hC hē₁ ihRest =>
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
      hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn hPn hEff hRet hEC hTT ihRest =>
    rw [←hΓ] at hEff hRet
    cases h with
    | mk eff tx tk body_eff tr body_ret =>
      have hPnBodyEff := lem_weakening_pn_choreo F D Θ Γ Δ (tk :: tx :: Γ') body_eff
      have hPnBodyRet := lem_weakening_pn_choreo F D Θ Γ Δ (tr :: Γ') body_ret
      simp at hPnBodyEff hPnBodyRet
      rw [hΓ] at hPnBodyEff hPnBodyRet
      simp [Frame.pn, EvalCtx.pn, shiftEvalCtx, shiftFrame,
        shiftCHandler, pnCHandler, hPnBodyEff, hPnBodyRet, ihRest Γ' hΓ]
  | sub Θ Γ'' rest Θ' t1 t2 t1' t2' ē1 ē2 ē1' ē2' _ _ hT1Sub hT2Sub hEff1Sub hEff2Sub hRest ihRest =>
    exact ihRest Γ' hΓ

theorem lem_weakening_ctx_general
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ Δ Γ' : TyCtx) (ctx : EvalCtx) (Θ' : PCtx) (τ₁ τ₂ : Ty) (ē₁ ē₂ : List Effect)
    (h : TypedEC F D Θ (Γ' ++ Γ) ctx Θ' τ₁ τ₂ ē₁ ē₂) :
    TypedEC F D Θ (Γ' ++ Δ ++ Γ) (shiftEvalCtx Γ'.length Δ.length ctx) Θ' τ₁ τ₂ ē₁ ē₂ := by
  generalize hΓ : (Γ' ++ Γ) = Γ'' at h
  induction h generalizing Γ' with
  | empty Θ Γ'' τ ē hPnτ hPnē => exact TypedEC.empty Θ (Γ' ++ Δ ++ Γ) τ ē hPnτ hPnē
  -- | appL Θ Γ'' rest Θ' m₂ ps τ₁ τ₂ τ₃ ē ē' hEC hC ihRest =>
  --   rw [←hΓ] at hC
  --   exact TypedEC.appL Θ (Γ' ++ Δ ++ Γ) _ Θ' _ ps τ₁ τ₂ τ₃ ē ē'
  --     (ihRest Γ' hΓ)
  --     (lem_weakening_general F D Θ Γ Δ Γ' m₂ τ₂ ē hC)
  | appR Θ Γ'' rest Θ' v ps τ₁ τ₂ τ₃ ē₁ ē ē' hEC hC hē₁ ihRest =>
    rw [←hΓ] at hC
    exact TypedEC.appR Θ (Γ' ++ Δ ++ Γ) _ Θ' _ ps τ₁ τ₂ τ₃ ē₁ ē ē'
      (ihRest Γ' hΓ)
      (lem_weakening_general F D Θ Γ Δ Γ' (.val v) _ [] hC) hē₁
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
      hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn hPn hEff hRet hEC hTT ihRest =>
    rw [←hΓ] at hEff hRet
    cases h with
    | mk eff tx tk body_eff tr body_ret =>
      refine TypedEC.hdl Θ (Γ' ++ Δ ++ Γ) _ Θ'
        (CHandler.mk eff tx tk (shiftChoreo (Γ'.length + 2) Δ.length body_eff)
          tr (shiftChoreo (Γ'.length + 1) Δ.length body_ret))
        τ₁ τ₂ ē ē' qs rs sig
        hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn ?hPn'
        (lem_weakening_general F D _ Γ Δ (tk :: tx :: Γ') body_eff τ₂ ē hEff)
        (lem_weakening_general F D _ Γ Δ (tr :: Γ') body_ret τ₂ ē hRet)
        (ihRest Γ' hΓ) (by subst hΓ; exact TkTight.shift F D Θ hTT)
      case hPn' =>
        have hlem : EvalCtx.pn (Γ' ++ Γ) rest = EvalCtx.pn (Γ' ++ Δ ++ Γ) (shiftEvalCtx (List.length Γ') (List.length Δ) rest) := by
          rw [←hΓ] at hEC
          simp [CHandler.eff, CHandler.retVarTy] at hEC
          exact lem_weakening_ctx_pn F D _ Γ Δ Γ' rest Θ' _ _ _ _ hEC
        rw [←hlem, hΓ]
        simp [CHandler.eff]
        simp [CHandler.eff] at hPn
        exact hPn
  | sub Θ Γ'' ℰ Θ' τ₁ τ₂ τ₁' τ₂' ē₁ ē₂ ē₁' ē₂' hPnτ hPnē h1 h2 h3 h4 hEC ihEC =>
    exact TypedEC.sub Θ (Γ' ++ Δ ++ Γ) _ Θ' τ₁ τ₂ τ₁' τ₂' ē₁ ē₂ ē₁' ē₂'
      hPnτ hPnē h1 h2 h3 h4 (ihEC Γ' hΓ)

theorem lem_weakening_ctx
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ Γ' : TyCtx) (ctx : EvalCtx) (Θ' : PCtx) (τ₁ τ₂ : Ty) (ē₁ ē₂ : List Effect)
    (h : TypedEC F D Θ Γ ctx Θ' τ₁ τ₂ ē₁ ē₂) :
    TypedEC F D Θ (Γ' ++ Γ) (shiftEvalCtx 0 Γ'.length ctx) Θ' τ₁ τ₂ ē₁ ē₂ := by
  exact lem_weakening_ctx_general F D Θ Γ Γ' [] ctx Θ' τ₁ τ₂ ē₁ ē₂ h


-- ─── Effect erasure lemmas ───────────────────────────────────────────────────

-- When eff ∈ ē, pnEff eff ∪ pnEffRow(erased ē) = pnEffRow ē.
private theorem lem_pnEffRow_erase_split (eff : Effect) (ē : List Effect) (hIn : eff ∈ ē) :
    pnEff eff ∪ pnEffRow (eraseEffRow eff ē) = pnEffRow ē := by
  ext p; simp only [Finset.mem_union, pnEffRow_mem_iff, eraseEffRow, List.mem_filter,
    decide_eq_true_eq, ne_eq]
  constructor
  · rintro (hp | ⟨e, ⟨he, _⟩, hpe⟩)
    · exact ⟨eff, hIn, hp⟩
    · exact ⟨e, he, hpe⟩
  · rintro ⟨e, he, hpe⟩
    by_cases h : e = eff
    · exact Or.inl (h ▸ hpe)
    · exact Or.inr ⟨e, ⟨he, h⟩, hpe⟩

private theorem lem_EffRowNodup_eraseEffRow (eff : Effect) :
    EffRowNodup ē → EffRowNodup (eraseEffRow eff ē) := by
  intro hNodup; simp only [eraseEffRow, EffRowNodup]
  intro e he
  exact hNodup e (List.mem_of_mem_filter he)

-- lem_pnEffRow_eraseEffRow_subset: filter shrinks the pnEffRow.
private theorem lem_pnEffRow_eraseEffRow_subset (eff : Effect) (ē : List Effect) :
    pnEffRow (eraseEffRow eff ē) ⊆ pnEffRow ē := by
  intro p hp; rw [pnEffRow_mem_iff] at hp ⊢
  obtain ⟨e, he, hpe⟩ := hp; exact ⟨e, (List.mem_filter.mp he).1, hpe⟩

-- lem_pnTy_eraseEffTy_eq: erasing an effect preserves pnTy exactly.
-- This holds because removing eff from ē is compensated by adding eff.params to ps.
private theorem lem_pnTy_eraseEffTy_eq (eff : Effect) (τ : Ty) :
    pnTy (eraseEffTy eff τ) = pnTy τ := by
  induction τ with
  | baseat α p => simp [eraseEffTy]
  | arrow t1 ps ē t2 ih1 ih2 =>
    simp only [eraseEffTy, pnTy]
    rw [ih1, ih2]
    split_ifs with hIn
    · -- eff ∈ ē: ps grows by eff.params, ē shrinks by pnEff eff; they cancel.
      rw [List.toFinset_append, ← lem_pnEffRow_erase_split eff ē hIn, pnEff]
      ext p; simp only [Finset.mem_union]; tauto
    · -- eff ∉ ē: ps unchanged, eraseEffRow eff ē = ē.
      have hId : eraseEffRow eff ē = ē := by
        simp only [eraseEffRow]
        exact List.filter_eq_self.mpr (fun e he => by
          simp only [decide_eq_true_eq, ne_eq]; exact fun h => hIn (h ▸ he))
      rw [hId]

-- lem_TySub_eraseEffTy: TySub is monotone with respect to eraseEffTy.
-- NOTE: statement updated for new TySub Θ; proof needs:
--   baseat case: TySub.baseat α p h_mem (h_mem from induction)
--   arrow case: hTheta needs rw [lem_pnTy_eraseEffTy_eq]; EffRow.sub needs triple form using
--     lem_pnEffRow_eraseEffRow_subset for the pn-bounds and list filter for the subset.
private theorem lem_TySub_eraseEffTy {Θ : PCtx} (eff : Effect) (t₁ t₂ : Ty) (h : TySub Θ t₁ t₂) :
    TySub Θ (eraseEffTy eff t₁) (eraseEffTy eff t₂) := by
  induction h with
  | baseat α p hp => exact TySub.baseat α p hp
  | arrow t1 t1' t2 t2' ps ps' e1 e2 hd1 ho1 hPn hPn2 hEff hPt ih1 ih2 =>
    simp only [eraseEffTy]
    refine TySub.arrow _ _ _ _ _ _ _ _ ih1 ih2 ?_ ?_ ?_ ?_
    · -- pnTy preserved: erased source = original source ⊆ original target = erased target.
      calc pnTy (eraseEffTy eff (t1.arrow ps e1 t1'))
          = pnTy (t1.arrow ps e1 t1')   := lem_pnTy_eraseEffTy_eq eff _
        _ ⊆ pnTy (t2.arrow ps' e2 t2') := hPn
        _ = pnTy (eraseEffTy eff (t2.arrow ps' e2 t2')) := (lem_pnTy_eraseEffTy_eq eff _).symm
    · change pnTy (eraseEffTy eff (t2.arrow ps' e2 t2')) ⊆ Θ
      rw [lem_pnTy_eraseEffTy_eq]; exact hPn2
    · exact ⟨Finset.Subset.trans (lem_pnEffRow_eraseEffRow_subset eff e2) hEff.1,
             fun x hx => List.mem_filter.mpr
               ⟨hEff.2.1 (List.mem_filter.mp hx).1, (List.mem_filter.mp hx).2⟩, lem_EffRowNodup_eraseEffRow eff hEff.2.2⟩
    · calc pnTy (eraseEffTy eff (t2.arrow ps' e2 t2'))
          = pnTy (t2.arrow ps' e2 t2')   := lem_pnTy_eraseEffTy_eq eff _
        _ ⊆ pnTy (t1.arrow ps e1 t1') := hPt
        _ = pnTy (eraseEffTy eff (t1.arrow ps e1 t1')) := (lem_pnTy_eraseEffTy_eq eff _).symm

-- Helper: when pnEffRow ē ⊊ eff.params, eff ∉ ē and eraseEffRow eff ē = ē.
private theorem lem_eraseEffRow_id_of_pn_strict
    (eff : Effect) (ē : List Effect)
    (hSub : pnEffRow ē ⊆ eff.params.toFinset) (hNe : pnEffRow ē ≠ eff.params.toFinset) :
    eff ∉ ē ∧ eraseEffRow eff ē = ē := by
  have hNotIn : eff ∉ ē := fun hIn =>
    hNe (Finset.Subset.antisymm hSub (fun p hp => by
      rw [pnEffRow_mem_iff]; exact ⟨eff, hIn, hp⟩))
  exact ⟨hNotIn, by
    simp only [eraseEffRow]
    exact List.filter_eq_self.mpr (fun e he => by
      simp only [decide_eq_true_eq, ne_eq]
      exact fun h => hNotIn (h ▸ he))⟩

-- lem_typeEffectErase: eraseEffTy is the identity when pnTy τ ⊊ eff.params.
theorem lem_typeEffectErase
    (eff : Effect) (τ : Ty)
    (hPnτ : pnTy τ ⊆ eff.params.toFinset ∧ pnTy τ ≠ eff.params.toFinset) :
    eraseEffTy eff τ = τ := by
  induction τ with
  | baseat α p => simp [eraseEffTy]
  | arrow t1 ps ē t2 ih1 ih2 =>
    simp [pnTy] at hPnτ
    obtain ⟨hAll, hAllNe⟩ := hPnτ
    have hStrict : ∀ S, S ⊆ ps.toFinset ∪ (pnTy t1 ∪ (pnTy t2 ∪ pnEffRow ē)) →
        S ⊆ eff.params.toFinset ∧ S ≠ eff.params.toFinset :=
      fun S hS => ⟨Finset.Subset.trans hS hAll,
        fun heq => hAllNe (Finset.Subset.antisymm hAll (heq ▸ hS))⟩
    have hPnT1 := hStrict (pnTy t1)
      (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right)
    have hPnT2 := hStrict (pnTy t2)
      (Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right)
        Finset.subset_union_right)
    have hPnē := hStrict (pnEffRow ē)
      (Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right)
        Finset.subset_union_right)
    obtain ⟨hEffNotIn, hEraseId⟩ := lem_eraseEffRow_id_of_pn_strict eff ē hPnē.1 hPnē.2
    simp only [eraseEffTy, if_neg hEffNotIn, ih1 hPnT1, ih2 hPnT2, hEraseId]

-- lem_effectErase_strong
-- Simultaneously erase an effect from both the type and the effect row.
-- The new pn-preserving eraseEffTy makes the app and sub cases provable without sorry.
theorem lem_effectErase_strong
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) (hΓ : ∀ t ∈ Γ , TyEffNodup t)
    (hM  : TypedC F D Θ Γ M τ ē)
    (hPn : pnChoreo Γ M ⊆ eff.params.toFinset ∧ pnChoreo Γ M ≠ eff.params.toFinset) :
    TypedC F D Θ Γ M (eraseEffTy eff τ) (eraseEffRow eff ē) := by
  revert hPn
  induction hM with
  | com Θ Γ p q c hp hq =>
    intro _; simp [eraseEffRow, eraseEffTy]; exact TypedC.com Θ Γ p q c hp hq
  | const Θ Γ c p hp =>
    intro _; simp [eraseEffRow, eraseEffTy]; exact TypedC.const Θ Γ c p hp
  | var Θ Γ x t hIn hPn' =>
    intro hPn
    simp only [eraseEffRow]
    have hPnT : pnTy t ⊆ eff.params.toFinset ∧ pnTy t ≠ eff.params.toFinset := by
      simp only [pnChoreo, pnVal, hIn] at hPn; exact hPn
    rw [lem_typeEffectErase eff t hPnT]
    exact TypedC.var Θ Γ x t hIn hPn'
  | raise Θ Γ sig eff' v hSig hName hLen hNd hPs hv ihv =>
    intro hPn
    -- eff'.params ⊆ pn(raise eff' v), so both the result type and the effect row
    -- sit strictly inside eff.params and neither erasure does anything.
    have hEffSub : eff'.params.toFinset ⊆ pnChoreo Γ (.raise eff' v) := by
      simp only [pnChoreo, pnEff]; exact Finset.subset_union_left
    have hStrict : ∀ S, S ⊆ pnChoreo Γ (Choreo.raise eff' v) →
        S ⊆ eff.params.toFinset ∧ S ≠ eff.params.toFinset :=
      fun S hS => ⟨Finset.Subset.trans hS hPn.1,
        fun heq => hPn.2 (Finset.Subset.antisymm hPn.1 (heq ▸ hS))⟩
    have hWFsig := hWFF.2 sig hSig
    have hPnRet := hStrict (pnTy (substPNamesTy sig.params eff'.params sig.retType))
      (Finset.Subset.trans
        (lem_procsub_in_ty sig.params eff'.params sig.retType hLen.symm hWFsig.2.2.1) hEffSub)
    have hPnRow := hStrict (pnEffRow [eff'])
      (by simpa only [pnEffRow, List.foldl, Finset.empty_union, pnEff] using hEffSub)
    obtain ⟨-, hRow⟩ := lem_eraseEffRow_id_of_pn_strict eff [eff'] hPnRow.1 hPnRow.2
    rw [hRow, lem_typeEffectErase eff _ hPnRet]
    exact TypedC.raise Θ Γ sig eff' v hSig hName hLen hNd hPs hv
  | abs Θ Γ t t' ps ē body hBody hNodup hPnTy hTP ihBody =>
    intro hPn
    simp [pnChoreo, pnVal] at hPn
    simp [eraseEffRow]
    have hTP' : (if eff ∈ ē then ps ++ eff.params else ps).toFinset ∪ pnEffRow (eraseEffRow eff ē)
        ⊆ pnTy t ∪ pnChoreo (t :: Γ) body := by
      refine Finset.union_subset ?_ ((lem_pnEffRow_eraseEffRow_subset eff ē).trans
        (Finset.subset_union_right.trans hTP))
      split_ifs with hIn
      · rw [List.toFinset_append]
        refine Finset.union_subset (Finset.subset_union_left.trans hTP)
          (Finset.Subset.trans ?_ (Finset.subset_union_right.trans hTP))
        intro x hx; rw [pnEffRow_mem_iff]; exact ⟨eff, hIn, hx⟩
      · exact Finset.subset_union_left.trans hTP
    -- pnTy t ⊊ eff.params (since pnTy t ⊆ union ⊊ eff.params, and if pnTy t = eff.params then union ⊇ eff.params)
    have hPnT : pnTy t ⊆ eff.params.toFinset ∧ pnTy t ≠ eff.params.toFinset :=
      ⟨Finset.Subset.trans Finset.subset_union_left hPn.1,
       fun h => hPn.2 (Finset.Subset.antisymm hPn.1 (h ▸ Finset.subset_union_left))⟩
    have ht_eq : eraseEffTy eff t = t := lem_typeEffectErase eff t hPnT
    have hPnBody : pnChoreo (t :: Γ) body ⊆ eff.params.toFinset ∧ pnChoreo (t :: Γ) body ≠ eff.params.toFinset :=
      ⟨Finset.Subset.trans Finset.subset_union_right hPn.1,
       fun h => hPn.2 (Finset.Subset.antisymm hPn.1 (h ▸ Finset.subset_union_right))⟩
    have hPnEq : pnTy (eraseEffTy eff (t.arrow ps ē t')) = pnTy (t.arrow ps ē t') :=
      lem_pnTy_eraseEffTy_eq eff _
    have hEraseEq : eraseEffTy eff (t.arrow ps ē t') =
        t.arrow (if eff ∈ ē then ps ++ eff.params else ps) (eraseEffRow eff ē) (eraseEffTy eff t') := by
      simp only [eraseEffTy, ht_eq]
    have hPnEq' : pnTy (t.arrow (if eff ∈ ē then ps ++ eff.params else ps) (eraseEffRow eff ē) (eraseEffTy eff t')) =
        pnTy (t.arrow ps ē t') := by rw [← hEraseEq]; exact hPnEq
    rw [hEraseEq]
    apply TypedC.abs
    · rw [hPnEq']; exact ihBody (by simp; exact ⟨hNodup, hΓ⟩) hPnBody
    · exact hNodup
    · rw [hPnEq']; exact hPnTy
    · exact hTP'
  | app Θ Γ v m t t' ps ē₁ ē hm1 hē₁ hm2 ihm1 ihm2 =>
    intro hPn
    simp only [pnChoreo] at hPn
    have hS : ∀ S, S ⊆ pnVal Γ v ∪ pnChoreo Γ m →
        S ⊆ eff.params.toFinset ∧ S ≠ eff.params.toFinset :=
      fun S hS => ⟨Finset.Subset.trans hS hPn.1,
        fun h => hPn.2 (Finset.Subset.antisymm hPn.1 (h ▸ hS))⟩
    -- IH gives m1 : eraseEffTy eff (t.arrow ps ē t') | eraseEffRow eff ē.
    -- With the new definition, the inner arrow effect matches the outer, so TypedC.app applies.
    exact TypedC.app Θ Γ v m (eraseEffTy eff t) (eraseEffTy eff t') _ (eraseEffRow eff ē₁) (eraseEffRow eff ē)
      (ihm1 hΓ (hS _ Finset.subset_union_left))
      (fun x hx => List.mem_filter.mpr ⟨hē₁ (List.mem_filter.mp hx).1, (List.mem_filter.mp hx).2⟩)
      (ihm2 hΓ (hS _ Finset.subset_union_right))
  | ite Θ Γ m mt me p t ē hp hm hmt hme ihm ihmt ihme =>
    intro hPn
    simp only [pnChoreo] at hPn
    -- pnChoreo Γ (.ite p m mt me) = {p} ∪ pnChoreo Γ m ∪ pnChoreo Γ mt ∪ pnChoreo Γ me
    have hS : ∀ S, S ⊆ {p} ∪ pnChoreo Γ m ∪ pnChoreo Γ mt ∪ pnChoreo Γ me →
        S ⊆ eff.params.toFinset ∧ S ≠ eff.params.toFinset :=
      fun S hS => ⟨Finset.Subset.trans hS hPn.1,
        fun h => hPn.2 (Finset.Subset.antisymm hPn.1 (h ▸ hS))⟩
    exact TypedC.ite Θ Γ m mt me p (eraseEffTy eff t) (eraseEffRow eff ē) hp
      (ihm hΓ (hS _ (Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left) Finset.subset_union_left)))
      (ihmt hΓ (hS _ (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)))
      (ihme hΓ (hS _ Finset.subset_union_right))
  | letIn Θ Γ t1 t2 m1 m2 ē ht hm1 hm2 ihm1 ihm2 =>
    intro hPn
    simp only [pnChoreo] at hPn
    have hS : ∀ S, S ⊆ pnTy t1 ∪ pnChoreo Γ m1 ∪ pnChoreo (t1 :: Γ) m2 →
        S ⊆ eff.params.toFinset ∧ S ≠ eff.params.toFinset :=
      fun S hS => ⟨Finset.Subset.trans hS hPn.1,
        fun h => hPn.2 (Finset.Subset.antisymm hPn.1 (h ▸ hS))⟩
    have hPnT1 := hS (pnTy t1)
      (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
    have hm1' : TypedC F D Θ Γ m1 t1 (eraseEffRow eff ē) := by
      have := ihm1 hΓ (hS _ (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left))
      rwa [lem_typeEffectErase eff t1 hPnT1] at this
    have hWFm1 := lem_well_typed_TyEffNodup_EffRowNodup hWFF hWFD hm1 hΓ
    exact TypedC.letIn Θ Γ t1 (eraseEffTy eff t2) m1 m2 (eraseEffRow eff ē) ht
      hm1' (ihm2 (by simp; exact ⟨hWFm1.1, hΓ⟩) (hS _ Finset.subset_union_right))
  | sel Θ Γ p q l m t ē hp hq hm ihm =>
    intro hPn
    simp only [pnChoreo] at hPn
    have hS : ∀ S, S ⊆ {p, q} ∪ pnChoreo Γ m →
        S ⊆ eff.params.toFinset ∧ S ≠ eff.params.toFinset :=
      fun S hS => ⟨Finset.Subset.trans hS hPn.1,
        fun h => hPn.2 (Finset.Subset.antisymm hPn.1 (h ▸ hS))⟩
    exact TypedC.sel Θ Γ p q l m (eraseEffTy eff t) (eraseEffRow eff ē) hp hq
      (ihm hΓ (hS _ Finset.subset_union_right))
  | sub Θ Γ m t t' ē1 ē2 hInner hTySub hEffSub ih =>
    intro hPn
    -- NOTE: needs lem_TySub_eraseEffTy {Θ} and EffRow.sub triple for eraseEffRow.
    exact TypedC.sub Θ Γ m (eraseEffTy eff t) (eraseEffTy eff t') _ _
      (ih hΓ hPn)
      (lem_TySub_eraseEffTy eff t t' hTySub)
      ⟨Finset.Subset.trans (lem_pnEffRow_eraseEffRow_subset eff ē2) hEffSub.1,
       fun x hx => List.mem_filter.mpr ⟨hEffSub.2.1 (List.mem_filter.mp hx).1, (List.mem_filter.mp hx).2⟩, lem_EffRowNodup_eraseEffRow eff hEffSub.2.2⟩
  | call Θ Γ f ps qs t ē body hDef hLen hNd hPs =>
    intro hPn
    simp only [pnChoreo] at hPn
    have hWFD' := hWFD.2 _ hDef
    simp [WFProcDef] at hWFD'
    obtain ⟨-, -, -, hPnT, hPnE⟩ := hWFD'
    -- pnTy/pnEffRow of the substituted forms land in ps.toFinset ⊊ eff.params.toFinset
    have hPnSubT : pnTy (substPNamesTy qs ps t) ⊆ ps.toFinset :=
      lem_procsub_in_ty qs ps t hLen hPnT
    have hPnSubE : pnEffRow (substPNamesEffRow qs ps ē) ⊆ ps.toFinset :=
      lem_procsub_in_effrow qs ps ē hLen hPnE.1
    have hNeT : pnTy (substPNamesTy qs ps t) ≠ eff.params.toFinset :=
      fun h => hPn.2 (Finset.Subset.antisymm hPn.1 (h ▸ hPnSubT))
    have hNeE : pnEffRow (substPNamesEffRow qs ps ē) ≠ eff.params.toFinset :=
      fun h => hPn.2 (Finset.Subset.antisymm hPn.1 (h ▸ hPnSubE))
    rw [lem_typeEffectErase eff _ ⟨Finset.Subset.trans hPnSubT hPn.1, hNeT⟩,
        (lem_eraseEffRow_id_of_pn_strict eff _ (Finset.Subset.trans hPnSubE hPn.1) hNeE).2]
    exact TypedC.call Θ Γ f ps qs t ē body hDef hLen hNd hPs
  | handle Θ Γ m h t ē qs rs sig
      hSig hName hSigPs hLen hNd hT1 hTk hIn hTkPn hEff hRet hm hTT ihm ihEff ihRet =>
    intro hPn;
    simp only [pnChoreo] at hPn
    cases h with
    | mk eff' tx tk body_eff tr body_ret =>
      simp only [CHandler.eff, CHandler.effVarTy, CHandler.retVarTy, CHandler.contVarTy, CHandler.effBody, CHandler.retBody] at *
      simp only [pnCHandler] at *
      -- pnTy tk ⊊ eff.params (tk appears directly in pnChoreo Γ (handle ...))
      have hPnTkSub : pnTy tk ⊆
          pnChoreo Γ m ∪ (pnEff eff' ∪ pnTy tx ∪ pnTy tk ∪ pnChoreo (tk :: tx :: Γ) body_eff ∪ pnTy tr ∪ pnChoreo (tr :: Γ) body_ret) := by
        intro p hp; simp only [Finset.mem_union]; exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr hp))))
      have hPnTk : pnTy tk ⊆ eff.params.toFinset ∧ pnTy tk ≠ eff.params.toFinset :=
        ⟨Finset.Subset.trans hPnTkSub hPn.1,
         fun h => hPn.2 (Finset.Subset.antisymm hPn.1 (h ▸ hPnTkSub))⟩
      -- pnTy t and pnEffRow ē are both subsets of pnTy tk (from hTk)
      have hPnTsub : pnTy t ⊆ pnTy tk := by
        rw [hTk]; simp only [pnTy]
        exact Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left
      have hPnEsub : pnEffRow ē ⊆ pnTy tk := by
        rw [hTk]; simp only [pnTy]; exact Finset.subset_union_right
      -- Both are strict subsets of eff.params.toFinset
      have hPnT : pnTy t ⊆ eff.params.toFinset ∧ pnTy t ≠ eff.params.toFinset :=
        ⟨Finset.Subset.trans hPnTsub hPnTk.1,
         fun h => hPnTk.2 (Finset.Subset.antisymm hPnTk.1 (h ▸ hPnTsub))⟩
      have hPnE : pnEffRow ē ⊆ eff.params.toFinset ∧ pnEffRow ē ≠ eff.params.toFinset :=
        ⟨Finset.Subset.trans hPnEsub hPnTk.1,
         fun h => hPnTk.2 (Finset.Subset.antisymm hPnTk.1 (h ▸ hPnEsub))⟩
      -- Erasure is the identity on t and ē, so the goal reduces to the original typing
      rw [lem_typeEffectErase eff t hPnT,
          (lem_eraseEffRow_id_of_pn_strict eff ē hPnE.1 hPnE.2).2]
      exact TypedC.handle Θ Γ m (.mk eff' tx tk body_eff tr body_ret) t ē qs rs sig
        hSig hName hSigPs hLen hNd hT1 hTk hIn hTkPn hEff hRet hm hTT


-- ─── Preservation ────────────────────────────────────────────────────────────

lemma lem_steppable_ctx_empty_binders
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (ps : List PName)
    (Θ' : PCtx) (Γ : TyCtx) (ctx : EvalCtx)
    (τ₁ τ₂ : Ty) (ē₁ ē₂ : List Effect)
    (hEC : TypedEC F D ps.toFinset Γ ctx Θ' τ₁ τ₂ ē₁ ē₂)
    (hSteppable : SteppableAll ps Γ ctx) :
    ctx.boundVariables = [] := by
  generalize hΘ : ps.toFinset = Θ at hEC
  induction hEC generalizing ps with
  | empty Γ τ ē => simp [EvalCtx.boundVariables]
  | appR Θ Γ rest Θ' v ps' τ₁ τ₂ τ₃ ē₁ ē ē' hRest hv _ ih =>
    simp [EvalCtx.boundVariables]
    have hSteppable' : SteppableAll ps Γ rest := by
      intro p hp
      cases hSteppable p hp with
      | frame _ _ _ hRest' => exact hRest'
    exact ih ps hSteppable' hΘ
  | ite Θ Γ rest Θ' p ps' mt me τ₁ τ₂ ē ē' hp hRest hmt hme ih =>
    simp [EvalCtx.boundVariables]
    have hSteppable' : SteppableAll ps Γ rest := by
      intro p hp
      cases hSteppable p hp with
      | frame _ _ _ hRest' => exact hRest'
    exact ih ps hSteppable' hΘ
  | letL Θ Γ rest Θ' m₂ _ t τ₁ τ₂ ē ē' hPn hRest hm₂ ih =>
    simp [EvalCtx.boundVariables]
    have hSteppable' : SteppableAll ps Γ rest := by
      intro p hp
      cases hSteppable p hp with
      | frame _ _ _ hRest' => exact hRest'
    exact ih ps hSteppable' hΘ
  | letR Θ Γ rest Θ' m t τ₁ τ₂ ē ē' hPn hRest hm ih =>
    simp [SteppableAll] at hSteppable
    obtain ⟨p, hp⟩ := lem_pnChoreo_nonempty (hWFF := hWFF) (hWFD := hWFD) hm
    have hpΘ : p ∈ ps.toFinset := hΘ ▸ (lem_pn_in_pctx hWFF hWFD hm).1 hp
    cases hSteppable p (List.mem_toFinset.mp hpΘ) with
    | ans _ _ _ hPn' hRest' => simp [AnsCtx.blk] at hPn'; exact absurd hp hPn'
  | selA Θ Γ rest Θ' p q l τ₁ τ₂ ē ē' hp hq hRest ih =>
    simp [SteppableAll] at hSteppable
    cases hSteppable p (List.mem_toFinset.mp (hΘ.symm ▸ hp)) with
    | ans _ _ _ hPn' hRest' => simp [AnsCtx.blk] at hPn'
  | hdl Θ Γ rest Θ' h τ₁ τ₂ ē ē' qs rs sig
        hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn hRestPn hEffBody hRetBody hRest hTT ih =>
    simp [EvalCtx.boundVariables]
    have hSteppable' : SteppableAll h.eff.params Γ rest := by
      intro p hp
      cases hSteppable p (List.mem_toFinset.mp (hΘ.symm ▸ hTkPn (hIn (List.mem_toFinset.mpr hp)))) with
      | frame _ _ _ hRest' => exact hRest'
    exact ih h.eff.params hSteppable' (by simp)
  | sub Θ Γ ℰ Θ' τ₁ τ₂ τ₁' τ₂' ē₁ ē₂ ē₁' ē₂' hPnτ₁' hPnē₁' hτ₁Sub hτ₂Sub hē₁Sub hē₂Sub hInner ih =>
    exact ih ps hSteppable hΘ

-- If val (const c p) is typed at baseat α p, then α = constTy c.
private lemma lem_val_const_basety
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (c : Const) (p : PName) (α : BaseTy) (ē : List Effect)
    (h : TypedC F D Θ Γ (.val (.const c p)) (.baseat α p) ē) :
    α = constTy c := by
  generalize hmv : (Choreo.val (.const c p) : Choreo) = mv at h
  generalize hτ : Ty.baseat α p = τ at h
  induction h generalizing c p α with
  | const _ _ c' p' _ =>
    simp only [Choreo.val.injEq] at hmv
    simp only [Ty.baseat.injEq] at hτ
    obtain ⟨hα, hp'⟩ := hτ
    obtain ⟨rfl, rfl⟩ := hmv
    exact hα
  | sub _ _ _ _ _ ē1 _ hInner hTySub hEffSub ih =>
    subst hτ
    cases hTySub with
    | baseat => exact ih c p α hmv rfl
  | var _ _ x _ hLookup _ =>
    exact absurd hmv (by simp)
  | com | abs =>
    simp only [reduceCtorEq] at hτ
  | sel | app | ite | letIn | call | handle | raise =>
    exact absurd hmv (by simp)

/-- The typing facts the `handle` reduct is assembled from, shared by
`lem_preservationSmall` and projection preservation: the continuation
`λ T₂. handle (shift ctx)[#|bv|] with shift h` has exactly the handler's
continuation type, and the raised value has exactly its argument type.  The
premises are those of `TypedC.handle` together with the `ChoreoRed.handle`
side conditions. -/
theorem lem_handle_continuation_typed
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) (hΓ : ∀ t ∈ Γ, TyEffNodup t)
    {Θ : PCtx} {ctx : EvalCtx} {h : CHandler} {v : Val} {t : Ty} {ē : List Effect}
    {qs rs : List PName} {sig sig' : CEffSig}
    (hSigT : sig ∈ F) (hName : sig.name = h.eff.name) (hSigPs : sig.params = qs)
    (hLen : h.eff.params.length = qs.length) (hNodup : h.eff.params.Nodup)
    (hT1 : h.effVarTy = substPNamesTy qs h.eff.params sig.argType)
    (hTk : h.contVarTy = .arrow (substPNamesTy qs h.eff.params sig.retType) rs ē t)
    (hIn : h.eff.params.toFinset ⊆ pnTy h.contVarTy) (hTkPn : pnTy h.contVarTy ⊆ Θ)
    (hEff : TypedC F D (pnTy h.contVarTy) (h.contVarTy :: h.effVarTy :: Γ) h.effBody t ē)
    (hRet : TypedC F D (pnTy h.contVarTy) (h.retVarTy :: Γ) h.retBody t ē)
    (hm : TypedC F D h.eff.params.toFinset Γ (ctx.fill (.raise h.eff v)) h.retVarTy
      (h.eff :: ē))
    (hTT : TkTight Γ h)
    (hSig : sig' ∈ F) (hSigName : sig'.name = h.eff.name)
    (hStep : SteppableAll h.eff.params Γ ctx) :
    sig' = sig ∧
    TypedC F D Θ Γ
      (.val (.lam (substPNamesTy sig'.params h.eff.params sig'.retType)
        (((shiftEvalCtx 0 1 ctx).fill (.val (.var ctx.boundVariables.length))).handle
          (shiftCHandler 0 1 h)))) h.contVarTy [] ∧
    TypedC F D Θ Γ (.val v) h.effVarTy [] := by
  obtain ⟨Θ', τ', ē', hCtx, hHole, hBv⟩ := lem_effectsToContexts hWFF hWFD hΓ hm
  have hWFTys : ∀ t ∈ ctx.boundVariables ++ Γ, TyEffNodup t := by
    intro t ht
    simp at ht
    cases ht with
    | inl hCtxBv => exact hBv t hCtxBv
    | inr hΓBv => exact hΓ t hΓBv
  -- `raise` is now a term former, so the hole is inverted directly.
  have hWFhole := lem_well_typed_TyEffNodup_EffRowNodup hWFF hWFD hHole hWFTys
  obtain ⟨sig'', hSig', hName', hLen'', hNodup'', hPs, hEffMem, hv, hT2Sub⟩ :=
    lem_inv_raise F D hWFF _ _ _ _ _ _ hHole
  have hSigEq : sig' = sig'' :=
    List.inj_on_of_nodup_map hWFF.1 hSig hSig' (hSigName.trans hName'.symm)
  subst hSigEq
  have hSigEq' : sig = sig' := by
    have hSigInF : sig ∈ F := hSigT
    exact List.inj_on_of_nodup_map hWFF.1 hSigInF hSig (hName.trans hSigName.symm)
  subst hSigEq'
  rw [hSigPs] at hv hT2Sub

  have hCtxEmpty := by exact lem_steppable_ctx_empty_binders F D hWFF hWFD h.eff.params Θ' Γ ctx _ _ _ _ hCtx hStep
  rw [hCtxEmpty] at hv

  obtain ⟨hPnM, hPnτ', hPnē'⟩ := lem_pn_in_pctx hWFF hWFD hHole

  have hPnT1 : pnTy (substPNamesTy qs h.eff.params sig.argType) ⊆ h.eff.params.toFinset := by
    simp [WFEffSigs, WFEffSig] at hWFF
    have hPnArgType := (hWFF.2 sig hSig).2.1
    rw [hSigPs] at hPnArgType
    rw [lem_pnTy_substPNames]
    apply Finset.Subset.trans (Finset.image_subset_image hPnArgType)
    intro x hx
    simp only [Finset.mem_image, List.mem_toFinset] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    simp only [List.mem_toFinset]
    exact lem_procsub_in_p qs h.eff.params q hq hLen
  have hPnT2 : pnTy (substPNamesTy qs h.eff.params sig.retType) ⊆ Θ' := by
    simp [WFEffSigs, WFEffSig] at hWFF
    have hPnRetType := (hWFF.2 sig hSig).2.2
    rw [hSigPs] at hPnRetType
    rw [lem_pnTy_substPNames]
    apply Finset.Subset.trans (Finset.image_subset_image hPnRetType.1)
    apply Finset.Subset.trans _ hPs
    intro x hx
    simp only [Finset.mem_image, List.mem_toFinset] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    simp only [List.mem_toFinset]
    exact lem_procsub_in_p qs h.eff.params q hq hLen

  have hWFF' := hWFF.2 sig hSig
  simp [WFEffSig] at hWFF'
  rw [hSigPs] at hWFF'
  have hWFm := lem_well_typed_TyEffNodup_EffRowNodup hWFF hWFD hm hΓ
  have hWFretBody := hWFhole

  -- Θ ; Γ, T₂[qs/h.eff.params] ⊢ v : T₂[qs/h.eff.params] | ē
  have hy :=
    TypedC.sub _ _ _ (substPNamesTy qs h.eff.params sig.retType) (substPNamesTy qs h.eff.params sig.retType) _ ē'
    (TypedC.var (D := D) (F := F) Θ' (ctx.boundVariables ++ (substPNamesTy qs h.eff.params sig.retType) :: Γ) ctx.boundVariables.length _ (by simp) hPnT2)
    (TySub.refl _ hPnT2 (lem_TyEffNodup_substPNames qs h.eff.params _ hNodup hLen hWFF'.2.2.1 hWFF'.2.2.2.2)) ⟨hPnē', List.nil_subset _, hWFretBody.2⟩

  have hCtxPn := lem_pn_in_pctx_context F D hWFF hWFD _ _ _ _ _ _ _ _ hCtx
  have hCtx' : TypedEC F D h.eff.params.toFinset ((substPNamesTy qs h.eff.params sig.retType) :: Γ) (shiftEvalCtx 0 1 ctx) Θ' (substPNamesTy qs h.eff.params sig.retType) h.retVarTy ē' (h.eff :: ē) := by
    have hΘ'Θ := lem_context_pctx_monotone F D _ _ _ _ _ _ _ _ hCtx
    have hCtxSub := TypedEC.sub _ _ ctx _ _ _ _ _ ē' (h.eff :: ē) ē' (h.eff :: ē)
      hPnT2
      hCtxPn.2.1
      (TySub_mono (Finset.Subset.trans (TySub_pnTy_right_subset hT2Sub) hΘ'Θ)
        (TySub_self_ctx hT2Sub))
      (TySub.refl _ (lem_pn_in_pctx hWFF hWFD hm).2.1 hWFm.1)
      ⟨Finset.Subset.trans hPnē' hΘ'Θ, List.Subset.refl _, hWFretBody.2⟩
      ⟨hCtxPn.2.2.2, List.Subset.refl _, hWFm.2⟩
      hCtx

    exact lem_weakening_ctx F D _ _ [substPNamesTy qs h.eff.params sig.retType] ctx _ _ _ _ _ hCtxSub

  have hCtxbv : ∀ctx c d, (shiftEvalCtx c d ctx).boundVariables = ctx.boundVariables := by
    intro ctx
    induction ctx with
    | nil => simp [shiftEvalCtx]
    | frame f rest ihRest => simp [shiftEvalCtx, EvalCtx.boundVariables]; exact ihRest
    | ans a rest ihRest =>
      simp [shiftEvalCtx];
      cases a with
      | letA t_a m_a =>
        intro c d
        simp [AnsCtx.binderCount, shiftAnsCtx, EvalCtx.boundVariables, ihRest (c + 1) d]
      | selA p q l =>
        simp [AnsCtx.binderCount]
        exact ihRest
  have hWFTys : ∀ t ∈ (shiftEvalCtx 0 1 ctx).boundVariables ++ substPNamesTy qs h.eff.params sig.retType :: Γ, TyEffNodup t := by
    intro t ht
    simp [hCtxbv] at ht
    match ht with
    | .inl hIn => exact hBv t hIn
    | .inr (.inl hIn) => subst hIn; exact lem_TyEffNodup_substPNames qs h.eff.params _ hNodup hLen hWFF'.2.2.1 hWFF'.2.2.2.2
    | .inr (.inr hIn) => exact hΓ t hIn
  have hSub := lem_contextSub hWFF hWFD hWFTys hCtx'
    (by rw [hCtxbv]; exact hy)

  -- Θ ; Γ, T₂[qs/h.eff.params] ⊢ handle (ctx.fill (var ctx.depth)) h : t | ē
  have hPnShiftH : pnCHandler (substPNamesTy qs h.eff.params sig.retType :: Γ) (shiftCHandler 0 1 h)
      = pnCHandler Γ h := by
    have := lem_weakening_pn_handler F D ∅ Γ [substPNamesTy qs h.eff.params sig.retType] [] h
    simpa using this.symm
  have hTkInH : pnTy h.contVarTy ⊆ pnCHandler Γ h := by
    cases h with
    | mk eff tx tk be tr br =>
      simp only [pnCHandler, CHandler.contVarTy]
      intro x hx; simp only [Finset.mem_union]; tauto
  have hHandle : TypedC F D (pnTy h.contVarTy) (substPNamesTy qs h.eff.params sig.retType :: Γ) (((shiftEvalCtx 0 1 ctx).fill (Choreo.val (Val.var (ctx.boundVariables.length)))).handle (shiftCHandler 0 1 h)) t ē := by
    have hTH' := hPnShiftH ▸ lem_handler_pn_tight hWFF hWFD hSigT hSigPs hLen hT1 hIn hEff hRet hm
    have hTTs : TkTight (substPNamesTy qs h.eff.params sig.retType :: Γ) (shiftCHandler 0 1 h) := by
      have := TkTight.shift (Γ := Γ) (Δ := [substPNamesTy qs h.eff.params sig.retType]) (Γ' := [])
        F D ∅ hTT
      simpa using this
    cases h with
    | mk eff tx tk body_eff tr body_ret =>
      simp [shiftCHandler, CHandler.eff]
      exact TypedC.handle _ _ _ _ _ _ _ _ sig hSig hName hSigPs hLen hNodup
        hT1 hTk hIn (by simp [CHandler.contVarTy])
        (by simp [CHandler.effVarTy, CHandler.effBody, CHandler.contVarTy]; simp [CHandler.effVarTy, CHandler.effBody, CHandler.contVarTy] at hEff; exact lem_weakening_general F D _ Γ [substPNamesTy qs eff.params sig.retType] [tk, tx] _ _ _ hEff)
        (by simp [CHandler.retVarTy, CHandler.retBody]; simp [CHandler.retVarTy, CHandler.retBody] at hRet; exact lem_weakening_general F D _ Γ [substPNamesTy qs eff.params sig.retType] [tr] _ _ _ hRet)
        (by simp [CHandler.eff, CHandler.retVarTy]; simp [CHandler.eff, CHandler.retVarTy] at hSub; exact hSub)
        (by simpa [TkTight, shiftCHandler, CHandler.eff, CHandler.contVarTy, CHandler.effVarTy,
              CHandler.effBody, CHandler.retVarTy, CHandler.retBody] using hTTs)


  -- Θ ; Γ ⊢ λ T₂[qs/h.eff.params] . handle (ctx.fill (var ctx.depth)) h : T₂[qs/h.eff.params] → t | []
  have hk : TypedC F D Θ Γ
    (Choreo.val (Val.lam (substPNamesTy qs h.eff.params sig.retType) (((shiftEvalCtx 0 1 ctx).fill (Choreo.val (Val.var (ctx.boundVariables.length)))).handle (shiftCHandler 0 1 h))))
    h.contVarTy [] := by
    -- pn-tight: the continuation's annotation is part of the handler it re-installs.
    have hTP : rs.toFinset ∪ pnEffRow ē ⊆ pnTy (substPNamesTy qs h.eff.params sig.retType) ∪
        pnChoreo (substPNamesTy qs h.eff.params sig.retType :: Γ)
          (((shiftEvalCtx 0 1 ctx).fill (Choreo.val (Val.var (ctx.boundVariables.length)))).handle
            (shiftCHandler 0 1 h)) := by
      refine Finset.Subset.trans ?_ Finset.subset_union_right
      simp only [pnChoreo, hPnShiftH]
      refine Finset.Subset.trans ?_ (hTkInH.trans Finset.subset_union_right)
      rw [hTk]; simp only [pnTy]
      exact Finset.union_subset
        ((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left)
        Finset.subset_union_right
    rw [hTk] at hHandle hTkPn
    rw [hTk]
    exact TypedC.abs Θ _ _ _ _ _ _ hHandle (lem_TyEffNodup_substPNames qs h.eff.params _ hNodup hLen hWFF'.2.2.1 hWFF'.2.2.2.2) hTkPn hTP

  -- Θ ; Γ ⊢ v : T₁[qs/h.eff.params] | ē
  -- `hv` already carries the exact argument type and an empty effect row.
  have hv' : TypedC F D Θ Γ (Choreo.val v) (substPNamesTy qs h.eff.params sig.argType) [] :=
    lem_pctx_extend F D Θ' Θ _ _ _ _ hv
      (Finset.Subset.trans (lem_context_pctx_monotone F D _ _ _ _ _ _ _ _ hCtx')
        (Finset.Subset.trans hIn hTkPn))

  rw [← hT1] at hv'
  rw [hSigPs]
  exact ⟨rfl, hk, hv'⟩

-- A value typed at baseat "Bool" p must be a boolean constant at p.
lemma lem_val_bool_const
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (v : Val) (p : PName)
    (h : TypedC F D Θ [] (.val v) (.baseat "Bool" p) []) :
    ∃ b : Bool, v = .const (.bool b) p := by
  generalize hmv : (.val v : Choreo) = mv at h
  generalize hτ : Ty.baseat "Bool" p = τ at h
  generalize hΓ_lem : ([] : TyCtx) = Γ_lem at h
  generalize hē_lem : ([] : List Effect) = ē_lem at h
  induction h generalizing v p with
  | const _ _ c p' _ =>
    simp only [Choreo.val.injEq] at hmv
    simp only [Ty.baseat.injEq] at hτ
    obtain ⟨hα, hp'⟩ := hτ
    cases c with
    | bool b =>
      obtain ⟨rfl⟩ := hmv
      exact ⟨b, by rw [←hp']⟩
    | unit => simp [constTy] at hα
  | var _ _ x _ hLookup _ =>
    simp only [Choreo.val.injEq] at hmv
    rw [←hΓ_lem] at hLookup; simp at hLookup
  | sub _ _ _ _ _ ē1 _ hInner hTySub hEffSub ih =>
    subst hτ
    have he1 : ē1 = [] := List.subset_nil.mp (hē_lem ▸ hEffSub.2.1)
    cases hTySub with
    | baseat =>
      exact ih v p hmv rfl hΓ_lem he1.symm
  | com | abs =>
    simp only [reduceCtorEq] at hτ
  | sel | app | ite | letIn | call | handle | raise =>
    exact absurd hmv (by simp)

lemma lem_val_bool_const_non_var
    (v : Val) (p : PName)
    (hv : ¬∃ i, v = .var i)
    (h : TypedC F D Θ Γ (.val v) (.baseat "Bool" p) []) :
    ∃ b : Bool, v = .const (.bool b) p := by
  generalize hmv : (.val v : Choreo) = mv at h
  generalize hτ : Ty.baseat "Bool" p = τ at h
  generalize hē_lem : ([] : List Effect) = ē_lem at h
  induction h generalizing v p with
  | const _ _ c p' _ =>
    simp only [Choreo.val.injEq] at hmv
    simp only [Ty.baseat.injEq] at hτ
    obtain ⟨hα, hp'⟩ := hτ
    cases c with
    | bool b =>
      obtain ⟨rfl⟩ := hmv
      exact ⟨b, by rw [←hp']⟩
    | unit => simp [constTy] at hα
  | var _ _ x _ hLookup _ =>
    obtain ⟨rfl⟩ := hmv
    absurd hv; exists x
  | sub _ _ _ _ _ ē1 _ hInner hTySub hEffSub ih =>
    subst hτ
    have he1 : ē1 = [] := List.subset_nil.mp (hē_lem ▸ hEffSub.2.1)
    cases hTySub with
    | baseat =>
      exact ih v p hv hmv rfl he1.symm
  | com | abs =>
    simp only [reduceCtorEq] at hτ
  | sel | app | ite | letIn | call | handle | raise =>
    exact absurd hmv (by simp)

-- A value typed at an arrow type must be com, lam, var, or raise.
-- Proved by generalising term + type + effects before induction so the sub IH fires.
private lemma lem_val_arrow_inv
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (v : Val) (t t' : Ty) (ps : List PName) (ē : List Effect)
    (h : TypedC F D Θ Γ (.val v) (.arrow t ps ē t') []) :
    (∃ p q α, v = .com p q ∧ t = Ty.baseat α p ∧ t' = Ty.baseat α q) ∨
    (∃ t1 body, v = .lam t1 body) ∨
    (∃ x, v = .var x) := by
  generalize hmv : (.val v : Choreo)          = mv    at h
  generalize hτ  : (Ty.arrow t ps ē t')       = τ_val at h
  generalize hε  : ([] : List Effect)          = ε_val at h
  induction h generalizing v t ps ē t' with
  | com _ _ p q α _ _ =>
    simp [Ty.arrow.injEq] at hτ; obtain ⟨rfl, rfl, rfl, rfl⟩ := hτ
    simp only [Choreo.val.injEq] at hmv; exact Or.inl ⟨p, q, α, hmv, rfl, rfl⟩
  | abs _ _ t1 _ _ _ body _ _ =>
    simp only [Choreo.val.injEq] at hmv; exact Or.inr (Or.inl ⟨t1, body, hmv⟩)
  | var _ _ x _ _ _ =>
    simp only [Choreo.val.injEq] at hmv; exact Or.inr (Or.inr ⟨x, hmv⟩)
  | const _ _ _ _ _ => simp at hτ
  | sub _ _ _ _ _ ε1 _ hInner hTySub hEffSub ih =>
    rw [←hε] at hEffSub
    have hε1 : ε1 = [] := List.subset_nil.mp hEffSub.2.1
    subst hε1
    cases hTySub with
    | baseat => simp at hτ
    | arrow t1 t1' t2 t2' ps1 ps2 e1 e2 hSub_t hSub_t' _ _ hEff_inner =>
      simp only [Ty.arrow.injEq] at hτ
      obtain ⟨ht_eq, _, hē_eq, ht'_eq⟩ := hτ
      subst ht_eq; subst ht'_eq
      rcases ih v t1 t1' ps1 e1 hmv rfl rfl with ⟨p, q, α, hv, ht1, ht1'⟩ | h | h
      · rw [ht1] at hSub_t; rw [ht1'] at hSub_t'
        cases hSub_t; cases hSub_t'
        exact Or.inl ⟨p, q, α, hv, rfl, rfl⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  | sel _ _ _ _ _ _ _ _ _ _ _ _ | app _ _ _ _ _ _ _ _ _ _ _ _
  | ite _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ | letIn _ _ _ _ _ _ _ _ _ _ _ _
  | call _ _ _ _ _ _ _ _ _ _ _ _ | handle _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  | raise _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases hmv

-- A value typed at a base type in an empty context must be exactly .const c p.
private lemma lem_val_baseat_inv
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (v : Val) (α : BaseTy) (p : PName)
    (h : TypedC F D Θ [] (.val v) (.baseat α p) []) :
    ∃ c, v = .const c p := by
  generalize hmv : (.val v : Choreo) = mv    at h
  generalize hΓ  : ([] : TyCtx)     = Γ_lem at h
  generalize hτ  : (Ty.baseat α p)  = τ     at h
  generalize hε  : ([] : List Effect) = ε   at h
  induction h with
  | const _ _ c p' _ =>
    simp only [Choreo.val.injEq] at hmv
    simp only [Ty.baseat.injEq] at hτ
    exact ⟨c, hmv ▸ hτ.2 ▸ rfl⟩
  | var _ _ _ _ hLookup _ =>
    rw [←hΓ] at hLookup; simp at hLookup
  | com _ _ _ _ _ _ _ | abs _ _ _ _ _ _ _ _ _ =>
    simp at hτ
  | raise _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases hmv
  | sub _ _ _ _ _ ε1 _ hInner hTySub hEffSub ih =>
    rw [←hε] at hEffSub
    have hε1 := List.subset_nil.mp hEffSub.2.1
    subst hε1
    cases hTySub with
    | baseat => exact ih hmv hΓ hτ rfl
    | arrow => simp at hτ
  | sel _ _ _ _ _ _ _ _ _ _ _ _ | app _ _ _ _ _ _ _ _ _ _ _ _
  | ite _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ | letIn _ _ _ _ _ _ _ _ _ _ _ _
  | call _ _ _ _ _ _ _ _ _ _ _ _ | handle _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases hmv

-- A variable value cannot be typed in an empty context.
private lemma lem_val_var_empty
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (x : Nat) (τ : Ty)
    (h : TypedC F D Θ [] (.val (.var x)) τ []) : False := by
  generalize hmv  : (.val (.var x) : Choreo) = mv    at h
  generalize hΓ   : ([] : TyCtx)             = Γ_lem at h
  generalize hε   : ([] : List Effect)        = ε_val at h
  induction h with
  | var _ _ x' _ hLookup _ =>
    simp only [Choreo.val.injEq] at hmv
    rw [←hΓ] at hLookup; simp at hLookup
  | sub _ _ _ _ _ ε1 _ hInner _ hEffSub ih =>
    rw [←hε] at hEffSub
    exact ih hmv hΓ (List.subset_nil.mp hEffSub.2.1).symm
  | _ => cases hmv

-- lem_progressEff (Progress with Effects)
-- If Θ ; [] ⊢ M : τ | ē, then one of the following holds:
--   (1) M is a value,
--   (2) ∃ M' lbl, ChoreoStep D [] M lbl M',
--   (3) M = ℰ[raise eff V] where eff ∈ ē, eff ∉ bh(ℰ), and the parameters of eff are steppable in ℰ.
/-- Progress with ambient effects: a well-typed closed choreography is
either a value, can take a `ChoreoStep`, or is stuck decomposed as
`ℰ[raise eff V]` for an effect `eff` declared in `ē` but not handled by `ℰ`. -/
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
        ctx.fill (.raise eff v) = M) := by
  generalize hΓ : [] = Γ at hM
  induction hM with
  | com Θ Γ p q α hpΘ hqΘ => exact Or.inl ⟨Val.com p q, by simp⟩
  | var Θ Γ x t hLookup hPn => exact Or.inl ⟨Val.var x, by simp⟩
  | const Θ Γ c p hpΘ => exact Or.inl ⟨Val.const c p, by simp⟩
  | abs Θ Γ t t' ps ē body hBody hPn hPnEq _ => exact Or.inl ⟨Val.lam t body, by simp⟩
  | raise Θ Γ sig eff v hSig hName hLen hNodup hPs hV ihV =>
    -- `raise eff v` is itself the (uncaught) raise decomposition, with an empty context.
    exact Or.inr (Or.inr ⟨EvalCtx.nil, eff, v, by simp,
      by simp [SteppableAll]; intro p' _; exact Steppable.hole p' Γ,
      by simp [EvalCtx.boundHandlers],
      by simp [EvalCtx.fill]⟩)
  | sel Θ Γ p q l m τ ē hp hq hm ih =>
      exact Or.inr (Or.inl ⟨m, .sel p q l,
        ChoreoStep.sel p q l EvalCtx.nil _ _ (ChoreoRed.select p q l m) (Steppable.hole p Γ) (Steppable.hole q Γ)⟩)
  | app Θ Γ v m t t' ps ē₁ ē hm1 hē₁ hm2 ihm1 ihm2 =>
    -- match ihm1 hΓ with
    -- | Or.inl ⟨v, hVal⟩ =>
      --  cases m1 with
      -- | val v =>
        -- simp [Choreo.val.injEq] at hVal
        -- subst hVal
        have hFree := lem_val_EffectFree F D _ _ _ _ _ hm1
        match lem_val_arrow_inv F D Θ Γ v t t' ps ē₁ hFree with
        | Or.inl ⟨p, q, α, hv, ht, ht'⟩ =>
          match ihm2 hΓ with
          | Or.inl ⟨v2, hVal2⟩ =>
            rw [hVal2] at hm2
            have hFree2 := lem_val_EffectFree F D _ _ _ _ _ hm2
            rw [ht, ← hΓ] at hFree2
            obtain ⟨c, hv2⟩ := lem_val_baseat_inv F D _ v2 α p hFree2
            rw [hv, hVal2, hv2]
            exact Or.inr (Or.inl ⟨.val (.const c q), .com p q,
              ChoreoStep.com p q EvalCtx.nil _ _ (ChoreoRed.com p q c)
                (Steppable.hole p Γ) (Steppable.hole q Γ)⟩)
          | Or.inr (Or.inl ⟨M', lbl, hStep⟩) =>
            have hStep' : ChoreoStep F D Γ (.app (.com p q) m) lbl (.app (Val.com p q) M') := by
              cases hStep with
              | com p' q' ctx M1 M2 hRed hPStep hQStep =>
                exact ChoreoStep.com p' q' (EvalCtx.frame (Frame.appR (Val.com p q)) ctx) M1 M2 hRed (Steppable.frame p' Γ (Frame.appR (Val.com p q)) ctx hPStep) (Steppable.frame q' Γ (Frame.appR (Val.com p q)) ctx hQStep)
              | sel p' q' l ctx M1 M2 hRed hPStep hQStep =>
                exact ChoreoStep.sel p' q' l (EvalCtx.frame (Frame.appR (Val.com p q)) ctx) M1 M2 hRed (Steppable.frame p' Γ (Frame.appR (Val.com p q)) ctx hPStep) (Steppable.frame q' Γ (Frame.appR (Val.com p q)) ctx hQStep)
              | tau p' ps ctx M1 M2 hRed hP hPStep =>
                exact ChoreoStep.tau p' ps (EvalCtx.frame (Frame.appR (Val.com p q)) ctx) M1 M2 hRed hP (Steppable.frame p' Γ (Frame.appR (Val.com p q)) ctx hPStep)
              | tau_norm p' ctx M1 M2 hRed =>
                exact ChoreoStep.tau_norm p' (EvalCtx.frame (Frame.appR (Val.com p q)) ctx) M1 M2 hRed
            rw [←hv] at hStep'
            exact Or.inr (Or.inl ⟨.app v M', lbl, hStep'⟩)
          | Or.inr (Or.inr ⟨ctx, eff', v', hEffIn', hSteppable', hUnbound', hDecomp'⟩) =>
            exact Or.inr (Or.inr ⟨EvalCtx.frame (Frame.appR (Val.com p q)) ctx, eff', v', hEffIn',
              by simp [SteppableAll] at *; intro p'' hp''; exact Steppable.frame p'' Γ (Frame.appR (Val.com p q)) ctx (hSteppable' p'' hp''),
              by simp [EvalCtx.boundHandlers] at *; exact hUnbound',
              by simp only [EvalCtx.fill, Frame.fill]; rw [← hv, hDecomp']⟩)
        | Or.inr (Or.inl ⟨t1, body, hv_lam⟩) =>
          rw [hv_lam] at hFree
          obtain ⟨p, hPnVal⟩ := lem_pnVal_nonempty (hWFF := hWFF) (hWFD := hWFD) hFree
          rw [hv_lam]
          exact Or.inr (Or.inl ⟨_, _, ChoreoStep.tau_norm p EvalCtx.nil _ _
            (ChoreoRed.app t1 body m) -- (Steppable.hole p Γ) (by simp [pnChoreo, EvalCtx.boundVariables]; exact Or.inl hPnVal)
            ⟩)
        | Or.inr (Or.inr ⟨x, hv_var⟩) =>
          rw [hv_var, ← hΓ] at hFree
          exact (lem_val_var_empty F D Θ x (t.arrow ps ē₁ t') hFree).elim
      -- | _ => cases hVal
    -- | Or.inr (Or.inl ⟨M', lbl, hStep⟩) =>
    --   have hStep' : ChoreoStep F D Γ (.app v m) lbl (M'.app m2) := by
    --     cases hStep with
    --     | com p q ctx M1 M2 hRed hPStep hQStep =>
    --       exact ChoreoStep.com p q (EvalCtx.frame (Frame.appL m2) ctx) M1 M2 hRed (Steppable.frame p Γ (Frame.appL m2) ctx hPStep) (Steppable.frame q Γ (Frame.appL m2) ctx hQStep)
    --     | sel p q l ctx M1 M2 hRed hPStep hQStep =>
    --       exact ChoreoStep.sel p q l (EvalCtx.frame (Frame.appL m2) ctx) M1 M2 hRed (Steppable.frame p Γ (Frame.appL m2) ctx hPStep) (Steppable.frame q Γ (Frame.appL m2) ctx hQStep)
    --     | tau p ps ctx M1 M2 hRed hP hPStep =>
    --       exact ChoreoStep.tau p ps (EvalCtx.frame (Frame.appL m2) ctx) M1 M2 hRed hP (Steppable.frame p Γ (Frame.appL m2) ctx hPStep)
    --     | tau_norm p ctx M1 M2 hRed =>
    --       exact ChoreoStep.tau_norm p (EvalCtx.frame (Frame.appL m2) ctx) M1 M2 hRed
    --   exact Or.inr (Or.inl ⟨M'.app m2, lbl, hStep'⟩)
    -- | Or.inr (Or.inr ⟨ctx, eff, v, hEffIn, hSteppable, hUnbound, hDecomp⟩) =>
    --   have hSteppable' : SteppableAll eff.params Γ (EvalCtx.frame (Frame.appL m2) ctx) := by
    --     simp [SteppableAll]
    --     intro p hp
    --     exact Steppable.frame p Γ (Frame.appL m2) ctx (hSteppable p hp)
    --   have hDecomp' : (EvalCtx.frame (Frame.appL m2) ctx).fill ((Choreo.val (Val.raise eff)).app (Choreo.val v)) = m1.app m2 := by
    --     simp [EvalCtx.fill, Frame.fill]
    --     rw [hDecomp]
    --   exact Or.inr (Or.inr ⟨_, eff, v, hEffIn, hSteppable', hUnbound, hDecomp'⟩)
  | ite Θ Γ m mt me p τ ē hp hm hmt hme ihm ihmt ihme =>
    match ihm hΓ with
    | Or.inl ⟨v, hVal⟩ =>
      -- v is a value of type Bool, so it must be either true or false
      have hBool : ∃ b, v = Val.const (.bool b) p :=
        lem_val_bool_const F D Θ v p
          (hΓ ▸ (lem_val_EffectFree F D _ _ _ _ _ (hVal ▸ hm)))
      rcases hBool with ⟨b, hb⟩
      rw [hb] at hVal
      cases b with
      | true => rw [hVal]; exact Or.inr (Or.inl ⟨_, _, ChoreoStep.tau p {p} EvalCtx.nil _ _ (ChoreoRed.ifTrue p mt me) (Finset.mem_singleton_self p) (Steppable.hole p Γ)⟩)
      | false => rw [hVal]; exact Or.inr (Or.inl ⟨_, _, ChoreoStep.tau p {p} EvalCtx.nil _ _ (ChoreoRed.ifFalse p mt me) (Finset.mem_singleton_self p) (Steppable.hole p Γ)⟩)
    | Or.inr (Or.inl ⟨M', lbl, hStep⟩) =>
      have hStep' : ChoreoStep F D Γ (.ite p m mt me) lbl (.ite p M' mt me) := by
        cases hStep with
        | com p' q ctx M1 M2 hRed hPStep hQStep =>
          exact ChoreoStep.com p' q (EvalCtx.frame (Frame.ite p mt me) ctx) M1 M2 hRed (Steppable.frame p' Γ (Frame.ite p mt me) ctx hPStep) (Steppable.frame q Γ (Frame.ite p mt me) ctx hQStep)
        | sel p' q l ctx M1 M2 hRed hPStep hQStep =>
          exact ChoreoStep.sel p' q l (EvalCtx.frame (Frame.ite p mt me) ctx) M1 M2 hRed (Steppable.frame p' Γ (Frame.ite p mt me) ctx hPStep) (Steppable.frame q Γ (Frame.ite p mt me) ctx hQStep)
        | tau p' ps ctx M1 M2 hRed hP hPStep =>
          exact ChoreoStep.tau p' ps (EvalCtx.frame (Frame.ite p mt me) ctx) M1 M2 hRed hP (Steppable.frame p' Γ (Frame.ite p mt me) ctx hPStep)
        | tau_norm p' ctx M1 M2 hRed =>
          exact ChoreoStep.tau_norm p' (EvalCtx.frame (Frame.ite p mt me) ctx) M1 M2 hRed -- (Steppable.frame p' Γ (Frame.ite p mt me) ctx hPStep) hPn
      exact Or.inr (Or.inl ⟨.ite p M' mt me, lbl, hStep'⟩)
    | Or.inr (Or.inr ⟨ctx, eff, v, hEffIn, hSteppable, hUnbound, hDecomp⟩) =>
      have hSteppable' : SteppableAll eff.params Γ (EvalCtx.frame (Frame.ite p mt me) ctx) := by
        simp [SteppableAll]
        intro p' hp'
        exact Steppable.frame p' Γ (Frame.ite p mt me) ctx (hSteppable p' hp')
      have hDecomp' : (EvalCtx.frame (Frame.ite p mt me) ctx).fill (.raise eff v) = .ite p m mt me := by
        simp [EvalCtx.fill, Frame.fill]
        rw [hDecomp]
      exact Or.inr (Or.inr ⟨_, eff, v, hEffIn, hSteppable', hUnbound, hDecomp'⟩)
  | letIn Θ Γ t1 t2 m1 m2 ē ht hm1 hm2 ihm1 ihm2 =>
    match ihm1 hΓ with
    | Or.inl ⟨v, hVal⟩ =>
      rw [hVal] at hm1
      have hP : ∃p, p ∈ pnVal Γ v := lem_pnVal_nonempty (hWFF := hWFF) (hWFD := hWFD) (lem_val_EffectFree F D _ _ _ _ _ hm1)
      rcases hP with ⟨p, hp⟩
      rw [hVal]
      exact Or.inr (Or.inl ⟨_, .tau, ChoreoStep.tau p _ EvalCtx.nil _ _ (ChoreoRed.letVal t1 v m2) hp (Steppable.hole p Γ)⟩)
    | Or.inr (Or.inl ⟨M', lbl, hStep⟩) =>
      have hStep' : ChoreoStep F D Γ (Choreo.letIn t1 m1 m2) lbl (Choreo.letIn t1 M' m2) := by
        cases hStep with
        | com p q ctx M1 M2 hRed hPStep hQStep =>
          exact ChoreoStep.com p q (EvalCtx.frame (Frame.letL t1 m2) ctx) M1 M2 hRed (Steppable.frame p Γ (Frame.letL t1 m2) ctx hPStep) (Steppable.frame q Γ (Frame.letL t1 m2) ctx hQStep)
        | sel p q l ctx M1 M2 hRed hPStep hQStep =>
          exact ChoreoStep.sel p q l (EvalCtx.frame (Frame.letL t1 m2) ctx) M1 M2 hRed (Steppable.frame p Γ (Frame.letL t1 m2) ctx hPStep) (Steppable.frame q Γ (Frame.letL t1 m2) ctx hQStep)
        | tau p ps ctx M1 M2 hRed hP hPStep =>
          exact ChoreoStep.tau p ps (EvalCtx.frame (Frame.letL t1 m2) ctx) M1 M2 hRed hP (Steppable.frame p Γ (Frame.letL t1 m2) ctx hPStep)
        | tau_norm p ctx M1 M2 hRed =>
          exact ChoreoStep.tau_norm p (EvalCtx.frame (Frame.letL t1 m2) ctx) M1 M2 hRed -- (Steppable.frame p Γ (Frame.letL t1 m2) ctx hPStep) hPn
      exact Or.inr (Or.inl ⟨.letIn t1 M' m2, lbl, hStep'⟩)
    | Or.inr (Or.inr ⟨ctx, eff, v, hEffIn, hSteppable, hUnbound, hDecomp⟩) =>
      have hSteppable' : SteppableAll eff.params Γ (EvalCtx.frame (Frame.letL t1 m2) ctx) := by
        simp [SteppableAll]
        intro p hp
        exact Steppable.frame p Γ (Frame.letL t1 m2) ctx (hSteppable p hp)
      have hDecomp' : (EvalCtx.frame (Frame.letL t1 m2) ctx).fill (.raise eff v) = Choreo.letIn t1 m1 m2 := by
        simp [EvalCtx.fill, Frame.fill]
        rw [hDecomp]
      exact Or.inr (Or.inr ⟨_, eff, v, hEffIn, hSteppable', hUnbound, hDecomp'⟩)
  | call Θ Γ f ps qs t ē body hDef hLen hNodup hPs =>
    -- TODO: show ps is non-empty, and replace f with p ∈ ps
    have hP : ∃p, p ∈ ps := by
      simp [WFProcDefs] at hWFD
      rcases hWFD.2 _ hDef with ⟨hNotEmpty, _⟩
      have hQsNE : qs ≠ [] := by intro h; simp [h] at hNotEmpty
      have hPsNE : ps ≠ [] := by intro h; simp [h] at hLen; exact hQsNE (List.eq_nil_of_length_eq_zero hLen.symm)
      exact ⟨ps.head hPsNE, List.head_mem hPsNE⟩
    rcases hP with ⟨p, hp⟩
    exact Or.inr (Or.inl ⟨_, .tau, ChoreoStep.tau p ps.toFinset EvalCtx.nil _ _ (ChoreoRed.def_ f ps qs t ē body hDef hLen hNodup) (List.mem_toFinset.mpr hp) (Steppable.hole p Γ)⟩)
  | handle Θ Γ m h t ē qs rs sig
      hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn hEff hRet hm _ _ _ ihm=>
    match ihm hΓ with
    | Or.inl ⟨v, hVal⟩ =>
      rw [hVal] at hm
      have hP : ∃p, p ∈ h.eff.params := by
        rw [←hSigPs] at hLen
        simp [WFEffSigs] at hWFF
        rcases hWFF.2 _ hSig with ⟨_, hArgType, _⟩
        have hSigPsNE : sig.params ≠ [] := by
          rcases lem_pnTy_nonempty sig.argType with ⟨p, hp⟩
          have h' := hArgType hp
          intro h
          simp [h] at h'
        have hEffPsNE : h.eff.params ≠ [] := by
          intro h
          simp [h] at hLen
          exact hSigPsNE (List.eq_nil_of_length_eq_zero hLen.symm)
        exact ⟨h.eff.params.head hEffPsNE, List.head_mem hEffPsNE⟩
      rcases hP with ⟨p, hp⟩
      rw [hVal]
      exact Or.inr (Or.inl ⟨_, .tau, ChoreoStep.tau p _ EvalCtx.nil _ _ (ChoreoRed.return_ h v) (List.mem_toFinset.mpr hp) (Steppable.hole p Γ)⟩)
    | Or.inr (Or.inl ⟨M', lbl, hStep⟩) =>
      have hStep' : ChoreoStep F D Γ (m.handle h) lbl (M'.handle h) := by
        cases hStep with
        | com p q ctx M1 M2 hRed hPStep hQStep =>
          exact ChoreoStep.com p q (EvalCtx.frame (Frame.handle h) ctx) M1 M2 hRed (Steppable.frame p Γ (Frame.handle h) ctx hPStep) (Steppable.frame q Γ (Frame.handle h) ctx hQStep)
        | sel p q l ctx M1 M2 hRed hPStep hQStep =>
          exact ChoreoStep.sel p q l (EvalCtx.frame (Frame.handle h) ctx) M1 M2 hRed (Steppable.frame p Γ (Frame.handle h) ctx hPStep) (Steppable.frame q Γ (Frame.handle h) ctx hQStep)
        | tau p ps ctx M1 M2 hRed hP hPStep =>
          exact ChoreoStep.tau p ps (EvalCtx.frame (Frame.handle h) ctx) M1 M2 hRed hP (Steppable.frame p Γ (Frame.handle h) ctx hPStep)
        | tau_norm p ctx M1 M2 hRed =>
          exact ChoreoStep.tau_norm p (EvalCtx.frame (Frame.handle h) ctx) M1 M2 hRed
      exact Or.inr (Or.inl ⟨M'.handle h, lbl, hStep'⟩)
    | Or.inr (Or.inr ⟨ctx, eff, v, hEffIn, hSteppable, hUnbound, hDecomp⟩) =>
      by_cases hEffInHandler : eff = h.eff
      · -- The effect is handled by this handler, so it can take a step by the return_ rule.
        have hP : ∃p, p ∈ eff.params := by
          rcases lem_pnChoreo_nonempty (hWFF := hWFF) (hWFD := hWFD) hm with ⟨p, hp⟩
          have hPn := lem_pn_in_pctx hWFF hWFD hm
          simp [hEffInHandler]
          exact ⟨p, List.mem_toFinset.mp (hPn.1 hp)⟩
        rcases hP with ⟨p, hp⟩
        rw [hEffInHandler] at hUnbound hSteppable hp
        rw [←hDecomp, hEffInHandler]
        exact Or.inr (Or.inl ⟨_, .tau, ChoreoStep.tau p h.eff.params.toFinset EvalCtx.nil _ _ (ChoreoRed.handle sig ctx h v hSteppable hSig hName hUnbound) (List.mem_toFinset.mpr hp) (Steppable.hole p Γ)⟩)
      · have hSteppable' : SteppableAll eff.params Γ (EvalCtx.frame (Frame.handle h) ctx) := by
          simp [SteppableAll]
          intro p hp
          exact Steppable.frame p Γ (Frame.handle h) ctx (hSteppable p hp)
        have hDecomp' : (EvalCtx.frame (Frame.handle h) ctx).fill (.raise eff v) = Choreo.handle m h := by
          simp [EvalCtx.fill, Frame.fill]
          rw [hDecomp]
        exact Or.inr (Or.inr ⟨_, eff, v, (by simp [hEffInHandler] at hEffIn; exact hEffIn), hSteppable', (by simp [EvalCtx.boundHandlers, hUnbound, hEffInHandler]), hDecomp'⟩)
  | sub Θ Γ m t1 t2 ē1 ē2 hInner hTySub hEffSub ih =>
    match ih hΓ with
    | Or.inl ⟨v, hVal⟩ => exact Or.inl ⟨v, hVal⟩
    | Or.inr (Or.inl ⟨M', lbl, hStep⟩) => exact Or.inr (Or.inl ⟨M', lbl, hStep⟩)
    | Or.inr (Or.inr ⟨ctx, eff, v, hEffIn, hSteppable, hUnbound, hDecomp⟩) =>
      exact Or.inr (Or.inr ⟨ctx, eff, v, hEffSub.2.1 hEffIn, hSteppable, hUnbound, hDecomp⟩)


-- thm_progress (Progress)
-- If θ ; [] ⊢ M : τ | [], then either M is a value or M steps.
/-- Main Choreo-level progress theorem, no ambient effects (`ē = []`):
a well-typed closed choreography is either a value or can take a
`ChoreoStep`. Specializes `lem_progressEff` by ruling out the stuck-raise
case, which is impossible when `ē = []`. -/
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


-- Helpers for other proofs --

-- ─── pnTy_inner: inner return-type process names ─────────────────────────────
--
-- A3': TySub preserves pnTy_inner exactly (equality, not just inclusion),
-- because TySub on baseat is reflexive and TySub on arrow is covariant in the
-- return type.
theorem TySub_pnTy_inner {Θ : PCtx} {t t' : Ty} (h : TySub Θ t t') : pnTy_inner t = pnTy_inner t' := by
  induction h with
  | baseat α p => rfl
  | arrow t1 t1' t2 t2' ps ps' e1 e2 _ _ _ _ _ _ _ iho =>
    simp only [pnTy_inner]; exact iho

-- A2: pnTy_inner t ⊆ pnTy t.
theorem pnTy_inner_sub_pnTy (t : Ty) : pnTy_inner t ⊆ pnTy t := by
  induction t with
  | baseat α p => simp [pnTy_inner, pnTy]
  | arrow t1 ps ē t2 _ ih2 =>
    simp only [pnTy_inner, pnTy]
    exact Finset.Subset.trans ih2
      (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)

-- C1: pnTy_inner t ⊆ pnChoreo Γ M whenever Θ ; Γ ⊢ M : t | ē.
-- Key: pnTy_inner strips arrow wrappers, so the abs case works even though
-- the ps/ē annotations of the arrow type need not appear in the body.
theorem lem_pnTy_inner_sub_pnChoreo
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (M : Choreo) (t : Ty) (ē : List Effect)
    (hM : TypedC F D Θ Γ M t ē) :
    pnTy_inner t ⊆ pnChoreo Γ M := by
  -- pn-tight: a corollary of lem_pnTy_sub_pnChoreo.
  exact (pnTy_inner_sub_pnTy t).trans (lem_pnTy_sub_pnChoreo hWFF hWFD hM)

-- C2: If Θ ; Γ ⊢ M : baseat α p | ē then p ∈ pnChoreo Γ M.
theorem lem_baseat_pname_in_pnChoreo
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (M : Choreo) (α : BaseTy) (p : PName) (ē : List Effect)
    (hM : TypedC F D Θ Γ M (.baseat α p) ē) :
    p ∈ pnChoreo Γ M := by
  have h := lem_pnTy_inner_sub_pnChoreo F D hWFF hWFD Θ Γ M (.baseat α p) ē hM
  simp only [pnTy_inner] at h
  exact Finset.singleton_subset_iff.mp h

-- ─── pnTy_dom: mirror of pnTy_inner for domain (contravariant) positions ─────
--
-- pnTy_inner (above) tracks the covariant/final-result part of a type.
-- pnTy_dom is its mirror image: it collects the pn of *every* domain along the
-- currying spine, i.e. every contravariant position. Together with
-- pnTy_inner_sub_pnChoreo this shows that the only part of pnTy T that can
-- "outrun" pnChoreo Γ M is the decorative `ps` annotation directly on T itself
-- (subtyping can freely widen that), not any domain or the innermost base type.

-- D1: pnTy_dom t ⊆ pnTy t.
theorem pnTy_dom_sub_pnTy (t : Ty) : pnTy_dom t ⊆ pnTy t := by
  induction t with
  | baseat α p => simp [pnTy_dom]
  | arrow t1 ps ē t2 _ ih2 =>
    simp only [pnTy_dom, pnTy]
    apply Finset.union_subset
    · exact Finset.Subset.trans
        (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
        Finset.subset_union_left
    · exact Finset.Subset.trans ih2
        (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)

-- D2: TySub is antitone on pnTy_dom — widening a type (t <: t') can only shrink
-- the domain-positions pn, dually to how TySub_pnTy_inner keeps the covariant
-- inner type fixed and lem_pn_subset_ty_sub grows the whole-type pn.
theorem lem_pnTy_dom_antitone {Θ : PCtx} {t t' : Ty} (h : TySub Θ t t') :
    pnTy_dom t' ⊆ pnTy_dom t := by
  induction h with
  | baseat α p _ => simp [pnTy_dom]
  | arrow t1 t1' t2 t2' ps ps' e1 e2 h12 h12' hps hTheta he _ ih12 ih12' =>
    simp only [pnTy_dom]
    exact Finset.union_subset
      (Finset.Subset.trans (lem_pn_subset_ty_sub t2 t1 h12) Finset.subset_union_left)
      (Finset.Subset.trans ih12' Finset.subset_union_right)

-- D3: pnTy_dom t ⊆ pnChoreo Γ M whenever Θ ; Γ ⊢ M : t | ē.
-- Mirror of lem_pnTy_inner_sub_pnChoreo, using antitonicity in the `sub` case
-- instead of the equality TySub_pnTy_inner.
theorem lem_pnTy_dom_sub_pnChoreo
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (M : Choreo) (t : Ty) (ē : List Effect)
    (hM : TypedC F D Θ Γ M t ē) :
    pnTy_dom t ⊆ pnChoreo Γ M := by
  -- pn-tight: a corollary of lem_pnTy_sub_pnChoreo.
  exact (pnTy_dom_sub_pnTy t).trans (lem_pnTy_sub_pnChoreo hWFF hWFD hM)

-- Answer to: in a well-typed application (app M (val V)), can a process
-- mentioned by the argument V be absent from pnChoreo Γ M? No — every process
-- name in a value's pn is already accounted for by the function it is applied to.
theorem lem_pnVal_arg_sub_pnChoreo_fun
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (M : Choreo) (V : Val) (t t' : Ty) (ps : List PName) (ē₁ ē : List Effect)
    (hM : TypedC F D Θ Γ M (.arrow t ps ē₁ t') ē)
    (hV : TypedC F D Θ Γ (.val V) t ē) :
    pnVal Γ V ⊆ pnChoreo Γ M := by
  have hV' := lem_pn_subset_val F D hWFF hWFD Θ Γ V t ē hV
  have hDom : pnTy t ⊆ pnTy_dom (.arrow t ps ē₁ t') := by
    simp only [pnTy_dom]; exact Finset.subset_union_left
  have hM' := lem_pnTy_dom_sub_pnChoreo F D hWFF hWFD Θ Γ M _ ē hM
  exact Finset.Subset.trans hV' (Finset.Subset.trans hDom hM')

-- ─── Private helpers for D0 ──────────────────────────────────────────────────

-- Uniqueness of CEffSig by name (from WFEffSigs nodup constraint).
-- Needed for the raise case: two raise derivations for the same eff must use the same sig.
private theorem lem_effsig_unique_by_name
    (F : List CEffSig) (hNodup : (F.map (·.name)).Nodup)
    (s s' : CEffSig) (hs : s ∈ F) (hs' : s' ∈ F) (hname : s.name = s'.name) :
    s = s' := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_get.mp hs
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_get.mp hs'
  have hmap_eq : (F.map (·.name)).get ⟨i, by simp⟩ =
                 (F.map (·.name)).get ⟨j, by simp⟩ := by
    simp [List.getElem_map]; exact hname
  have hij : (⟨i, by simp⟩ : Fin (F.map (·.name)).length) = ⟨j, by simp⟩ :=
    hNodup.get_inj_iff.mp hmap_eq
  injection hij with h_coer
  exact congrArg F.get (Fin.ext h_coer)

-- Uniqueness of CProcDef by name (from WFProcDefs nodup constraint).
-- Needed for the call case: two call derivations for the same f must use the same def.
private theorem lem_procdef_unique_by_name
    (D : List CProcDef) (hNodup : (D.map (·.name)).Nodup)
    (d d' : CProcDef) (hd : d ∈ D) (hd' : d' ∈ D) (hname : d.name = d'.name) :
    d = d' := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_get.mp hd
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_get.mp hd'
  have hmap_eq : (D.map (·.name)).get ⟨i, by simp⟩ =
                 (D.map (·.name)).get ⟨j, by simp⟩ := by
    simp [List.getElem_map]; exact hname
  have hij : (⟨i, by simp⟩ : Fin (D.map (·.name)).length) = ⟨j, by simp⟩ :=
    hNodup.get_inj_iff.mp hmap_eq
  injection hij with h_coer
  exact congrArg D.get (Fin.ext h_coer)

-- pnTy_inner of a var-typed term equals pnTy_inner of the looked-up context type.
-- (The type may be wrapped in TySub layers by the sub rule.)
private theorem lem_pnTy_inner_of_var
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (x : Nat) (t0 t : Ty) (ē : List Effect)
    (hLookup : Γ[x]? = some t0)
    (hM : TypedC F D Θ Γ (.val (.var x)) t ē) :
    pnTy_inner t = pnTy_inner t0 := by
  generalize heq : (.val (.var x) : Choreo) = M at hM
  induction hM with
  | var _ _ _ t0' hLookup' _ =>
    simp only [Choreo.val.injEq, Val.var.injEq] at heq; subst heq
    simp only [hLookup'] at hLookup; exact congrArg pnTy_inner (Option.some.inj hLookup)
  | sub _ _ _ _ _ _ _ _ hTySub _ ih =>
    rw [← TySub_pnTy_inner hTySub]; exact ih hLookup heq
  | _ => simp at heq

-- pnTy_inner of a const-typed term is {p} (the constant's location).
private theorem lem_pnTy_inner_of_const
    (F : List CEffSig) (D : List CProcDef)
    (Θ : PCtx) (Γ : TyCtx) (c : Const) (p : PName) (t : Ty) (ē : List Effect)
    (hM : TypedC F D Θ Γ (.val (.const c p)) t ē) :
    pnTy_inner t = {p} := by
  generalize heq : (.val (.const c p) : Choreo) = M at hM
  induction hM with
  | const _ _ c' p' _ =>
    simp only [Choreo.val.injEq, Val.const.injEq] at heq
    obtain ⟨_, rfl⟩ := heq; simp [pnTy_inner]
  | sub _ _ _ _ _ _ _ _ hTySub _ ih =>
    rw [← TySub_pnTy_inner hTySub]; exact ih heq
  | _ => simp at heq

-- pnTy_inner of a call-typed term equals pnTy_inner of the canonical substPNamesTy result.
-- Uses WFProcDefs name uniqueness: both derivations must reference the same def.
private theorem lem_pnTy_inner_of_call
    (F : List CEffSig) (D : List CProcDef)
    (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (f : ProcName) (ps qs : List PName)
    (t_def : Ty) (ē_def : List Effect) (body : Choreo)
    (hDef : ⟨f, qs, t_def, ē_def, body⟩ ∈ D)
    (t' : Ty) (ē' : List Effect)
    (hM' : TypedC F D Θ Γ (.call f ps) t' ē') :
    pnTy_inner t' = pnTy_inner (substPNamesTy qs ps t_def) := by
  generalize heq : (.call f ps : Choreo) = M at hM'
  induction hM' with
  | call _ _ f' ps' qs' t_def' ē_def' body' hDef' _ _ _ =>
    simp only [Choreo.call.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
    have hSame := lem_procdef_unique_by_name D hWFD.1
      ⟨f, qs', t_def', ē_def', body'⟩ ⟨f, qs, t_def, ē_def, body⟩ hDef' hDef rfl
    simp only [CProcDef.mk.injEq] at hSame
    obtain ⟨_, rfl, rfl, _⟩ := hSame
    rfl
  | sub _ _ _ _ _ _ _ _ hTySub _ ih =>
    rw [← TySub_pnTy_inner hTySub]; exact ih heq
  | _ => simp at heq

-- D0: Two typing derivations for the same M under the same Γ yield equal pnTy_inner.
-- Proof: induction on the first derivation hM; for each constructor, use the appropriate
-- lem_inv_* to extract the matching structure from hM', then apply the IH.
theorem lem_pnTy_inner_unique
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) (hΓ : ∀ t ∈ Γ, TyEffNodup t)
    (hM  : TypedC F D Θ  Γ M t  ē )
    (hM' : TypedC F D Θ' Γ M t' ē') :
    pnTy_inner t = pnTy_inner t' := by
  induction hM generalizing Θ' t' ē' with
  -- ── Values ───────────────────────────────────────────────────────────────
  | var _ Γ x t0 hLookup _ =>
    -- t0 = Γ[x]; both derivations anchor to the same lookup.
    exact (lem_pnTy_inner_of_var F D Θ' Γ x t0 t' ē' hLookup hM').symm
  | const _ Γ c p _ =>
    -- Type is .baseat (constTy c) p; rigid under TySub.
    simp only [pnTy_inner]
    exact (lem_pnTy_inner_of_const F D Θ' Γ c p t' ē' hM').symm
  | com _ Γ p q _ _ _ =>
    -- Both derivations give .arrow (.baseat _ p) _ _ (.baseat _ q); pnTy_inner = {q}.
    obtain ⟨α', ps_c, ē_c, _, _, hτ'⟩ := lem_inv_com hM'
    subst hτ'; simp [pnTy_inner]
  | abs _ Γ t_arg t_ret ps_abs ē_abs body _ hNodup _ _ ihBody =>
    -- pnTy_inner (.arrow t_arg ps_abs ē_abs t_ret) = pnTy_inner t_ret.
    -- Invert hM' via lem_inv_lam to get the body typed under t_arg :: Γ;
    -- apply the IH for the body.
    obtain ⟨_, t'_la, _, _, hτ', _, _, _, hBodyB⟩ := lem_inv_lam hM'
    subst hτ'
    simp only [pnTy_inner]
    exact ihBody (by simp; exact ⟨hNodup, hΓ⟩) hBodyB
  | raise _ Γ sig eff v hSig hName _ _ _ _ _ =>
    -- Both derivations raise the same eff, so WFEffSigs uniqueness forces sig' = sig;
    -- the result type is then the same up to a TySub, which preserves pnTy_inner.
    obtain ⟨sig', hSig', hName', _, _, _, _, _, hT2Sub'⟩ :=
      lem_inv_raise F D hWFF Θ' Γ eff v t' ē' hM'
    have hSigEq := lem_effsig_unique_by_name F hWFF.1 sig' sig hSig' hSig (hName'.trans hName.symm)
    subst hSigEq
    exact TySub_pnTy_inner hT2Sub'
  -- ── Compound forms ───────────────────────────────────────────────────────
  | app _ Γ m1 _ t_arg t_ret ps_app ē₁ ē_app _ _ _ ihm1 _ =>
    -- pnTy_inner of m1's arrow type is pnTy_inner t_ret.
    -- lem_inv_app gives m1 : .arrow t_a ps_a ē' t'; apply IH to m1.
    obtain ⟨t_a, ps_a, _, hm1', _, _⟩ := lem_inv_app hWFF hWFD hΓ hM'
    have h := ihm1 hΓ hm1'
    simpa [pnTy_inner] using h
  | sel _ Γ p q l m t_sel ē_sel _ _ _ ihm =>
    -- pnTy_inner is unchanged by select; invert hM' and apply IH to m.
    obtain ⟨_, _, hm'⟩ := lem_inv_sel hM'
    exact ihm hΓ hm'
  | ite _ Γ _ m1 _ _ t_ite ē_ite _ _ _ _ _ ihm1 _ =>
    -- Both branches have the same type; use the then-branch IH.
    obtain ⟨_, _, hm1', _⟩ := lem_inv_ite hM'
    exact ihm1 hΓ hm1'
  | letIn _ Γ t1 _ _ m2 _ _ hm1 _ _ ihm2 =>
    -- m2 is typed under t1 :: Γ in both derivations; apply IH.
    obtain ⟨_, hWFt1, _, hm2'⟩ := lem_inv_letIn hWFF hWFD hΓ hM'
    exact ihm2 (by simp; exact ⟨hWFt1, hΓ⟩) hm2'
  | handle _ Γ m h t_hdl ē_hdl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihEffBody ihRetBody _ =>
    -- The outer type equals the retBody result type directly (no TySub in TypedC.handle).
    -- lem_inv_handle peels off sub layers; t_b is the retBody type before sub.
    obtain ⟨t_b, _, _, _, _, hSub_b, _, _, hWFtr, _, _, _, _, _, _, _, _, _, _, hEffB, hRetB, hm, _⟩ :=
      lem_inv_handle hWFF hWFD hΓ hM'
    rw [← TySub_pnTy_inner hSub_b]
    exact ihRetBody (by simp; exact ⟨hWFtr, hΓ⟩) hRetB
  | call _ Γ f ps qs t_def ē_def body hDef _ _ _ =>
    -- Both derivations reference the def with name f; WFProcDefs uniqueness forces the same def.
    exact (lem_pnTy_inner_of_call F D hWFD Θ' Γ f ps qs t_def ē_def body hDef t' ē' hM').symm
  -- ── Sub rule ─────────────────────────────────────────────────────────────
  | sub _ _ _ t_mid _ _ _ _ hTySub _ ihInner =>
    -- TySub preserves pnTy_inner (A3'), so reduce to the inner type.
    rw [← TySub_pnTy_inner hTySub]
    exact ihInner hΓ hM'

-- D1: If M can be typed as both baseat α p and baseat β q under the same Γ, then p = q.
theorem lem_baseat_participant_unique
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) (hΓ : ∀ t ∈ Γ, TyEffNodup t)
    (hM  : TypedC F D Θ  Γ M (.baseat α p) ē )
    (hM' : TypedC F D Θ' Γ M (.baseat β q) ē') :
    p = q := by
  have h := lem_pnTy_inner_unique hWFF hWFD hΓ hM hM'
  simp only [pnTy_inner] at h
  exact Finset.singleton_inj.mp h

lemma lem_EvalCtx_fill_pnChoreo:
    pnChoreo Γ (EvalCtx.fill ctx M) = pnChoreo (ctx.boundVariables ++ Γ) M ∪ ctx.pn Γ := by
  induction ctx generalizing Γ with
  | nil => simp [EvalCtx.fill, EvalCtx.pn, EvalCtx.boundVariables]
  | frame f rest ih =>
    cases f with
    -- | appL M2 =>
    --   simp [EvalCtx.fill, EvalCtx.pn, EvalCtx.boundVariables, Frame.fill, pnChoreo, Frame.pn, ih, EvalCtx.pn]
    --   nth_rewrite 2 [Finset.union_comm]
    --   rfl
    | appR V =>
      simp [EvalCtx.fill, EvalCtx.pn, EvalCtx.boundVariables, Frame.fill, pnChoreo, Frame.pn, ih, EvalCtx.pn]
      rw [←Finset.union_assoc]
      nth_rewrite 2 [Finset.union_comm]
      rw [Finset.union_assoc]
    | ite p M1 M2 =>
      simp [EvalCtx.fill, EvalCtx.pn, EvalCtx.boundVariables, Frame.fill, pnChoreo, Frame.pn, ih, EvalCtx.pn]
      nth_rewrite 2 [Finset.union_comm]
      rw [Finset.union_assoc]
    | letL t M2 =>
      simp [EvalCtx.fill, EvalCtx.pn, EvalCtx.boundVariables, Frame.fill, pnChoreo, Frame.pn, ih, EvalCtx.pn]
      rw [←Finset.union_assoc]
      nth_rewrite 2 [Finset.union_comm]
      nth_rewrite 3 [Finset.union_comm]
      rw [Finset.union_assoc]
    | handle h =>
      simp [EvalCtx.fill, EvalCtx.pn, EvalCtx.boundVariables, Frame.fill, pnChoreo, Frame.pn, ih, EvalCtx.pn]
      nth_rewrite 2 [Finset.union_comm]
      rfl
  | ans a rest ih =>
    cases a with
    | letA t M1 =>
      simp [EvalCtx.fill, EvalCtx.pn, EvalCtx.boundVariables, AnsCtx.fill, AnsCtx.binders, pnChoreo, AnsCtx.pn, ih, EvalCtx.pn]
      rw [←Finset.union_assoc]
      rw [←Finset.union_assoc]
      nth_rewrite 2 [Finset.union_comm]
      rw [Finset.union_assoc]
      rw [Finset.union_assoc]
    | selA p q l =>
      simp [EvalCtx.fill, EvalCtx.pn, EvalCtx.boundVariables, AnsCtx.fill, AnsCtx.binders, pnChoreo, AnsCtx.pn, ih, EvalCtx.pn]

-- A value typed at a base type `α@p` is either a constant located at `p`,
-- or a variable (whose type in Γ is `α@p`).  Generalises `lem_val_baseat_inv`
-- to an arbitrary term context and an arbitrary effect row.
theorem lem_val_baseat
    -- (F : List CEffSig) (D : List CProcDef)
    -- (Θ : PCtx) (Γ : TyCtx) (v : Val) (α : BaseTy) (p : PName) (ē : List Effect)
    (h : TypedC F D Θ Γ (.val v) (.baseat α p) ē) :
    (∃ c, v = .const c p) ∨ (∃ i, v = .var i) := by
  generalize hmv : (.val v : Choreo) = mv at h
  generalize hτ  : (Ty.baseat α p)   = τ  at h
  induction h generalizing v α p with
  | const _ _ c p' _ =>
    simp only [Choreo.val.injEq] at hmv
    simp only [Ty.baseat.injEq] at hτ
    exact Or.inl ⟨c, hmv ▸ hτ.2 ▸ rfl⟩
  | var _ _ x _ _ _ =>
    simp only [Choreo.val.injEq] at hmv
    exact Or.inr ⟨x, hmv⟩
  | com _ _ _ _ _ _ _ | abs _ _ _ _ _ _ _ _ _ =>
    simp at hτ
  | raise _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases hmv
  | sub _ _ _ _ _ _ _ hInner hTySub hEffSub ih =>
    subst hτ
    cases hTySub with
    | baseat => exact ih hmv rfl
  | sel _ _ _ _ _ _ _ _ _ _ _ _ | app _ _ _ _ _ _ _ _ _ _ _ _
  | ite _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ | letIn _ _ _ _ _ _ _ _ _ _ _ _
  | call _ _ _ _ _ _ _ _ _ _ _ _ | handle _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    cases hmv

-- ─── Sharp effect erasure: erase from the row only, keeping the type ─────────
--
-- `lem_effectErase_strong` erases `eff` from the type as well as from the row,
-- so its users pay an extra `pnTy τ ⊊ eff.params` hypothesis to rewrite
-- `eraseEffTy eff τ` back to `τ` (`lem_typeEffectErase`).  That hypothesis is
-- not available where it matters (a handler whose body type has slack at a
-- participant absent from the body).
--
-- It is not needed.  `eff` can only occur in *covariant* positions of `τ`: a
-- contravariant position is a domain, and `lem_pnTy_dom_sub_pnChoreo` bounds
-- the domains by `pn(M) ⊊ eff.params`, so erasure is the identity there
-- (`lem_typeEffectErase`) and the erased type is a *subtype* of the original.
-- One `TypedC.sub` then recovers `τ`.

-- `eraseEffTy eff τ ≤ τ` whenever erasure leaves every domain of `τ` alone.
theorem lem_eraseEffTy_sub {Θ : PCtx} (eff : Effect) :
    ∀ (τ : Ty), pnTy_dom τ ⊆ eff.params.toFinset → pnTy_dom τ ≠ eff.params.toFinset →
      pnTy τ ⊆ Θ → TyEffNodup τ → TySub Θ (eraseEffTy eff τ) τ := by
  intro τ
  induction τ with
  | baseat α p =>
    intro _ _ hΘ _
    exact TySub.baseat α p (hΘ (by simp [pnTy]))
  | arrow t1 ps ē t2 _ ih2 =>
    intro hSub hNe hΘ hNd
    simp only [pnTy_dom] at hSub hNe
    have hΘ' := hΘ
    simp only [pnTy, Finset.union_subset_iff] at hΘ'
    obtain ⟨⟨⟨hPs, hPn1⟩, hPn2⟩, hPnē⟩ := hΘ'
    obtain ⟨hNdē, hNd1, hNd2⟩ := hNd
    -- every subset of `pnTy_dom (arrow …)` sits strictly inside `eff.params`
    have hStrict : ∀ S : Finset PName, S ⊆ pnTy t1 ∪ pnTy_dom t2 →
        S ⊆ eff.params.toFinset ∧ S ≠ eff.params.toFinset := fun S hS =>
      ⟨Finset.Subset.trans hS hSub,
       fun hEq => hNe (Finset.Subset.antisymm hSub (hEq ▸ hS))⟩
    have hId1 : eraseEffTy eff t1 = t1 :=
      lem_typeEffectErase eff t1 (hStrict _ Finset.subset_union_left)
    have hdom2 := hStrict (pnTy_dom t2) Finset.subset_union_right
    have hEq := lem_pnTy_eraseEffTy_eq eff (Ty.arrow t1 ps ē t2)
    simp only [eraseEffTy] at hEq
    simp only [eraseEffTy]
    refine TySub.arrow _ _ _ _ _ _ _ _ ?_ (ih2 hdom2.1 hdom2.2 hPn2 hNd2) ?_ hΘ ?_ ?_
    · rw [hId1]; exact TySub.refl t1 hPn1 hNd1
    · exact le_of_eq hEq
    · exact ⟨hPnē, fun x hx => (List.mem_filter.mp hx).1, hNdē⟩
    · exact ge_of_eq hEq

-- The sharp version of `lem_effectErase_strong`: the type is unchanged.
theorem lem_effectErase_row
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) (hΓ : ∀ t ∈ Γ, TyEffNodup t)
    (hM : TypedC F D Θ Γ M τ ē)
    (hPn : pnChoreo Γ M ⊆ eff.params.toFinset ∧ pnChoreo Γ M ≠ eff.params.toFinset) :
    TypedC F D Θ Γ M τ (eraseEffRow eff ē) := by
  have hErased := lem_effectErase_strong hWFF hWFD hΓ hM hPn
  have hdom : pnTy_dom τ ⊆ pnChoreo Γ M :=
    lem_pnTy_dom_sub_pnChoreo F D hWFF hWFD Θ Γ M τ ē hM
  have hdomSub : pnTy_dom τ ⊆ eff.params.toFinset := Finset.Subset.trans hdom hPn.1
  have hdomNe : pnTy_dom τ ≠ eff.params.toFinset := fun hEq =>
    hPn.2 (Finset.Subset.antisymm hPn.1 (hEq ▸ hdom))
  obtain ⟨-, hPnτ, hPnē⟩ := lem_pn_in_pctx hWFF hWFD hM
  obtain ⟨hNdτ, hNdē⟩ := lem_well_typed_TyEffNodup_EffRowNodup hWFF hWFD hM hΓ
  exact TypedC.sub Θ Γ M _ τ _ _ hErased
    (lem_eraseEffTy_sub eff τ hdomSub hdomNe hPnτ hNdτ)
    ⟨Finset.Subset.trans (lem_pnEffRow_eraseEffRow_subset eff ē) hPnē,
     List.Subset.refl _, lem_EffRowNodup_eraseEffRow eff hNdē⟩

-- lem_preservationSmall (Small Step Preservation)
-- If Θ ; Γ ⊢ M : τ | ē  and  F D ⊢ M ↦^lbl M',
-- then Θ ; Γ ⊢ M' : τ | ē.
-- Proof: By induction on the typing derivation hM, so that the sub case gets a usable IH.
/-- Preservation for a single unlabeled `ChoreoRed` step (no evaluation
context involved yet): typing is preserved across the step. -/
theorem lem_preservationSmall
    (F : List CEffSig) (D : List CProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) (hΓ : ∀ t ∈ Γ, TyEffNodup t)
    (M M' : Choreo) (lbl : CLabel)
    (hM  : TypedC F D Θ Γ M τ ē)
    (hRed : ChoreoRed F D Γ M lbl M') :
    TypedC F D Θ Γ M' τ ē := by
  revert M' lbl hRed
  induction hM with
  | sub Θ Γ m t t' ē1 ē2 hInner hTySub hEffSub ih =>
    -- KEY CASE: The IH on hInner gives
    --   ih : ∀ M' lbl, ChoreoRed D Γ m lbl M' → TypedC F D Θ Γ M' t ē1
    -- Apply it and wrap with TypedC.sub.
    intro M' lbl hRed
    exact TypedC.sub Θ Γ M' t t' ē1 ē2 (ih hΓ M' lbl hRed) hTySub hEffSub
  -- ── Generalize helper macro ───────────────────────────────────────────────────
  -- To case-split on hRed when M is a concrete term, we generalize M to a free
  -- variable M_gen, record the equation h : concrete_M = M_gen, intro hRed, then
  -- cases hRed works because M_gen is free. In each branch M_gen is substituted
  -- with the constructor's LHS, turning h into a contradiction or equality.
  --
  -- For commute: h : concrete_M = f.fill (a.fill m). Cases on f; each branch
  -- makes f.fill concrete (.app/.ite/.letIn/.handle), and simp_all [Frame.fill]
  -- closes impossible branches.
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
  | const Θ Γ c p hpΘ =>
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
  | raise Θ Γ sig eff v hSig hName hLen hNodup hPs hV ihV =>
    generalize h : Choreo.raise eff v = M_gen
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
  -- commute with f = .appL or .appR is possible
  | app Θ Γ v1 m2 t t' ps ē₁ ē hm1 hē₁ hm2 ihm1 ihm2 =>
    generalize h : Choreo.app v1 m2 = M_gen
    intro M' lbl hRed
    cases hRed with
    | app ty body m' =>
      simp only [Choreo.app.injEq] at h
      have hm1_eq := h.1; have hm2_eq := h.2
      subst hm1_eq; subst hm2_eq
      -- hm1 : TypedC ... (.val (.lam ty body)) (.arrow t ps ē t') ē
      -- lem_inv_lam gives: TySub t ty, body typed under ty :: Γ at t' | ē
      obtain ⟨t_a, t'_a, ps_a, ē_a, hτ, hNdTy, hPn, hSub, hBody⟩ :=
        lem_inv_lam hm1
      simp only [Ty.arrow.injEq] at hτ
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hτ
      -- Now: hSub : TySub t ty, hBody : TypedC ... (ty :: Γ) body t' ē
      -- subst hm2_eq substituted m' := m2, so use m2 here
      have hPn' : pnTy ty ⊆ Θ ∧ pnEffRow ē ⊆ Θ:= by
        have hPnChoreoM1 := (lem_pn_in_pctx hWFF hWFD hm1).1
        have hPnEffM1 := (lem_pn_in_pctx hWFF hWFD hm1).2.2
        simp [pnChoreo, pnVal] at hPnChoreoM1
        exact ⟨Finset.Subset.trans (Finset.subset_union_left) hPnChoreoM1, hPnEffM1⟩
      have hWFm2 := lem_well_typed_TyEffNodup_EffRowNodup hWFF hWFD hm2 hΓ
      have hm2' := TypedC.sub Θ Γ m2 t ty ē ē hm2 hSub ⟨hPn'.2, List.Subset.refl _, hWFm2.2⟩
      -- pn-tight: the body is typed at the function's latent row ē₁ ⊆ ē; widen it here.
      have hBodyΘ := lem_pctx_extend F D _ _ _ _ _ _ hBody hPn
      have hWFbody := lem_well_typed_TyEffNodup_EffRowNodup hWFF hWFD hBodyΘ
        (by intro x hx; simp at hx; rcases hx with rfl | hx; exact hNdTy; exact hΓ x hx)
      have hBody' := TypedC.sub _ _ _ t' t' ē₁ ē hBodyΘ
        (TySub.refl t' (lem_pn_in_pctx hWFF hWFD hBodyΘ).2.1 hWFbody.1)
        ⟨hPn'.2, hē₁, hWFm2.2⟩
      exact TypedC.letIn Θ Γ ty t' m2 body ē hPn'.1 hm2' hBody'
    | com p q c =>
      -- h : .app m1 m2 = .app (.val (.com p q)) (.val (.const c p))
      -- Reduction: (.app (.val (.com p q)) (.val (.const c p))) → (.val (.const c q))
      simp only [Choreo.app.injEq] at h
      have hm1_eq := h.1; have hm2_eq := h.2
      subst hm1_eq; subst hm2_eq
      -- hm1 : TypedC ... (.val (.com p q)) (.arrow t ps ē t') ē
      -- lem_inv_com gives: t = .baseat α p, t' = .baseat α q, q ∈ Θ
      obtain ⟨α, ps_c, ē_c, hpΘ, hqΘ, hτ⟩ :=
        lem_inv_com hm1
      simp only [Ty.arrow.injEq] at hτ
      obtain ⟨ht, _, _, ht'⟩ := hτ
      -- ht : t = .baseat α p; ht' : t' = .baseat α q; goal is TypedC ... (.val (.const c q)) t' ē
      subst ht'
      subst ht
      have hm1Pn := lem_pn_in_pctx hWFF hWFD hm1
      have hWF := lem_well_typed_TyEffNodup_EffRowNodup hWFF hWFD hm1 hΓ
      simp [pnTy] at hm1Pn
      have hα_eq : constTy c = α :=
        (lem_val_const_basety F D Θ Γ c p α ē hm2).symm
      exact TypedC.sub Θ Γ _ (.baseat (constTy c) q) (.baseat α q) [] ē
        (TypedC.const Θ Γ c q hqΘ)
        (hα_eq ▸ TySub.baseat (constTy c) q hqΘ)
        ⟨hm1Pn.2.2, List.nil_subset _, hWF.2⟩
    | commute f a m' _ =>
      cases f with
      -- | appL _ =>
      --   -- .app (a.fill m') m2_f -> a.fill (.app m' m2_f)
      --   obtain ⟨rfl⟩ := h
      --   cases a with
      --   | letA t_a m2_a =>
      --     -- .app (letIn t_a m2_a m') m2 -> letIn t_a m2_a (.app m' m2)
      --     simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill]
      --     obtain ⟨ht_a, _, hm_a, hm'⟩ := lem_inv_letIn hWFF hWFD hΓ hm1
      --     have hApp := TypedC.app Θ (t_a :: Γ) m' (shiftChoreo 0 1 m2) t t' ps ē hm' (lem_weakening_choreo F D Θ Γ [t_a] m2 t ē hm2)
      --     exact TypedC.letIn Θ Γ t_a t' m2_a (.app m' (shiftChoreo 0 1 m2)) ē ht_a hm_a hApp
      --   | selA p q l =>
      --     -- .app (selA p q l m') m2 -> selA p q l (.app m' m2)
      --     simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill, shiftChoreo_zero]
      --     obtain ⟨hp, hq, hm'⟩ := lem_inv_sel hm1
      --     have hApp := TypedC.app Θ Γ m' m2 t t' ps ē hm' hm2
      --     exact TypedC.sel Θ Γ _ _ _ _ _ _ hp hq hApp
      | appR v  =>
        obtain ⟨rfl⟩ := h
        -- .app (val v) (a.fill m') -> a.fill (.app (val v) m')
        cases a with
        | letA t_a m2_a =>
          -- .app (val v) (letIn t_a m2_a m') -> letIn t_a m2_a (.app (val v) m')
          simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill]
          obtain ⟨ht_a, _, hm_a, hm'⟩ := lem_inv_letIn hWFF hWFD hΓ hm2
          have hApp := TypedC.app Θ (t_a :: Γ) (shiftVal 0 1 v1) m' t t' ps ē₁ ē (lem_weakening_val F D Θ Γ [t_a] v1 (t.arrow ps ē₁ t') ē hm1) hē₁ hm'
          exact TypedC.letIn Θ Γ t_a t' m2_a (.app (shiftVal 0 1 v1) m') ē ht_a hm_a hApp
        | selA p q l =>
          -- .app (val v) (selA p q l m') -> selA p q l (.app (val v) m')
          simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill, shiftVal_zero]
          obtain ⟨hp, hq, hm'⟩ := lem_inv_sel hm2
          exact TypedC.sel Θ Γ _ _ _ _ _ _ hp hq (TypedC.app Θ Γ v1 m' t t' ps ē₁ ē hm1 hē₁ hm')
      | _ => simp_all [Frame.fill]
    | _ => simp_all
  -- ── ite case ─────────────────────────────────────────────────────────────────
  -- Applicable rules: ifTrue (→ mt), ifFalse (→ me), commute (with .ite frame).
  | ite Θ Γ m mt me p τ ē hp hm hmt hme ihm ihmt ihme =>
    generalize h : Choreo.ite p m mt me = M_gen
    intro M' lbl hRed
    cases hRed with
    | ifTrue p' mt' me' =>
      -- h : .ite p m mt me = .ite p' (.val (.const (.bool true) p')) mt' me'
      -- → p = p', mt = mt', M' = mt
      simp only [Choreo.ite.injEq] at h
      exact h.2.2.1 ▸ hmt
    | ifFalse p' mt' me' =>
      -- → p = p', me = me', M' = me
      simp only [Choreo.ite.injEq] at h
      exact h.2.2.2 ▸ hme
    | commute f a m' _ =>
      cases f with
      | ite p_f mt_f me_f =>
        -- .ite p_f (a.fill m') mt_f me_f -> a.fill (.ite p_f m' mt_f me_f)
        obtain ⟨rfl⟩ := h
        cases a with
        | letA t_a m2_a =>
          -- .ite p (letIn t_a m2_a m') mt me -> letIn t_a m2_a (.ite p m' mt me)
          simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill]
          obtain ⟨ht_a, _, hm_a, hm'⟩ := lem_inv_letIn hWFF hWFD hΓ hm
          have hIte := TypedC.ite Θ (t_a :: Γ) m' (shiftChoreo 0 1 mt) (shiftChoreo 0 1 me) p τ ē hp hm'
            (lem_weakening_choreo F D Θ Γ [t_a] mt τ ē hmt) (lem_weakening_choreo F D Θ Γ [t_a] me τ ē hme)
          exact TypedC.letIn Θ Γ t_a τ m2_a (Choreo.ite p m' (shiftChoreo 0 1 mt) (shiftChoreo 0 1 me)) ē ht_a hm_a hIte
        | selA p' q l =>
          -- .ite p (selA p' q l m') mt me -> selA p' q l (.ite p m' mt me)
          simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill, shiftChoreo_zero]
          obtain ⟨hp', hq, hm'⟩ := lem_inv_sel hm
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
      exact lem_varSub_choreo F D hWFF hWFD Θ Θ Γ m2 v t2 t1 ē hm2 (lem_val_EffectFree F D Θ Γ v t1 ē hm1)
    | commute f a m' _ =>
      cases f with
      | letL _ m2_f =>
        -- .letIn t1 (a.fill m') m2 -> a.fill (.letIn t1 m' m2)
        obtain ⟨rfl⟩ := h
        cases a with
        | letA t_a m2_a =>
          -- .letIn t1 (letIn t_a m2_a m') m2 -> letIn t_a m2_a (.letIn t1 m' m2)
          simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill]
          obtain ⟨ht_a, _, hm_a, hm'⟩ := lem_inv_letIn hWFF hWFD hΓ hm1
          have hLet := TypedC.letIn Θ (t_a :: Γ) t1 t2 m' (shiftChoreo 1 1 m2) ē ht
            hm' (lem_weakening_general F D Θ Γ [t_a] [t1] m2 t2 ē hm2)
          exact TypedC.letIn Θ Γ t_a t2 m2_a (.letIn t1 m' (shiftChoreo 1 1 m2)) ē ht_a hm_a hLet
        | selA p q l =>
          -- .letIn t1 (selA p q l m') m2 -> selA p q l (.letIn t1 m' m2)
          simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill, shiftChoreo_zero]
          obtain ⟨hp, hq, hm'⟩ := lem_inv_sel hm1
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

      -- Use call.injEq for f and ps; nodup names in D for the rest.
      have h_inj := List.inj_on_of_nodup_map hWFD.1 hDef hDef'
      have hDefEq : f = f' := by simp only [Choreo.call.injEq] at h; exact h.1
      have hPsEq : ps = ps' := by simp only [Choreo.call.injEq] at h; exact h.2
      have hRecEq := h_inj (by simp [hDefEq])
      have hQsEq : qs = qs' := congr_arg CProcDef.params hRecEq
      have hTEq : t = t' := congr_arg CProcDef.ty hRecEq
      have hEffRowEq : ē = ē' := congr_arg CProcDef.effs hRecEq
      have hBodyEq : body = body' := congr_arg CProcDef.body hRecEq
      subst hDefEq hPsEq hQsEq hTEq hEffRowEq hBodyEq

      have hProcSub := lem_procsub_in_choreo F D hWFF hWFD _ _ _ _ _ qs ps hLen hNodup (hWFD.2 _ hDef).2.1 (by simp) (hWFD.2 _ hDef).2.2.1
      simp at hProcSub
      have hImage : Finset.image (substPName qs ps) qs.toFinset = ps.toFinset := by
        have hQsNodup : qs.Nodup := (hWFD.2 _ hDef).2.1
        apply Finset.ext; intro x
        simp only [Finset.mem_image, List.mem_toFinset]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact lem_procsub_in_p qs ps a ha hLen
        · intro hx
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
          have hi' : i < qs.length := by omega
          exact ⟨qs[i]'hi', List.getElem_mem hi', by
            simp only [substPName]
            have hIdx : List.findIdx (fun x => x == qs[i]) qs = i := by
              have h := hQsNodup.idxOf_getElem i hi'
              unfold List.idxOf at h; exact h
            rw [hIdx]; grind⟩
      have hExtended := lem_pctx_extend F D _ Θ _ _ _ _ hProcSub (by rw [hImage]; exact hPs)
      exact lem_closed_typed_any_ctx Γ hExtended
    | commute f' a m' _ => cases f' <;> simp_all [Frame.fill]
    | _ => simp_all
  -- ── handle case ──────────────────────────────────────────────────────────────
  -- Applicable rules: handle (effect firing), return_ (return), commute (with .handle frame).
  | handle Θ Γ m h t ē qs rs sig
      hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn hEff hRet hm hTT ihm ihEff ihRet =>
    generalize hEq : Choreo.handle m h = M_gen
    intro M' lbl hRed
    cases hRed with
    | handle sig' ctx h_eff v hStep hSig' hSigName hNotBound =>
      simp only [Choreo.handle.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      obtain ⟨rfl, hk, hv'⟩ := lem_handle_continuation_typed hWFF hWFD hΓ hSig hName hSigPs
        hLen hNodup hT1 hTk hIn hTkPn hEff hRet hm hTT hSig' hSigName hStep
      have hSubv : TypedC F D Θ (h.contVarTy :: Γ) (substChoreo 1 v h.effBody) t ē :=
        lem_varSub_choreo_generalized F D hWFF hWFD Θ Θ [h.contVarTy] Γ _ _ _ _ _ _
          (lem_pctx_extend F D _ _ _ _ _ _ hEff hTkPn) hv'
      exact lem_varSub_choreo F D hWFF hWFD Θ Θ Γ _ _ t _ ē hSubv hk

    | return_ h_ret v =>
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
      have h' := lem_varSub_choreo F D hWFF hWFD (pnTy h.contVarTy) _ Γ h.retBody v t h.retVarTy ē hRet (lem_val_EffectFree F D _ _ _ _ _ hm)
      exact lem_pctx_extend F D _ _ _ _ _ _ h' hTkPn
    | retEarly h_e m_e hCond =>
      -- (return-early): the handler is inert, so it becomes a `let`
      simp only [Choreo.handle.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      have hmPn := lem_pn_in_pctx hWFF hWFD hm
      have hNeq : pnChoreo Γ m ≠ h.eff.params.toFinset := by
        intro heq; exact hCond (heq ▸ Finset.Subset.refl _)
      have hErased := lem_effectErase_row hWFF hWFD hΓ hm ⟨hmPn.1, hNeq⟩
      have hEffPn : pnEffRow ē ⊆ h.eff.params.toFinset := by
        intro p hp
        apply hmPn.2.2
        rw [pnEffRow_mem_iff] at hp ⊢
        obtain ⟨e', he', hpe'⟩ := hp
        exact ⟨e', List.mem_cons_of_mem _ he', hpe'⟩
      have hEraseSubē : eraseEffRow h.eff (h.eff :: ē) ⊆ ē := by
        intro x hx
        unfold eraseEffRow at hx
        rw [List.mem_filter, List.mem_cons, decide_eq_true_eq, ne_eq] at hx
        exact hx.1.resolve_left hx.2
      have hWFm := lem_well_typed_TyEffNodup_EffRowNodup hWFF hWFD hm hΓ
      simp only [EffRowNodup, List.mem_cons] at hWFm
      have hmRow : TypedC F D h.eff.params.toFinset Γ m h.retVarTy ē :=
        TypedC.sub _ _ _ _ _ _ _ hErased (TySub.refl _ hmPn.2.1 hWFm.1)
          ⟨hEffPn, hEraseSubē, fun e he => hWFm.2 e (Or.inr he)⟩
      have hΘsub : h.eff.params.toFinset ⊆ Θ := Finset.Subset.trans hIn hTkPn
      exact TypedC.letIn Θ Γ h.retVarTy t m h.retBody ē
        (Finset.Subset.trans hmPn.2.1 hΘsub)
        (lem_pctx_extend F D _ _ _ _ _ _ hmRow hΘsub)
        (lem_pctx_extend F D _ _ _ _ _ _ hRet hTkPn)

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
          obtain ⟨ht_a, _, hm_a, hm'⟩ := lem_inv_letIn hWFF hWFD hΓ hm
          have hSameEff : h.eff = (shiftCHandler 0 1 h).eff := by cases h with | mk eff => simp [shiftCHandler, CHandler.eff]
          have hSameEffVarTy : h.effVarTy = (shiftCHandler 0 1 h).effVarTy := by cases h with | mk eff => simp [shiftCHandler, CHandler.effVarTy]
          have hSameContVarTy : h.contVarTy = (shiftCHandler 0 1 h).contVarTy := by cases h with | mk eff => simp [shiftCHandler, CHandler.contVarTy]
          have hSameRetVarTy : h.retVarTy = (shiftCHandler 0 1 h).retVarTy := by cases h with | mk eff retBody => simp [shiftCHandler, CHandler.retVarTy]

          have hEff' : TypedC F D (pnTy h.contVarTy) (h.contVarTy :: h.effVarTy :: t_a :: Γ) (shiftCHandler 0 1 h).effBody t ē := by
            have hEffBody : (shiftCHandler 0 1 h).effBody = (shiftChoreo 2 1 h.effBody) := by
              cases h with | mk eff effBody => simp [shiftCHandler, CHandler.effBody]
            rw [hEffBody]
            exact lem_weakening_general F D (pnTy h.contVarTy) Γ [t_a] [h.contVarTy, h.effVarTy] h.effBody t ē hEff

          have hRet' : TypedC F D (pnTy h.contVarTy) (h.retVarTy :: t_a :: Γ) (shiftCHandler 0 1 h).retBody t ē := by
            have hRetBody : (shiftCHandler 0 1 h).retBody = (shiftChoreo 1 1 h.retBody) := by
              cases h with | mk eff retBody => simp [shiftCHandler, CHandler.retBody]
            rw [hRetBody]
            exact lem_weakening_general F D (pnTy h.contVarTy) Γ [t_a] [h.retVarTy] h.retBody t ē hRet

          simp only [AnsCtx.blk] at hPnCommute
          have hm_a' : TypedC F D Θ Γ m2_a t_a ē := by
            have hM2aPn := lem_pn_in_pctx hWFF hWFD hm_a
            have hM2aNeq : pnChoreo Γ m2_a ≠ h.eff.params.toFinset := by
              intro heq; exact hPnCommute ⟨h, rfl, heq ▸ Finset.Subset.refl _⟩
            -- sharp erasure: only the row loses `h.eff`, the type is kept
            have hErased := lem_effectErase_row hWFF hWFD hΓ hm_a ⟨hM2aPn.1, hM2aNeq⟩
            have hEffPn : pnEffRow ē ⊆ h.eff.params.toFinset := by
              intro p hp
              apply hM2aPn.2.2
              rw [pnEffRow_mem_iff] at hp ⊢
              obtain ⟨e', he', hpe'⟩ := hp
              exact ⟨e', List.mem_cons_of_mem _ he', hpe'⟩
            have hEraseSubē : eraseEffRow h.eff (h.eff :: ē) ⊆ ē := by
              intro x hx
              unfold eraseEffRow at hx
              rw [List.mem_filter, List.mem_cons, decide_eq_true_eq, ne_eq] at hx
              exact hx.1.resolve_left hx.2
            have hWFm_a := lem_well_typed_TyEffNodup_EffRowNodup hWFF hWFD hm_a hΓ
            simp [EffRowNodup] at hWFm_a
            have hM2aEffRow : TypedC F D h.eff.params.toFinset Γ m2_a t_a ē :=
              TypedC.sub _ _ _ _ _ _ _ hErased (TySub.refl _ ht_a hWFm_a.1)
                ⟨hEffPn, hEraseSubē, hWFm_a.2.2⟩
            exact lem_pctx_extend F D _ Θ _ _ _ _ hM2aEffRow (Finset.Subset.trans hIn hTkPn)

          have hTT' : TkTight (t_a :: Γ) (shiftCHandler 0 1 h) := by
            simpa using TkTight.shift (Γ := Γ) (Δ := [t_a]) (Γ' := []) F D ∅ hTT
          rw [hSameEff] at hName hLen hNodup hT1 hTk hm'
          rw [hSameEffVarTy] at hT1 hEff'
          rw [hSameRetVarTy] at hRet' hm'
          rw [hSameContVarTy] at hTk hEff' hRet'
          have hHandle := TypedC.handle Θ (t_a :: Γ) m' (shiftCHandler 0 1 h) t ē qs rs sig
            hSig hName hSigPs hLen hNodup hT1 hTk (by rw [←hSameEff, ←hSameContVarTy]; exact hIn) (by rw [←hSameContVarTy]; exact hTkPn) hEff' hRet' hm' hTT'
            -- (lem_weakening_general F D Θ Γ [t'] t_a m2 t1 (h.eff :: ē) hm_a)
          exact TypedC.letIn (F := F) (D := D) Θ Γ t_a t m2_a (.handle m' (shiftCHandler 0 1 h)) ē (Finset.Subset.trans ht_a (Finset.Subset.trans hIn hTkPn)) hm_a' hHandle
        | selA p q l =>
          -- .handle (selA p q l m') h -> selA p q l (.handle m' h)
          simp [AnsCtx.fill, AnsCtx.binderCount, shiftFrame, Frame.fill, shiftCHandler_zero]
          -- simp [pnChoreo] at hPn
          obtain ⟨hp, hq, hm'⟩ := lem_inv_sel hm
          have hHandle := TypedC.handle Θ Γ m' h t ē qs rs sig
            hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn hEff hRet hm' hTT
          exact TypedC.sel Θ Γ _ _ _ _ _ _ ((Finset.Subset.trans hIn hTkPn) hp) ((Finset.Subset.trans hIn hTkPn) hq) hHandle
      | _ => simp_all [Frame.fill]
    | _ => simp_all

-- thm_preservation (Preservation)
-- If Θ ; Γ ⊢ M : τ | ē  and  F D ⊢ M --lbl--> M',
-- then Θ ; Γ ⊢ M' : τ | ē.
/-- Main Choreo-level subject reduction theorem: a `ChoreoStep` (a
`ChoreoRed` step taken under any steppable evaluation context, any label)
preserves the type and effect row. -/
theorem thm_preservation
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) (hΓ : ∀ t ∈ Γ, TyEffNodup t)
    (M M' : Choreo) (lbl : EvalLabel)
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
      obtain ⟨Θ', τ', ē', hCtx, hHole, hBv⟩ := lem_effectsToContexts hWFF hWFD hΓ hM
      have hWFTys : ∀ t ∈ ctx.boundVariables ++ Γ, TyEffNodup t := by
        intro t ht
        cases List.mem_append.mp ht with
        | inl hBound => exact hBv t hBound
        | inr hΓ' => exact hΓ _ hΓ'
      have hM2 := lem_preservationSmall F D hWFF hWFD hWFTys M1 M2 (.com p q) hHole hRed
      exact lem_contextSub hWFF hWFD hWFTys hCtx hM2
  | sel p q l =>
    cases hStep with
    | sel p q l ctx M1 M2 hRed =>
      obtain ⟨Θ', τ', ē', hCtx, hHole, hBv⟩ := lem_effectsToContexts hWFF hWFD hΓ hM
      have hWFTys : ∀ t ∈ ctx.boundVariables ++ Γ, TyEffNodup t := by
        intro t ht
        cases List.mem_append.mp ht with
        | inl hBound => exact hBv t hBound
        | inr hΓ' => exact hΓ _ hΓ'
      have hM2 := lem_preservationSmall F D hWFF hWFD hWFTys M1 M2 (.sel p q l) hHole hRed
      exact lem_contextSub hWFF hWFD hWFTys hCtx hM2
  | tau =>
    cases hStep with
    | tau p ps ctx M1 M2 hRed hP hPStep =>
      obtain ⟨Θ', τ', ē', hCtx, hHole, hBv⟩ := lem_effectsToContexts hWFF hWFD hΓ hM
      have hWFTys : ∀ t ∈ ctx.boundVariables ++ Γ, TyEffNodup t := by
        intro t ht
        cases List.mem_append.mp ht with
        | inl hBound => exact hBv t hBound
        | inr hΓ' => exact hΓ _ hΓ'
      have hM2 := lem_preservationSmall F D hWFF hWFD hWFTys M1 M2 (.parts ps) hHole hRed
      exact lem_contextSub hWFF hWFD hWFTys hCtx hM2
    | tau_norm p ctx M1 M2 hRed =>
      obtain ⟨Θ', τ', ē', hCtx, hHole, hBv⟩ := lem_effectsToContexts hWFF hWFD hΓ hM
      have hWFTys : ∀ t ∈ ctx.boundVariables ++ Γ, TyEffNodup t := by
        intro t ht
        cases List.mem_append.mp ht with
        | inl hBound => exact hBv t hBound
        | inr hΓ' => exact hΓ _ hΓ'
      have hM2 := lem_preservationSmall F D hWFF hWFD hWFTys M1 M2 (.norm) hHole hRed
      exact lem_contextSub hWFF hWFD hWFTys hCtx hM2

/-- Preservation for a notion of reduction under *any* evaluation context: typing
never needed the steppability premises of `ChoreoStep`. -/
theorem thm_preservation_red
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) (hΓ : ∀ t ∈ Γ, TyEffNodup t)
    (ctx : EvalCtx) {m m' : Choreo} {lbl : CLabel}
    (hM : TypedC F D Θ Γ (ctx.fill m) τ ē)
    (hRed : ChoreoRed F D (ctx.boundVariables ++ Γ) m lbl m') :
    TypedC F D Θ Γ (ctx.fill m') τ ē := by
  obtain ⟨Θ', τ', ē', hCtx, hHole, hBv⟩ := lem_effectsToContexts hWFF hWFD hΓ hM
  have hWFTys : ∀ t ∈ ctx.boundVariables ++ Γ, TyEffNodup t := by
    intro t ht
    cases List.mem_append.mp ht with
    | inl hBound => exact hBv t hBound
    | inr hΓ' => exact hΓ _ hΓ'
  have hM2 := lem_preservationSmall F D hWFF hWFD hWFTys m m' lbl hHole hRed
  exact lem_contextSub hWFF hWFD hWFTys hCtx hM2

/-- Any typing of `m` (in a well-formed context `G`) also types `m'`: what a hole
replacement needs for its context to stay typed.  A reduction gives it
(`HoleTyped.ofRed`); so does a re-annotation of a `let` (branch `global-tight`). -/
def HoleTyped (F : List CEffSig) (D : List CProcDef) (G : TyCtx) (m m' : Choreo) : Prop :=
  (∀ t ∈ G, TyEffNodup t) → ∀ {Θ' : PCtx} {τ' : Ty} {ē' : List Effect},
    TypedC F D Θ' G m τ' ē' → TypedC F D Θ' G m' τ' ē'

theorem HoleTyped.ofRed (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    {G : TyCtx} {m m' : Choreo} {lbl : CLabel} (hRed : ChoreoRed F D G m lbl m') :
    HoleTyped F D G m m' :=
  fun hG _ _ _ hT => lem_preservationSmall F D hWFF hWFD hG m m' lbl hT hRed

/-- `thm_preservation_red` for any typed hole replacement. -/
theorem fill_holeTyped
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) (hΓ : ∀ t ∈ Γ, TyEffNodup t)
    (ctx : EvalCtx) {m m' : Choreo}
    (hM : TypedC F D Θ Γ (ctx.fill m) τ ē)
    (hH : HoleTyped F D (ctx.boundVariables ++ Γ) m m') :
    TypedC F D Θ Γ (ctx.fill m') τ ē := by
  obtain ⟨Θ', τ', ē', hCtx, hHole, hBv⟩ := lem_effectsToContexts hWFF hWFD hΓ hM
  have hWFTys : ∀ t ∈ ctx.boundVariables ++ Γ, TyEffNodup t := by
    intro t ht
    cases List.mem_append.mp ht with
    | inl hBound => exact hBv t hBound
    | inr hΓ' => exact hΓ _ hΓ'
  exact lem_contextSub hWFF hWFD hWFTys hCtx (hH hWFTys hHole)

-- ─── Progress ────────────────────────────────────────────────────────────────


-- ─── The proposed `return` normalizing step preserves typing ────────────────
--
--   handle M with H  ↦  let x : H.retVarTy = M in H.retBody      (`.norm`)
--     when  ¬(H.eff.params ⊆ pn(M))
--
-- The side condition is `commute`'s, stated against `pn(M)` alone (no type
-- annotation): `THandle` types the body at `Θ = H.eff.params`, so it says
-- `pn(M) ⊊ H.eff.params`, which is exactly `lem_effectErase_row`'s hypothesis.
-- Dropping the handler is therefore sound: `M` cannot raise the handled effect,
-- so it can be re-typed without it.
theorem lem_handle_to_let_typed
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) (hΓ : ∀ t ∈ Γ, TyEffNodup t)
    (hM : TypedC F D Θ Γ (.handle m h) τ ē)
    (hNot : ¬(h.eff.params.toFinset ⊆ pnChoreo Γ m)) :
    TypedC F D Θ Γ (.letIn h.retVarTy m h.retBody) τ ē := by
  obtain ⟨t, ē₀, _, _, _, hTySub, hEffSub, -, hNdRet, -, -, -, -, -, -, -, -,
    hSubCont, hContΘ, -, hRetBody, hBody, -⟩ := lem_inv_handle hWFF hWFD hΓ hM
  obtain ⟨hPnM, hPnRetTy, -⟩ := lem_pn_in_pctx hWFF hWFD hBody
  -- `pn(M) ⊊ H.eff.params`
  have hStrict : pnChoreo Γ m ⊆ h.eff.params.toFinset ∧
      pnChoreo Γ m ≠ h.eff.params.toFinset :=
    ⟨hPnM, fun hEq => hNot (hEq ▸ Finset.Subset.refl _)⟩
  have hΘsub : h.eff.params.toFinset ⊆ Θ := Finset.Subset.trans hSubCont hContΘ
  have hRetTyΘ : pnTy h.retVarTy ⊆ Θ := Finset.Subset.trans hPnRetTy hΘsub
  refine TypedC.letIn Θ Γ h.retVarTy τ m h.retBody ē hRetTyΘ ?_ ?_
  · -- the body, re-typed without the handled effect
    have hErased := lem_effectErase_row (eff := h.eff) hWFF hWFD hΓ hBody hStrict
    refine TypedC.sub Θ Γ m h.retVarTy h.retVarTy _ ē
      (lem_pctx_extend F D _ Θ Γ m _ _ hErased hΘsub)
      (TySub.refl h.retVarTy hRetTyΘ hNdRet)
      ⟨hEffSub.1, ?_, hEffSub.2.2⟩
    intro x hx
    have hx' : x ∈ h.eff :: ē₀ := List.mem_of_mem_filter hx
    rcases List.mem_cons.mp hx' with rfl | hx''
    · exact absurd hx (by simp [eraseEffRow])
    · exact hEffSub.2.1 hx''
  · -- the return clause, weakened from `pnTy H.contVarTy` to `Θ`
    exact TypedC.sub Θ (h.retVarTy :: Γ) h.retBody t τ ē₀ ē
      (lem_pctx_extend F D _ Θ _ _ _ _ hRetBody hContΘ) hTySub hEffSub

-- ─── Changing one context entry's type ───────────────────────────────────────

-- Replacing one context entry's type changes `pn` by at most that type's names.
mutual
theorem pnVal_ctx_repl (T T' : Ty) (Γ : TyCtx) : ∀ (Δ : TyCtx) (V : Val),
    pnVal (Δ ++ T' :: Γ) V ⊆ pnVal (Δ ++ T :: Γ) V ∪ pnTy T'
  | Δ, .var i => by
      simp only [pnVal]
      rcases Nat.lt_trichotomy i Δ.length with h | rfl | h
      · rw [List.getElem?_append_left h, List.getElem?_append_left h]
        exact Finset.subset_union_left
      · rw [List.getElem?_append_right (le_refl _), List.getElem?_append_right (le_refl _)]
        simp
      · have hle : Δ.length ≤ i := le_of_lt h
        rw [List.getElem?_append_right hle, List.getElem?_append_right hle]
        obtain ⟨n, hn⟩ : ∃ n, i - Δ.length = n + 1 := ⟨i - Δ.length - 1, by omega⟩
        rw [hn]; simp only [List.getElem?_cons_succ]; exact Finset.subset_union_left
  | Δ, .lam t b => by
      have hb := pnChoreo_ctx_repl T T' Γ (t :: Δ) b
      simp only [List.cons_append] at hb
      simp only [pnVal]
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (Or.inl hx)
      · rcases Finset.mem_union.mp (hb hx) with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
  | _, .com _ _ => by simp [pnVal]
  | _, .const _ _ => by simp [pnVal]

theorem pnCHandler_ctx_repl (T T' : Ty) (Γ : TyCtx) : ∀ (Δ : TyCtx) (h : CHandler),
    pnCHandler (Δ ++ T' :: Γ) h ⊆ pnCHandler (Δ ++ T :: Γ) h ∪ pnTy T'
  | Δ, .mk eff tx tk be tr br => by
      have h1 := pnChoreo_ctx_repl T T' Γ (tk :: tx :: Δ) be
      have h2 := pnChoreo_ctx_repl T T' Γ (tr :: Δ) br
      simp only [List.cons_append] at h1 h2
      simp only [pnCHandler]
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))
      · rcases Finset.mem_union.mp (h1 hx) with h | h
        · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
        · exact Or.inr h
      · exact Or.inl (Or.inl (Or.inr hx))
      · rcases Finset.mem_union.mp (h2 hx) with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h

theorem pnChoreo_ctx_repl (T T' : Ty) (Γ : TyCtx) : ∀ (Δ : TyCtx) (M : Choreo),
    pnChoreo (Δ ++ T' :: Γ) M ⊆ pnChoreo (Δ ++ T :: Γ) M ∪ pnTy T'
  | Δ, .val v => by simp only [pnChoreo]; exact pnVal_ctx_repl T T' Γ Δ v
  | Δ, .app v m => by
      have h1 := pnVal_ctx_repl T T' Γ Δ v
      have h2 := pnChoreo_ctx_repl T T' Γ Δ m
      simp only [pnChoreo]
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · rcases Finset.mem_union.mp (h1 hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (h2 hx) with h | h <;> tauto
  | Δ, .letIn t m1 m2 => by
      have h1 := pnChoreo_ctx_repl T T' Γ Δ m1
      have h2 := pnChoreo_ctx_repl T T' Γ (t :: Δ) m2
      simp only [List.cons_append] at h2
      simp only [pnChoreo]
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · tauto
      · rcases Finset.mem_union.mp (h1 hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (h2 hx) with h | h <;> tauto
  | Δ, .ite p m m1 m2 => by
      have h0 := pnChoreo_ctx_repl T T' Γ Δ m
      have h1 := pnChoreo_ctx_repl T T' Γ Δ m1
      have h2 := pnChoreo_ctx_repl T T' Γ Δ m2
      simp only [pnChoreo]
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with ((hx | hx) | hx) | hx
      · tauto
      · rcases Finset.mem_union.mp (h0 hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (h1 hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (h2 hx) with h | h <;> tauto
  | Δ, .select p q l m => by
      have h0 := pnChoreo_ctx_repl T T' Γ Δ m
      simp only [pnChoreo]
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · tauto
      · rcases Finset.mem_union.mp (h0 hx) with h | h <;> tauto
  | Δ, .handle m h => by
      have h0 := pnChoreo_ctx_repl T T' Γ Δ m
      have h1 := pnCHandler_ctx_repl T T' Γ Δ h
      simp only [pnChoreo]
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · rcases Finset.mem_union.mp (h0 hx) with h | h <;> tauto
      · rcases Finset.mem_union.mp (h1 hx) with h | h <;> tauto
  | Δ, .raise eff v => by
      have h1 := pnVal_ctx_repl T T' Γ Δ v
      simp only [pnChoreo]
      intro x hx
      simp only [Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · tauto
      · rcases Finset.mem_union.mp (h1 hx) with h | h <;> tauto
  | _, .call _ _ => by simp [pnChoreo]
end


-- ─── pn-tight: typing implies tightness ──────────────────────────────────────
--
-- Every typed choreography is tight at every process: `let` annotations by
-- `lem_pnTy_sub_pnChoreo`, handler continuation annotations by `THandle`'s `TkTight`
-- premise.  So `SpineTight`/`TightC` need never be established by re-tightening.

theorem lem_typed_spineTight (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (hM : TypedC F D Θ Γ M T ē) (r : PName) : SpineTight r Γ M := by
  induction hM with
  | com | var | const | abs | call | raise => simp [SpineTight]
  | sel _ _ _ _ _ _ _ _ _ _ _ ih => simpa [SpineTight] using ih
  | app _ _ _ _ _ _ _ _ _ _ _ _ _ ih2 => simpa [SpineTight] using ih2
  | ite _ _ _ _ _ _ _ _ _ _ _ _ ih _ _ => simpa [SpineTight] using ih
  | letIn _ _ t1 _ m1 _ _ _ hm1 _ ih1 ih2 =>
      exact ⟨fun hr ht => hr (lem_pnTy_sub_pnChoreo hWFF hWFD hm1 ht), ih1, ih2⟩
  | handle Θ Γ m h t ē qs rs sig hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn hEff hRet hm hTT ihEff ihRet ihm =>
      refine ⟨ihm, fun hs hr => ?_⟩
      obtain ⟨hps, hpe, hpr⟩ := hs
      have := hTT hr
      simp only [Finset.mem_union, List.mem_toFinset] at this
      rcases this with (h1 | h1) | h1
      · exact hps h1
      · exact hpe h1
      · exact hpr h1
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih

theorem lem_typed_tightC (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (hM : TypedC F D Θ Γ M T ē) (r : PName) : TightC r Γ M := by
  induction hM with
  | com | var | const | call => simp [TightC, TightV]
  | abs _ _ _ _ _ _ _ _ _ _ _ ih => simpa [TightC, TightV] using ih
  | raise Θ Γ sig eff v hSig hName hLen hNodup hPs hV ih => simpa [TightC] using ih
  | sel _ _ _ _ _ _ _ _ _ _ _ ih => simpa [TightC] using ih
  | app _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 => exact ⟨by simpa [TightC] using ih1, ih2⟩
  | ite _ _ _ _ _ _ _ _ _ _ _ _ ih ih1 ih2 => exact ⟨ih, ih1, ih2⟩
  | letIn _ _ t1 _ m1 _ _ _ hm1 _ ih1 ih2 =>
      exact ⟨fun hr ht => hr (lem_pnTy_sub_pnChoreo hWFF hWFD hm1 ht), ih1, ih2⟩
  | handle Θ Γ m h t ē qs rs sig hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn hEff hRet hm hTT ihEff ihRet ihm =>
      cases h with
      | mk eff tx tk be tr br => exact ⟨ihm, ihEff, ihRet⟩
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih

-- `retEarly`'s tight successor is its plain successor: no absent parameter occurs in the
-- return type (it is the body's type, whose names all occur in the body).
theorem lem_retEarly_absent_not_in_retTy (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (hΓ : ∀ t ∈ Γ, TyEffNodup t) (hM : TypedC F D Θ Γ (.handle m h) T ē)
    {q : PName} (hq : q ∉ pnChoreo Γ m) : q ∉ pnTy h.retVarTy := by
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hBody, -⟩ :=
    lem_inv_handle hWFF hWFD hΓ hM
  exact fun hx => hq (lem_pnTy_sub_pnChoreo hWFF hWFD hBody hx)

end Choreff.Choreo

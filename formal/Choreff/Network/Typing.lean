import Choreff.Network.Subst

-- Network language typing rules (Figure 10).
--
--   Θ ; Γ ⊢ P : τ | ē    (`TypedN 𝔽 𝔻 Θ Γ P τ ē`)
--   Θ ⊢ τ₁ ≤ τ₂          (`TySub Θ τ₁ τ₂`)
--   Θ ⊢ ē₁ ≤ ē₂          (`EffSet.Sub Θ ē₁ ē₂`)
--
-- The paper's handler judgment (NTHandler) is inlined into [NTHandle].
--
-- Θ : Finset PName   — process context
-- Γ : List Ty        — term context (de Bruijn; index 0 = head)

namespace Choreff.Network

abbrev TyCtx := List Ty
abbrev PCtx  := Finset PName

-- ─── Process names mentioned in terms ────────────────────────────────────────

def pnEff : Effect → Finset PName
  | e => e.params.toFinset

def pnEffSet (ē : EffSet) : Finset PName :=
  ē.biUnion pnEff

@[simp] theorem pnEffSet_empty : pnEffSet ∅ = ∅ := Finset.biUnion_empty

@[simp] theorem pnEffSet_singleton (e : Effect) : pnEffSet {e} = pnEff e :=
  Finset.singleton_biUnion

theorem pnEffSet_insert (e : Effect) (ē : EffSet) :
    pnEffSet (insert e ē) = pnEff e ∪ pnEffSet ē := Finset.biUnion_insert

def pnTy : Ty → Finset PName
  | .arrow t1 ē t2 => pnTy t1 ∪ pnTy t2 ∪ pnEffSet ē
  | .bool          => ∅
  | .bot           => ∅

-- ─── Effect subtyping ─────────────────────────────────────────────────────────
--
--   ē₁ ⊆ ē₂   pn(ē₂) ⊆ Θ  ⟹  Θ ⊢ ē₁ ≤ ē₂

def EffSet.Sub (Θ : PCtx) (e1 e2 : EffSet) : Prop := e1 ⊆ e2 ∧ pnEffSet e2 ⊆ Θ

-- ─── Type subtyping ───────────────────────────────────────────────────────────
--
--   Θ ⊢ Bool ≤ Bool        Θ ⊢ ⊥ ≤ ⊥
--   Θ ⊢ τ₂ ≤ τ₁   Θ ⊢ τ₁' ≤ τ₂'   Θ ⊢ ē₁ ≤ ē₂  ⟹  Θ ⊢ τ₁ →^ē₁ τ₁' ≤ τ₂ →^ē₂ τ₂'
--   Θ ⊢ τ₁ ≤ τ₂   Θ ⊢ τ₂ ≤ τ₃  ⟹  Θ ⊢ τ₁ ≤ τ₃
--
-- ⊥ is related only to itself: applying ⊥ is typed by [NTAppBot], not by
-- unfolding ⊥ to an arrow type, so no arrow type has ⊥ as a value.

inductive TySub (Θ : PCtx) : Ty → Ty → Prop where
  | bool : TySub Θ .bool .bool
  | bot   : TySub Θ .bot .bot
  | arrow (t2 t1 t1' t2' : Ty) (e1 e2 : EffSet) :
      TySub Θ t2 t1 →
      TySub Θ t1' t2' →
      EffSet.Sub Θ e1 e2 →
      TySub Θ (.arrow t1 e1 t1') (.arrow t2 e2 t2')
  | trans (t1 t2 t3 : Ty) :
      TySub Θ t1 t2 →
      TySub Θ t2 t3 →
      TySub Θ t1 t3

theorem TySub.refl (Θ : PCtx) (t : Ty) (h : pnTy t ⊆ Θ) : TySub Θ t t :=
  match t with
  | .bool => TySub.bool
  | .bot     => TySub.bot
  | .arrow t1 e t2 => by
      simp [pnTy] at h
      exact TySub.arrow t1 t1 t2 t2 e e
        (TySub.refl Θ t1 (Finset.Subset.trans Finset.subset_union_left h))
        (TySub.refl Θ t2 (Finset.Subset.trans (.trans Finset.subset_union_left Finset.subset_union_right) h))
        (by simp [EffSet.Sub]; exact Finset.Subset.trans (.trans Finset.subset_union_right Finset.subset_union_right) h)

-- ─── Typing judgment ──────────────────────────────────────────────────────────
--
-- TypedN 𝔽 𝔻 Θ Γ P τ ē  :=  Θ ; Γ ⊢ P : τ | ē

inductive TypedN (𝔽 : List EffSig) (𝔻 : List ProcDef)
    : PCtx → TyCtx → Exp → Ty → EffSet → Prop where

  -- [NTBot]   Θ ; Γ ⊢ ⊥ : ⊥ | ∅
  | bot (Θ : PCtx) (Γ : TyCtx) :
      TypedN 𝔽 𝔻 Θ Γ (.val .bot) .bot ∅

  -- [NTVar]   x:τ ∈ Γ  ⟹  Θ ; Γ ⊢ x : τ | ∅   (Lean also asks pn(τ) ⊆ Θ)
  | var (Θ : PCtx) (Γ : TyCtx) (x : Nat) (τ : Ty) :
      Γ[x]? = some τ →
      pnTy τ ⊆ Θ →
      TypedN 𝔽 𝔻 Θ Γ (.val (.var x)) τ ∅

  -- [NTConst]   Θ ; Γ ⊢ c : Bool | ∅
  | const (Θ : PCtx) (Γ : TyCtx) (c : Bool) :
      TypedN 𝔽 𝔻 Θ Γ (.val (.const c)) .bool ∅

  -- [NTSend]   p ∈ Θ   pn(τ) ⊆ Θ  ⟹  Θ ; Γ ⊢ send_p : τ →^∅ ⊥ | ∅
  | send (Θ : PCtx) (Γ : TyCtx) (p : PName) (τ : Ty) :
      p ∈ Θ →
      pnTy τ ⊆ Θ →
      TypedN 𝔽 𝔻 Θ Γ (.val (.send p)) (.arrow τ ∅ .bot) ∅

  -- [NTRecv]   p ∈ Θ   pn(τ) ⊆ Θ  ⟹  Θ ; Γ ⊢ recv_p : ⊥ →^∅ τ | ∅
  | recv (Θ : PCtx) (Γ : TyCtx) (p : PName) (τ : Ty) :
      p ∈ Θ →
      pnTy τ ⊆ Θ →
      TypedN 𝔽 𝔻 Θ Γ (.val (.recv p)) (.arrow .bot ∅ τ) ∅

  -- [NTAbs]   Θ ; Γ, x:τ ⊢ P : τ' | ē   pn(τ →^ē τ') ⊆ Θ  ⟹  Θ ; Γ ⊢ λx:τ. P : τ →^ē τ' | ∅
  | abs (Θ : PCtx) (Γ : TyCtx) (τ τ' : Ty) (ē : EffSet) (body : Exp) :
      TypedN 𝔽 𝔻 Θ (τ :: Γ) body τ' ē →
      pnTy (.arrow τ ē τ') ⊆ Θ →
      TypedN 𝔽 𝔻 Θ Γ (.val (.lam τ body)) (.arrow τ ē τ') ∅

  -- [NTApp]   Θ ; Γ ⊢ P₁ : τ →^ē τ' | ē   Θ ; Γ ⊢ P₂ : τ | ē  ⟹  Θ ; Γ ⊢ P₁ P₂ : τ' | ē
  | app (Θ : PCtx) (Γ : TyCtx) (P1 P2 : Exp) (τ τ' : Ty) (ē : EffSet) :
      TypedN 𝔽 𝔻 Θ Γ P1 (.arrow τ ē τ') ē →
      TypedN 𝔽 𝔻 Θ Γ P2 τ ē →
      TypedN 𝔽 𝔻 Θ Γ (.app P1 P2) τ' ē

  -- [NTAppBot]   Θ ; Γ ⊢ P₁ : ⊥ | ē   Θ ; Γ ⊢ P₂ : ⊥ | ē  ⟹  Θ ; Γ ⊢ P₁ P₂ : ⊥ | ē
  | appBot (Θ : PCtx) (Γ : TyCtx) (P1 P2 : Exp) (ē : EffSet) :
      TypedN 𝔽 𝔻 Θ Γ P1 .bot ē →
      TypedN 𝔽 𝔻 Θ Γ P2 .bot ē →
      TypedN 𝔽 𝔻 Θ Γ (.app P1 P2) .bot ē

  -- [NTIf]   Θ ; Γ ⊢ P : Bool | ē   Θ ; Γ ⊢ P₁ : τ | ē   Θ ; Γ ⊢ P₂ : τ | ē
  --          ⟹  Θ ; Γ ⊢ if P then P₁ else P₂ : τ | ē
  | ite (Θ : PCtx) (Γ : TyCtx) (P P1 P2 : Exp) (τ : Ty) (ē : EffSet) :
      TypedN 𝔽 𝔻 Θ Γ P .bool ē →
      TypedN 𝔽 𝔻 Θ Γ P1 τ ē →
      TypedN 𝔽 𝔻 Θ Γ P2 τ ē →
      TypedN 𝔽 𝔻 Θ Γ (.ite P P1 P2) τ ē

  -- [NTChoice]   p ∈ Θ   Θ ; Γ ⊢ P : τ | ē  ⟹  Θ ; Γ ⊢ ⊕_p l P : τ | ē
  | choose (Θ : PCtx) (Γ : TyCtx) (p : PName) (l : BrLabel) (P : Exp) (τ : Ty) (ē : EffSet) :
      p ∈ Θ →
      TypedN 𝔽 𝔻 Θ Γ P τ ē →
      TypedN 𝔽 𝔻 Θ Γ (.select p l P) τ ē

  -- [NTOffer]   p ∈ Θ   Θ ; Γ ⊢ Pᵢ : τ | ē (1 ≤ i ≤ n, n ≥ 1)  ⟹  Θ ; Γ ⊢ &_p {l₁:P₁, …, lₙ:Pₙ} : τ | ē
  | offer (Θ : PCtx) (Γ : TyCtx) (p : PName) (branches : List (BrLabel × Exp))
          (τ : Ty) (ē : EffSet) :
      p ∈ Θ →
      branches ≠ [] →
      (∀ l P, (l, P) ∈ branches → TypedN 𝔽 𝔻 Θ Γ P τ ē) →
      TypedN 𝔽 𝔻 Θ Γ (.offer p branches) τ ē

  -- [NTFix]   τ_f = ⊥ →^ē τ   pn(τ_f) ⊆ Θ   Θ ; Γ, f:τ_f ⊢ &_p {l₁:P₁, …} : τ | ē
  --           ⟹  Θ ; Γ ⊢ fix f:τ_f. &_p {l₁:P₁, …} : τ | ē
  | fix (Θ : PCtx) (Γ : TyCtx) (τk τ : Ty) (ē : EffSet) (p : PName)
        (branches : List (BrLabel × Exp)) :
      τk = .arrow .bot ē τ →
      pnTy τk ⊆ Θ →
      TypedN 𝔽 𝔻 Θ (τk :: Γ) (.offer p branches) τ ē →
      TypedN 𝔽 𝔻 Θ Γ (.fix τk p branches) τ ē

  -- [NTDef]   (f(q̄) : τ | ē = P) ∈ 𝔻   distinct(p̄)   p̄ ⊆ Θ  ⟹  Θ ; Γ ⊢ f(p̄) : τ[q̄ := p̄] | ē[q̄ := p̄]
  --   (Lean also asks |p̄| = |q̄|.)
  | call (Θ : PCtx) (Γ : TyCtx) (f : ProcName)
         (ps qs : List PName) (τ : Ty) (ē : EffSet) (body : Exp) :
      ⟨f, qs, τ, ē, body⟩ ∈ 𝔻 →
      ps.length = qs.length →
      ps.Nodup →
      (∀ p, p ∈ ps → p ∈ Θ) →
      TypedN 𝔽 𝔻 Θ Γ (.call f ps) (substPNamesTy qs ps τ) (substPNamesEffSet qs ps ē)

  -- [NTHandle], with [NTHandler] inlined:
  --   (F(q̄) : τ₁' → τ₂') ∈ 𝔽   distinct(p̄)   |p̄| = |q̄|   τ₁ = τ₁'[q̄ := p̄]   τ₂ = τ₂'[q̄ := p̄]
  --   τ_k = τ₂ →^ē τ   Θ ; Γ, x:τ₁, k:τ_k ⊢ P₁ : τ | ē   Θ ; Γ, y:τ_r ⊢ P₂ : τ | ē
  --   Θ ; Γ ⊢ P : τ_r | ē ∪ {F(p̄)}
  --   ⟹  Θ ; Γ ⊢ handle P with {F(p̄) ↦ λ(x:τ₁, k:τ_k). P₁, return ↦ λy:τ_r. P₂} : τ | ē
  | handle (Θ : PCtx) (Γ : TyCtx) (P : Exp) (H : Handler)
           (τ : Ty)(ē : EffSet) (sig : EffSig) :
      sig ∈ 𝔽 →
      sig.name = H.eff.name →
      H.eff.params.length = sig.params.length →
      H.eff.params.Nodup →
      H.effVarTy = substPNamesTy sig.params H.eff.params sig.argType →
      H.contVarTy = .arrow (substPNamesTy sig.params H.eff.params sig.retType) ē τ →
      TypedN 𝔽 𝔻 Θ (H.contVarTy :: H.effVarTy :: Γ) H.effBody τ ē →
      TypedN 𝔽 𝔻 Θ (H.retVarTy :: Γ) H.retBody τ ē →
      TypedN 𝔽 𝔻 Θ Γ P H.retVarTy (insert H.eff ē) →
      TypedN 𝔽 𝔻 Θ Γ (.handle P H) τ ē

  -- [NTRaise]   (F(q̄) : τ₁ → τ₂) ∈ 𝔽   distinct(p̄)   |p̄| = |q̄|   p̄ ⊆ Θ   Θ ; Γ ⊢ P : τ₁[q̄ := p̄] | ē
  --           ⟹  Θ ; Γ ⊢ raise_{F(p̄)} P : τ₂[q̄ := p̄] | ē ∪ {F(p̄)}
  | raise (Θ : PCtx) (Γ : TyCtx) (sig : EffSig) (eff : Effect) (P : Exp) (ē : EffSet) :
      sig ∈ 𝔽 →
      sig.name = eff.name →
      sig.params.length = eff.params.length →
      eff.params.Nodup →
      eff.params.toFinset ⊆ Θ →
      TypedN 𝔽 𝔻 Θ Γ P (substPNamesTy sig.params eff.params sig.argType) ē →
      TypedN 𝔽 𝔻 Θ Γ (.raise eff P) (substPNamesTy sig.params eff.params sig.retType) (insert eff ē)

  -- [NTSub]   Θ ; Γ ⊢ P : τ₁ | ē₁   Θ ⊢ τ₁ ≤ τ₂   Θ ⊢ ē₁ ≤ ē₂  ⟹  Θ ; Γ ⊢ P : τ₂ | ē₂
  | sub (Θ : PCtx) (Γ : TyCtx) (P : Exp) (τ₁ τ₂ : Ty) (ē₁ ē₂ : EffSet) :
      TypedN 𝔽 𝔻 Θ Γ P τ₁ ē₁ →
      TySub Θ τ₁ τ₂ →
      EffSet.Sub Θ ē₁ ē₂ →
      TypedN 𝔽 𝔻 Θ Γ P τ₂ ē₂

/-- [NTHandle] with the signature's parameters named `qs`: the shape most proofs build it
in. -/
theorem TypedN.handle_qs {𝔽 : List EffSig} {𝔻 : List ProcDef} (Θ : PCtx) (Γ : TyCtx)
    (qs : List PName) (P : Exp) (H : Handler) (τ : Ty) (ē : EffSet) (sig : EffSig)
    (hSig : sig ∈ 𝔽) (hName : sig.name = H.eff.name) (hSigPs : sig.params = qs)
    (hLen : H.eff.params.length = qs.length) (hNodup : H.eff.params.Nodup)
    (hEffTy : H.effVarTy = substPNamesTy qs H.eff.params sig.argType)
    (hContTy : H.contVarTy = .arrow (substPNamesTy qs H.eff.params sig.retType) ē τ)
    (hEff : TypedN 𝔽 𝔻 Θ (H.contVarTy :: H.effVarTy :: Γ) H.effBody τ ē)
    (hRet : TypedN 𝔽 𝔻 Θ (H.retVarTy :: Γ) H.retBody τ ē)
    (hP : TypedN 𝔽 𝔻 Θ Γ P H.retVarTy (insert H.eff ē)) : TypedN 𝔽 𝔻 Θ Γ (.handle P H) τ ē := by
  subst hSigPs
  exact .handle Θ Γ P H τ ē sig hSig hName hLen hNodup hEffTy hContTy hEff hRet hP

-- ─── Well-Formedness of Definitions ──────────────────────────────────────────

-- Well-formedness of a single effect signature:
-- Declared parameters are distinct, and all process names mentioned in the
-- argument/return types (via nested effect sets) are among the declared params.
def WFEffSig (sig : EffSig) : Prop :=
  sig.params.Nodup ∧ pnTy sig.argType ⊆ sig.params.toFinset ∧ pnTy sig.retType ⊆ sig.params.toFinset

-- Well-formedness of all effect signatures.
-- Requires distinct effect names so that lookup by name is unambiguous.
def WFEffSigs (𝔽 : List EffSig) : Prop :=
  (𝔽.map (·.name)).Nodup ∧ ∀ sig ∈ 𝔽, WFEffSig sig

-- Well-formedness of a single procedure definition:
-- Declared parameters are non-empty and distinct, the body is closed and
-- well-typed under the declared parameter list, and all process names in the
-- result type and effect set are among the declared parameters.
def WFProcDef (𝔽 : List EffSig) (𝔻 : List ProcDef) (d : ProcDef) : Prop :=
  d.params.Nodup ∧ TypedN 𝔽 𝔻 d.params.toFinset [] d.body d.ty d.effs ∧
  pnTy d.ty ⊆ d.params.toFinset ∧ pnEffSet d.effs ⊆ d.params.toFinset

-- Well-formedness of all procedure definitions.
-- Requires distinct procedure names so that lookup by name is unambiguous.
def WFProcDefs (𝔽 : List EffSig) (𝔻 : List ProcDef) : Prop :=
  (𝔻.map (·.name)).Nodup ∧ ∀ d ∈ 𝔻, WFProcDef 𝔽 𝔻 d

end Choreff.Network

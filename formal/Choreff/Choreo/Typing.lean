import Choreff.Choreo.Subst

-- Choreography language typing rules (Figure 5), with the process names `pn(·)` of Figure 4.
--
--   Θ ; Γ ⊢ M : τ | ē    (`TypedC 𝔽 𝔻 Θ Γ M τ ē`)
--   Θ ⊢ τ₁ ≤ τ₂          (`TySub Θ τ₁ τ₂`)
--   Θ ⊢ ē₁ ≤ ē₂          (`EffSet.Sub Θ ē₁ ē₂`)
--
-- The paper's handler judgment Θ ; Γ ⊢ H : F(p̄) | τ' → τ | ē (THandler) is inlined into
-- [THandle].
--
-- Γ : List Ty        — term context (de Bruijn; index 0 = head)
-- Θ : Finset PName   — process context

namespace Choreff.Choreo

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
  | .arrow τ₁ ps ē τ₂ => ps ∪ pnTy τ₁ ∪ pnTy τ₂ ∪ pnEffSet ē
  | .boolAt p        => {p}

-- Process names of the innermost return type (strips arrow layers).
def pnTyInner : Ty → Finset PName
  | .boolAt p    => {p}
  | .arrow _ _ _ τ => pnTyInner τ

-- Process names of every domain along the currying spine (contravariant positions).
def pnTyDom : Ty → Finset PName
  | .boolAt _      => ∅
  | .arrow τ₁ _ _ τ₂ => pnTy τ₁ ∪ pnTyDom τ₂

mutual
  def pnVal (Γ : TyCtx) : Val → Finset PName
    | .var i       => match Γ[i]? with
                      | some τ => pnTy τ
                      | none   => ∅
    | .lam τ body  => pnTy τ ∪ pnCExp (τ :: Γ) body
    | .com p q     => {p, q}
    | .const _ p   => {p}
    -- | .raise eff   => pnEff eff

  def pnCHandler (Γ : TyCtx) : CHandler → Finset PName
    | .mk eff tx tk body_eff tr body_ret =>
        pnEff eff ∪ pnTy tx ∪ pnTy tk ∪ pnCExp (tk :: tx :: Γ) body_eff
          ∪ pnTy tr ∪ pnCExp (tr :: Γ) body_ret

  def pnCExp (Γ : TyCtx) : CExp → Finset PName
    | .val V           => pnVal Γ V
    | .app V M         => pnVal Γ V ∪ pnCExp Γ M
    | .letIn τ M₁ M₂   => pnTy τ ∪ pnCExp Γ M₁ ∪ pnCExp (τ :: Γ) M₂
    | .ite p M₁ M₂ M₃  => {p} ∪ pnCExp Γ M₁ ∪ pnCExp Γ M₂ ∪ pnCExp Γ M₃
    | .select p q _ M  => {p, q} ∪ pnCExp Γ M
    | .handle M H      => pnCExp Γ M ∪ pnCHandler Γ H
    | .raise eff V     => pnEff eff ∪ pnVal Γ V
    | .call _ ps       => ps.toFinset
end

-- ─── Effect subtyping  (ē₁ ≤ ē₂  iff  ē₁ ⊆ ē₂) ─────────────────────────────

def EffSetNodup (ē : EffSet) : Prop := ∀ e ∈ ē, e.params.Nodup

def EffSet.Sub (Θ : PCtx) (e1 e2 : EffSet) : Prop := pnEffSet e2 ⊆ Θ ∧ e1 ⊆ e2 ∧ EffSetNodup e2

-- ─── Type subtyping ───────────────────────────────────────────────────────────

def TyEffNodup : Choreo.Ty → Prop
  | .boolAt _      => True
  | .arrow τ₁ _ ē τ₂ => EffSetNodup ē ∧ TyEffNodup τ₁ ∧ TyEffNodup τ₂

/-- A well-formed term context: every type in it is well formed (`TyEffNodup`). -/
abbrev WFTyCtx (Γ : TyCtx) : Prop := ∀ τ ∈ Γ, TyEffNodup τ

theorem WFTyCtx.nil : WFTyCtx [] := fun _ h => absurd h List.not_mem_nil

@[simp] theorem WFTyCtx.nil_iff : WFTyCtx [] ↔ True := iff_true_intro WFTyCtx.nil

@[simp] theorem WFTyCtx.cons_iff {τ : Ty} {Γ : TyCtx} :
    WFTyCtx (τ :: Γ) ↔ TyEffNodup τ ∧ WFTyCtx Γ := List.forall_mem_cons

@[simp] theorem WFTyCtx.append_iff {Δ Γ : TyCtx} :
    WFTyCtx (Δ ++ Γ) ↔ WFTyCtx Δ ∧ WFTyCtx Γ := List.forall_mem_append

theorem WFTyCtx.cons {τ : Ty} {Γ : TyCtx} (ht : TyEffNodup τ) (hΓ : WFTyCtx Γ) :
    WFTyCtx (τ :: Γ) := by
  intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exacts [ht, hΓ x hx]

theorem WFTyCtx.append {Δ Γ : TyCtx} (hΔ : WFTyCtx Δ) (hΓ : WFTyCtx Γ) : WFTyCtx (Δ ++ Γ) := by
  intro x hx; rcases List.mem_append.mp hx with hx | hx; exacts [hΔ x hx, hΓ x hx]

theorem WFTyCtx.of_append_right {Δ Γ : TyCtx} (h : WFTyCtx (Δ ++ Γ)) : WFTyCtx Γ :=
  fun x hx => h x (List.mem_append_right _ hx)

--                         Θ ⊢ τ₂ ≤ τ₁   Θ ⊢ τ₁' ≤ τ₂'   Θ ⊢ ē₁ ≤ ē₂
--      p ∈ Θ              pn(τ₁ →_p̄^ē₁ τ₁') = pn(τ₂ →_q̄^ē₂ τ₂') ⊆ Θ
--  ───────────────────    ───────────────────────────────────────────
--  Θ ⊢ Bool@p ≤ Bool@p      Θ ⊢ τ₁ →_p̄^ē₁ τ₁'  ≤  τ₂ →_q̄^ē₂ τ₂'
inductive TySub (Θ: PCtx): Ty → Ty → Prop where
  | boolAt (p : PName) : p ∈ Θ → TySub Θ (.boolAt p) (.boolAt p)
  | arrow (τ₁ τ₁' τ₂ τ₂' : Ty) (ps ps' : Finset PName) (e1 e2 : EffSet) :
      TySub Θ τ₂ τ₁ → TySub Θ τ₁' τ₂' →
      pnTy (.arrow τ₁ ps e1 τ₁') ⊆ pnTy (.arrow τ₂ ps' e2 τ₂') →
      pnTy (.arrow τ₂ ps' e2 τ₂') ⊆ Θ →
      EffSet.Sub Θ e1 e2 →
      pnTy (.arrow τ₂ ps' e2 τ₂') ⊆ pnTy (.arrow τ₁ ps e1 τ₁') →
      TySub Θ (.arrow τ₁ ps e1 τ₁') (.arrow τ₂ ps' e2 τ₂')

mutual

theorem TyEffNodup.trans (Θ : PCtx) : ∀ {τ₁ τ₂}, TySub Θ τ₁ τ₂ → TyEffNodup τ₁ → TyEffNodup τ₂
  | _, _, .boolAt _ hP, _ => by simp [TyEffNodup]
  | _, _, .arrow _ _ _ _ _ _ _ _ hSub1 hSub2 _ _ hEffSub _, ⟨hEff, hDom', hCodom'⟩ => by
      exact ⟨hEffSub.2.2, TyEffNodup.conv Θ hSub1 hDom', TyEffNodup.trans Θ hSub2 hCodom'⟩

theorem TyEffNodup.conv (Θ : PCtx) : ∀ {τ₁ τ₂}, TySub Θ τ₁ τ₂ → TyEffNodup τ₂ → TyEffNodup τ₁
  | _, _, .boolAt _ hP, _ => by simp [TyEffNodup]
  | _, _, .arrow _ _ _ _ _ _ e1 e2 hSub1 hSub2 _ _ hEffSub _, ⟨hEff, hDom', hCodom'⟩ => by
      have hEff' : EffSetNodup e1 := by
        simp [EffSet.Sub] at hEffSub
        simp [EffSetNodup] at *
        intro e he
        exact hEff e (hEffSub.2.1 he)
      exact ⟨hEff', TyEffNodup.trans Θ hSub1 hDom', TyEffNodup.conv Θ hSub2 hCodom'⟩

end

-- ─── The continuation stub of a handler ─────────────────────────────────────

/-- The type at which [THandle]'s tightness premise measures the continuation `k` in the
effect clause: the continuation type `τ₂ →_r̄^ē τ` with the handler's parameters as its
participants and no latent effects, `τ₂ →_p̄^∅ τ`.  Measuring `k` at its own annotation
would make the premise trivial whenever the clause uses `k`; the stub only contributes
`p̄` and the return type, both already accounted for (`p̄` directly, `τ` by the return
clause, whose type it is). -/
def CHandler.contStub (H : CHandler) : Ty :=
  match H.contVarTy with
  | .arrow τ₂ _ _ τ => .arrow τ₂ H.eff.params.toFinset ∅ τ
  | τ => τ

/-- [THandle]'s tightness premise: every process of the continuation annotation `tk` is a
parameter or occurs in a clause, the effect clause measured with `k` at the stub
`τ₂ →_p̄^∅ τ` (`CHandler.contStub`).  Being a statement about `pn`, it is stable under
renaming, weakening and (tight) substitution, because all three leave `pn` alone (up to
the renaming's image). -/
def TkTight (Γ : TyCtx) (H : CHandler) : Prop :=
  pnTy H.contVarTy ⊆ H.eff.params.toFinset ∪
    pnCExp (H.contStub :: H.effVarTy :: Γ) H.effBody ∪ pnCExp (H.retVarTy :: Γ) H.retBody

-- ─── Typing judgment ────────────────────────────────────────────────────────

-- TypedC 𝔽 𝔻 Θ Γ M τ ē  :=  Θ ; Γ ⊢ M : τ | ē
--
-- The handler is typed inline in the `handle` constructor, so `TypedC` is not mutually
-- recursive and the `induction` tactic works on it directly.
inductive TypedC (𝔽 : List CEffSig) (𝔻 : List CProcDef)
    : PCtx → TyCtx → CExp → Ty → EffSet → Prop where

  -- [TCom]   p, q ∈ Θ  ⟹  Θ ; Γ ⊢ com_{p,q} : Bool@p → Bool@q | ∅
  | com (Θ : PCtx) (Γ : TyCtx) (p q : PName) :
      p ∈ Θ → q ∈ Θ →
      TypedC 𝔽 𝔻 Θ Γ (.val (.com p q)) (.arrow (.boolAt p) ∅ ∅ (.boolAt q)) ∅

  -- [TSel]   Θ ; Γ ⊢ M : τ | ē   p, q ∈ Θ  ⟹  Θ ; Γ ⊢ select_{p,q} l M : τ | ē
  | sel (Θ : PCtx) (Γ : TyCtx) (p q : PName) (l : BrLabel) (M : CExp) (τ : Ty) (ē : EffSet) :
      p ∈ Θ → q ∈ Θ →
      TypedC 𝔽 𝔻 Θ Γ M τ ē →
      TypedC 𝔽 𝔻 Θ Γ (.select p q l M) τ ē

  -- [TVar]   x:τ ∈ Γ   pn(τ) ⊆ Θ  ⟹  Θ ; Γ ⊢ x : τ | ∅
  | var (Θ : PCtx) (Γ : TyCtx) (x : Nat) (τ : Ty) :
      Γ[x]? = some τ →
      pnTy τ ⊆ Θ →
      TypedC 𝔽 𝔻 Θ Γ (.val (.var x)) τ ∅

  -- [TConst]   p ∈ Θ  ⟹  Θ ; Γ ⊢ c@p : Bool@p | ∅
  | const (Θ : PCtx) (Γ : TyCtx) (c : Bool) (p : PName) :
      p ∈ Θ →
      TypedC 𝔽 𝔻 Θ Γ (.val (.const c p)) (.boolAt p) ∅

  -- [TAbs]   Θ' ; Γ, x:τ ⊢ M : τ' | ē   pn(τ →_p̄^ē τ') = Θ' ⊆ Θ   p̄ ∪ pn(ē) ⊆ pn(τ) ∪ pn(M)
  --          ⟹  Θ ; Γ ⊢ λx:τ. M : τ →_p̄^ē τ' | ∅
  --   (Lean also asks the effects in τ to be distinct, `TyEffNodup`.)
  | abs (Θ : PCtx) (Γ : TyCtx) (τ τ' : Ty) (ps : Finset PName) (ē : EffSet) (body : CExp) :
      TypedC 𝔽 𝔻 (pnTy (.arrow τ ps ē τ')) (τ :: Γ) body τ' ē →
      TyEffNodup τ →
      pnTy (.arrow τ ps ē τ') ⊆ Θ →
      ps ∪ pnEffSet ē ⊆ pnTy τ ∪ pnCExp (τ :: Γ) body →
      TypedC 𝔽 𝔻 Θ Γ (.val (.lam τ body)) (.arrow τ ps ē τ') ∅

  -- [TApp]   Θ ; Γ ⊢ V : τ →_p̄^ē' τ' | ē   ē' ⊆ ē   Θ ; Γ ⊢ M : τ | ē  ⟹  Θ ; Γ ⊢ V M : τ' | ē
  | app (Θ : PCtx) (Γ : TyCtx) (V : Val) (M : CExp) (τ τ' : Ty) (ps : Finset PName) (ē₁ ē : EffSet) :
      TypedC 𝔽 𝔻 Θ Γ (.val V) (.arrow τ ps ē₁ τ') ē →
      ē₁ ⊆ ē →
      TypedC 𝔽 𝔻 Θ Γ M τ ē →
      TypedC 𝔽 𝔻 Θ Γ (.app V M) τ' ē

  -- [TIf]   Θ ; Γ ⊢ M : Bool@p | ē   p ∈ Θ   Θ ; Γ ⊢ M₁ : τ | ē   Θ ; Γ ⊢ M₂ : τ | ē
  --         ⟹  Θ ; Γ ⊢ if M then M₁ else M₂ : τ | ē
  | ite (Θ : PCtx) (Γ : TyCtx) (M M₁ M₂ : CExp) (p : PName) (τ : Ty) (ē : EffSet) :
      p ∈ Θ →
      TypedC 𝔽 𝔻 Θ Γ M (.boolAt p) ē →
      TypedC 𝔽 𝔻 Θ Γ M₁ τ ē →
      TypedC 𝔽 𝔻 Θ Γ M₂ τ ē →
      TypedC 𝔽 𝔻 Θ Γ (.ite p M M₁ M₂) τ ē

  -- [TLet]   Θ ; Γ ⊢ M₁ : τ₁ | ē   Θ ; Γ, x:τ₁ ⊢ M₂ : τ₂ | ē  ⟹  Θ ; Γ ⊢ let x:τ₁ = M₁ in M₂ : τ₂ | ē
  | letIn (Θ : PCtx) (Γ : TyCtx) (τ₁ τ₂ : Ty) (M₁ M₂ : CExp) (ē : EffSet) :
      TypedC 𝔽 𝔻 Θ Γ M₁ τ₁ ē →
      TypedC 𝔽 𝔻 Θ (τ₁ :: Γ) M₂ τ₂ ē →
      TypedC 𝔽 𝔻 Θ Γ (.letIn τ₁ M₁ M₂) τ₂ ē

  -- [TDef]   (f(q̄) : τ | ē = M) ∈ 𝔻   distinct(p̄)   |p̄| = |q̄|   p̄ ⊆ Θ
  --          ⟹  Θ ; Γ ⊢ f(p̄) : τ[q̄ := p̄] | ē[q̄ := p̄]
  | call (Θ : PCtx) (Γ : TyCtx) (f : ProcName)
         (ps qs : List PName) (τ : Ty) (ē : EffSet) (body : CExp) :
      ⟨f, qs, τ, ē, body⟩ ∈ 𝔻 →
      ps.length = qs.length →
      ps.Nodup →
      ps.toFinset ⊆ Θ →
      TypedC 𝔽 𝔻 Θ Γ (.call f ps)
        (substPNamesTy qs ps τ)
        (substPNamesEffSet qs ps ē)

  -- [THandle], with [THandler] inlined:
  --   (F(q̄) : τ₁' → τ₂') ∈ 𝔽   distinct(p̄)   |p̄| = |q̄|   τ₁ = τ₁'[q̄ := p̄]   τ₂ = τ₂'[q̄ := p̄]
  --   τ_k = τ₂ →_r̄^ē τ   p̄ ⊆ pn(τ_k) ⊆ Θ   pn(τ_k) ⊆ p̄ ∪ pn_{k:τ₂→_p̄^∅τ}(M₁) ∪ pn(M₂) (`TkTight`)
  --   pn(τ_k) ; Γ, x:τ₁, k:τ_k ⊢ M₁ : τ | ē   pn(τ_k) ; Γ, y:τ_r ⊢ M₂ : τ | ē
  --   p̄ ; Γ ⊢ M : τ_r | ē ∪ {F(p̄)}
  --   ⟹  Θ ; Γ ⊢ handle M with {F(p̄) ↦ λ(x:τ₁, k:τ_k). M₁, return ↦ λy:τ_r. M₂} : τ | ē
  | handle (Θ : PCtx) (Γ : TyCtx) (M : CExp) (H : CHandler)
           (τ : Ty) (ē : EffSet) (rs : Finset PName) (sig : CEffSig) :
      sig ∈ 𝔽 →
      sig.name = H.eff.name →
      H.eff.params.length = sig.params.length →
      H.eff.params.Nodup →
      H.effVarTy = substPNamesTy sig.params H.eff.params sig.argType →
      H.contVarTy = .arrow (substPNamesTy sig.params H.eff.params sig.retType) rs ē τ →
      H.eff.params.toFinset ⊆ pnTy H.contVarTy ∧ pnTy H.contVarTy ⊆ Θ →
      TypedC 𝔽 𝔻 (pnTy H.contVarTy) (H.contVarTy :: H.effVarTy :: Γ) H.effBody τ ē →
      TypedC 𝔽 𝔻 (pnTy H.contVarTy) (H.retVarTy :: Γ) H.retBody τ ē →
      TypedC 𝔽 𝔻 H.eff.params.toFinset Γ M H.retVarTy (insert H.eff ē) →
      TkTight Γ H →
      TypedC 𝔽 𝔻 Θ Γ (.handle M H) τ ē

  -- [TRaise]   (F(q̄) : τ₁ → τ₂) ∈ 𝔽   distinct(p̄)   |p̄| = |q̄|   p̄ ⊆ Θ   Θ ; Γ ⊢ V : τ₁[q̄ := p̄] | ∅
  --           ⟹  Θ ; Γ ⊢ raise_{F(p̄)} V : τ₂[q̄ := p̄] | {F(p̄)}
  | raise (Θ : PCtx) (Γ : TyCtx) (sig : CEffSig) (eff : Effect) (V : Val) :
      sig ∈ 𝔽 →
      sig.name = eff.name →
      sig.params.length = eff.params.length →
      eff.params.Nodup →
      eff.params.toFinset ⊆ Θ →
      TypedC 𝔽 𝔻 Θ Γ (.val V) (substPNamesTy sig.params eff.params sig.argType) ∅ →
      TypedC 𝔽 𝔻 Θ Γ (.raise eff V) (substPNamesTy sig.params eff.params sig.retType) {eff}

  -- [TSub]   Θ ; Γ ⊢ M : τ₁ | ē₁   Θ ⊢ τ₁ ≤ τ₂   Θ ⊢ ē₁ ≤ ē₂  ⟹  Θ ; Γ ⊢ M : τ₂ | ē₂
  | sub (Θ : PCtx) (Γ : TyCtx) (M : CExp) (τ τ' : Ty) (ē1 ē2 : EffSet) :
      TypedC 𝔽 𝔻 Θ Γ M τ ē1 →
      TySub Θ τ τ' →
      EffSet.Sub Θ ē1 ē2 →
      TypedC 𝔽 𝔻 Θ Γ M τ' ē2

/-- [THandle] with the signature's parameters named `qs` and the two scope premises
separate: the shape most proofs build it in. -/
theorem TypedC.handle_qs {𝔽 : List CEffSig} {𝔻 : List CProcDef} (Θ : PCtx) (Γ : TyCtx)
    (M : CExp) (H : CHandler) (τ : Ty) (ē : EffSet) (qs : List PName) (rs : Finset PName)
    (sig : CEffSig) (hSig : sig ∈ 𝔽) (hName : sig.name = H.eff.name) (hSigPs : sig.params = qs)
    (hLen : H.eff.params.length = qs.length) (hNodup : H.eff.params.Nodup)
    (hT1 : H.effVarTy = substPNamesTy qs H.eff.params sig.argType)
    (hTk : H.contVarTy = .arrow (substPNamesTy qs H.eff.params sig.retType) rs ē τ)
    (hIn : H.eff.params.toFinset ⊆ pnTy H.contVarTy) (hTkPn : pnTy H.contVarTy ⊆ Θ)
    (hEff : TypedC 𝔽 𝔻 (pnTy H.contVarTy) (H.contVarTy :: H.effVarTy :: Γ) H.effBody τ ē)
    (hRet : TypedC 𝔽 𝔻 (pnTy H.contVarTy) (H.retVarTy :: Γ) H.retBody τ ē)
    (hm : TypedC 𝔽 𝔻 H.eff.params.toFinset Γ M H.retVarTy (insert H.eff ē))
    (hTT : TkTight Γ H) : TypedC 𝔽 𝔻 Θ Γ (.handle M H) τ ē := by
  subst hSigPs
  exact .handle Θ Γ M H τ ē rs sig hSig hName hLen hNodup hT1 hTk ⟨hIn, hTkPn⟩ hEff hRet hm hTT

-- ─── Well-Formedness of Definitions ──────────────────────────────────────────

-- Well-formedness of a single effect signature:
-- Declared parameters are distinct, and both argument and return types
-- mention only the declared parameter names.
def WFEffSig (sig : CEffSig) : Prop :=
  sig.params.Nodup ∧ pnTy sig.argType ⊆ sig.params.toFinset ∧ pnTy sig.retType ⊆ sig.params.toFinset
  ∧ TyEffNodup sig.argType ∧ TyEffNodup sig.retType

-- Well-formedness of all effect signatures.
-- Requires distinct effect names so that lookup by name is unambiguous.
def WFEffSigs (𝔽 : List CEffSig) : Prop :=
  (𝔽.map (·.name)).Nodup ∧ ∀ sig ∈ 𝔽, WFEffSig sig

-- Well-formedness of a single procedure definition:
-- Declared parameters are distinct, the body is closed and well-typed
-- under the declared parameter list, and all process names in the result
-- type and effect set are among the declared parameters.
def WFProcDef (𝔽 : List CEffSig) (𝔻 : List CProcDef) (d : CProcDef) : Prop :=
  ¬d.params.isEmpty ∧
  d.params.Nodup ∧ TypedC 𝔽 𝔻 d.params.toFinset [] d.body d.ty d.effs ∧
  pnTy d.ty ⊆ d.params.toFinset ∧ pnEffSet d.effs ⊆ d.params.toFinset
  ∧ TyEffNodup d.ty ∧ EffSetNodup d.effs

-- Well-formedness of all procedure definitions.
-- Requires distinct procedure names so that lookup by name is unambiguous.
def WFProcDefs (𝔽 : List CEffSig) (𝔻 : List CProcDef) : Prop :=
  (𝔻.map (·.name)).Nodup ∧ ∀ d ∈ 𝔻, WFProcDef 𝔽 𝔻 d

end Choreff.Choreo

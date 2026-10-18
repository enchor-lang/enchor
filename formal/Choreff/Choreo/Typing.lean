import Choreff.Choreo.Subst

-- Choreography language typing rules.
--
-- Term judgment:     Θ ; Γ ⊢ M : T | ē
-- Handler judgment:  Θ ; Γ ⊢ H : F(p̄) | T' → T | ē
--
-- Γ : List Ty        — term context (de Bruijn; index 0 = head)
-- Θ : Finset PName   — process context (set of participant names)

namespace Choreff.Choreo

abbrev TyCtx := List Ty
abbrev PCtx  := Finset PName

-- ─── Process names mentioned in terms ────────────────────────────────────────

def pnEff : Effect → Finset PName
  | e => e.params.toFinset

def pnEffSet (ē : List Effect) : Finset PName :=
  ē.foldl (fun acc e => acc ∪ pnEff e) ∅

def pnTy : Ty → Finset PName
  | .arrow t1 ps ē t2 => ps.toFinset ∪ pnTy t1 ∪ pnTy t2 ∪ pnEffSet ē
  | .baseat _ p        => {p}

-- Process names of the innermost return type (strips arrow layers).
def pnTyInner : Ty → Finset PName
  | .baseat _ p    => {p}
  | .arrow _ _ _ t => pnTyInner t

-- Process names of every domain along the currying spine (contravariant positions).
def pnTyDom : Ty → Finset PName
  | .baseat _ _      => ∅
  | .arrow t1 _ _ t2 => pnTy t1 ∪ pnTyDom t2

mutual
  def pnVal (Γ : TyCtx) : Val → Finset PName
    | .var i       => match Γ[i]? with
                      | some t => pnTy t
                      | none   => ∅
    | .lam t body  => pnTy t ∪ pnChoreo (t :: Γ) body
    | .com p q     => {p, q}
    | .const _ p   => {p}
    -- | .raise eff   => pnEff eff

  def pnCHandler (Γ : TyCtx) : CHandler → Finset PName
    | .mk eff tx tk body_eff tr body_ret =>
        pnEff eff ∪ pnTy tx ∪ pnTy tk ∪ pnChoreo (tk :: tx :: Γ) body_eff
          ∪ pnTy tr ∪ pnChoreo (tr :: Γ) body_ret

  def pnChoreo (Γ : TyCtx) : Choreo → Finset PName
    | .val v           => pnVal Γ v
    | .app v m         => pnVal Γ v ∪ pnChoreo Γ m
    | .letIn t m1 m2   => pnTy t ∪ pnChoreo Γ m1 ∪ pnChoreo (t :: Γ) m2
    | .ite p m1 m2 m3  => {p} ∪ pnChoreo Γ m1 ∪ pnChoreo Γ m2 ∪ pnChoreo Γ m3
    | .select p q _ m  => {p, q} ∪ pnChoreo Γ m
    | .handle m h      => pnChoreo Γ m ∪ pnCHandler Γ h
    | .raise eff v     => pnEff eff ∪ pnVal Γ v
    | .call _ ps       => ps.toFinset
end

-- ─── Effect subtyping  (ē₁ ≤ ē₂  iff  ē₁ ⊆ ē₂) ─────────────────────────────

def EffSetNodup (ē : List Effect) : Prop := ∀ e ∈ ē, e.params.Nodup

def EffSet.Sub (Θ : PCtx) (e1 e2 : List Effect) : Prop := pnEffSet e2 ⊆ Θ ∧ e1 ⊆ e2 ∧ EffSetNodup e2

-- ─── Type subtyping ───────────────────────────────────────────────────────────

def TyEffNodup : Choreo.Ty → Prop
  | .baseat _ _      => True
  | .arrow t1 _ ē t2 => EffSetNodup ē ∧ TyEffNodup t1 ∧ TyEffNodup t2

/-- A well-formed term context: every type in it is well formed (`TyEffNodup`). -/
abbrev WFTyCtx (Γ : TyCtx) : Prop := ∀ t ∈ Γ, TyEffNodup t

theorem WFTyCtx.nil : WFTyCtx [] := fun _ h => absurd h List.not_mem_nil

@[simp] theorem WFTyCtx.nil_iff : WFTyCtx [] ↔ True := iff_true_intro WFTyCtx.nil

@[simp] theorem WFTyCtx.cons_iff {t : Ty} {Γ : TyCtx} :
    WFTyCtx (t :: Γ) ↔ TyEffNodup t ∧ WFTyCtx Γ := List.forall_mem_cons

@[simp] theorem WFTyCtx.append_iff {Δ Γ : TyCtx} :
    WFTyCtx (Δ ++ Γ) ↔ WFTyCtx Δ ∧ WFTyCtx Γ := List.forall_mem_append

theorem WFTyCtx.cons {t : Ty} {Γ : TyCtx} (ht : TyEffNodup t) (hΓ : WFTyCtx Γ) :
    WFTyCtx (t :: Γ) := by
  intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exacts [ht, hΓ x hx]

theorem WFTyCtx.head {t : Ty} {Γ : TyCtx} (h : WFTyCtx (t :: Γ)) : TyEffNodup t :=
  h t List.mem_cons_self

theorem WFTyCtx.tail {t : Ty} {Γ : TyCtx} (h : WFTyCtx (t :: Γ)) : WFTyCtx Γ :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem WFTyCtx.append {Δ Γ : TyCtx} (hΔ : WFTyCtx Δ) (hΓ : WFTyCtx Γ) : WFTyCtx (Δ ++ Γ) := by
  intro x hx; rcases List.mem_append.mp hx with hx | hx; exacts [hΔ x hx, hΓ x hx]

theorem WFTyCtx.of_append_left {Δ Γ : TyCtx} (h : WFTyCtx (Δ ++ Γ)) : WFTyCtx Δ :=
  fun x hx => h x (List.mem_append_left _ hx)

theorem WFTyCtx.of_append_right {Δ Γ : TyCtx} (h : WFTyCtx (Δ ++ Γ)) : WFTyCtx Γ :=
  fun x hx => h x (List.mem_append_right _ hx)

inductive TySub (Θ: PCtx): Ty → Ty → Prop where
  | baseat    (α : BaseTy) (p : PName) : p ∈ Θ → TySub Θ (.baseat α p) (.baseat α p)
  | arrow (t1 t1' t2 t2' : Ty) (ps ps' : List PName) (e1 e2 : List Effect) :
      TySub Θ t2 t1 → TySub Θ t1' t2' →
      pnTy (.arrow t1 ps e1 t1') ⊆ pnTy (.arrow t2 ps' e2 t2') →
      pnTy (.arrow t2 ps' e2 t2') ⊆ Θ →
      EffSet.Sub Θ e1 e2 →
      -- pn-tight: subtyping never adds participants (so a value's pn equals its type's)
      pnTy (.arrow t2 ps' e2 t2') ⊆ pnTy (.arrow t1 ps e1 t1') →
      TySub Θ (.arrow t1 ps e1 t1') (.arrow t2 ps' e2 t2')

mutual

theorem TyEffNodup.trans (Θ : PCtx) : ∀ {t1 t2}, TySub Θ t1 t2 → TyEffNodup t1 → TyEffNodup t2
  | _, _, .baseat _ _ hP, _ => by simp [TyEffNodup]
  | _, _, .arrow _ _ _ _ _ _ _ _ hSub1 hSub2 _ _ hEffSub _, ⟨hEff, hDom', hCodom'⟩ => by
      exact ⟨hEffSub.2.2, TyEffNodup.conv Θ hSub1 hDom', TyEffNodup.trans Θ hSub2 hCodom'⟩

theorem TyEffNodup.conv (Θ : PCtx) : ∀ {t1 t2}, TySub Θ t1 t2 → TyEffNodup t2 → TyEffNodup t1
  | _, _, .baseat _ _ hP, _ => by simp [TyEffNodup]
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
effect clause: the continuation type `T₂ →_r̄^ē T` with the handler's parameters as its
participants and no latent effects, `T₂ →_p̄^∅ T`.  Measuring `k` at its own annotation
would make the premise trivial whenever the clause uses `k`; the stub only contributes
`p̄` and the return type, both already accounted for (`p̄` directly, `T` by the return
clause, whose type it is). -/
def CHandler.contStub (h : CHandler) : Ty :=
  match h.contVarTy with
  | .arrow t₂ _ _ t => .arrow t₂ h.eff.params [] t
  | t => t

/-- [THandle]'s pn-tight premise: every process of the continuation annotation `tk` is a
parameter or occurs in a clause, the effect clause measured with `k` at the stub
`T₂ →_p̄^∅ T` (`CHandler.contStub`).  Being a statement about `pn`, it is stable under
renaming, weakening and (tight) substitution, because all three leave `pn` alone (up to
the renaming's image). -/
def TkTight (Γ : TyCtx) (h : CHandler) : Prop :=
  pnTy h.contVarTy ⊆ h.eff.params.toFinset ∪
    pnChoreo (h.contStub :: h.effVarTy :: Γ) h.effBody ∪ pnChoreo (h.retVarTy :: Γ) h.retBody

-- ─── Mutually recursive typing judgments ─────────────────────────────────────

-- TypedC F D Θ Γ M T ē  :=  Θ ; Γ ⊢_{F,D}  M : T | ē
--
-- TypedH has been inlined into the handle constructor; TypedC is no longer mutually recursive,
-- so the `induction` tactic works on it directly.
inductive TypedC (F : List CEffSig) (D : List CProcDef)
    : PCtx → TyCtx → Choreo → Ty → List Effect → Prop where

  -- [TCom]   p, q ∈ Θ
  | com (Θ : PCtx) (Γ : TyCtx) (p q : PName) (α : BaseTy) :
      p ∈ Θ → q ∈ Θ →
      TypedC F D Θ Γ (.val (.com p q)) (.arrow (.baseat α p) [] [] (.baseat α q)) []

  -- [TSel]   p, q ∈ Θ
  | sel (Θ : PCtx) (Γ : TyCtx) (p q : PName) (l : BrLabel) (m : Choreo) (t : Ty) (ē : List Effect) :
      p ∈ Θ → q ∈ Θ →
      TypedC F D Θ Γ m t ē →
      TypedC F D Θ Γ (.select p q l m) t ē

  -- [TVar]   Γ[x] = T,  pn(T) ⊆ Θ
  | var (Θ : PCtx) (Γ : TyCtx) (x : Nat) (t : Ty) :
      Γ[x]? = some t →
      pnTy t ⊆ Θ →
      TypedC F D Θ Γ (.val (.var x)) t []

  -- [TConst]   p ∈ Θ
  | const (Θ : PCtx) (Γ : TyCtx) (c : Const) (p : PName) :
      p ∈ Θ →
      TypedC F D Θ Γ (.val (.const c p)) (.baseat (constTy c) p) []

  -- [TAbs]
  | abs (Θ : PCtx) (Γ : TyCtx) (t t' : Ty) (ps : List PName) (ē : List Effect) (body : Choreo) :
      TypedC F D (pnTy (.arrow t ps ē t')) (t :: Γ) body t' ē →
      TyEffNodup t →
      pnTy (.arrow t ps ē t') ⊆ Θ →
      -- pn-tight: no participant slack in the annotation (neither in p̄ nor in the latent row)
      ps.toFinset ∪ pnEffSet ē ⊆ pnTy t ∪ pnChoreo (t :: Γ) body →
      TypedC F D Θ Γ (.val (.lam t body)) (.arrow t ps ē t') []

  -- [TApp]
  --   pn-tight: the function's latent row ē₁ is only required to be contained in the
  --   ambient row ē (algorithmic), instead of being widened to ē by subtyping, which
  --   would add participants to the function's type.
  | app (Θ : PCtx) (Γ : TyCtx) (v : Val) (m : Choreo) (t t' : Ty) (ps : List PName) (ē₁ ē : List Effect) :
      TypedC F D Θ Γ (.val v) (.arrow t ps ē₁ t') ē →
      ē₁ ⊆ ē →
      TypedC F D Θ Γ m t ē →
      TypedC F D Θ Γ (.app v m) t' ē

  -- [TIf]
  | ite (Θ : PCtx) (Γ : TyCtx) (m m1 m2 : Choreo) (p : PName) (t : Ty) (ē : List Effect) :
      p ∈ Θ →
      TypedC F D Θ Γ m (.baseat "Bool" p) ē →
      TypedC F D Θ Γ m1 t ē →
      TypedC F D Θ Γ m2 t ē →
      TypedC F D Θ Γ (.ite p m m1 m2) t ē

  -- [TLet]
  | letIn (Θ : PCtx) (Γ : TyCtx) (t1 t2 : Ty) (m1 m2 : Choreo) (ē : List Effect) :
      TypedC F D Θ Γ m1 t1 ē →
      TypedC F D Θ (t1 :: Γ) m2 t2 ē →
      TypedC F D Θ Γ (.letIn t1 m1 m2) t2 ē

  -- [TDef]   (f(q̄):T|ē=M) ∈ D,  |p̄|=|q̄|,  distinct(p̄),  p̄ ⊆ Θ
  --          The premise p̄ ⊆ Θ is not in the paper. It makes the rule stricter: every
  --          process a call names must be in scope, also those its type does not mention.
  | call (Θ : PCtx) (Γ : TyCtx) (f : ProcName)
         (ps qs : List PName) (t : Ty) (ē : List Effect) (body : Choreo) :
      ⟨f, qs, t, ē, body⟩ ∈ D →
      ps.length = qs.length →
      ps.Nodup →
      ps.toFinset ⊆ Θ →
      TypedC F D Θ Γ (.call f ps)
        (substPNamesTy qs ps t)
        (substPNamesEffSet qs ps ē)

  -- [THandle]  (THandler inlined)
  --   (F(q̄):T₁'→T₂') ∈ 𝔽 (q̄ = sig.params),  |p̄|=|q̄|,  distinct(p̄)
  --   t₁ = T₁'[q̄:=p̄],  t₂ = T₂'[q̄:=p̄],  tk = t₂ →_r̄^ē t,  p̄ ⊆ pn(tk) ⊆ Θ,  TkTight
  --   In h.effBody: index 0 = k (type tk), index 1 = x (type t₁)
  --   In h.retBody: index 0 = x (type t₂)
  | handle (Θ : PCtx) (Γ : TyCtx) (m : Choreo) (h : CHandler)
           (t : Ty) (ē : List Effect) (rs : List PName) (sig : CEffSig) :
      sig ∈ F →
      sig.name = h.eff.name →
      h.eff.params.length = sig.params.length →
      h.eff.params.Nodup →
      h.effVarTy = substPNamesTy sig.params h.eff.params sig.argType →
      h.contVarTy = .arrow (substPNamesTy sig.params h.eff.params sig.retType) rs ē t →
      h.eff.params.toFinset ⊆ pnTy h.contVarTy ∧ pnTy h.contVarTy ⊆ Θ →
      TypedC F D (pnTy h.contVarTy) (h.contVarTy :: h.effVarTy :: Γ) h.effBody t ē →
      TypedC F D (pnTy h.contVarTy) (h.retVarTy :: Γ) h.retBody t ē →
      TypedC F D h.eff.params.toFinset Γ m h.retVarTy (h.eff :: ē) →
      -- pn-tight: no slack in the continuation annotation.
      TkTight Γ h →
      TypedC F D Θ Γ (.handle m h) t ē

  -- [TRaise]  p̄ ⊆ Θ, where the paper requires p̄ = Θ. The weaker premise is what lets Θ grow
  --   (`TypedC.mono_pctx`), which preservation and substitution use. It types no more
  --   handleable raises: Θ only shrinks from a term to its subterms ([TAbs], [THandle]),
  --   and [THandle] types the handled term at Θ = p̄, so a raise of F(p̄) under a handler
  --   of F(p̄) has p̄ ⊆ Θ ⊆ p̄. A raise typed at a larger Θ can only escape unhandled, and
  --   the paper's results about whole programs concern programs without unhandled effects.
  -- | raise (Θ : PCtx) (Γ : TyCtx) (ps qs : List PName)
  --         (t1 t2 : Ty) (sig : CEffSig) (eff : Effect) :
  --     sig ∈ F →
  --     ps.toFinset ⊆ Θ →
  --     sig.name = eff.name →
  --     sig.params = qs →
  --     eff.params = ps →
  --     ps.length = qs.length →
  --     ps.Nodup →
  --     t1 = substPNamesTy qs ps sig.argType →
  --     t2 = substPNamesTy qs ps sig.retType →
  --     TypedC F D Θ Γ (.val (.raise eff)) (.arrow t1 [] [eff] t2) []
  | raise (Θ : PCtx) (Γ : TyCtx) (sig : CEffSig) (eff : Effect) (v : Val) :
      sig ∈ F →
      sig.name = eff.name →
      sig.params.length = eff.params.length →
      eff.params.Nodup →
      eff.params.toFinset ⊆ Θ →
      TypedC F D Θ Γ (.val v) (substPNamesTy sig.params eff.params sig.argType) [] →
      TypedC F D Θ Γ (.raise eff v) (substPNamesTy sig.params eff.params sig.retType) [eff]

  -- [TSub]  t ≤ t',  ē₁ ≤ ē₂
  | sub (Θ : PCtx) (Γ : TyCtx) (m : Choreo) (t t' : Ty) (ē1 ē2 : List Effect) :
      TypedC F D Θ Γ m t ē1 →
      TySub Θ t t' →
      EffSet.Sub Θ ē1 ē2 →
      TypedC F D Θ Γ m t' ē2

/-- [THandle] with the signature's parameters named `qs` and the two scope premises
separate: the shape most proofs build it in. -/
theorem TypedC.handle_qs {F : List CEffSig} {D : List CProcDef} (Θ : PCtx) (Γ : TyCtx)
    (m : Choreo) (h : CHandler) (t : Ty) (ē : List Effect) (qs rs : List PName)
    (sig : CEffSig) (hSig : sig ∈ F) (hName : sig.name = h.eff.name) (hSigPs : sig.params = qs)
    (hLen : h.eff.params.length = qs.length) (hNodup : h.eff.params.Nodup)
    (hT1 : h.effVarTy = substPNamesTy qs h.eff.params sig.argType)
    (hTk : h.contVarTy = .arrow (substPNamesTy qs h.eff.params sig.retType) rs ē t)
    (hIn : h.eff.params.toFinset ⊆ pnTy h.contVarTy) (hTkPn : pnTy h.contVarTy ⊆ Θ)
    (hEff : TypedC F D (pnTy h.contVarTy) (h.contVarTy :: h.effVarTy :: Γ) h.effBody t ē)
    (hRet : TypedC F D (pnTy h.contVarTy) (h.retVarTy :: Γ) h.retBody t ē)
    (hm : TypedC F D h.eff.params.toFinset Γ m h.retVarTy (h.eff :: ē))
    (hTT : TkTight Γ h) : TypedC F D Θ Γ (.handle m h) t ē := by
  subst hSigPs
  exact .handle Θ Γ m h t ē rs sig hSig hName hLen hNodup hT1 hTk ⟨hIn, hTkPn⟩ hEff hRet hm hTT

-- ─── Well-Formedness of Definitions ──────────────────────────────────────────

-- Well-formedness of a single effect signature:
-- Declared parameters are distinct, and both argument and return types
-- mention only the declared parameter names.
def WFEffSig (sig : CEffSig) : Prop :=
  sig.params.Nodup ∧ pnTy sig.argType ⊆ sig.params.toFinset ∧ pnTy sig.retType ⊆ sig.params.toFinset
  ∧ TyEffNodup sig.argType ∧ TyEffNodup sig.retType

-- Well-formedness of all effect signatures.
-- Requires distinct effect names so that lookup by name is unambiguous.
def WFEffSigs (F : List CEffSig) : Prop :=
  (F.map (·.name)).Nodup ∧ ∀ sig ∈ F, WFEffSig sig

-- Well-formedness of a single procedure definition:
-- Declared parameters are distinct, the body is closed and well-typed
-- under the declared parameter list, and all process names in the result
-- type and effect set are among the declared parameters.
def WFProcDef (F : List CEffSig) (D : List CProcDef) (d : CProcDef) : Prop :=
  ¬d.params.isEmpty ∧
  d.params.Nodup ∧ TypedC F D d.params.toFinset [] d.body d.ty d.effs ∧
  pnTy d.ty ⊆ d.params.toFinset ∧ pnEffSet d.effs ⊆ d.params.toFinset
  ∧ TyEffNodup d.ty ∧ EffSetNodup d.effs

-- Well-formedness of all procedure definitions.
-- Requires distinct procedure names so that lookup by name is unambiguous.
def WFProcDefs (F : List CEffSig) (D : List CProcDef) : Prop :=
  (D.map (·.name)).Nodup ∧ ∀ d ∈ D, WFProcDef F D d

end Choreff.Choreo

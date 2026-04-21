import Choreff.Choreo.Syntax
import Choreff.Choreo.Subst

-- Choreography language typing rules.
--
-- Term judgment:     Θ ; Γ ⊢ M : T | ē
-- Handler judgment:  Θ ; Γ ⊢ H : F(p̄) | T' → T | ē
--
-- Γ : List Ty  — term context (de Bruijn; index 0 = head)

namespace Choreff.Choreo

abbrev TyCtx := List Ty
abbrev PCtx  := List PName

-- ─── Effect subtyping  (ē₁ ≤ ē₂  iff  ē₁ ⊆ ē₂) ─────────────────────────────

def EffRow.sub (e1 e2 : List Effect) : Prop :=
  ∀ e, e ∈ e1 → e ∈ e2

-- ─── Type subtyping ───────────────────────────────────────────────────────────

inductive TySub : Ty → Ty → Prop where
  | at    (α : BaseTy) (p : PName) : TySub (.at α p) (.at α p)
  | arrow (ps : List PName) (t2 t1 t1' t2' : Ty) (e1 e2 : List Effect) :
      TySub t2 t1 → TySub t1' t2' → EffRow.sub e1 e2 →
      TySub (.arrow t1 ps e1 t1') (.arrow t2 ps e2 t2')

-- ─── Process names mentioned in terms ────────────────────────────────────────

def pnEff : Effect → List PName
  | e => e.params

def pnTy : Ty → List PName
  | .arrow t1 ps ē t2 => ps ++ pnTy t1 ++ pnTy t2 ++ ē.foldl (fun acc e => acc ++ pnEff e) []
  | .at _ p           => [p]

mutual
  def pnVal (Γ : TyCtx) : Val → List PName
    | .var i       => match Γ[i]? with
                      | some t => pnTy t
                      | none   => []  -- Unbound variable
    | .lam t body  => pnTy t ++ pnChoreo Γ body
    | .com p q     => [p, q]
    | .const _ p   => [p]
    | .raise eff   => pnEff eff

  def pnCHandler (Γ : TyCtx) : CHandler → List PName
    | .mk eff tx tk body_eff tr body_ret =>
        pnEff eff ++ pnTy tx ++ pnTy tk ++ pnChoreo Γ body_eff ++ pnTy tr ++ pnChoreo Γ body_ret

  def pnChoreo (Γ : TyCtx) : Choreo → List PName
    | .val v           => pnVal Γ v
    | .app m1 m2       => pnChoreo Γ m1 ++ pnChoreo Γ m2
    | .letIn t m1 m2   => pnTy t ++ pnChoreo Γ m1 ++ pnChoreo (t :: Γ) m2
    | .ite p m1 m2 m3  => [p] ++ pnChoreo Γ m1 ++ pnChoreo Γ m2 ++ pnChoreo Γ m3
    | .select p q _ m  => [p, q] ++ pnChoreo Γ m
    | .handle m h      => pnChoreo Γ m ++ pnCHandler Γ h
    | .call _ ps       => ps
end

-- ─── Mutually recursive typing judgments ─────────────────────────────────────

mutual

  -- TypedC F D Θ Γ M T ē  :=  Θ ; Γ ⊢_{F,D}  M : T | ē
  inductive TypedC (F : List CEffSig) (D : List CProcDef)
      : PCtx → TyCtx → Choreo → Ty → List Effect → Prop where

    -- [TCom]   p, q ∈ Θ
    | com (Θ : PCtx) (Γ : TyCtx) (p q : PName) (α : BaseTy) :
        p ∈ Θ → q ∈ Θ →
        TypedC F D Θ Γ (.val (.com p q)) (.arrow (.at α p) [] [] (.at α q)) []

    -- [TSel]   p, q ∈ Θ
    | sel (Θ : PCtx) (Γ : TyCtx) (p q : PName) (l : BrLabel) (m : Choreo) (t : Ty) (ē : List Effect) :
        p ∈ Θ → q ∈ Θ →
        TypedC F D Θ Γ m t ē →
        TypedC F D Θ Γ (.select p q l m) t ē

    -- [TVar]   Γ[x] = T,  pn(T) ⊆ Θ
    | var (Θ : PCtx) (Γ : TyCtx) (x : Nat) (t : Ty) :
        Γ[x]? = some t →
        (∀ p, p ∈ pnTy t → p ∈ Θ) →
        TypedC F D Θ Γ (.val (.var x)) t []

    -- [TConst]   p ∈ Θ
    | const (Θ : PCtx) (Γ : TyCtx) (c : Const) (p : PName) (α : BaseTy) :
        p ∈ Θ →
        TypedC F D Θ Γ (.val (.const c p)) (.at α p) []

    -- [TAbs]   pn(T →_p̄^ē T') = Θ' ⊆ Θ
    | abs (Θ Θ' : PCtx) (Γ : TyCtx) (t t' : Ty) (ps : List PName) (ē : List Effect) (body : Choreo) :
        Θ' ⊆ Θ →
        pnTy (.arrow t ps ē t') = Θ' →
        TypedC F D Θ' (t :: Γ) body t' ē →
        TypedC F D Θ Γ (.val (.lam t body)) (.arrow t ps ē t') []

    -- [TApp]
    | app (Θ : PCtx) (Γ : TyCtx) (m1 m2 : Choreo) (t t' : Ty) (ps : List PName) (ē : List Effect) :
        TypedC F D Θ Γ m1 (.arrow t ps ē t') ē →
        TypedC F D Θ Γ m2 t ē →
        TypedC F D Θ Γ (.app m1 m2) t' ē

    -- [TIf]   p ∈ Θ
    | ite (Θ : PCtx) (Γ : TyCtx) (m m1 m2 : Choreo) (p : PName) (t : Ty) (ē : List Effect) :
        p ∈ Θ →
        TypedC F D Θ Γ m (.at "Bool" p) ē →
        TypedC F D Θ Γ m1 t ē →
        TypedC F D Θ Γ m2 t ē →
        TypedC F D Θ Γ (.ite p m m1 m2) t ē

    -- [TLet]
    | letIn (Θ : PCtx) (Γ : TyCtx) (t1 t2 : Ty) (m1 m2 : Choreo) (ē : List Effect) :
        TypedC F D Θ Γ m1 t1 ē →
        TypedC F D Θ (t1 :: Γ) m2 t2 ē →
        TypedC F D Θ Γ (.letIn t1 m1 m2) t2 ē

    -- [TDef]   (f(q̄):T|ē=M) ∈ D,  |p̄|=|q̄|,  distinct(p̄)
    | call (Θ : PCtx) (Γ : TyCtx) (f : ProcName)
           (ps qs : List PName) (t : Ty) (ē : List Effect) (body : Choreo) :
        ⟨f, qs, t, ē, body⟩ ∈ D →
        ps.length = qs.length →
        ps.Nodup →
        TypedC F D Θ Γ (.call f ps)
          (substPNamesTy qs ps t)
          (substPNamesEffRow qs ps ē)

    -- [THandle]
    | handle (Θ ps : PCtx) (Γ : TyCtx) (m : Choreo) (h : CHandler) (t t' : Ty) (ē : List Effect) :
        TypedH F D Θ Γ h t' t ē →
        TypedC F D ps Γ m t' (h.eff :: ē) →
        TypedC F D Θ Γ (.handle m h) t ē

    -- [TRaise]
    | raise (Θ : PCtx) (Γ : TyCtx) (ps qs rs : List PName)
            (t1 t2 : Ty) (sig : CEffSig) (eff : Effect) :
        sig ∈ F →
        sig.name = eff.name →
        sig.params = qs →
        eff.params = ps →
        ps.length = qs.length →
        ps.Nodup →
        t1 = substPNamesTy qs ps sig.argType →
        t2 = substPNamesTy qs ps sig.retType →
        (∀ p, p ∈ pnTy (.arrow t1 rs [eff] t2) → p ∈ Θ) →
        TypedC F D Θ Γ (.val (.raise eff)) (.arrow t1 rs [eff] t2) []

    -- [TSub]
    | sub (Θ : PCtx) (Γ : TyCtx) (m : Choreo) (t1 t2 : Ty) (ē1 ē2 : List Effect) :
        TypedC F D Θ Γ m t1 ē1 →
        TySub t1 t2 →
        EffRow.sub ē1 ē2 →
        TypedC F D Θ Γ m t2 ē2

  -- TypedH F D Θ Γ H T' T ē  :=  Θ ; Γ ⊢ H : F(p̄) | T' → T | ē
  inductive TypedH (F : List CEffSig) (D : List CProcDef)
      : PCtx → TyCtx → CHandler → Ty → Ty → List Effect → Prop where

    -- [THandler]
    --   (F(q̄):T₁'→T₂') ∈ 𝔽,  |p̄|=|q̄|,  distinct(p̄),  p̄ ⊆ Θ
    --   T₁ = T₁'[q̄:=p̄],  T_k = T₂'[q̄:=p̄] →_r̄^ē T,  pn(T_k) = p̄
    --   In h.effBody: index 0 = k (type T_k), index 1 = x (type T₁)
    --   In h.retBody: index 0 = x (type T₂)
    | handler (Θ : PCtx) (Γ : TyCtx) (h : CHandler) (t t1 t2 tk : Ty)
              (ē : List Effect) (qs rs : List PName) (sig : CEffSig) :
        sig ∈ F →
        sig.name = h.eff.name →
        sig.params = qs →
        h.eff.params.length = qs.length →
        h.eff.params.Nodup →
        (∀ p, p ∈ h.eff.params → p ∈ Θ) →
        t1 = substPNamesTy qs h.eff.params sig.argType →
        t2 = substPNamesTy qs h.eff.params sig.retType →
        tk = .arrow t2 rs ē t →
        pnTy tk = h.eff.params →
        TypedC F D Θ (tk :: t1 :: Γ) h.effBody t ē →
        TypedC F D Θ (t2 :: Γ)       h.retBody t ē →
        TypedH F D Θ Γ h t2 t ē

    -- [THdlSub]   ē₁ ≤ ē₂
    | sub (Θ : PCtx) (Γ : TyCtx) (h : CHandler) (t1 t2 : Ty) (ē1 ē2 : List Effect) :
        TypedH F D Θ Γ h t1 t2 ē1 →
        EffRow.sub ē1 ē2 →
        TypedH F D Θ Γ h t1 t2 ē2

end

end Choreff.Choreo

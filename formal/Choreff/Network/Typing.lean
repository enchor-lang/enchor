import Choreff.Network.Syntax
import Choreff.Network.Semantics
import Mathlib.Data.Finset.Basic

-- Network language typing rules.
--
-- Judgment:  Θ ; Γ ⊢ P : τ | ē
--   Θ : List PName   — process names in scope
--   Γ : List Ty      — term context (de Bruijn; index 0 = head)
--   P : Proc
--   τ : Ty
--   ē : List Effect  — effect row

namespace Choreff.Network

abbrev TyCtx := List Ty
abbrev PCtx  := Finset PName

-- Canonical type of a constant (type(c) = α)
def constTy : Const → BaseTy
  | .bool _ => "Bool"
  | .unit   => "Unit"

-- ─── Process names mentioned in terms ────────────────────────────────────────

def pnEff : Effect → Finset PName
  | e => e.params.toFinset

def pnEffRow (ē : List Effect) : Finset PName :=
  ē.foldl (fun acc e => acc ∪ pnEff e) ∅

def pnTy : Ty → Finset PName
  | .arrow t1 ē t2 => pnTy t1 ∪ pnTy t2 ∪ pnEffRow ē
  | .base _        => ∅
  | .bot           => ∅

mutual

def pnVal (Γ : TyCtx) : Val → Finset PName
  | .var _       => ∅
  | .lam t body  => pnTy t ∪ pnProc (t :: Γ) body
  | .const _     => ∅
  | .send p      => {p}
  | .recv p      => {p}
  | .bot         => ∅
  -- | .raise eff   => pnEff eff
  | .fix t1 t2 body  => pnTy t1 ∪ pnTy t2 ∪ pnProc (t2 :: t1 :: Γ) body

def pnProc (Γ : TyCtx) : Proc → Finset PName
  | .val v           => pnVal Γ v
  | .app P1 P2       => pnProc Γ P1 ∪ pnProc Γ P2
  | .ite P P1 P2     => pnProc Γ P ∪ pnProc Γ P1 ∪ pnProc Γ P2
  | .select p _ P    => {p} ∪ pnProc Γ P
  | .offer p branches =>
      {p} ∪ pnBranches Γ branches
  | .handle P hdl    =>
      pnProc Γ P ∪ pnHandler Γ hdl
  | .raise e P       => pnEff e ∪ pnProc Γ P
  | .call _ ps       => ps.toFinset
  | .mu t P          => pnTy t ∪ pnProc (t :: .bot :: Γ) P

-- Union of `pnProc` over the bodies of an `offer`'s branches.
-- Kept as a separate function (rather than an inlined `foldl`) so that the
-- recursive call `pnProc Γ P` is a structural subterm of the branch list.
def pnBranches (Γ : TyCtx) : List (BrLabel × Proc) → Finset PName
  | []             => ∅
  | (_, P) :: rest => pnProc Γ P ∪ pnBranches Γ rest

def pnHandler (Γ : TyCtx) : Handler → Finset PName
  | .mk eff tx tk P_eff tr P_ret =>
      pnEff eff ∪ pnTy tx ∪ pnTy tk ∪ pnProc (tk :: tx :: Γ) P_eff
        ∪ pnTy tr ∪ pnProc (tr :: Γ) P_ret

end

-- ─── Effect subtyping ─────────────────────────────────────────────────────────
--
-- ē₁ ≤ ē₂  iff  ē₁ ⊆ ē₂  (effect rows are sets)

def EffRow.sub (Θ : PCtx) (e1 e2 : List Effect) : Prop := e1 ⊆ e2 ∧ pnEffRow e2 ⊆ Θ

-- ─── Type subtyping ───────────────────────────────────────────────────────────
--
--   α ≤ α
--   ⊥ ≤ ⊥
--   T₂ ≤ T₁   T₁' ≤ T₂'   ē₁ ≤ ē₂
--   ────────────────────────────────
--   T₁ →^ē₁ T₁'  ≤  T₂ →^ē₂ T₂'
--
-- ⊥ is related only to itself: applying ⊥ is typed by [NTAppBot], not by
-- unfolding ⊥ to an arrow type, so no arrow type has ⊥ as a value.

inductive TySub (Θ : PCtx) : Ty → Ty → Prop where
  | base  (α : BaseTy) : TySub Θ (.base α) (.base α)
  | bot   : TySub Θ .bot .bot
  | arrow (t2 t1 t1' t2' : Ty) (e1 e2 : List Effect) :
      TySub Θ t2 t1 →
      TySub Θ t1' t2' →
      EffRow.sub Θ e1 e2 →
      TySub Θ (.arrow t1 e1 t1') (.arrow t2 e2 t2')
  | trans (t1 t2 t3 : Ty) :
      TySub Θ t1 t2 →
      TySub Θ t2 t3 →
      TySub Θ t1 t3


def TySub.refl (Θ : PCtx) (t : Ty) (h : pnTy t ⊆ Θ) : TySub Θ t t :=
  match t with
  | .base α => TySub.base α
  | .bot     => TySub.bot
  | .arrow t1 e t2 => by
      simp [pnTy] at h
      exact TySub.arrow t1 t1 t2 t2 e e
        (TySub.refl Θ t1 (Finset.Subset.trans Finset.subset_union_left h))
        (TySub.refl Θ t2 (Finset.Subset.trans (.trans Finset.subset_union_left Finset.subset_union_right) h))
        (by simp [EffRow.sub]; exact Finset.Subset.trans (.trans Finset.subset_union_right Finset.subset_union_right) h)

-- ─── Typing judgment ──────────────────────────────────────────────────────────
--
-- TypedN F D Θ Γ P τ ē  :=  Θ ; Γ ⊢_F,D  P : τ | ē

/-- The body of a `μ` (branch `handler-muoffer`): an offer, or `⊥`. -/
def MuBody : Proc → Prop
  | .val .bot   => True
  | .offer _ _  => True
  | _           => False

theorem MuBody.shift {P : Proc} (c d : Nat) (h : MuBody P) : MuBody (shiftProc c d P) := by
  match P, h with
  | .val .bot, _ => simp [shiftProc, shiftVal, MuBody]
  | .offer _ _, _ => simp [shiftProc, MuBody]

theorem MuBody.subst {P : Proc} (i : Nat) (v : Val) (h : MuBody P) :
    MuBody (substProc i v P) := by
  match P, h with
  | .val .bot, _ => simp [substProc, substVal, MuBody]
  | .offer _ _, _ => simp [substProc, MuBody]

theorem MuBody.substPNames {P : Proc} (qs ps : List PName) (h : MuBody P) :
    MuBody (substPNamesProc qs ps P) := by
  match P, h with
  | .val .bot, _ => simp [substPNamesProc, substPNamesVal, MuBody]
  | .offer _ _, _ => simp [substPNamesProc, MuBody]

inductive TypedN (F : List EffSig) (D : List ProcDef)
    : PCtx → TyCtx → Proc → Ty → List Effect → Prop where

  -- [NTBot]   ⊥ has type ⊥ with no effects, in any context
  | bot (Θ : PCtx) (Γ : TyCtx) :
      TypedN F D Θ Γ (.val .bot) .bot []

  -- [NTVar]
  | var (Θ : PCtx) (Γ : TyCtx) (x : Nat) (τ : Ty) :
      Γ[x]? = some τ →
      pnTy τ ⊆ Θ →
      TypedN F D Θ Γ (.val (.var x)) τ []

  -- [NTConst]
  | const (Θ : PCtx) (Γ : TyCtx) (c : Const) :
      TypedN F D Θ Γ (.val (.const c)) (.base (constTy c)) []

  -- [NTSend]   p ∈ Θ
  | send (Θ : PCtx) (Γ : TyCtx) (p : PName) (τ : Ty) :
      p ∈ Θ →
      pnTy τ ⊆ Θ →
      TypedN F D Θ Γ (.val (.send p)) (.arrow τ [] .bot) []

  -- [NTRecv]   p ∈ Θ
  | recv (Θ : PCtx) (Γ : TyCtx) (p : PName) (τ : Ty) :
      p ∈ Θ →
      pnTy τ ⊆ Θ →
      TypedN F D Θ Γ (.val (.recv p)) (.arrow .bot [] τ) []

  -- [NTAbs]
  | abs (Θ : PCtx) (Γ : TyCtx) (τ τ' : Ty) (ē : List Effect) (body : Proc) :
      TypedN F D Θ (τ :: Γ) body τ' ē →
      pnTy (.arrow τ ē τ') ⊆ Θ →
      TypedN F D Θ Γ (.val (.lam τ body)) (.arrow τ ē τ') []

  -- [NTApp]
  | app (Θ : PCtx) (Γ : TyCtx) (P1 P2 : Proc) (τ τ' : Ty) (ē : List Effect) :
      TypedN F D Θ Γ P1 (.arrow τ ē τ') ē →
      TypedN F D Θ Γ P2 τ ē →
      TypedN F D Θ Γ (.app P1 P2) τ' ē

  -- [NTAppBot]   P₁ : ⊥ | ē,  P₂ : ⊥ | ē  ⟹  P₁ P₂ : ⊥ | ē
  --   An application at a process with no part in the function's type: the
  --   function, its argument and its result all project to ⊥ (pn-tight typing
  --   guarantees there is no other case), and `pBot` reduces `⊥ ⊥` to `⊥`.
  | appBot (Θ : PCtx) (Γ : TyCtx) (P1 P2 : Proc) (ē : List Effect) :
      TypedN F D Θ Γ P1 .bot ē →
      TypedN F D Θ Γ P2 .bot ē →
      TypedN F D Θ Γ (.app P1 P2) .bot ē

  -- [NTIf]
  | ite (Θ : PCtx) (Γ : TyCtx) (P P1 P2 : Proc) (τ : Ty) (ē : List Effect) :
      TypedN F D Θ Γ P (.base "Bool") ē →
      TypedN F D Θ Γ P1 τ ē →
      TypedN F D Θ Γ P2 τ ē →
      TypedN F D Θ Γ (.ite P P1 P2) τ ē

  -- [NTCho]   p ∈ Θ
  | choose (Θ : PCtx) (Γ : TyCtx) (p : PName) (l : BrLabel) (P : Proc) (τ : Ty) (ē : List Effect) :
      p ∈ Θ →
      TypedN F D Θ Γ P τ ē →
      TypedN F D Θ Γ (.select p l P) τ ē

  -- [NTOff]   p ∈ Θ, branches non-empty, all branches have type τ | ē
  --   (non-emptiness matters: with `branches = []` the ∀-premise is vacuous
  --   and would otherwise leave τ, ē unconstrained; a `branches = []` offer
  --   can also never take a step, so excluding it costs no expressiveness)
  | offer (Θ : PCtx) (Γ : TyCtx) (p : PName) (branches : List (BrLabel × Proc))
          (τ : Ty) (ē : List Effect) :
      p ∈ Θ →
      branches ≠ [] →
      (∀ l P, (l, P) ∈ branches → TypedN F D Θ Γ P τ ē) →
      TypedN F D Θ Γ (.offer p branches) τ ē

  -- [NTMu]   μk:τk. P  :  τ | ē   where τk = ⊥ →^ē τ   (branch `handler-muoffer`)
  --   P is typed under two binders: idx 0 = k : τk, idx 1 = x : ⊥
  --   P is an offer or ⊥ (`MuBody`): `μ`'s own rules read its head, and nothing else
  --   rewrites it (the prophecy congruence under `μ` only reaches into branches).
  | mu (Θ : PCtx) (Γ : TyCtx) (τk τ : Ty) (ē : List Effect) (P : Proc) :
      τk = .arrow .bot ē τ →
      pnTy τk ⊆ Θ →
      MuBody P →
      TypedN F D Θ (τk :: .bot :: Γ) P τ ē →
      TypedN F D Θ Γ (.mu τk P) τ ē

  -- [NTFix]   μ f. λ x:τ. body  :  τ →^ē τ'
  --   body is typed under two binders: idx 0 = x : τ, idx 1 = f : τ →^ē τ'
  | fix (Θ : PCtx) (Γ : TyCtx) (τ τ' : Ty) (ē : List Effect) (body : Proc) :
      TypedN F D Θ (τ :: .arrow τ ē τ' :: Γ) body τ' ē →
      pnTy (.arrow τ ē τ') ⊆ Θ →
      TypedN F D Θ Γ (.val (.fix (.arrow τ ē τ') τ body)) (.arrow τ ē τ') []

  -- [NTDef]   (f(q̄):τ|ē=P) ∈ D,  |p̄|=|q̄|,  distinct(p̄),  p̄ ⊆ Θ
  | call (Θ : PCtx) (Γ : TyCtx) (f : ProcName)
         (ps qs : List PName) (τ : Ty) (ē : List Effect) (body : Proc) :
      ⟨f, qs, τ, ē, body⟩ ∈ D →
      ps.length = qs.length →
      ps.Nodup →
      (∀ p, p ∈ ps → p ∈ Θ) →
      TypedN F D Θ Γ (.call f ps) (substPNamesTy qs ps τ) (substPNamesEffRow qs ps ē)

  -- [NTHandle]
  --   In h.effBody: index 0 = k (continuation), index 1 = x (effect arg)
  --   In h.retBody: index 0 = x (return value)
  | handle (Θ : PCtx) (Γ : TyCtx) (qs : List PName) (P : Proc) (h : Handler)
           (τ : Ty)(ē : List Effect) (sig : EffSig) :
      sig ∈ F →
      sig.name = h.eff.name →
      sig.params = qs →
      h.eff.params.length = qs.length →
      h.eff.params.Nodup →
      h.effVarTy = substPNamesTy qs h.eff.params sig.argType →
      h.contVarTy = .arrow (substPNamesTy qs h.eff.params sig.retType) ē τ →
      h.eff.params.toFinset ⊆ Θ →
      TypedN F D Θ (h.contVarTy :: h.effVarTy :: Γ) h.effBody τ ē →
      TypedN F D Θ (h.retVarTy :: Γ) h.retBody τ ē →
      TypedN F D Θ Γ P h.retVarTy (h.eff :: ē) →
      TypedN F D Θ Γ (.handle P h) τ ē

  -- [NTRaise]   (F(q̄):τ₁→τ₂) ∈ 𝔽,  |p̄|=|q̄|,  distinct(p̄),  p̄ ⊆ Θ
  -- | raise (Θ : PCtx) (Γ : TyCtx) (ps qs : List PName) (τ₁ τ₂ : Ty) (sig : EffSig) (eff : Effect) :
  --     sig ∈ F →
  --     ps.toFinset ⊆ Θ →
  --     sig.name = eff.name →
  --     sig.params = qs →
  --     eff.params = ps →
  --     ps.length = qs.length →
  --     ps.Nodup →
  --     τ₁ = substPNamesTy qs ps sig.argType →
  --     τ₂ = substPNamesTy qs ps sig.retType →
  --     TypedN F D Θ Γ (.val (.raise eff)) (.arrow τ₁ [eff] τ₂) []
  | raise (Θ : PCtx) (Γ : TyCtx) (sig : EffSig) (eff : Effect) (P : Proc) :
      sig ∈ F →
      sig.name = eff.name →
      sig.params.length = eff.params.length →
      eff.params.Nodup →
      eff.params.toFinset ⊆ Θ →
      TypedN F D Θ Γ P (substPNamesTy sig.params eff.params sig.argType) [] →
      TypedN F D Θ Γ (.raise eff P) (substPNamesTy sig.params eff.params sig.retType) [eff]

  -- [Sub]   T₁ ≤ T₂,  ē₁ ≤ ē₂
  | sub (Θ : PCtx) (Γ : TyCtx) (P : Proc) (τ₁ τ₂ : Ty) (ē₁ ē₂ : List Effect) :
      TypedN F D Θ Γ P τ₁ ē₁ →
      TySub Θ τ₁ τ₂ →
      EffRow.sub Θ ē₁ ē₂ →
      TypedN F D Θ Γ P τ₂ ē₂

-- ─── Well-Formedness of Definitions ──────────────────────────────────────────

-- Well-formedness of a single effect signature:
-- Declared parameters are distinct, and all process names mentioned in the
-- argument/return types (via nested effect rows) are among the declared params.
def WFEffSig (sig : EffSig) : Prop :=
  sig.params.Nodup ∧ pnTy sig.argType ⊆ sig.params.toFinset ∧ pnTy sig.retType ⊆ sig.params.toFinset

-- Well-formedness of all effect signatures.
-- Requires distinct effect names so that lookup by name is unambiguous.
def WFEffSigs (F : List EffSig) : Prop :=
  (F.map (·.name)).Nodup ∧ ∀ sig ∈ F, WFEffSig sig

-- Well-formedness of a single procedure definition:
-- Declared parameters are non-empty and distinct, the body is closed and
-- well-typed under the declared parameter list, and all process names in the
-- result type and effect row are among the declared parameters.
def WFProcDef (F : List EffSig) (D : List ProcDef) (d : ProcDef) : Prop :=
  d.params.Nodup ∧ TypedN F D d.params.toFinset [] d.body d.ty d.effs ∧
  pnTy d.ty ⊆ d.params.toFinset ∧ pnEffRow d.effs ⊆ d.params.toFinset

-- Well-formedness of all procedure definitions.
-- Requires distinct procedure names so that lookup by name is unambiguous.
def WFProcDefs (F : List EffSig) (D : List ProcDef) : Prop :=
  (D.map (·.name)).Nodup ∧ ∀ d ∈ D, WFProcDef F D d

end Choreff.Network

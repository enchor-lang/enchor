import Choreff.Choreo.Typing.Inversion

-- pn-tight experiment: the motivating example.
--
-- `M₁ M₂` where `M₁ = λx:()@p. x` only involves `p`, and `M₂ = raise F(p,q) ()@p`
-- raises an effect shared by `p` and `q`.
--
-- * Before: `TypedC.app` forced the function's latent row to *equal* the ambient row, so
--   `M₁` had to be widened by subtyping to `()@p →^{F(p,q)} ()@p`, whose `pnTy` is
--   `{p, q}` although `pn(M₁) = {p}`.
-- * Now: that widening is not a subtyping any more (`TySub.arrow` must keep `pnTy`), and
--   it is not needed: `TypedC.app` only asks the latent row to be *contained* in the
--   ambient one (`app_example`).  The widened typing is outright impossible
--   (`no_widened_typing`), as is any participant slack in the arrow (`no_ps_slack`):
--   both are instances of `TypedC.pnVal_eq_pnTy`.

namespace Choreff.Counterexamples.PnTight

open Choreo

def unitAt (p : PName) : Ty := .baseat "Unit" p

def sigF : CEffSig := ⟨"F", ["a", "b"], unitAt "a", unitAt "a"⟩
def Fs : List CEffSig := [sigF]
def effF : Effect := ⟨"F", ["p", "q"]⟩

theorem wfF : WFEffSigs Fs := by
  refine ⟨by decide, ?_⟩
  intro sig hsig
  simp only [Fs, List.mem_singleton] at hsig; subst hsig
  refine ⟨by decide, ?_, ?_, trivial, trivial⟩ <;>
    simp [sigF, unitAt, pnTy]

theorem wfD : WFProcDefs Fs [] := ⟨by simp, by simp⟩

def M₁ : Val := .lam (unitAt "p") (.val (.var 0))
def M₂ : Choreo := .raise effF (.const .unit "p")

def Θpq : PCtx := {"p", "q"}

theorem M₁_typed :
    TypedC Fs [] Θpq [] (.val M₁) (.arrow (unitAt "p") [] [] (unitAt "p")) [] := by
  refine TypedC.abs _ _ _ _ _ _ _ ?_ trivial ?_ ?_
  · exact TypedC.var _ _ 0 _ rfl (by simp [pnTy, unitAt, pnEffRow])
  · simp [pnTy, unitAt, pnEffRow, Θpq]
  · simp [pnEffRow]

theorem M₂_typed : TypedC Fs [] Θpq [] M₂ (unitAt "p") [effF] := by
  have h := TypedC.raise (F := Fs) (D := []) Θpq [] sigF effF (.const .unit "p")
    (by simp [Fs]) rfl rfl (by decide) (by simp [effF, Θpq])
    (by
      have : substPNamesTy sigF.params effF.params sigF.argType = .baseat (constTy .unit) "p" := by
        simp [substPNamesTy, substPName, sigF, effF, unitAt, constTy]; rfl
      rw [this]; exact TypedC.const _ _ _ _ (by simp [Θpq]))
  have hr : substPNamesTy sigF.params effF.params sigF.retType = unitAt "p" := by
    simp [substPNamesTy, substPName, sigF, effF, unitAt]; rfl
  rw [hr] at h; exact h

-- The application is typed with the function keeping its own (empty) latent row.
theorem app_example : TypedC Fs [] Θpq [] (.app M₁ M₂) (unitAt "p") [effF] := by
  refine TypedC.app _ _ _ _ (unitAt "p") _ [] [] [effF] ?_ (List.nil_subset _) M₂_typed
  refine TypedC.sub _ _ _ _ _ [] [effF] M₁_typed
    (TySub.refl _ (by simp [pnTy, unitAt, pnEffRow, Θpq]) ⟨by simp [EffRowNodup], trivial, trivial⟩)
    ⟨by simp [pnEffRow, pnEff, effF, Θpq], List.nil_subset _, by simp [EffRowNodup, effF]⟩

-- The old derivation's widened type for `M₁` is not available any more.
theorem no_widened_typing (Θ : PCtx) (ē : List Effect) :
    ¬ TypedC Fs [] Θ [] (.val M₁) (.arrow (unitAt "p") [] [effF] (unitAt "p")) ē := by
  intro h
  have := TypedC.pnVal_eq_pnTy wfF wfD h
  have hq : "q" ∈ pnTy (.arrow (unitAt "p") [] [effF] (unitAt "p")) := by
    simp [pnTy, pnEffRow, pnEff, effF]
  rw [← this] at hq
  simp [M₁, pnVal, pnChoreo, unitAt, pnTy] at hq

-- Nor can the arrow claim a participant the λ does not have.
theorem no_ps_slack (Θ : PCtx) (ē : List Effect) :
    ¬ TypedC Fs [] Θ [] (.val M₁) (.arrow (unitAt "p") ["q"] [] (unitAt "p")) ē := by
  intro h
  have := TypedC.pnVal_eq_pnTy wfF wfD h
  have hq : "q" ∈ pnTy (.arrow (unitAt "p") ["q"] [] (unitAt "p")) := by
    simp [pnTy]
  rw [← this] at hq
  simp [M₁, pnVal, pnChoreo, unitAt, pnTy] at hq

-- ─── The existing soundness counterexamples are no longer typable ────────────

-- The let-slack witness (formerly in a `SlackSoundness.lean`, now deleted): `let x : (Bool@r →_{[p]} Bool@r) = M₁ in …`
-- with `p ∉ pn(M₁)`.
namespace SlackSoundness

abbrev Br : Ty := .baseat "Bool" "r"
abbrev Tt : Ty := .arrow Br ["p"] [] Br
abbrev lamR : Val := .lam Br (.val (.var 0))
abbrev cond : Choreo := .app (.com "q" "r") (.val (.const (.bool true) "q"))
abbrev M₁ : Choreo := .ite "r" cond (.val lamR) (.val lamR)
abbrev Mb : Choreo := .app (.com "p" "s") (.val (.const (.bool true) "p"))
abbrev M : Choreo := .letIn Tt M₁ Mb

theorem untypable (F : List CEffSig) (D : List CProcDef) (hWFF : WFEffSigs F)
    (hWFD : WFProcDefs F D) (Θ : PCtx) (τ : Ty) (ē : List Effect) :
    ¬ TypedC F D Θ [] M τ ē := by
  intro h
  have := letIn_annotation_tight hWFF hWFD (by simp) h
  have hp : "p" ∈ pnTy Tt := by simp [pnTy]
  have := this hp
  simp [pnChoreo, pnVal, pnTy] at this

end SlackSoundness

-- `EraseSlack.lean` (deleted): `let x : (Bool@q →^{E(p,q)} Bool@q) = M₁ in …` with
-- `p ∉ pn(M₁)`.
namespace EraseSlack

abbrev E : Effect := ⟨"E", ["p", "q"]⟩
abbrev Bq : Ty := .baseat "Bool" "q"
abbrev T : Ty := .arrow Bq [] [E] Bq
abbrev lamQ : Val := .lam Bq (.val (.var 0))
abbrev cond : Choreo := .app (.com "r" "q") (.val (.const (.bool true) "r"))
abbrev M₁ : Choreo := .ite "q" cond (.val lamQ) (.val lamQ)
abbrev M : Choreo := .letIn T M₁ (.val (.const (.bool true) "p"))

theorem untypable (F : List CEffSig) (D : List CProcDef) (hWFF : WFEffSigs F)
    (hWFD : WFProcDefs F D) (Θ : PCtx) (τ : Ty) (ē : List Effect) :
    ¬ TypedC F D Θ [] M τ ē := by
  intro h
  have := letIn_annotation_tight hWFF hWFD (by simp) h
  have hp : "p" ∈ pnTy T := by simp [pnTy, pnEffRow, pnEff]
  have := this hp
  simp [pnChoreo, pnVal, pnTy] at this

end EraseSlack

end Choreff.Counterexamples.PnTight

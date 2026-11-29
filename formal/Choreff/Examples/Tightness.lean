import Choreff.Choreo.Typing.Inversion

/-!
# Examples of tight typing

A value mentions exactly the processes of its type (`TypedC.pnVal_eq_pnTy`), and a `let`
annotation only processes of the bound term (`letIn_annotation_tight`).  These examples
show what that allows and what it rules out.

`M₁ M₂`, where `M₁ = λx:Bool@p. x` only involves `p` and `M₂ = raise F(p,q) true@p`
raises an effect shared by `p` and `q`, is typed with `M₁` keeping its own (empty) latent
row: `TypedC.app` only asks the function's row to be *contained* in the ambient one
(`app_example`).  Widening `M₁`'s type to `Bool@p →^{F(p,q)} Bool@p`, which mentions `q`,
is impossible (`no_widened_typing`), as is an arrow claiming a participant the λ does not
have (`no_ps_slack`); and a `let` annotation cannot mention a process the bound term does
not (`LetSlack`, `LetEffectSlack`).
-/

namespace Choreff.Examples.Tightness

open Choreo

def sigF : CEffSig := ⟨"F", ["a", "b"], (Ty.boolAt "a"), (Ty.boolAt "a")⟩
def Fs : List CEffSig := [sigF]
def effF : Effect := ⟨"F", ["p", "q"]⟩

theorem wfF : WFEffSigs Fs := by
  refine ⟨by decide, ?_⟩
  intro sig hsig
  simp only [Fs, List.mem_singleton] at hsig; subst hsig
  refine ⟨by decide, ?_, ?_, trivial, trivial⟩ <;>
    simp [sigF, pnTy]

theorem wfD : WFProcDefs Fs [] := ⟨by simp, by simp⟩

def M₁ : Val := .lam ((Ty.boolAt "p")) (.val (.var 0))
def M₂ : CExp := .raise effF (.const true "p")

def Θpq : PCtx := {"p", "q"}

theorem M₁_typed :
    TypedC Fs [] Θpq [] (.val M₁) (.arrow ((Ty.boolAt "p")) ∅ ∅ ((Ty.boolAt "p"))) ∅ := by
  refine TypedC.abs _ _ _ _ _ _ _ ?_ trivial ?_ ?_
  · exact TypedC.var _ _ 0 _ rfl (by simp [pnTy, pnEffSet])
  · simp [pnTy, pnEffSet, Θpq]
  · simp [pnEffSet]

theorem M₂_typed : TypedC Fs [] Θpq [] M₂ ((Ty.boolAt "p")) {effF} := by
  have h := TypedC.raise (𝔽 := Fs) (𝔻 := ∅) Θpq [] sigF effF (.const true "p")
    (by simp [Fs]) rfl rfl (by decide) (by simp [effF, Θpq])
    (by
      have : substPNamesTy sigF.params effF.params sigF.argType = .boolAt "p" := by
        simp [substPNamesTy, substPName, sigF, effF]; rfl
      rw [this]; exact TypedC.const _ _ _ _ (by simp [Θpq]))
  have hr : substPNamesTy sigF.params effF.params sigF.retType = (Ty.boolAt "p") := by
    simp [substPNamesTy, substPName, sigF, effF]; rfl
  rw [hr] at h; exact h

-- The application is typed with the function keeping its own (empty) latent row.
theorem app_example : TypedC Fs [] Θpq [] (.app M₁ M₂) ((Ty.boolAt "p")) {effF} := by
  refine TypedC.app _ _ _ _ ((Ty.boolAt "p")) _ ∅ ∅ {effF} ?_ (List.nil_subset _) M₂_typed
  refine TypedC.sub _ _ _ _ _ ∅ {effF} M₁_typed
    (TySub.refl _ (by simp [pnTy, pnEffSet, Θpq]) ⟨by simp [EffSetNodup], trivial, trivial⟩)
    ⟨by simp [pnEffSet, pnEff, effF, Θpq], List.nil_subset _, by simp [EffSetNodup, effF]⟩

-- The widened type for `M₁` is not available.
theorem no_widened_typing (Θ : PCtx) (ē : EffSet) :
    ¬ TypedC Fs [] Θ [] (.val M₁) (.arrow ((Ty.boolAt "p")) ∅ {effF} ((Ty.boolAt "p"))) ē := by
  intro h
  have := TypedC.pnVal_eq_pnTy wfF wfD h
  have hq : "q" ∈ pnTy (.arrow ((Ty.boolAt "p")) ∅ {effF} ((Ty.boolAt "p"))) := by
    simp [pnTy, pnEffSet, pnEff, effF]
  rw [← this] at hq
  simp [M₁, pnVal, pnCExp, pnTy] at hq

-- Nor can the arrow claim a participant the λ does not have.
theorem no_ps_slack (Θ : PCtx) (ē : EffSet) :
    ¬ TypedC Fs [] Θ [] (.val M₁) (.arrow ((Ty.boolAt "p")) {"q"} ∅ ((Ty.boolAt "p"))) ē := by
  intro h
  have := TypedC.pnVal_eq_pnTy wfF wfD h
  have hq : "q" ∈ pnTy (.arrow ((Ty.boolAt "p")) {"q"} ∅ ((Ty.boolAt "p"))) := by
    simp [pnTy]
  rw [← this] at hq
  simp [M₁, pnVal, pnCExp, pnTy] at hq

-- ─── `let` annotations cannot mention absent processes ──────────────────────

-- `let x : (Bool@r →_{[p]} Bool@r) = M₁ in …` with `p ∉ pn(M₁)` is untypable.
namespace LetSlack

abbrev Br : Ty := .boolAt "r"
abbrev Tt : Ty := .arrow Br {"p"} ∅ Br
abbrev lamR : Val := .lam Br (.val (.var 0))
abbrev cond : CExp := .app (.com "q" "r") (.val (.const true "q"))
abbrev M₁ : CExp := .ite "r" cond (.val lamR) (.val lamR)
abbrev Mb : CExp := .app (.com "p" "s") (.val (.const true "p"))
abbrev M : CExp := .letIn Tt M₁ Mb

theorem untypable (𝔽 : List CEffSig) (𝔻 : List CProcDef) (hWFF : WFEffSigs 𝔽)
    (hWFD : WFProcDefs 𝔽 𝔻) (Θ : PCtx) (τ : Ty) (ē : EffSet) :
    ¬ TypedC 𝔽 𝔻 Θ [] M τ ē := by
  intro h
  have := letIn_annotation_tight hWFF hWFD (by simp) h
  have hp : "p" ∈ pnTy Tt := by simp [pnTy]
  have := this hp
  simp [pnCExp, pnVal, pnTy] at this

end LetSlack

-- So is `let x : (Bool@q →^{E(p,q)} Bool@q) = M₁ in …` with `p ∉ pn(M₁)`, where `p`
-- occurs only through the latent row.
namespace LetEffectSlack

abbrev E : Effect := ⟨"E", ["p", "q"]⟩
abbrev Bq : Ty := .boolAt "q"
abbrev T : Ty := .arrow Bq ∅ {E} Bq
abbrev lamQ : Val := .lam Bq (.val (.var 0))
abbrev cond : CExp := .app (.com "r" "q") (.val (.const true "r"))
abbrev M₁ : CExp := .ite "q" cond (.val lamQ) (.val lamQ)
abbrev M : CExp := .letIn T M₁ (.val (.const true "p"))

theorem untypable (𝔽 : List CEffSig) (𝔻 : List CProcDef) (hWFF : WFEffSigs 𝔽)
    (hWFD : WFProcDefs 𝔽 𝔻) (Θ : PCtx) (τ : Ty) (ē : EffSet) :
    ¬ TypedC 𝔽 𝔻 Θ [] M τ ē := by
  intro h
  have := letIn_annotation_tight hWFF hWFD (by simp) h
  have hp : "p" ∈ pnTy T := by simp [pnTy, pnEffSet, pnEff]
  have := this hp
  simp [pnCExp, pnVal, pnTy] at this

end LetEffectSlack

end Choreff.Examples.Tightness

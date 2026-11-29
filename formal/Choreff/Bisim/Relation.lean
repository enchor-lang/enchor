import Choreff.Bisim.Decomp
import Choreff.Bisim.Measure
import Choreff.Projection.Completeness

/-!
# The relation

`ProjStar` (`𝒩 ⇝* ⟦M⟧` at a projection network), `ProjRel` (each process `⇝*` its projection
of `M`) and its closure lemmas, and `proj_step_passive`/`proj_step_active` (a process that does
not / does act in a choreography step).  `TypedRel` packages a typed choreography with a
related network: `TypedRel.normalize` (choreography τ steps reach a normal form, the
network untouched) and `TypedRel.init` (the projection of a typed choreography is related to it).
-/

namespace Choreff
open Choreo (ChoreoRed pnCExp pnVal pnTy EvalCtx AnsCtx TypedC Steppable SpineTight)
open Choreo (CExp)
open Network (Exp Ty TypedN ProcDef)
open Prophecy (ProphecyProcRedStar)

section Core
variable {𝔽 : List Choreo.CEffSig} {𝔻 : List Choreo.CProcDef}

/-- `𝒩 ⇝* ⟦M⟧` at the projected types, for an effect-free `M` of type `T`: process `r` at
`Θ \ {r}` and `⟦T⟧_r`.  The relation of the prophecy theorem. -/
abbrev ProjStar (𝔽 : List Choreo.CEffSig) (𝔻n : List ProcDef) (Θ : Choreo.PCtx) (T : Choreo.Ty)
    (𝒩 𝒩₁ : Network.Network) : Prop :=
  Prophecy.NetProphecyStar (projCEffSigs 𝔽) 𝔻n (fun r => Θ \ {r})
    (fun r => (projTy T r, projEffSet ∅ r)) 𝒩 𝒩₁

variable (𝔽 𝔻 𝔻n) in
/-- **One** term for every process: each process `⇝*`-reaches its projection of `M`. -/
def ProjRel (Θ : Choreo.PCtx) (T : Choreo.Ty) (ē : EffSet) (M : Choreo.CExp)
    (𝒩 : Network.Network) : Prop :=
  ∀ r, ∃ Q, ProjCExp 𝔽 𝔻 r [] M Q ∧
    ProphecyProcRedStar (projCEffSigs 𝔽) 𝔻n (Θ \ {r}) [] (projTy T r) (projEffSet ē r) (𝒩 r) Q

theorem ProjRel.pre {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : EffSet} {M : Choreo.CExp}
    {𝒩 𝒩' : Network.Network}
    (hS : Prophecy.NetProphecyStar (projCEffSigs 𝔽) 𝔻n (fun r => Θ \ {r})
      (fun r => (projTy T r, projEffSet ē r)) 𝒩 𝒩')
    (h : ProjRel 𝔽 𝔻 𝔻n Θ T ē M 𝒩') : ProjRel 𝔽 𝔻 𝔻n Θ T ē M 𝒩 := fun r => by
  obtain ⟨Q, hQ, hc'⟩ := h r
  exact ⟨Q, hQ, (hS r).trans hc'⟩

/-- The projection network is related to its choreography. -/
theorem ProjRel.ofProjection {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : EffSet} {M : CExp}
    {𝒩₁ : Network.Network} (hProj : Projection 𝔽 𝔻 M 𝒩₁) :
    ProjRel 𝔽 𝔻 𝔻n Θ T ē M 𝒩₁ :=
  fun r => ⟨𝒩₁ r, hProj r, .refl⟩

/-- A related network `⇝*`-reaches the projection network, pointwise. -/
theorem ProjRel.toStar {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : EffSet} {M : CExp}
    {𝒩 𝒩₁ : Network.Network} (hR : ProjRel 𝔽 𝔻 𝔻n Θ T ē M 𝒩)
    (hProj : Projection 𝔽 𝔻 M 𝒩₁) :
    Prophecy.NetProphecyStar (projCEffSigs 𝔽) 𝔻n (fun r => Θ \ {r})
      (fun r => (projTy T r, projEffSet ē r)) 𝒩 𝒩₁ := by
  intro r
  obtain ⟨Q, hQ, hc⟩ := hR r
  obtain rfl := ProjCExp.inj_eq hQ (hProj r)
  exact hc

/-- A related choreography has a projection network. -/
theorem ProjRel.projection {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : EffSet} {M : CExp}
    {𝒩 : Network.Network} (hR : ProjRel 𝔽 𝔻 𝔻n Θ T ē M 𝒩) :
    ∃ 𝒩₁, Projection 𝔽 𝔻 M 𝒩₁ :=
  Projection.exists (fun r => by obtain ⟨Q, hQ, -⟩ := hR r; exact ⟨Q, hQ⟩)

/-- A `.ε` step keeps the relation, with the network untouched: every process's
projection `⇝*`-reaches the successor's (`projection_normal`). -/
theorem ProjRel.norm (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hWFFn : Network.WFEffSigs (projCEffSigs 𝔽))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ℰ : Choreo.EvalCtx} {M M' : CExp}
    {𝒩 : Network.Network}
    (hT : TypedC 𝔽 𝔻 Θ [] (ℰ.fill M) T ∅)
    (hR : ProjRel 𝔽 𝔻 𝔻n Θ T ∅ (ℰ.fill M) 𝒩)
    (hRed : ChoreoRed 𝔽 𝔻 (ℰ.boundVariables ++ []) M .ε M') :
    ProjRel 𝔽 𝔻 𝔻n Θ T ∅ (ℰ.fill M') 𝒩 := by
  intro r
  obtain ⟨Q, hQ, hc⟩ := hR r
  obtain ⟨Q', hQ'⟩ := proj_succ_exists hWFF hWFD hDn hT hRed hQ
  exact ⟨Q', hQ', hc.trans (projection_normal hWFF hWFD (by simp) hT
    (.single (.mk ℰ M M' hRed)) hQ hQ' hDn hWFFn)⟩

/-- A process that does not act: its projection `⇝*`-reaches the projection of the
successor. -/
theorem proj_step_passive (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hWFFn : Network.WFEffSigs (projCEffSigs 𝔽))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : EffSet} {ℰ : Choreo.EvalCtx}
    {n n' : CExp} {a : Choreo.CAction} {r : PName} {Q : Exp}
    (hT : TypedC 𝔽 𝔻 Θ [] (ℰ.fill n) T ē)
    (hRed : ChoreoRed 𝔽 𝔻 (ℰ.boundVariables ++ []) n a n')
    (hHole : r ∈ pnCExp (ℰ.boundVariables ++ []) n →
      ∀ {Θ' : Choreo.PCtx} {T' : Choreo.Ty} {ē' : EffSet} {Q Q' : Exp},
        (Choreo.WFTyCtx (ℰ.boundVariables ++ [])) →
        TypedC 𝔽 𝔻 Θ' (ℰ.boundVariables ++ ∅) n T' ē' →
        ProjCExp 𝔽 𝔻 r (ℰ.boundVariables ++ []) n Q →
        ProjCExp 𝔽 𝔻 r (ℰ.boundVariables ++ []) n' Q' →
        ProphecyProcRedStar (projCEffSigs 𝔽) 𝔻n (Θ' \ {r})
          (projCtx (ℰ.boundVariables ++ []) r) (projTy T' r) (projEffSet ē' r) Q Q')
    (hQ : ProjCExp 𝔽 𝔻 r [] (ℰ.fill n) Q) :
    ∃ Q'', ProjCExp 𝔽 𝔻 r [] (ℰ.fill n') Q'' ∧
      ProphecyProcRedStar (projCEffSigs 𝔽) 𝔻n (Θ \ {r}) [] (projTy T r) (projEffSet ē r) Q Q'' := by
  obtain ⟨Q', hQ'⟩ := proj_succ_exists hWFF hWFD hDn hT hRed hQ
  have h1 := proj_proc_passive hWFF hWFD hDn hWFFn (by simp) hT hRed hHole hQ hQ'
  exact ⟨Q', hQ', by simpa [projCtx] using h1⟩

/-- A process that acts: one real step, then `⇝*` to the projection of the
successor. -/
theorem proj_step_active (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hWFFn : Network.WFEffSigs (projCEffSigs 𝔽))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : EffSet} {ℰ : Choreo.EvalCtx}
    {n n' : CExp} {a : Choreo.CAction} {r : PName} {Q : Exp} {a' : Network.Action}
    (hT : TypedC 𝔽 𝔻 Θ [] (ℰ.fill n) T ē)
    (hRed : ChoreoRed 𝔽 𝔻 (ℰ.boundVariables ++ []) n a n')
    (hStp : Choreo.Steppable r [] ℰ) (hrm : r ∈ pnCExp (ℰ.boundVariables ++ []) n)
    (hBase : ∀ {Θ' : Choreo.PCtx} {T' : Choreo.Ty} {ē' : EffSet} {Q Q' : Exp},
        (Choreo.WFTyCtx (ℰ.boundVariables ++ [])) →
        TypedC 𝔽 𝔻 Θ' (ℰ.boundVariables ++ ∅) n T' ē' →
        ProjCExp 𝔽 𝔻 r (ℰ.boundVariables ++ []) n Q →
        ProjCExp 𝔽 𝔻 r (ℰ.boundVariables ++ []) n' Q' →
        ∃ X, Network.ProcStep (projCEffSigs 𝔽) 𝔻n Q a' X ∧
          ProphecyProcRedStar (projCEffSigs 𝔽) 𝔻n (Θ' \ {r})
            (projCtx (ℰ.boundVariables ++ []) r) (projTy T' r) (projEffSet ē' r) X Q')
    (hQ : ProjCExp 𝔽 𝔻 r [] (ℰ.fill n) Q) :
    ∃ Y Q'', Network.ProcStep (projCEffSigs 𝔽) 𝔻n Q a' Y ∧
      ProjCExp 𝔽 𝔻 r [] (ℰ.fill n') Q'' ∧
      ProphecyProcRedStar (projCEffSigs 𝔽) 𝔻n (Θ \ {r}) [] (projTy T r) (projEffSet ē r) Y Q'' := by
  obtain ⟨Q', hQ'⟩ := proj_succ_exists hWFF hWFD hDn hT hRed hQ
  obtain ⟨Y, hY, h1⟩ := proj_ctx_lift_step hWFF hWFD hDn hWFFn ℰ (by simp) hT hRed hStp hrm hBase hQ hQ'
  exact ⟨Y, Q', hY, hQ', by simpa [projCtx] using h1⟩

end Core

section TypedRel

variable {𝔽 : List Choreo.CEffSig} {𝔻 : List Choreo.CProcDef} {𝔻n : List ProcDef}

variable (𝔽 𝔻 𝔻n) in
/-- A typed, effect-free choreography and a network related to it by `ProjRel` (each process
`⇝*` its projection). -/
structure TypedRel (Θ : Choreo.PCtx) (T : Choreo.Ty) (M : CExp) (𝒩 : Network.Network) : Prop where
  typed : Choreo.TypedC 𝔽 𝔻 Θ [] M T ∅
  rel : ProjRel 𝔽 𝔻 𝔻n Θ T ∅ M 𝒩

variable (𝔽 𝔻) in
/-- Choreography τ steps. -/
def ChoreoTauStar : CExp → CExp → Prop :=
  Relation.ReflTransGen (fun M M' => Choreo.ChoreoStep 𝔽 𝔻 [] M .tau M')

/-- **Normalization.**  Each `.ε` step decreases `(lambdaCount, commutePotential)`
lexicographically (`norm_step_measure`). -/
theorem TypedRel.normalize (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hWFFn : Network.WFEffSigs (projCEffSigs 𝔽))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {𝒩 : Network.Network} :
    ∀ {M : CExp}, TypedRel 𝔽 𝔻 𝔻n Θ T M 𝒩 →
      ∃ M', ChoreoTauStar 𝔽 𝔻 M M' ∧ NormalForm 𝔽 𝔻 [] M' ∧
        TypedRel 𝔽 𝔻 𝔻n Θ T M' 𝒩 := by
  suffices aux : ∀ a c (M : CExp), lambdaCount M = a → commutePotential M = c →
      TypedRel 𝔽 𝔻 𝔻n Θ T M 𝒩 →
      ∃ M', ChoreoTauStar 𝔽 𝔻 M M' ∧ NormalForm 𝔽 𝔻 [] M' ∧
        TypedRel 𝔽 𝔻 𝔻n Θ T M' 𝒩 from
    by intro M hB; exact aux _ _ M rfl rfl hB
  intro a
  induction a using Nat.strong_induction_on with
  | _ a iha =>
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ihc =>
  intro M ha hc hB
  by_cases hNF : NormalForm 𝔽 𝔻 [] M
  · exact ⟨M, .refl, hNF, hB⟩
  simp only [NormalForm, not_forall, not_not] at hNF
  obtain ⟨ℰ, Δ, rfl, Δ', hRed⟩ := hNF
  have hT₁ := Choreo.ChoreoRed.preservation_fill hWFF hWFD (by simp) ℰ hB.typed hRed
  have hB₂ : TypedRel 𝔽 𝔻 𝔻n Θ T (ℰ.fill Δ') 𝒩 :=
    ⟨hT₁, ProjRel.norm hWFF hWFD hDn hWFFn hB.typed hB.rel hRed⟩
  have hStep : Choreo.ChoreoStep 𝔽 𝔻 [] (ℰ.fill Δ) .tau (ℰ.fill Δ') :=
    .tau_norm ℰ Δ Δ' hRed
  rcases norm_step_measure (Γ := []) hRed with hlt | ⟨heq, hlt⟩
  · obtain ⟨M', hτ, hnf, hb⟩ := iha _ (by rw [← ha]; exact hlt) _ _ rfl rfl hB₂
    exact ⟨M', .head hStep hτ, hnf, hb⟩
  · obtain ⟨M', hτ, hnf, hb⟩ := ihc _ (by rw [← hc]; exact hlt) _
      (by rw [heq, ha]) rfl hB₂
    exact ⟨M', .head hStep hτ, hnf, hb⟩

/-- **Start**: the projection of a typed choreography is related to it. -/
theorem TypedRel.init {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : CExp} {𝒩 : Network.Network}
    (hT : TypedC 𝔽 𝔻 Θ [] M T ∅) (hN : Projection 𝔽 𝔻 M 𝒩) :
    TypedRel 𝔽 𝔻 𝔻n Θ T M 𝒩 :=
  ⟨hT, ProjRel.ofProjection hN⟩

end TypedRel

end Choreff

import EnChor.Projection.Completeness.Parts
import EnChor.Prophecy.Completeness.Net

/-!
# Projection completeness

`projection_completeness_red` and `projection_completeness` (the Projection Theorem, completeness).
-/

namespace EnChor
open Choreo (CExp ChoreoRed pnCExp pnVal pnTy)
open Network (Exp Ty TypedN ProcDef WFEffSigs WFProcDefs)
open Prophecy (ProphecyProcRed ProphecyProcRedStar)

section NetLevel

variable {𝔽 : List Choreo.CEffSig} {𝔻 : List Choreo.CProcDef} {𝔻n : List ProcDef}

/-- A process that does not act on the step: its projections are `⇝*`-related,
through the context if it occurs in the redex (`proj_ctx_lift_star`), and equal
otherwise (modularity). -/
theorem proj_proc_passive (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hWFFn : Network.WFEffSigs (projCEffSigs 𝔽))
    {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} (hΓ : Choreo.WFTyCtx Γ)
    {T : Choreo.Ty} {ē : EffSet} {ℰ : Choreo.EvalCtx} {M M' : CExp}
    {a : Choreo.CAction} {r : PName} {P₁ P₂ : Exp}
    (hT : Choreo.TypedC 𝔽 𝔻 Θ Γ (ℰ.fill M) T ē)
    (hRed : ChoreoRed 𝔽 𝔻 (ℰ.boundVariables ++ Γ) M a M')
    (hHole : r ∈ pnCExp (ℰ.boundVariables ++ Γ) M →
      ∀ {Θ' : Choreo.PCtx} {T' : Choreo.Ty} {ē' : EffSet} {Q Q' : Exp},
        (Choreo.WFTyCtx (ℰ.boundVariables ++ Γ)) →
        Choreo.TypedC 𝔽 𝔻 Θ' (ℰ.boundVariables ++ Γ) M T' ē' →
        ProjCExp 𝔽 𝔻 r (ℰ.boundVariables ++ Γ) M Q →
        ProjCExp 𝔽 𝔻 r (ℰ.boundVariables ++ Γ) M' Q' →
        ProphecyProcRedStar (projCEffSigs 𝔽) 𝔻n (Θ' \ {r})
          (projCtx (ℰ.boundVariables ++ Γ) r) (projTy T' r) (projEffSet ē' r) Q Q')
    (hP₁ : ProjCExp 𝔽 𝔻 r Γ (ℰ.fill M) P₁)
    (hP₂ : ProjCExp 𝔽 𝔻 r Γ (ℰ.fill M') P₂) :
    ProphecyProcRedStar (projCEffSigs 𝔽) 𝔻n (Θ \ {r}) (projCtx Γ r)
      (projTy T r) (projEffSet ē r) P₁ P₂ := by
  by_cases hrm : r ∈ pnCExp (ℰ.boundVariables ++ Γ) M
  · exact proj_ctx_lift_star hWFF hWFD hDn hWFFn ℰ hΓ hT hRed hrm (hHole hrm) hP₁ hP₂
  · -- `r` is not in the redex, nor (`pn` only shrinks) in the contractum
    obtain ⟨Θ', T', ē', -, hTm, hbvNd⟩ := Choreo.TypedC.decompose_fill hWFF hWFD hΓ hT
    have hΓ' : Choreo.WFTyCtx (ℰ.boundVariables ++ Γ) := Choreo.WFTyCtx.append hbvNd hΓ
    obtain ⟨Qm, hQm⟩ := proj_evalCtx_hole hWFF hWFD ℰ hΓ hT hP₁
    obtain ⟨-, hpn⟩ := proj_red_preserves hWFF hWFD hΓ' hDn.2.1 hTm hRed hQm
    rw [proj_evalCtx_modularity ℰ hrm (fun h => hrm (hpn h)) hP₁ hP₂]


/-- `projection_completeness_red` for a `.parts` step, with the acting process `p` chosen
by the caller: the network step is `p`'s. -/
theorem projection_completeness_parts_at (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hWFFn : Network.WFEffSigs (projCEffSigs 𝔽))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : EffSet}
    {ℰ : Choreo.EvalCtx} {M M' : CExp} {qs : Finset PName} {p : PName}
    {𝒩₁ 𝒩₂ : Network.Network}
    (hT : Choreo.TypedC 𝔽 𝔻 Θ [] (ℰ.fill M) T ē)
    (hRed : ChoreoRed 𝔽 𝔻 (ℰ.boundVariables ++ []) M (.parts qs) M')
    (hRT : RetTightHole (ℰ.boundVariables ++ []) M (.parts qs) M')
    (hp : p ∈ qs) (hStp : Choreo.Steppable p [] ℰ)
    (hN₁ : Projection 𝔽 𝔻 (ℰ.fill M) 𝒩₁)
    (hN₂ : Projection 𝔽 𝔻 (ℰ.fill M') 𝒩₂) :
    ∃ Y, Network.ProcStep (projCEffSigs 𝔽) 𝔻n (𝒩₁ p) .ε Y ∧
      Prophecy.NetProphecyStar (projCEffSigs 𝔽) 𝔻n (fun r => Θ \ {r})
        (fun r => (projTy T r, projEffSet ē r)) (Function.update 𝒩₁ p Y) 𝒩₂ := by
  have hΓ : Choreo.WFTyCtx [] := by simp
  have hpm : p ∈ pnCExp (ℰ.boundVariables ++ []) M := hRed.parts_sub_pn hp
  obtain ⟨Y, hY, hYs⟩ := proj_ctx_lift_step hWFF hWFD hDn hWFFn ℰ hΓ hT hRed hStp hpm
    (fun {_ _ _ _ _} hΓ' hT' hQ hQ' => (proj_parts_redex hWFF hWFD hDn hWFFn hΓ' hT' hRed hRT hpm hQ hQ').1 hp)
    (hN₁ p) (hN₂ p)
  refine ⟨Y, hY, ?_⟩
  intro r
  by_cases hrp : r = p
  · subst hrp; simpa using hYs
  · rw [Function.update_of_ne hrp]
    exact proj_proc_passive hWFF hWFD hDn hWFFn hΓ hT hRed
      (fun hrm {_ _ _ _ _} hΓ' hT' hQ hQ' =>
        (proj_parts_redex hWFF hWFD hDn hWFFn hΓ' hT' hRed hRT hrm hQ hQ').2) (hN₁ r) (hN₂ r)

/-- **Projection Theorem, completeness**, for the non-`.ε` steps.  If a closed
choreography steps by a notion of reduction `a ≠ .ε` at the hole of `ℰ`,
then its projected network takes the matching network step, after which every
process `⇝*`-reaches the projection of the result.

The processes acting on `a` are steppable in `ℰ` (`ActionSteppable`); for `.parts ps`
one of them — the one `ChoreoStep.tau` picks — takes the real step and the others
catch up by prophecy steps.  Every process is related at its own `Θ \ {r}`, the
context projection types it at. -/
theorem projection_completeness_red (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hWFFn : Network.WFEffSigs (projCEffSigs 𝔽))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : EffSet}
    {ℰ : Choreo.EvalCtx} {M M' : CExp} {a : Choreo.CAction}
    {𝒩₁ 𝒩₂ : Network.Network}
    (hT : Choreo.TypedC 𝔽 𝔻 Θ [] (ℰ.fill M) T ē)
    (hRed : ChoreoRed 𝔽 𝔻 (ℰ.boundVariables ++ []) M a M')
    (hRT : RetTightHole (ℰ.boundVariables ++ []) M a M')
    (hStp : Choreo.ActionSteppable [] a ℰ) (hNorm : a ≠ .ε)
    (hN₁ : Projection 𝔽 𝔻 (ℰ.fill M) 𝒩₁)
    (hN₂ : Projection 𝔽 𝔻 (ℰ.fill M') 𝒩₂) :
    ∃ 𝒩', Network.NetStep (projCEffSigs 𝔽) 𝔻n 𝒩₁ a.toObservable 𝒩' ∧
      Prophecy.NetProphecyStar (projCEffSigs 𝔽) 𝔻n (fun r => Θ \ {r})
        (fun r => (projTy T r, projEffSet ē r)) 𝒩' 𝒩₂ := by
  have hΓ : Choreo.WFTyCtx [] := by simp
  -- a process that does not act
  have passive : ∀ r, (r ∈ pnCExp (ℰ.boundVariables ++ []) M →
      ∀ {Θ' : Choreo.PCtx} {T' : Choreo.Ty} {ē' : EffSet} {Q Q' : Exp},
        (Choreo.WFTyCtx (ℰ.boundVariables ++ [])) →
        Choreo.TypedC 𝔽 𝔻 Θ' (ℰ.boundVariables ++ ∅) M T' ē' →
        ProjCExp 𝔽 𝔻 r (ℰ.boundVariables ++ []) M Q →
        ProjCExp 𝔽 𝔻 r (ℰ.boundVariables ++ []) M' Q' →
        ProphecyProcRedStar (projCEffSigs 𝔽) 𝔻n (Θ' \ {r})
          (projCtx (ℰ.boundVariables ++ []) r) (projTy T' r) (projEffSet ē' r) Q Q') →
      ProphecyProcRedStar (projCEffSigs 𝔽) 𝔻n (Θ \ {r}) [] (projTy T r) (projEffSet ē r)
        (𝒩₁ r) (𝒩₂ r) :=
    fun r hHole => proj_proc_passive hWFF hWFD hDn hWFFn hΓ hT hRed hHole (hN₁ r) (hN₂ r)
  cases a with
  | ε => exact absurd rfl hNorm
  | parts qs =>
      obtain ⟨p, hp, hStp⟩ := id hStp
      obtain ⟨Y, hY, hRel⟩ :=
        projection_completeness_parts_at hWFF hWFD hDn hWFFn hT hRed hRT hp hStp hN₁ hN₂
      generalize hP₁ : 𝒩₁ p = P₁ at hY
      cases hY with
      | step R R' ℰn _ hR =>
          exact ⟨_, .tau p ℰn R R' 𝒩₁ hP₁ hR, hRel⟩
  | com p q =>
      obtain ⟨hStpP, hStpQ⟩ := hStp
      have hT' := Choreo.ChoreoRed.preservation_fill hWFF hWFD hΓ ℰ hT hRed
      cases hRed with
      | com _ _ c =>
      have hpm : p ∈ pnCExp (ℰ.boundVariables ++ []) (.app (.com p q) (.val (.const c p))) := by
        simp [pnCExp, pnVal]
      have hqm : q ∈ pnCExp (ℰ.boundVariables ++ []) (.app (.com p q) (.val (.const c p))) := by
        simp [pnCExp, pnVal]
      -- `p ≠ q`, read off `p`'s projection of the redex
      obtain ⟨Qp, hQp⟩ := proj_evalCtx_hole hWFF hWFD ℰ hΓ hT (hN₁ p)
      obtain ⟨Qp', hQp'⟩ := proj_evalCtx_hole hWFF hWFD ℰ hΓ hT' (hN₂ p)
      have hpq := ((proj_com_redex (𝔻n := 𝔻n) hQp hQp').1 rfl).1
      obtain ⟨Y, hY, hYs⟩ := proj_ctx_lift_step hWFF hWFD (a' := .send q c) hDn hWFFn ℰ hΓ hT (.com p q c)
        hStpP hpm
        (fun {_ _ _ _ _} _ _ hQ hQ' => ⟨_, .step _ _ [] _ ((proj_com_redex hQ hQ').1 rfl).2, .refl⟩)
        (hN₁ p) (hN₂ p)
      obtain ⟨Z, hZ, hZs⟩ := proj_ctx_lift_step hWFF hWFD (a' := .recv p c) hDn hWFFn ℰ hΓ hT (.com p q c)
        hStpQ hqm
        (fun {_ _ _ _ _} _ _ hQ hQ' => ⟨_, .step _ _ [] _ ((proj_com_redex hQ hQ').2.1 rfl), .refl⟩)
        (hN₁ q) (hN₂ q)
      generalize h1 : 𝒩₁ p = P₁ at hY
      generalize g1 : 𝒩₁ q = R₁ at hZ
      cases hY with
      | step A A' c1 _ hA =>
      cases hZ with
      | step B B' c2 _ hB =>
      refine ⟨_, .com p q c1 c2 A A' B B' 𝒩₁ c h1 g1 hA hB, ?_⟩
      intro r
      by_cases hrq : r = q
      · subst hrq; simpa using hZs
      · rw [Function.update_of_ne hrq]
        by_cases hrp : r = p
        · subst hrp; simpa using hYs
        · rw [Function.update_of_ne hrp]
          exact passive r (fun _ {_ _ _ _ _} _ _ hQ hQ' => by
            rw [(proj_com_redex (𝔻n := 𝔻n) hQ hQ').2.2 hrp hrq])
  | select p q l =>
      obtain ⟨hStpP, hStpQ⟩ := hStp
      have hT' := Choreo.ChoreoRed.preservation_fill hWFF hWFD hΓ ℰ hT hRed
      cases hRed with
      | select _ _ _ _ =>
      have hpm : p ∈ pnCExp (ℰ.boundVariables ++ []) (.select p q l M') := by
        simp [pnCExp]
      have hqm : q ∈ pnCExp (ℰ.boundVariables ++ []) (.select p q l M') := by
        simp [pnCExp]
      obtain ⟨Y, hY, hYs⟩ := proj_ctx_lift_step hWFF hWFD (a' := .select q l) hDn hWFFn ℰ hΓ hT
        (.select p q l M') hStpP hpm
        (fun {_ _ _ _ _} _ _ hQ hQ' => ⟨_, .step _ _ [] _ ((proj_sel_redex hQ hQ').1 rfl).2, .refl⟩)
        (hN₁ p) (hN₂ p)
      obtain ⟨Z, hZ, hZs⟩ := proj_ctx_lift_step hWFF hWFD (a' := .offer p l) hDn hWFFn ℰ hΓ hT
        (.select p q l M') hStpQ hqm
        (fun {_ _ _ _ _} _ _ hQ hQ' => ⟨_, .step _ _ [] _ ((proj_sel_redex hQ hQ').2.1 rfl), .refl⟩)
        (hN₁ q) (hN₂ q)
      -- `p ≠ q`, read off `p`'s projection of the redex
      obtain ⟨Qp, hQp⟩ := proj_evalCtx_hole hWFF hWFD ℰ hΓ hT (hN₁ p)
      obtain ⟨Qp', hQp'⟩ := proj_evalCtx_hole hWFF hWFD ℰ hΓ hT' (hN₂ p)
      have hpq := ((proj_sel_redex (𝔻n := 𝔻n) hQp hQp').1 rfl).1
      generalize h1 : 𝒩₁ p = P₁ at hY
      generalize g1 : 𝒩₁ q = R₁ at hZ
      cases hY with
      | step A A' c1 _ hA =>
      cases hZ with
      | step B B' c2 _ hB =>
      refine ⟨_, .select p q c1 c2 A A' B B' 𝒩₁ l h1 g1 hA hB, ?_⟩
      intro r
      by_cases hrq : r = q
      · subst hrq; simpa using hZs
      · rw [Function.update_of_ne hrq]
        by_cases hrp : r = p
        · subst hrp; simpa using hYs
        · rw [Function.update_of_ne hrp]
          exact passive r (fun _ {_ _ _ _ _} _ _ hQ hQ' => by
            rw [(proj_sel_redex (𝔻n := 𝔻n) hQ hQ').2.2 hrp hrq])


/-- Every step of a typed choreography satisfies `StepRetTight`: a
`retEarly` step's result `let` is already tight (`Choreo.retEarly_absent_not_in_retTy`). -/
theorem stepRetTight_of_typed (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : EffSet} {M M' : CExp}
    (hT : Choreo.TypedC 𝔽 𝔻 Θ [] M T ē) : StepRetTight M M' := by
  intro ℰ m m' a hM _ H M₀ hm _ _ _ s _ hs
  subst hM hm
  obtain ⟨_, _, _, _, hHole, hBv⟩ :=
    Choreo.TypedC.decompose_fill hWFF hWFD (by simp) hT
  exact Choreo.retEarly_absent_not_in_retTy hWFF hWFD
    (by simpa using hBv) hHole hs

/-- **Projection Theorem, completeness** (Theorem 6), for any choreography step.  A step that
is not a `.ε` step is matched by one network step and then
`⇝*`; a `.ε` step (`app`, `commute`) is matched by `⇝*` alone (`projection_normal`).  The
second disjunct says that the step is normalizing (`M₁ = ℰ[M]`, `M₂ = ℰ[M']` with
`M →ε M'`), so a step that is not normalizing gets the first, as the paper states.  The two
cases are what the completeness half of the bisimulation needs. -/
theorem projection_completeness (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hWFFn : Network.WFEffSigs (projCEffSigs 𝔽))
    {Θ : Choreo.PCtx} {τ : Choreo.Ty} {ē : EffSet} {M₁ M₂ : CExp}
    {μ : Observable} {𝒩₁ 𝒩₂ : Network.Network}
    (hT : Choreo.TypedC 𝔽 𝔻 Θ [] M₁ τ ē) (hStep : Choreo.ChoreoStep 𝔽 𝔻 [] M₁ μ M₂)
    (hN₁ : Projection 𝔽 𝔻 M₁ 𝒩₁) (hN₂ : Projection 𝔽 𝔻 M₂ 𝒩₂) :
    (∃ 𝒩', Network.NetStep (projCEffSigs 𝔽) 𝔻n 𝒩₁ μ 𝒩' ∧
      Prophecy.NetProphecyStar (projCEffSigs 𝔽) 𝔻n (fun r => Θ \ {r})
        (fun r => (projTy τ r, projEffSet ē r)) 𝒩' 𝒩₂) ∨
    (μ = .tau ∧
      (∃ (ℰ : Choreo.EvalCtx) (M M' : CExp),
        M₁ = ℰ.fill M ∧ M₂ = ℰ.fill M' ∧ ChoreoRed 𝔽 𝔻 (ℰ.boundVariables ++ []) M .ε M') ∧
      Prophecy.NetProphecyStar (projCEffSigs 𝔽) 𝔻n (fun r => Θ \ {r})
        (fun r => (projTy τ r, projEffSet ē r)) 𝒩₁ 𝒩₂) := by
  have hRT := stepRetTight_of_typed (M' := M₂) hWFF hWFD hT
  cases hStep with
  | tau p qs ℰ M M' hRed hp hStp =>
      exact Or.inl (projection_completeness_red hWFF hWFD hDn hWFFn hT hRed (hRT _ _ _ _ rfl rfl) ⟨p, hp, hStp⟩ (by simp)
        hN₁ hN₂)
  | com p q ℰ M M' hRed hSp hSq =>
      exact Or.inl (projection_completeness_red hWFF hWFD hDn hWFFn hT hRed (hRT _ _ _ _ rfl rfl)
        ⟨hSp, hSq⟩ (by simp)
        hN₁ hN₂)
  | sel p q l ℰ M M' hRed hSp hSq =>
      exact Or.inl (projection_completeness_red hWFF hWFD hDn hWFFn hT hRed (hRT _ _ _ _ rfl rfl)
        ⟨hSp, hSq⟩ (by simp)
        hN₁ hN₂)
  | tau_norm ℰ M M' hRed =>
      refine Or.inr ⟨rfl, ⟨ℰ, M, M', rfl, rfl, hRed⟩, ?_⟩
      intro r
      exact projection_normal hWFF hWFD (by simp) hT
        (.single (.mk ℰ M M' hRed)) (hN₁ r) (hN₂ r) hDn hWFFn

end NetLevel

end EnChor

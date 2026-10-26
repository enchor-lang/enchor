import Choreff.Projection.Completeness.Parts
import Choreff.Prophecy.Completeness

/-!
# Projection completeness

`projection_completeness_red` and `projection_completeness` (`thm:projection-completeness`).
-/

namespace Choreff
open Choreo (Choreo ChoreoRed pnChoreo pnVal pnTy)
open Network (Proc Ty TypedN ProcDef WFEffSigs WFProcDefs)
open Prophecy (ProphecyProcRed ProphecyProcRedStar)

/-- The network label a choreography label is observed as. -/
def Choreo.CLabel.toNLabel : Choreo.CLabel → Network.NLabel
  | .norm => .silent
  | .parts _ => .silent
  | .com p q => .com p q
  | .sel p q l => .sel p q l

section NetLevel

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef} {D_n : List ProcDef}

/-- A process that does not act on the step: its projections are `⇝*`-related,
through the context if it occurs in the redex (`proj_ctx_lift_star`), and equal
otherwise (modularity). -/
theorem proj_proc_passive (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) (hDn : IsProjProcDefs F D D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} (hΓ : Choreo.WFTyCtx Γ)
    {T : Choreo.Ty} {ē : List Effect} {ctx : Choreo.EvalCtx} {m m' : Choreo}
    {lbl : Choreo.CLabel} {r : PName} {P₁ P₂ : Proc}
    (hT : Choreo.TypedC F D Θ Γ (ctx.fill m) T ē)
    (hRed : ChoreoRed F D (ctx.boundVariables ++ Γ) m lbl m') (hOK : True)
    (hHole : r ∈ pnChoreo (ctx.boundVariables ++ Γ) m →
      ∀ {Θ' : Choreo.PCtx} {T' : Choreo.Ty} {ē' : List Effect} {Q Q' : Proc},
        (Choreo.WFTyCtx (ctx.boundVariables ++ Γ)) →
        Choreo.TypedC F D Θ' (ctx.boundVariables ++ Γ) m T' ē' →
        ProjChoreo F D r (ctx.boundVariables ++ Γ) m Q →
        ProjChoreo F D r (ctx.boundVariables ++ Γ) m' Q' →
        ProphecyProcRedStar (projCEffSigs F) D_n (Θ' \ {r})
          (projCtx (ctx.boundVariables ++ Γ) r) (projTy T' r) (projEffSet ē' r) Q Q')
    (hP₁ : ProjChoreo F D r Γ (ctx.fill m) P₁)
    (hP₂ : ProjChoreo F D r Γ (ctx.fill m') P₂) :
    ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r)
      (projTy T r) (projEffSet ē r) P₁ P₂ := by
  by_cases hrm : r ∈ pnChoreo (ctx.boundVariables ++ Γ) m
  · exact proj_ctx_lift_star hWFF hWFD hDn hWFFn ctx hΓ hT hRed hOK hrm (hHole hrm) hP₁ hP₂
  · -- `r` is not in the redex, nor (`pn` only shrinks) in the contractum
    obtain ⟨Θ', T', ē', -, hTm, hbvNd⟩ := Choreo.TypedC.decompose_fill hWFF hWFD hΓ hT
    have hΓ' : Choreo.WFTyCtx (ctx.boundVariables ++ Γ) := Choreo.WFTyCtx.append hbvNd hΓ
    obtain ⟨Qm, hQm⟩ := proj_evalCtx_hole hWFF hWFD ctx hΓ hT hP₁
    obtain ⟨-, hpn⟩ := proj_red_preserves hWFF hWFD hΓ' hDn.2.1 hTm hRed hQm
    rw [proj_evalCtx_modularity ctx hrm (fun h => hrm (hpn h)) hP₁ hP₂]
    exact .refl _


/-- `projection_completeness_red` for a `.parts` step, with the acting process `p` chosen
by the caller: the network step is `p`'s. -/
theorem projection_completeness_parts_at (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) (hDn : IsProjProcDefs F D D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect}
    {ctx : Choreo.EvalCtx} {m m' : Choreo} {qs : Finset PName} {p : PName}
    {N₁ N₂ : Network.Network}
    (hT : Choreo.TypedC F D Θ [] (ctx.fill m) T ē)
    (hRed : ChoreoRed F D (ctx.boundVariables ++ []) m (.parts qs) m')
    (hRT : RetTightHole (ctx.boundVariables ++ []) m (.parts qs) m')
    (hp : p ∈ qs) (hStp : Choreo.SteppableA p [] ctx)
    (hN₁ : Projection F D (ctx.fill m) N₁)
    (hN₂ : Projection F D (ctx.fill m') N₂) :
    ∃ Y, Network.ProcStep (projCEffSigs F) D_n (N₁ p) .silent Y ∧
      Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
        (fun r => (projTy T r, projEffSet ē r)) (Function.update N₁ p Y) N₂ := by
  have hΓ : Choreo.WFTyCtx [] := by simp
  have hOK : True := trivial
  have hpm : p ∈ pnChoreo (ctx.boundVariables ++ []) m := hRed.parts_sub_pn hp
  obtain ⟨Y, hY, hYs⟩ := proj_ctx_lift_step hWFF hWFD hDn hWFFn ctx hΓ hT hRed hOK hStp hpm
    (fun {_ _ _ _ _} hΓ' hT' hQ hQ' => (proj_parts_redex hWFF hWFD hDn hWFFn hΓ' hT' hRed hRT hpm hQ hQ').1 hp)
    (hN₁ p) (hN₂ p)
  refine ⟨Y, hY, ?_⟩
  intro r
  by_cases hrp : r = p
  · subst hrp; simpa using hYs
  · rw [Function.update_of_ne hrp]
    exact proj_proc_passive hWFF hWFD hDn hWFFn hΓ hT hRed hOK
      (fun hrm {_ _ _ _ _} hΓ' hT' hQ hQ' =>
        (proj_parts_redex hWFF hWFD hDn hWFFn hΓ' hT' hRed hRT hrm hQ hQ').2) (hN₁ r) (hN₂ r)

/-- **`thm:projection-completeness`**, for the non-`.norm` steps.  If a closed
choreography steps by a notion of reduction `lbl ≠ .norm` at the hole of `ctx`,
then its projected network takes the matching network step, after which every
process `⇝*`-reaches the projection of the result.

The processes acting on `lbl` are steppable in `ctx` (`StepOK`); for `.parts ps`
one of them — the one `ChoreoStep.tau` picks — takes the real step and the others
catch up by prophecy steps.  Every process is related at its own `Θ \ {r}`, the
context projection types it at. -/
theorem projection_completeness_red (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) (hDn : IsProjProcDefs F D D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect}
    {ctx : Choreo.EvalCtx} {m m' : Choreo} {lbl : Choreo.CLabel}
    {N₁ N₂ : Network.Network}
    (hT : Choreo.TypedC F D Θ [] (ctx.fill m) T ē)
    (hRed : ChoreoRed F D (ctx.boundVariables ++ []) m lbl m')
    (hRT : RetTightHole (ctx.boundVariables ++ []) m lbl m')
    (hOKA : Choreo.StepOKA [] lbl ctx) (hNorm : lbl ≠ .norm)
    (hN₁ : Projection F D (ctx.fill m) N₁)
    (hN₂ : Projection F D (ctx.fill m') N₂) :
    ∃ N', Network.NetStep (projCEffSigs F) D_n N₁ lbl.toNLabel N' ∧
      Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
        (fun r => (projTy T r, projEffSet ē r)) N' N₂ := by
  have hΓ : Choreo.WFTyCtx [] := by simp
  have hOK : True := trivial
  -- a process that does not act
  have passive : ∀ r, (r ∈ pnChoreo (ctx.boundVariables ++ []) m →
      ∀ {Θ' : Choreo.PCtx} {T' : Choreo.Ty} {ē' : List Effect} {Q Q' : Proc},
        (Choreo.WFTyCtx (ctx.boundVariables ++ [])) →
        Choreo.TypedC F D Θ' (ctx.boundVariables ++ []) m T' ē' →
        ProjChoreo F D r (ctx.boundVariables ++ []) m Q →
        ProjChoreo F D r (ctx.boundVariables ++ []) m' Q' →
        ProphecyProcRedStar (projCEffSigs F) D_n (Θ' \ {r})
          (projCtx (ctx.boundVariables ++ []) r) (projTy T' r) (projEffSet ē' r) Q Q') →
      ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) [] (projTy T r) (projEffSet ē r)
        (N₁ r) (N₂ r) :=
    fun r hHole => proj_proc_passive hWFF hWFD hDn hWFFn hΓ hT hRed hOK hHole (hN₁ r) (hN₂ r)
  cases lbl with
  | norm => exact absurd rfl hNorm
  | parts qs =>
      obtain ⟨p, hp, hStp⟩ := id hOKA
      obtain ⟨Y, hY, hRel⟩ :=
        projection_completeness_parts_at hWFF hWFD hDn hWFFn hT hRed hRT hp hStp hN₁ hN₂
      generalize hP₁ : N₁ p = P₁ at hY
      cases hY with
      | step R R' ectx _ hR =>
          exact ⟨_, .tau p ectx R R' N₁ hP₁ hR, hRel⟩
  | com p q =>
      obtain ⟨hStpP, hStpQ⟩ := hOKA
      have hOK' : True := trivial
      have hT' := Choreo.ChoreoRed.preservation_fill hWFF hWFD hΓ ctx hT hRed
      cases hRed with
      | com _ _ c =>
      have hpm : p ∈ pnChoreo (ctx.boundVariables ++ []) (.app (.com p q) (.val (.const c p))) := by
        simp [pnChoreo, pnVal]
      have hqm : q ∈ pnChoreo (ctx.boundVariables ++ []) (.app (.com p q) (.val (.const c p))) := by
        simp [pnChoreo, pnVal]
      -- `p ≠ q`, read off `p`'s projection of the redex
      obtain ⟨Qp, hQp⟩ := proj_evalCtx_hole hWFF hWFD ctx hΓ hT (hN₁ p)
      obtain ⟨Qp', hQp'⟩ := proj_evalCtx_hole hWFF hWFD ctx hΓ hT' (hN₂ p)
      have hpq := ((proj_com_redex (D_n := D_n) hQp hQp').1 rfl).1
      obtain ⟨Y, hY, hYs⟩ := proj_ctx_lift_step hWFF hWFD (μ := .sendL q c) hDn hWFFn ctx hΓ hT (.com p q c)
        hOK' hStpP hpm
        (fun {_ _ _ _ _} _ _ hQ hQ' => ⟨_, .step _ _ [] _ ((proj_com_redex hQ hQ').1 rfl).2, .refl _⟩)
        (hN₁ p) (hN₂ p)
      obtain ⟨Z, hZ, hZs⟩ := proj_ctx_lift_step hWFF hWFD (μ := .recvL p c) hDn hWFFn ctx hΓ hT (.com p q c)
        hOK' hStpQ hqm
        (fun {_ _ _ _ _} _ _ hQ hQ' => ⟨_, .step _ _ [] _ ((proj_com_redex hQ hQ').2.1 rfl), .refl _⟩)
        (hN₁ q) (hN₂ q)
      generalize h1 : N₁ p = P₁ at hY
      generalize g1 : N₁ q = R₁ at hZ
      cases hY with
      | step A A' c1 _ hA =>
      cases hZ with
      | step B B' c2 _ hB =>
      refine ⟨_, .com p q c1 c2 A A' B B' N₁ c h1 g1 hA hB, ?_⟩
      intro r
      by_cases hrq : r = q
      · subst hrq; simpa using hZs
      · rw [Function.update_of_ne hrq]
        by_cases hrp : r = p
        · subst hrp; simpa using hYs
        · rw [Function.update_of_ne hrp]
          exact passive r (fun _ {_ _ _ _ _} _ _ hQ hQ' => by
            rw [(proj_com_redex (D_n := D_n) hQ hQ').2.2 hrp hrq]; exact .refl _)
  | sel p q l =>
      obtain ⟨hStpP, hStpQ⟩ := hOKA
      have hOK' : True := trivial
      have hT' := Choreo.ChoreoRed.preservation_fill hWFF hWFD hΓ ctx hT hRed
      cases hRed with
      | select _ _ _ _ =>
      have hpm : p ∈ pnChoreo (ctx.boundVariables ++ []) (.select p q l m') := by
        simp [pnChoreo]
      have hqm : q ∈ pnChoreo (ctx.boundVariables ++ []) (.select p q l m') := by
        simp [pnChoreo]
      obtain ⟨Y, hY, hYs⟩ := proj_ctx_lift_step hWFF hWFD (μ := .selectL q l) hDn hWFFn ctx hΓ hT
        (.select p q l m') hOK' hStpP hpm
        (fun {_ _ _ _ _} _ _ hQ hQ' => ⟨_, .step _ _ [] _ ((proj_sel_redex hQ hQ').1 rfl).2, .refl _⟩)
        (hN₁ p) (hN₂ p)
      obtain ⟨Z, hZ, hZs⟩ := proj_ctx_lift_step hWFF hWFD (μ := .offerL p l) hDn hWFFn ctx hΓ hT
        (.select p q l m') hOK' hStpQ hqm
        (fun {_ _ _ _ _} _ _ hQ hQ' => ⟨_, .step _ _ [] _ ((proj_sel_redex hQ hQ').2.1 rfl), .refl _⟩)
        (hN₁ q) (hN₂ q)
      -- `p ≠ q`, read off `p`'s projection of the redex
      obtain ⟨Qp, hQp⟩ := proj_evalCtx_hole hWFF hWFD ctx hΓ hT (hN₁ p)
      obtain ⟨Qp', hQp'⟩ := proj_evalCtx_hole hWFF hWFD ctx hΓ hT' (hN₂ p)
      have hpq := ((proj_sel_redex (D_n := D_n) hQp hQp').1 rfl).1
      generalize h1 : N₁ p = P₁ at hY
      generalize g1 : N₁ q = R₁ at hZ
      cases hY with
      | step A A' c1 _ hA =>
      cases hZ with
      | step B B' c2 _ hB =>
      refine ⟨_, .select p q c1 c2 A A' B B' N₁ l h1 g1 hA hB, ?_⟩
      intro r
      by_cases hrq : r = q
      · subst hrq; simpa using hZs
      · rw [Function.update_of_ne hrq]
        by_cases hrp : r = p
        · subst hrp; simpa using hYs
        · rw [Function.update_of_ne hrp]
          exact passive r (fun _ {_ _ _ _ _} _ _ hQ hQ' => by
            rw [(proj_sel_redex (D_n := D_n) hQ hQ').2.2 hrp hrq]; exact .refl _)


/-- The network label a choreography step is observed as. -/
def Choreo.EvalLabel.toNLabel : Choreo.EvalLabel → Network.NLabel
  | .tau => .silent
  | .com p q => .com p q
  | .sel p q l => .sel p q l

/-- **`thm:projection-completeness`**, for any choreography step.  A step that
is not a `.norm` step (`app`/`commute`) is matched by one network step and then
`⇝*`; a `.norm` step is matched by `⇝*` alone (`projection_normal`).  The two
cases are what the completeness half of the bisimulation needs. -/
theorem projection_completeness (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) (hDn : IsProjProcDefs F D D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M₁ M₂ : Choreo}
    {μ : Choreo.EvalLabel} {N₁ N₂ : Network.Network}
    (hT : Choreo.TypedC F D Θ [] M₁ T ē) (hStep : Choreo.ChoreoStep F D [] M₁ μ M₂)
    (hN₁ : Projection F D M₁ N₁) (hN₂ : Projection F D M₂ N₂)
    -- the annotated view is tight at every process (see `docs/history/DERIVATION_BISIM.md`)
    (hTight : ∀ r, Choreo.TightC r [] M₁) (hRT : StepRetTight M₁ M₂) :
    (∃ N', Network.NetStep (projCEffSigs F) D_n N₁ μ.toNLabel N' ∧
      Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
        (fun r => (projTy T r, projEffSet ē r)) N' N₂) ∨
    (μ = .tau ∧
      (∃ (ctx : Choreo.EvalCtx) (m m' : Choreo),
        M₁ = ctx.fill m ∧ ChoreoRed F D (ctx.boundVariables ++ []) m .norm m') ∧
      Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
        (fun r => (projTy T r, projEffSet ē r)) N₁ N₂) := by
  cases hStep with
  | tau p qs ctx m m' hRed hp hStp =>
      have tc := fun r => (Choreo.TightC.fill r ctx [] m (hTight r)).1
      exact Or.inl (projection_completeness_red hWFF hWFD hDn hWFFn hT hRed (hRT _ _ _ _ rfl rfl) ⟨p, hp, hStp.toA (tc p)⟩ (by simp)
        hN₁ hN₂)
  | com p q ctx m m' hRed hSp hSq =>
      have tc := fun r => (Choreo.TightC.fill r ctx [] m (hTight r)).1
      exact Or.inl (projection_completeness_red hWFF hWFD hDn hWFFn hT hRed (hRT _ _ _ _ rfl rfl)
        ⟨hSp.toA (tc p), hSq.toA (tc q)⟩ (by simp)
        hN₁ hN₂)
  | sel p q l ctx m m' hRed hSp hSq =>
      have tc := fun r => (Choreo.TightC.fill r ctx [] m (hTight r)).1
      exact Or.inl (projection_completeness_red hWFF hWFD hDn hWFFn hT hRed (hRT _ _ _ _ rfl rfl)
        ⟨hSp.toA (tc p), hSq.toA (tc q)⟩ (by simp)
        hN₁ hN₂)
  | tau_norm p ctx m m' hRed =>
      refine Or.inr ⟨rfl, ⟨ctx, m, m', rfl, hRed⟩, ?_⟩
      intro r
      exact projection_normal hWFF hWFD (by simp) hT
        (.step [] ctx m m' _ hRed (.base _ _)) (hN₁ r) (hN₂ r) hDn hWFFn

end NetLevel

end Choreff

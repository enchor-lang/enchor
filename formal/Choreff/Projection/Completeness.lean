import Choreff.Projection.Completeness.Parts
import Choreff.Prophecy.Completeness

/-!
# Projection completeness

`projection_completeness_red` and `projection_completeness` (`thm:projection-completeness`).
-/

namespace Choreff
open Choreo (Choreo ChoreoRed pnChoreo pnVal pnTy)
open Network (Proc Ty TypedN ProcDef WFEffSigs WFProcDefs)
open Prophecy (DegenerateCtx DegenerateFrame ProphecyProcRed ProphecyProcRedStar)

/-- The network label a choreography label is observed as. -/
def Choreo.CLabel.toNLabel : Choreo.CLabel → Network.NLabel
  | .norm => .silent
  | .parts _ => .silent
  | .com p q => .com p q
  | .sel p q l => .sel p q l

section NetLevel

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D} {D_n : List ProcDef}

/-- A process that does not act on the step: its projections are `⇝*`-related,
through the context if it occurs in the redex (`proj_ctx_lift_star`), and equal
otherwise (modularity). -/
theorem proj_proc_passive (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    {T : Choreo.Ty} {ē : List Effect} {ctx : Choreo.EvalCtx} {m m' : Choreo}
    {lbl : Choreo.CLabel} {r : PName} {P₁ P₂ : Proc}
    (hT : Choreo.TypedC F D Θ Γ (ctx.fill m) T ē)
    (hRed : ChoreoRed F D (ctx.boundVariables ++ Γ) m lbl m') (hOK : True)
    (hHole : r ∈ pnChoreo (ctx.boundVariables ++ Γ) m →
      ∀ {Θ' : Choreo.PCtx} {T' : Choreo.Ty} {ē' : List Effect} {Q Q' : Proc},
        (∀ t ∈ ctx.boundVariables ++ Γ, Choreo.TyEffNodup t) →
        Choreo.TypedC F D Θ' (ctx.boundVariables ++ Γ) m T' ē' →
        ProjChoreo F D hWFF hWFD r (ctx.boundVariables ++ Γ) m Q →
        ProjChoreo F D hWFF hWFD r (ctx.boundVariables ++ Γ) m' Q' →
        ProphecyProcRedStar (projCEffSigs F) D_n (Θ' \ {r})
          (projCtx (ctx.boundVariables ++ Γ) r) (projTy T' r) (projEffRow ē' r) Q Q')
    (hP₁ : ProjChoreo F D hWFF hWFD r Γ (ctx.fill m) P₁)
    (hP₂ : ProjChoreo F D hWFF hWFD r Γ (ctx.fill m') P₂) :
    ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r)
      (projTy T r) (projEffRow ē r) P₁ P₂ := by
  by_cases hrm : r ∈ pnChoreo (ctx.boundVariables ++ Γ) m
  · exact proj_ctx_lift_star hDn hWFFn ctx hΓ hT hRed hOK hrm (hHole hrm) hP₁ hP₂
  · -- `r` is not in the redex, nor (`pn` only shrinks) in the contractum
    obtain ⟨Θ', T', ē', -, hTm, hbvNd⟩ := Choreo.TypedC.decompose_fill hWFF hWFD hΓ hT
    have hΓ' : ∀ t ∈ ctx.boundVariables ++ Γ, Choreo.TyEffNodup t := by
      intro t ht
      rcases List.mem_append.mp ht with h | h
      exacts [hbvNd t h, hΓ t h]
    obtain ⟨Qm, hQm⟩ := proj_evalCtx_hole ctx hΓ hT hP₁
    obtain ⟨-, hpn⟩ := proj_red_preserves hΓ' hDn.2.1 hTm hRed hQm
    rw [proj_evalCtx_modularity ctx hrm (fun h => hrm (hpn h)) hP₁ hP₂]
    exact .refl _


/-- `projection_completeness_red` for a `.parts` step, with the acting process `p` chosen
by the caller: the network step is `p`'s. -/
theorem projection_completeness_parts_at (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect}
    {ctx : Choreo.EvalCtx} {m m' : Choreo} {qs : Finset PName} {p : PName}
    {ps : Finset PName} {N₁ N₂ : Network.Network}
    (hT : Choreo.TypedC F D Θ [] (ctx.fill m) T ē)
    (hRed : ChoreoRed F D (ctx.boundVariables ++ []) m (.parts qs) m')
    (hRT : RetTightHole (ctx.boundVariables ++ []) m (.parts qs) m')
    (hp : p ∈ qs) (hStp : Choreo.SteppableA p [] ctx)
    (hN₁ : Projection F D hWFF hWFD ps (ctx.fill m) N₁)
    (hN₂ : Projection F D hWFF hWFD ps (ctx.fill m') N₂)
    (hps : pnChoreo [] (ctx.fill m) ⊆ ps) :
    ∃ P Y, N₁.lookup p = some P ∧ Network.ProcStep (projCEffSigs F) D_n P .silent Y ∧
      Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
        (fun r => (projTy T r, projEffRow ē r)) (N₁.insert p Y) N₂ := by
  have hΓ : ∀ t ∈ ([] : Choreo.TyCtx), Choreo.TyEffNodup t := by simp
  have hOK : True := trivial
  have proj₁ : ∀ {r P}, N₁.lookup r = some P → ProjChoreo F D hWFF hWFD r [] (ctx.fill m) P :=
    fun h => (hN₁.lookup_some h).2
  have proj₂ : ∀ {r P}, N₂.lookup r = some P → ProjChoreo F D hWFF hWFD r [] (ctx.fill m') P :=
    fun h => (hN₂.lookup_some h).2
  -- a process of the redex has a projection on both sides
  have lookupOf : ∀ {r}, r ∈ pnChoreo (ctx.boundVariables ++ []) m →
      ∃ P₁ P₂, N₁.lookup r = some P₁ ∧ N₂.lookup r = some P₂ := by
    intro r hr
    have hmem : r ∈ ps := hps ((Choreo.evalCtx_fill_pn [] ctx m).2.2 hr)
    obtain ⟨P₁, h1⟩ := hN₁.exists_lookup hmem
    obtain ⟨P₂, h2⟩ := hN₂.exists_lookup hmem
    exact ⟨P₁, P₂, h1, h2⟩
  -- a process that does not act
  have passive : ∀ r, (r ∈ pnChoreo (ctx.boundVariables ++ []) m →
      ∀ {Θ' : Choreo.PCtx} {T' : Choreo.Ty} {ē' : List Effect} {Q Q' : Proc},
        (∀ t ∈ ctx.boundVariables ++ [], Choreo.TyEffNodup t) →
        Choreo.TypedC F D Θ' (ctx.boundVariables ++ []) m T' ē' →
        ProjChoreo F D hWFF hWFD r (ctx.boundVariables ++ []) m Q →
        ProjChoreo F D hWFF hWFD r (ctx.boundVariables ++ []) m' Q' →
        ProphecyProcRedStar (projCEffSigs F) D_n (Θ' \ {r})
          (projCtx (ctx.boundVariables ++ []) r) (projTy T' r) (projEffRow ē' r) Q Q') →
      (N₁.lookup r = none ∧ N₂.lookup r = none) ∨
        ∃ P P', N₁.lookup r = some P ∧ N₂.lookup r = some P' ∧
          ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) [] (projTy T r) (projEffRow ē r)
            P P' := by
    intro r hHole
    cases h1 : N₁.lookup r with
    | none =>
        refine Or.inl ⟨rfl, ?_⟩
        rw [hN₂.lookup_none_iff]; exact (hN₁.lookup_none_iff r).mp h1
    | some P₁ =>
        obtain ⟨P₂, h2⟩ := hN₂.exists_lookup (hN₁.lookup_some h1).1
        exact Or.inr ⟨P₁, P₂, rfl, h2,
          proj_proc_passive hDn hWFFn hΓ hT hRed hOK hHole (proj₁ h1) (proj₂ h2)⟩

  have hpm : p ∈ pnChoreo (ctx.boundVariables ++ []) m := hRed.parts_sub_pn hp
  obtain ⟨P₁, P₂, h1, h2⟩ := lookupOf hpm
  obtain ⟨Y, hY, hYs⟩ := proj_ctx_lift_step hDn hWFFn ctx hΓ hT hRed hOK hStp hpm
    (fun {_ _ _ _ _} hΓ' hT' hQ hQ' => (proj_parts_redex hDn hWFFn hΓ' hT' hRed hRT hpm hQ hQ').1 hp)
    (proj₁ h1) (proj₂ h2)
  refine ⟨P₁, Y, h1, hY, ?_⟩
  intro r
  by_cases hrp : r = p
  · subst hrp; exact Or.inr ⟨_, _, Finmap.lookup_insert _, h2, hYs⟩
  · rw [Finmap.lookup_insert_of_ne _ hrp]
    exact passive r (fun hrm {_ _ _ _ _} hΓ' hT' hQ hQ' =>
      (proj_parts_redex hDn hWFFn hΓ' hT' hRed hRT hrm hQ hQ').2)

/-- **`thm:projection-completeness`**, for the non-`.norm` steps.  If a closed
choreography steps by a notion of reduction `lbl ≠ .norm` at the hole of `ctx`,
then its projected network takes the matching network step, after which every
process `⇝*`-reaches the projection of the result.

The processes acting on `lbl` are steppable in `ctx` (`StepOK`); for `.parts ps`
one of them — the one `ChoreoStep.tau` picks — takes the real step and the others
catch up by prophecy steps.  Every process is related at its own `Θ \ {r}`, the
context projection types it at. -/
theorem projection_completeness_red (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect}
    {ctx : Choreo.EvalCtx} {m m' : Choreo} {lbl : Choreo.CLabel}
    {ps : Finset PName} {N₁ N₂ : Network.Network}
    (hT : Choreo.TypedC F D Θ [] (ctx.fill m) T ē)
    (hRed : ChoreoRed F D (ctx.boundVariables ++ []) m lbl m')
    (hRT : RetTightHole (ctx.boundVariables ++ []) m lbl m')
    (hOKA : Choreo.StepOKA [] lbl ctx) (hNorm : lbl ≠ .norm)
    (hN₁ : Projection F D hWFF hWFD ps (ctx.fill m) N₁)
    (hN₂ : Projection F D hWFF hWFD ps (ctx.fill m') N₂)
    (hps : pnChoreo [] (ctx.fill m) ⊆ ps) :
    ∃ N', Network.NetStep (projCEffSigs F) D_n N₁ lbl.toNLabel N' ∧
      Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
        (fun r => (projTy T r, projEffRow ē r)) N' N₂ := by
  have hΓ : ∀ t ∈ ([] : Choreo.TyCtx), Choreo.TyEffNodup t := by simp
  have hOK : True := trivial
  have proj₁ : ∀ {r P}, N₁.lookup r = some P → ProjChoreo F D hWFF hWFD r [] (ctx.fill m) P :=
    fun h => (hN₁.lookup_some h).2
  have proj₂ : ∀ {r P}, N₂.lookup r = some P → ProjChoreo F D hWFF hWFD r [] (ctx.fill m') P :=
    fun h => (hN₂.lookup_some h).2
  -- a process of the redex has a projection on both sides
  have lookupOf : ∀ {r}, r ∈ pnChoreo (ctx.boundVariables ++ []) m →
      ∃ P₁ P₂, N₁.lookup r = some P₁ ∧ N₂.lookup r = some P₂ := by
    intro r hr
    have hmem : r ∈ ps := hps ((Choreo.evalCtx_fill_pn [] ctx m).2.2 hr)
    obtain ⟨P₁, h1⟩ := hN₁.exists_lookup hmem
    obtain ⟨P₂, h2⟩ := hN₂.exists_lookup hmem
    exact ⟨P₁, P₂, h1, h2⟩
  -- a process that does not act
  have passive : ∀ r, (r ∈ pnChoreo (ctx.boundVariables ++ []) m →
      ∀ {Θ' : Choreo.PCtx} {T' : Choreo.Ty} {ē' : List Effect} {Q Q' : Proc},
        (∀ t ∈ ctx.boundVariables ++ [], Choreo.TyEffNodup t) →
        Choreo.TypedC F D Θ' (ctx.boundVariables ++ []) m T' ē' →
        ProjChoreo F D hWFF hWFD r (ctx.boundVariables ++ []) m Q →
        ProjChoreo F D hWFF hWFD r (ctx.boundVariables ++ []) m' Q' →
        ProphecyProcRedStar (projCEffSigs F) D_n (Θ' \ {r})
          (projCtx (ctx.boundVariables ++ []) r) (projTy T' r) (projEffRow ē' r) Q Q') →
      (N₁.lookup r = none ∧ N₂.lookup r = none) ∨
        ∃ P P', N₁.lookup r = some P ∧ N₂.lookup r = some P' ∧
          ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) [] (projTy T r) (projEffRow ē r)
            P P' := by
    intro r hHole
    cases h1 : N₁.lookup r with
    | none =>
        refine Or.inl ⟨rfl, ?_⟩
        rw [hN₂.lookup_none_iff]; exact (hN₁.lookup_none_iff r).mp h1
    | some P₁ =>
        obtain ⟨P₂, h2⟩ := hN₂.exists_lookup (hN₁.lookup_some h1).1
        exact Or.inr ⟨P₁, P₂, rfl, h2,
          proj_proc_passive hDn hWFFn hΓ hT hRed hOK hHole (proj₁ h1) (proj₂ h2)⟩
  cases lbl with
  | norm => exact absurd rfl hNorm
  | parts qs =>
      obtain ⟨p, hp, hStp⟩ := id hOKA
      have hpm : p ∈ pnChoreo (ctx.boundVariables ++ []) m := hRed.parts_sub_pn hp
      obtain ⟨P₁, P₂, h1, h2⟩ := lookupOf hpm
      obtain ⟨Y, hY, hYs⟩ := proj_ctx_lift_step hDn hWFFn ctx hΓ hT hRed hOK hStp hpm
        (fun {_ _ _ _ _} hΓ' hT' hQ hQ' => (proj_parts_redex hDn hWFFn hΓ' hT' hRed hRT hpm hQ hQ').1 hp)
        (proj₁ h1) (proj₂ h2)
      cases hY with
      | step R R' ectx _ hR =>
          refine ⟨_, .tau p ectx R R' N₁ h1 hR, ?_⟩
          intro r
          by_cases hrp : r = p
          · subst hrp; exact Or.inr ⟨_, _, Finmap.lookup_insert _, h2, hYs⟩
          · rw [Finmap.lookup_insert_of_ne _ hrp]
            exact passive r (fun hrm {_ _ _ _ _} hΓ' hT' hQ hQ' =>
              (proj_parts_redex hDn hWFFn hΓ' hT' hRed hRT hrm hQ hQ').2)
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
      obtain ⟨P₁, P₂, h1, h2⟩ := lookupOf hpm
      obtain ⟨R₁, R₂, g1, g2⟩ := lookupOf hqm
      -- `p ≠ q`, read off `p`'s projection of the redex
      obtain ⟨Qp, hQp⟩ := proj_evalCtx_hole ctx hΓ hT (proj₁ h1)
      obtain ⟨Qp', hQp'⟩ := proj_evalCtx_hole ctx hΓ hT' (proj₂ h2)
      have hpq := ((proj_com_redex (D_n := D_n) hQp hQp').1 rfl).1
      obtain ⟨Y, hY, hYs⟩ := proj_ctx_lift_step (μ := .sendL q c) hDn hWFFn ctx hΓ hT (.com p q c)
        hOK' hStpP hpm
        (fun {_ _ _ _ _} _ _ hQ hQ' => ⟨_, .step _ _ [] _ ((proj_com_redex hQ hQ').1 rfl).2, .refl _⟩)
        (proj₁ h1) (proj₂ h2)
      obtain ⟨Z, hZ, hZs⟩ := proj_ctx_lift_step (μ := .recvL p c) hDn hWFFn ctx hΓ hT (.com p q c)
        hOK' hStpQ hqm
        (fun {_ _ _ _ _} _ _ hQ hQ' => ⟨_, .step _ _ [] _ ((proj_com_redex hQ hQ').2.1 rfl), .refl _⟩)
        (proj₁ g1) (proj₂ g2)
      cases hY with
      | step A A' c1 _ hA =>
      cases hZ with
      | step B B' c2 _ hB =>
      refine ⟨_, .com p q c1 c2 A A' B B' N₁ c h1 g1 hA hB, ?_⟩
      intro r
      by_cases hrq : r = q
      · subst hrq; exact Or.inr ⟨_, _, Finmap.lookup_insert _, g2, hZs⟩
      · rw [Finmap.lookup_insert_of_ne _ hrq]
        by_cases hrp : r = p
        · subst hrp; exact Or.inr ⟨_, _, Finmap.lookup_insert _, h2, hYs⟩
        · rw [Finmap.lookup_insert_of_ne _ hrp]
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
      obtain ⟨P₁, P₂, h1, h2⟩ := lookupOf hpm
      obtain ⟨R₁, R₂, g1, g2⟩ := lookupOf hqm
      obtain ⟨Y, hY, hYs⟩ := proj_ctx_lift_step (μ := .selectL q l) hDn hWFFn ctx hΓ hT
        (.select p q l m') hOK' hStpP hpm
        (fun {_ _ _ _ _} _ _ hQ hQ' => ⟨_, .step _ _ [] _ ((proj_sel_redex hQ hQ').1 rfl).2, .refl _⟩)
        (proj₁ h1) (proj₂ h2)
      obtain ⟨Z, hZ, hZs⟩ := proj_ctx_lift_step (μ := .offerL p l) hDn hWFFn ctx hΓ hT
        (.select p q l m') hOK' hStpQ hqm
        (fun {_ _ _ _ _} _ _ hQ hQ' => ⟨_, .step _ _ [] _ ((proj_sel_redex hQ hQ').2.1 rfl), .refl _⟩)
        (proj₁ g1) (proj₂ g2)
      cases hY with
      | step A A' c1 _ hA =>
      cases hZ with
      | step B B' c2 _ hB =>
      refine ⟨_, .select p q c1 c2 A A' B B' N₁ l h1 g1 hA hB, ?_⟩
      -- `p ≠ q`, read off `p`'s projection of the redex
      obtain ⟨Qp, hQp⟩ := proj_evalCtx_hole ctx hΓ hT (proj₁ h1)
      obtain ⟨Qp', hQp'⟩ := proj_evalCtx_hole ctx hΓ hT' (proj₂ h2)
      have hpq := ((proj_sel_redex (D_n := D_n) hQp hQp').1 rfl).1
      intro r
      by_cases hrq : r = q
      · subst hrq; exact Or.inr ⟨_, _, Finmap.lookup_insert _, g2, hZs⟩
      · rw [Finmap.lookup_insert_of_ne _ hrq]
        by_cases hrp : r = p
        · subst hrp; exact Or.inr ⟨_, _, Finmap.lookup_insert _, h2, hYs⟩
        · rw [Finmap.lookup_insert_of_ne _ hrp]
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
theorem projection_completeness (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M₁ M₂ : Choreo}
    {μ : Choreo.EvalLabel} {ps : Finset PName} {N₁ N₂ : Network.Network}
    (hT : Choreo.TypedC F D Θ [] M₁ T ē) (hStep : Choreo.ChoreoStep F D [] M₁ μ M₂)
    (hN₁ : Projection F D hWFF hWFD ps M₁ N₁) (hN₂ : Projection F D hWFF hWFD ps M₂ N₂)
    (hps : pnChoreo [] M₁ ⊆ ps)
    -- the annotated view is tight at every process (see `docs/history/DERIVATION_BISIM.md`)
    (hTight : ∀ r, Choreo.TightC r [] M₁) (hRT : StepRetTight M₁ M₂) :
    (∃ N', Network.NetStep (projCEffSigs F) D_n N₁ μ.toNLabel N' ∧
      Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
        (fun r => (projTy T r, projEffRow ē r)) N' N₂) ∨
    (μ = .tau ∧
      (∃ (ctx : Choreo.EvalCtx) (m m' : Choreo),
        M₁ = ctx.fill m ∧ ChoreoRed F D (ctx.boundVariables ++ []) m .norm m') ∧
      Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
        (fun r => (projTy T r, projEffRow ē r)) N₁ N₂) := by
  cases hStep with
  | tau p qs ctx m m' hRed hp hStp =>
      have tc := fun r => (Choreo.TightC.fill r ctx [] m (hTight r)).1
      exact Or.inl (projection_completeness_red hDn hWFFn hT hRed (hRT _ _ _ _ rfl rfl) ⟨p, hp, hStp.toA (tc p)⟩ (by simp)
        hN₁ hN₂ hps)
  | com p q ctx m m' hRed hSp hSq =>
      have tc := fun r => (Choreo.TightC.fill r ctx [] m (hTight r)).1
      exact Or.inl (projection_completeness_red hDn hWFFn hT hRed (hRT _ _ _ _ rfl rfl)
        ⟨hSp.toA (tc p), hSq.toA (tc q)⟩ (by simp)
        hN₁ hN₂ hps)
  | sel p q l ctx m m' hRed hSp hSq =>
      have tc := fun r => (Choreo.TightC.fill r ctx [] m (hTight r)).1
      exact Or.inl (projection_completeness_red hDn hWFFn hT hRed (hRT _ _ _ _ rfl rfl)
        ⟨hSp.toA (tc p), hSq.toA (tc q)⟩ (by simp)
        hN₁ hN₂ hps)
  | tau_norm p ctx m m' hRed =>
      refine Or.inr ⟨rfl, ⟨ctx, m, m', rfl, hRed⟩, ?_⟩
      intro r
      cases h1 : N₁.lookup r with
      | none =>
          refine Or.inl ⟨rfl, ?_⟩
          rw [hN₂.lookup_none_iff]; exact (hN₁.lookup_none_iff r).mp h1
      | some P₁ =>
          obtain ⟨P₂, h2⟩ := hN₂.exists_lookup (hN₁.lookup_some h1).1
          exact Or.inr ⟨P₁, P₂, rfl, h2, projection_normal (by simp) hT
            (.step [] ctx m m' _ hRed (.base _ _)) (hN₁.lookup_some h1).2
            (hN₂.lookup_some h2).2 hDn hWFFn⟩

end NetLevel

end Choreff

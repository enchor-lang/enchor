import Choreff.Bisim.Soundness

/-!
# The bisimulation (handler-free fragment)

`Bisim`: the official choreography is typed, handler-free and globally tight, and
every process's network term `⇝*`-reaches the projection of its own view.

* `bisim_complete` — a choreography step is matched by `→τ* →μ` on the network
  (or, for a `.norm` step, by nothing).
* `bisim_sound` — a network step of a related network is matched by a
  choreography step (or absorbed, when the network only catches up with the
  prophecy).  It needs the official state to be in *normal form*: `.norm` steps
  (β and commute) are invisible to the network, and `bisim_normalize` performs
  them first, keeping the relation.

Together: `ViewRel` is a weak bisimulation up to the choreography's `.norm` steps
and re-annotation (`Same`), for handler-free choreographies with handler-free
procedure definitions.
-/

namespace Choreff

open Choreo (ChoreoRed pnChoreo pnVal pnTy Same NoHandle TightC eraseCtx eraseAnnV
  EvalCtx AnsCtx TypedC Steppable)
open Choreo (Choreo)
open Network (Proc Ty TypedN ProcDef)
open Prophecy (ProphecyProcRedStar)

section Bisim

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D} {D_n : List ProcDef}

variable (F D hWFF hWFD D_n) in
/-- The bisimulation relation. -/
structure Bisim (Θ : Choreo.PCtx) (T : Choreo.Ty) (M : Choreo) (N : Network.Network) : Prop where
  official : Official F D Θ T [] M
  rel : ViewRel F D hWFF hWFD D_n Θ T [] M N

/-- A `.norm` step keeps the relation, with the network untouched. -/
theorem view_simulation_norm (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) (hDnh : Choreo.NoHandleDefs D)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ctx : Choreo.EvalCtx} {m m' : Choreo}
    {N : Network.Network}
    (hnhM : NoHandle (ctx.fill m))
    (hR : ViewRel F D hWFF hWFD D_n Θ T [] (ctx.fill m) N)
    (hRed : ChoreoRed F D (ctx.boundVariables ++ []) m .norm m') :
    ViewRel F D hWFF hWFD D_n Θ T [] (ctx.fill m') N := by
  obtain ⟨N₁, hV, hStar⟩ := hR.toViewNet
  exact ViewRel.of_star hStar (viewnet_norm hDn hWFFn hDnh hnhM hV hRed)

/-- A whole `.norm` reduction keeps the relation. -/
theorem view_normRed (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) (hDnh : Choreo.NoHandleDefs D)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {N : Network.Network} :
    ∀ {M M₀ : Choreo}, Choreo.ChoreoNormRed F D [] M M₀ →
      Choreo.TypedC F D Θ [] M T [] → NoHandle M →
      ViewRel F D hWFF hWFD D_n Θ T [] M N → ViewRel F D hWFF hWFD D_n Θ T [] M₀ N := by
  intro M M₀ h
  induction h with
  | base m => exact fun _ _ hR => hR
  | step ctx m m' m'' hRed hRest ih =>
      intro hT hnh hR
      refine ih (Choreo.thm_preservation_red hWFF hWFD (by simp) ctx hT hRed) ?_
        (view_simulation_norm hDn hWFFn hDnh hnh hR hRed)
      obtain ⟨h1, h2⟩ := Choreo.NoHandle.fill ctx hnh
      exact h2 _ (Choreo.NoHandle.red hDnh hRed h1)

theorem normRed_typed (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} : ∀ {M M₀ : Choreo},
    Choreo.ChoreoNormRed F D [] M M₀ → Choreo.TypedC F D Θ [] M T ē →
    Choreo.TypedC F D Θ [] M₀ T ē := by
  intro M M₀ h
  induction h with
  | base m => exact fun hT => hT
  | step ctx m m' m'' hRed hRest ih =>
      exact fun hT => ih (Choreo.thm_preservation_red hWFF hWFD (by simp) ctx hT hRed)

theorem normRed_noHandle (hDnh : Choreo.NoHandleDefs D) : ∀ {M M₀ : Choreo},
    Choreo.ChoreoNormRed F D [] M M₀ → NoHandle M → NoHandle M₀ := by
  intro M M₀ h
  induction h with
  | base m => exact fun hnh => hnh
  | step ctx m m' m'' hRed hRest ih =>
      intro hnh
      obtain ⟨h1, h2⟩ := Choreo.NoHandle.fill ctx hnh
      exact ih (h2 _ (Choreo.NoHandle.red hDnh hRed h1))

/-- Every related state reaches, by `.norm` steps alone, a **normal form** that is
still related (and still official, after retightening). -/
theorem bisim_normalize (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) (hDnh : Choreo.NoHandleDefs D)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N : Network.Network}
    (hB : Bisim F D hWFF hWFD D_n Θ T M N) :
    ∃ M₀, Choreo.ChoreoNormRed F D [] M M₀ ∧
      normalForm F D [] (Choreo.retightAll Θ.toList M₀) ∧
      Bisim F D hWFF hWFD D_n Θ T (Choreo.retightAll Θ.toList M₀) N := by
  obtain ⟨M₀, hNF, hRed⟩ := lem_existenceNormalForm (F := F) (D := D) (M := M)
  have hR := view_normRed hDn hWFFn hDnh hRed hB.official.1 hB.official.2.1 hB.rel
  have hT₀ := normRed_typed hWFF hWFD hRed hB.official.1
  have hnh₀ := normRed_noHandle hDnh hRed hB.official.2.1
  have hsame := Choreo.retightAll_same Θ.toList M₀
  refine ⟨M₀, hRed, normalForm_of_same hnh₀ hsame.symm hNF, ⟨?_, hR.of_same hsame.symm⟩⟩
  refine ⟨Choreo.retightAll_typed hWFF hWFD _ hT₀, hnh₀.of_same hsame.symm, fun r => ?_⟩
  by_cases hr : r ∈ Θ
  · exact Choreo.retightAll_tight hWFF hWFD _ hT₀ r (Finset.mem_toList.mpr hr)
  · exact Choreo.tight_of_not_mem (Choreo.retightAll_typed hWFF hWFD _ hT₀) hr

/-- **Completeness half**: a choreography step of a related state is matched by
`→τ* →μ` on the network, or (a `.norm` step) by nothing. -/
theorem bisim_complete (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) (hDnh : Choreo.NoHandleDefs D)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M M' : Choreo} {N : Network.Network}
    {μ : Choreo.EvalLabel}
    (hB : Bisim F D hWFF hWFD D_n Θ T M N) (hStep : Choreo.ChoreoStep F D [] M μ M') :
    (μ = .tau ∧ Bisim F D hWFF hWFD D_n Θ T (Choreo.retightAll Θ.toList M') N) ∨
    ∃ N₂ N'', Network.NetStepSilent_Star (projCEffSigs F) D_n N N₂ ∧
      Network.NetStep (projCEffSigs F) D_n N₂ μ.toNLabel N'' ∧
      Bisim F D hWFF hWFD D_n Θ T (Choreo.retightAll Θ.toList M') N'' := by
  obtain ⟨hOff, hrest⟩ :=
    view_simulation_official hDn hWFFn hDnh hB.official hB.rel hStep
  rcases hrest with ⟨N₂, N'', h1, h2, h3⟩ | ⟨hμ, -, h3⟩
  · exact Or.inr ⟨N₂, N'', h1, h2, ⟨hOff, h3⟩⟩
  · exact Or.inl ⟨hμ, ⟨hOff, h3⟩⟩

/-- **Soundness half**: a network step of a related network, whose choreography is
in normal form, is matched by a choreography step — or absorbed, when the network
was only catching up with the prophecy.  The two side conditions are
`net_soundness`'s (see `Prophecy/Soundness.lean`). -/
theorem bisim_sound (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) (hDnh : Choreo.NoHandleDefs D)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N N' : Network.Network}
    {μ : Network.NLabel}
    (hB : Bisim F D hWFF hWFD D_n Θ T M N) (hNF : normalForm F D [] M)
    (hStep : Network.NetStep (projCEffSigs F) D_n N μ N')
    (hTy : ∀ r P, N'.lookup r = some P →
      TypedN (projCEffSigs F) D_n (Θ \ {r}) [] P (projTy T r) (projEffRow [] r))
    (hNodup : ∀ r P, N.lookup r = some P → Prophecy.OfferNodup P) :
    (μ = .silent ∧ Bisim F D hWFF hWFD D_n Θ T M N') ∨
    ∃ (μc : Choreo.EvalLabel) (M' : Choreo), μc.toNLabel = μ ∧
      Choreo.ChoreoStep F D [] M μc M' ∧
      Bisim F D hWFF hWFD D_n Θ T (Choreo.retightAll Θ.toList M') N' := by
  rcases view_soundness_rel hDn hWFFn hDnh hB.official hNF hB.rel hStep hTy hNodup with
    ⟨rfl, hR⟩ | ⟨μc, M', hlbl, hstep, hR⟩
  · exact Or.inl ⟨rfl, ⟨hB.official, hR⟩⟩
  · refine Or.inr ⟨μc, M', hlbl, hstep, ⟨hB.official.step hWFF hWFD hDnh hstep, ?_⟩⟩
    exact hR.of_same (Choreo.retightAll_same Θ.toList M').symm

/-- The relation holds at the start: the projection of an official choreography. -/
theorem bisim_init {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N : Network.Network}
    (hM : Official F D Θ T [] M) (hN : Projection F D hWFF hWFD Θ M N) :
    Bisim F D hWFF hWFD D_n Θ T M N :=
  ⟨hM, ViewRel.init hM hN⟩

/-- Retightening at every process makes any typed handler-free choreography official. -/
theorem Official.of_retightAll (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo}
    (hT : Choreo.TypedC F D Θ [] M T []) (hnh : NoHandle M) :
    Official F D Θ T [] (Choreo.retightAll Θ.toList M) := by
  have hsame := Choreo.retightAll_same Θ.toList M
  refine ⟨Choreo.retightAll_typed hWFF hWFD _ hT, hnh.of_same hsame.symm, fun r => ?_⟩
  by_cases hr : r ∈ Θ
  · exact Choreo.retightAll_tight hWFF hWFD _ hT r (Finset.mem_toList.mpr hr)
  · exact Choreo.tight_of_not_mem (Choreo.retightAll_typed hWFF hWFD _ hT) hr

/-- **The projection of *any* typed choreography is related** — to its
retightening, with `r`'s view `retight r M`: the network gets there by the
collapse chain of `proj_retight`. -/
theorem ViewRel.of_projection (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N : Network.Network}
    (hT : Choreo.TypedC F D Θ [] M T []) (hnh : NoHandle M)
    (hN : Projection F D hWFF hWFD Θ M N) :
    ViewRel F D hWFF hWFD D_n Θ T [] (Choreo.retightAll Θ.toList M) N := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  refine ⟨hN.lookup_none_iff, fun r P hP => ?_⟩
  have hPr := (hN.lookup_some hP).2
  obtain ⟨P', hP', hc, -⟩ := proj_retight (FSig := projCEffSigs F) (D := D_n) (Θn := Θ \ {r})
    hWFFn hWFDn r M hT (by simp) hPr
  obtain ⟨ht, htt⟩ := Choreo.retight_typed hWFF hWFD r hT (by simp) (Choreo.CtxSub.refl [])
  have hs1 := Choreo.retight_same r [] M
  have hs2 := Choreo.retightAll_same Θ.toList M
  refine ⟨_, P', ⟨hs1.trans hs2.symm, ht, htt, hnh.of_same hs1.symm⟩, hP', hc _ _ _ ?_⟩
  simpa [projCtx] using proj_type_preservation F D hWFF hWFD (by simp) D_n hDn hT r P hPr

end Bisim

end Choreff

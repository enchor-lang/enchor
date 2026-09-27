import Choreff.Bisim.GlobalSound
import Choreff.Bisim.Bisimulation

/-!
# The bisimulation with one official term (handler-free)

Branch `global-tight`.  The single-term counterpart of `Bisim/Bisimulation.lean`.

`GBisim`: the official choreography is typed, spine-tight at every process and
handler-free, and every process's network term `⇝*`-reaches its projection of that
one term.

* `gbisim_complete` — a choreography step is matched by `→τ* →μ` on the network (or
  by nothing, for a `.norm` step).  From `global_simulation`, which is not
  handler-free; only the `NoHandle` invariant is.
* `gbisim_sound` — a network step of a related network is matched by a choreography
  step (or absorbed).  Needs the official state in normal form: `gbisim_normalize`
  performs the `.norm` steps first, keeping the relation.
* `gbisim_init` — the projection of any typed handler-free choreography is related to
  its official (spine-re-tightened) form.
-/

namespace Choreff

namespace Choreo

theorem spineRetight_same (q : PName) : ∀ (Γ : TyCtx) (M : Choreo), NoHandle M →
    Same (spineRetight q Γ M) M
  | _, .val _, _ => rfl
  | Γ, .app v m, hn => by
      have := spineRetight_same q Γ m hn.2
      simp only [Same] at this ⊢
      simp only [spineRetight, eraseAnn, this]
  | Γ, .letIn t m1 m2, hn => by
      simp only [Same, spineRetight]
      split
      · have h1 := spineRetight_same q Γ m1 hn.1
        have h2 := spineRetight_same q (t :: Γ) m2 hn.2
        simp only [Same] at h1 h2
        simp only [eraseAnn, h1, h2]
      · have h1 := spineRetight_same q Γ m1 hn.1
        have h2 := spineRetight_same q (eraseP q t :: Γ) m2 hn.2
        simp only [Same] at h1 h2
        simp only [eraseAnn, h1, h2]
  | Γ, .ite p m m1 m2, hn => by
      have := spineRetight_same q Γ m hn.1
      simp only [Same] at this ⊢
      simp only [spineRetight, eraseAnn, this]
  | Γ, .select p r l m, hn => by
      have := spineRetight_same q Γ m hn
      simp only [Same] at this ⊢
      simp only [spineRetight, eraseAnn, this]
  | _, .handle _ _, hn => hn.elim
  | _, .raise _ _, _ => rfl
  | _, .call _ _, _ => rfl

theorem spineRetightAll_same : ∀ (ps : List PName) (M : Choreo), NoHandle M →
    Same (spineRetightAll ps M) M
  | [], _, _ => rfl
  | p :: ps, M, hn => Same.trans
      (spineRetight_same p [] _ (hn.of_same (spineRetightAll_same ps M hn).symm))
      (spineRetightAll_same ps M hn)

end Choreo

open Choreo (ChoreoRed pnChoreo Same NoHandle EvalCtx TypedC)
open Choreo (Choreo)
open Network (Proc TypedN ProcDef)
open Prophecy (ProphecyProcRedStar)

section GBisim

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D} {D_n : List ProcDef}

variable (F D hWFF hWFD D_n) in
/-- The bisimulation relation, one official term. -/
structure GBisim (Θ : Choreo.PCtx) (T : Choreo.Ty) (M : Choreo) (N : Network.Network) : Prop where
  official : GOfficial F D Θ T [] M
  nh : NoHandle M
  rel : GRel F D hWFF hWFD D_n Θ T [] M N

/-- A `.norm` step keeps the relation, with the network untouched: every process's
projection `⇝*`-reaches the successor's (`projection_normal`). -/
theorem GRel.norm (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ctx : Choreo.EvalCtx} {m m' : Choreo}
    {N : Network.Network}
    (hT : TypedC F D Θ [] (ctx.fill m) T [])
    (hR : GRel F D hWFF hWFD D_n Θ T [] (ctx.fill m) N)
    (hRed : ChoreoRed F D (ctx.boundVariables ++ []) m .norm m') :
    GRel F D hWFF hWFD D_n Θ T [] (ctx.fill m') N := by
  refine ⟨hR.1, fun r P hP => ?_⟩
  obtain ⟨Q, hQ, hc⟩ := hR.2 r P hP
  obtain ⟨Q', hQ'⟩ := proj_succ_exists hDn hT hRed hQ
  exact ⟨Q', hQ', hc.append (projection_normal (by simp) hT
    (.step [] ctx m m' _ hRed (.base _ _)) hQ hQ' hDn hWFFn)⟩

/-- A whole `.norm` reduction keeps the relation. -/
theorem GRel.normRed (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {N : Network.Network} :
    ∀ {M M₀ : Choreo}, Choreo.ChoreoNormRed F D [] M M₀ → TypedC F D Θ [] M T [] →
      GRel F D hWFF hWFD D_n Θ T [] M N → GRel F D hWFF hWFD D_n Θ T [] M₀ N := by
  intro M M₀ h
  induction h with
  | base m => exact fun _ hR => hR
  | step ctx m m' m'' hRed hRest ih =>
      intro hT hR
      exact ih (Choreo.thm_preservation_red hWFF hWFD (by simp) ctx hT hRed)
        (GRel.norm hDn hWFFn hT hR hRed)

/-- Re-tightening the official term keeps the relation. -/
theorem GRel.retightAll (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N : Network.Network}
    (hT : TypedC F D Θ [] M T []) (hR : GRel F D hWFF hWFD D_n Θ T [] M N) :
    GRel F D hWFF hWFD D_n Θ T [] (Choreo.spineRetightAll Θ.toList M) N := by
  refine ⟨hR.1, fun r P hP => ?_⟩
  obtain ⟨Q, hQ, hc⟩ := hR.2 r P hP
  obtain ⟨Q', hQ', hc'⟩ := retightAll_chain hDn hWFFn hT Θ.toList hQ
  exact ⟨Q', hQ', hc.append hc'⟩

theorem GOfficial.of_typed (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} (hT : TypedC F D Θ [] M T []) :
    GOfficial F D Θ T [] (Choreo.spineRetightAll Θ.toList M) := by
  have hT'' := Choreo.spineRetightAll_typed hWFF hWFD Θ.toList hT
  refine ⟨hT'', fun r => ?_⟩
  by_cases hr : r ∈ Θ
  · exact Choreo.spineRetightAll_tight hWFF hWFD _ hT r (Finset.mem_toList.mpr hr)
  · exact Choreo.SpineTight.of_not_pn _ (fun h => hr ((Choreo.lem_pn_in_pctx hWFF hWFD hT'').1 h))

/-- Every related state reaches, by `.norm` steps alone, a **normal form** that is
still related (and still official, after re-tightening). -/
theorem gbisim_normalize (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) (hDnh : Choreo.NoHandleDefs D)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N : Network.Network}
    (hB : GBisim F D hWFF hWFD D_n Θ T M N) :
    ∃ M₀, Choreo.ChoreoNormRed F D [] M M₀ ∧
      normalForm F D [] (Choreo.spineRetightAll Θ.toList M₀) ∧
      GBisim F D hWFF hWFD D_n Θ T (Choreo.spineRetightAll Θ.toList M₀) N := by
  obtain ⟨M₀, hNF, hRed⟩ := lem_existenceNormalForm (F := F) (D := D) (M := M)
  have hT₀ := normRed_typed hWFF hWFD hRed hB.official.1
  have hnh₀ := normRed_noHandle hDnh hRed hB.nh
  have hsame := Choreo.spineRetightAll_same Θ.toList M₀ hnh₀
  refine ⟨M₀, hRed, normalForm_of_same hnh₀ hsame.symm hNF,
    ⟨GOfficial.of_typed hWFF hWFD hT₀, hnh₀.of_same hsame.symm, ?_⟩⟩
  exact GRel.retightAll hDn hWFFn hT₀ (GRel.normRed hDn hWFFn hRed hB.official.1 hB.rel)

/-- **Completeness half**: a choreography step of a related state is matched by
`→τ* →μ` on the network, or (a `.norm` step) by nothing. -/
theorem gbisim_complete (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) (hDnh : Choreo.NoHandleDefs D)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M M' : Choreo} {N : Network.Network}
    {μ : Choreo.EvalLabel}
    (hB : GBisim F D hWFF hWFD D_n Θ T M N) (hStep : Choreo.ChoreoStep F D [] M μ M') :
    (μ = .tau ∧ GBisim F D hWFF hWFD D_n Θ T (Choreo.spineRetightAll Θ.toList M') N) ∨
    ∃ N₂ N'', Network.NetStepSilent_Star (projCEffSigs F) D_n N N₂ ∧
      Network.NetStep (projCEffSigs F) D_n N₂ μ.toNLabel N'' ∧
      GBisim F D hWFF hWFD D_n Θ T (Choreo.spineRetightAll Θ.toList M') N'' := by
  have hnh' : NoHandle (Choreo.spineRetightAll Θ.toList M') :=
    (hB.nh.step hDnh hStep).of_same (Choreo.spineRetightAll_same Θ.toList M' (hB.nh.step hDnh hStep)).symm
  obtain ⟨hOff, hrest⟩ := global_simulation hDn hWFFn hB.official hB.rel hStep
    (fun ctx m m' _ hM _ => RetTightHole.of_noHandle (Choreo.NoHandle.fill ctx (hM ▸ hB.nh)).1)
  rcases hrest with ⟨N₂, N'', h1, h2, h3⟩ | ⟨hμ, h3⟩
  · exact Or.inr ⟨N₂, N'', h1, h2, ⟨hOff, hnh', h3⟩⟩
  · exact Or.inl ⟨hμ, ⟨hOff, hnh', h3⟩⟩

/-- **Soundness half**: a network step of a related network, whose official
choreography is in normal form, is matched by a choreography step — or absorbed,
when the network was only catching up with the prophecy. -/
theorem gbisim_sound (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) (hDnh : Choreo.NoHandleDefs D)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N N' : Network.Network}
    {μ : Network.NLabel}
    (hB : GBisim F D hWFF hWFD D_n Θ T M N) (hNF : normalForm F D [] M)
    (hStep : Network.NetStep (projCEffSigs F) D_n N μ N')
    (hTy : ∀ r P, N'.lookup r = some P →
      TypedN (projCEffSigs F) D_n (Θ \ {r}) [] P (projTy T r) (projEffRow [] r))
    (hNodup : ∀ r P, N.lookup r = some P → Prophecy.OfferNodup P) :
    (μ = .silent ∧ GBisim F D hWFF hWFD D_n Θ T M N') ∨
    ∃ (μc : Choreo.EvalLabel) (M' : Choreo), μc.toNLabel = μ ∧
      Choreo.ChoreoStep F D [] M μc M' ∧
      GBisim F D hWFF hWFD D_n Θ T (Choreo.spineRetightAll Θ.toList M') N' := by
  rcases g_soundness_rel hDn hWFFn hB.official hB.nh hNF hB.rel hStep hTy hNodup with
    ⟨rfl, hR⟩ | ⟨μc, M', hlbl, hstep, hR⟩
  · exact Or.inl ⟨rfl, ⟨hB.official, hB.nh, hR⟩⟩
  · refine Or.inr ⟨μc, M', hlbl, hstep, ⟨hB.official.step hWFF hWFD hstep, ?_, hR⟩⟩
    exact (hB.nh.step hDnh hstep).of_same (Choreo.spineRetightAll_same Θ.toList M' (hB.nh.step hDnh hstep)).symm

/-- **Start**: the projection of any typed handler-free choreography is related to
its official form. -/
theorem gbisim_init (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N : Network.Network}
    (hT : TypedC F D Θ [] M T []) (hnh : NoHandle M) (hN : Projection F D hWFF hWFD Θ M N) :
    GBisim F D hWFF hWFD D_n Θ T (Choreo.spineRetightAll Θ.toList M) N := by
  obtain ⟨hO, hR⟩ := GRel.init hDn hWFFn hT hN
  exact ⟨hO, hnh.of_same (Choreo.spineRetightAll_same Θ.toList M hnh).symm, hR⟩

end GBisim

end Choreff

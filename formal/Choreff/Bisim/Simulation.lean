import Choreff.Bisim.NoHandle
import Choreff.Prophecy.ProjCompleteness

/-!
# Weak simulation for the derivation-directed EPP (handler-free)

Every process `r` projects its own *view* `V_r` of the choreography `M`: a
re-annotation (`Same V_r M`) that is typed and tight at `r`, i.e. what EPP by
induction on a typing derivation chosen for `r` produces.  The network is related
to `M` when every process `⇝*`-reaches the projection of its view (`ViewRel`).

`view_simulation`: a step of a globally tight choreography (`Official`) is matched
by `→τ* →μ` on the network (or nothing, for a `.norm` step), and the relation is
re-established — every process has a new view, obtained by stepping its old view
and retightening at `r` (`proj_retight` absorbs the slack).
-/

namespace Choreff

open Choreo (Choreo ChoreoRed pnChoreo pnVal pnTy Same NoHandle TightC eraseCtx eraseAnnV)
open Network (Proc Ty TypedN ProcDef)
open Prophecy (ProphecyProcRedStar)

/-- A handler-free redex has no `retEarly` step, so its `RetTightHole` is vacuous. -/
theorem RetTightHole.of_noHandle {Γ : Choreo.TyCtx} {m m' : Choreo} {lbl : Choreo.CLabel}
    (h : NoHandle m) : RetTightHole Γ m lbl m' := by
  intro hd m0 hm; subst hm; simp [NoHandle] at h

-- ─── building a network pointwise ───────────────────────────────────────────

theorem Network.build (ps : Finset PName) (R : PName → Proc → Prop)
    (h : ∀ r ∈ ps, ∃ P, R r P) :
    ∃ N : Network.Network, (∀ r, N.lookup r = none ↔ r ∉ ps) ∧
      ∀ r P, N.lookup r = some P → R r P := by
  induction ps using Finset.induction_on with
  | empty => exact ⟨∅, fun _ => by simp, fun _ _ h => by simp at h⟩
  | insert a s _ ih =>
      obtain ⟨N, hN, hR⟩ := ih (fun r hr => h r (Finset.mem_insert_of_mem hr))
      obtain ⟨Pa, hPa⟩ := h a (Finset.mem_insert_self a s)
      refine ⟨N.insert a Pa, fun r => ?_, fun r P hr => ?_⟩
      · by_cases hra : r = a
        · subst hra; simp
        · rw [Finmap.lookup_insert_of_ne _ hra, hN]; simp [hra]
      · by_cases hra : r = a
        · subst hra; rw [Finmap.lookup_insert] at hr; cases hr; exact hPa
        · rw [Finmap.lookup_insert_of_ne _ hra] at hr; exact hR r P hr

theorem Network.NetStep.lookup_none_iff {FSig : List Network.EffSig} {D : List ProcDef}
    {N N' : Network.Network} {lbl : Network.NLabel} (h : Network.NetStep FSig D N lbl N')
    (r : PName) : N'.lookup r = none ↔ N.lookup r = none := by
  cases h with
  | tau p _ _ _ _ hp _ =>
      by_cases hrp : r = p
      · subst hrp; simp [hp]
      · rw [Finmap.lookup_insert_of_ne _ hrp]
  | com p q _ _ _ _ _ _ _ _ hp hq _ _ =>
      by_cases hrq : r = q
      · subst hrq; simp [hq]
      · rw [Finmap.lookup_insert_of_ne _ hrq]
        by_cases hrp : r = p
        · subst hrp; simp [hp]
        · rw [Finmap.lookup_insert_of_ne _ hrp]
  | select p q _ _ _ _ _ _ _ _ hp hq _ _ =>
      by_cases hrq : r = q
      · subst hrq; simp [hq]
      · rw [Finmap.lookup_insert_of_ne _ hrq]
        by_cases hrp : r = p
        · subst hrp; simp [hp]
        · rw [Finmap.lookup_insert_of_ne _ hrp]

section Sim

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D} {D_n : List ProcDef}

variable (F D) in
/-- `V` is `r`'s view of `M`. -/
structure IsView (r : PName) (Θ : Choreo.PCtx) (T : Choreo.Ty) (ē : List Effect)
    (M V : Choreo) : Prop where
  same : Same V M
  typed : Choreo.TypedC F D Θ [] V T ē
  tight : TightC r [] V
  nh : NoHandle V

variable (F D) in
/-- The official state: typed, handler-free, and tight at every process. -/
def Official (Θ : Choreo.PCtx) (T : Choreo.Ty) (ē : List Effect) (M : Choreo) : Prop :=
  Choreo.TypedC F D Θ [] M T ē ∧ NoHandle M ∧ ∀ r, TightC r [] M

variable (F D hWFF hWFD D_n) in
/-- The network is related to `M` if every process `⇝*`-reaches its view's projection. -/
def ViewRel (Θ : Choreo.PCtx) (T : Choreo.Ty) (ē : List Effect) (M : Choreo)
    (N : Network.Network) : Prop :=
  (∀ r, N.lookup r = none ↔ r ∉ Θ) ∧
  ∀ r P, N.lookup r = some P → ∃ V Q, IsView F D r Θ T ē M V ∧
    ProjChoreo F D hWFF hWFD r [] V Q ∧
    ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) [] (projTy T r) (projEffRow ē r) P Q

/-- After a step, the successor has a projection. -/
theorem proj_succ_exists (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {ctx : Choreo.EvalCtx}
    {n n' : Choreo} {lbl : Choreo.CLabel} {r : PName} {P : Proc}
    (hT : Choreo.TypedC F D Θ [] (ctx.fill n) T ē)
    (hRed : ChoreoRed F D (ctx.boundVariables ++ []) n lbl n')
    (hP : ProjChoreo F D hWFF hWFD r [] (ctx.fill n) P) :
    ∃ P', ProjChoreo F D hWFF hWFD r [] (ctx.fill n') P' := by
  have hΓ : ∀ t ∈ ([] : Choreo.TyCtx), Choreo.TyEffNodup t := by simp
  obtain ⟨Θ', T', ē', -, hTm, hbvNd⟩ := Choreo.lem_effectsToContexts hWFF hWFD hΓ hT
  have hΓ' : ∀ t ∈ ctx.boundVariables ++ [], Choreo.TyEffNodup t := by
    intro t ht; simp only [List.append_nil] at ht; exact hbvNd t ht
  obtain ⟨Qm, hQm⟩ := proj_evalCtx_hole ctx hΓ hT hP
  obtain ⟨⟨Q', hQ'⟩, hpn⟩ := proj_red_preserves hΓ' hDn.2.1 hTm hRed hQm
  exact (proj_evalCtx_congr ctx hΓ hT hP hQ' hpn).1

/-- A view decomposes like the official term, and takes the same step. -/
theorem view_decomp {ctx : Choreo.EvalCtx} {m m' V : Choreo} {lbl : Choreo.CLabel}
    (hRed : ChoreoRed F D (ctx.boundVariables ++ []) m lbl m')
    (hnh : NoHandle (ctx.fill m)) (hV : Same (ctx.fill m) V) :
    ∃ ctx' n n' lbl', V = ctx'.fill n ∧ eraseCtx ctx' = eraseCtx ctx ∧ Same m n ∧
      ChoreoRed F D (ctx'.boundVariables ++ []) n lbl' n' ∧
      Same (ctx.fill m') (ctx'.fill n') ∧
      (lbl' = lbl ∨ ∃ t v m₀ t' v' m₀', m = .letIn t (.val v) m₀ ∧ n = .letIn t' (.val v') m₀' ∧
        lbl = .parts (pnVal (ctx.boundVariables ++ []) v) ∧
        lbl' = .parts (pnVal (ctx'.boundVariables ++ []) v') ∧ eraseAnnV v = eraseAnnV v') := by
  obtain ⟨ctx', n, rfl, he, hs⟩ := Choreo.Same.decomp ctx hV
  obtain ⟨lbl', n', hR', hs', hl⟩ :=
    Choreo.red_transport (Γ' := ctx'.boundVariables ++ []) hRed (Choreo.NoHandle.fill ctx hnh).1 hs
  refine ⟨ctx', n, n', lbl', rfl, he, hs, hR', ?_, hl⟩
  show Choreo.eraseAnn _ = Choreo.eraseAnn _
  rw [Choreo.eraseAnn_fill, Choreo.eraseAnn_fill, he, hs']

/-- Retighten a successor view at `r`: the new view, and the collapse chain. -/
theorem view_retight (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M' V' : Choreo} {r : PName} {Q' : Proc}
    (hS : Same V' M') (hT : Choreo.TypedC F D Θ [] V' T ē) (hnh : NoHandle V')
    (hQ' : ProjChoreo F D hWFF hWFD r [] V' Q') :
    ∃ V'' Q'', IsView F D r Θ T ē M' V'' ∧ ProjChoreo F D hWFF hWFD r [] V'' Q'' ∧
      ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) [] (projTy T r) (projEffRow ē r) Q' Q'' := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  obtain ⟨Q'', hQ'', hr, -⟩ := proj_retight (FSig := projCEffSigs F) (D := D_n) (Θn := Θ \ {r})
    hWFFn hWFDn r V' hT (by simp) hQ'
  obtain ⟨ht, htt⟩ := Choreo.retight_typed hWFF hWFD r hT (by simp) (Choreo.CtxSub.refl [])
  have hsame := Choreo.retight_same r [] V'
  refine ⟨_, _, ⟨hsame.trans hS, ht, htt, hnh.of_same hsame.symm⟩, hQ'', hr _ _ _ ?_⟩
  simpa [projCtx] using proj_type_preservation F D hWFF hWFD (by simp) D_n hDn hT r Q' hQ'

/-- A process that does not act: its view's projection `⇝*`-reaches the next view's. -/
theorem view_passive (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {ctx : Choreo.EvalCtx}
    {n n' M' : Choreo} {lbl : Choreo.CLabel} {r : PName} {Q : Proc}
    (hT : Choreo.TypedC F D Θ [] (ctx.fill n) T ē)
    (hRed : ChoreoRed F D (ctx.boundVariables ++ []) n lbl n')
    (hnh : NoHandle (ctx.fill n')) (hS : Same (ctx.fill n') M')
    (hHole : r ∈ pnChoreo (ctx.boundVariables ++ []) n →
      ∀ {Θ' : Choreo.PCtx} {T' : Choreo.Ty} {ē' : List Effect} {Q Q' : Proc},
        (∀ t ∈ ctx.boundVariables ++ [], Choreo.TyEffNodup t) →
        Choreo.TypedC F D Θ' (ctx.boundVariables ++ []) n T' ē' →
        ProjChoreo F D hWFF hWFD r (ctx.boundVariables ++ []) n Q →
        ProjChoreo F D hWFF hWFD r (ctx.boundVariables ++ []) n' Q' →
        ProphecyProcRedStar (projCEffSigs F) D_n (Θ' \ {r})
          (projCtx (ctx.boundVariables ++ []) r) (projTy T' r) (projEffRow ē' r) Q Q')
    (hQ : ProjChoreo F D hWFF hWFD r [] (ctx.fill n) Q) :
    ∃ V'' Q'', IsView F D r Θ T ē M' V'' ∧ ProjChoreo F D hWFF hWFD r [] V'' Q'' ∧
      ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) [] (projTy T r) (projEffRow ē r) Q Q'' := by
  obtain ⟨Q', hQ'⟩ := proj_succ_exists hDn hT hRed hQ
  have hT' := Choreo.thm_preservation_red hWFF hWFD (by simp) ctx hT hRed
  have h1 := proj_proc_passive hDn hWFFn (by simp) hT hRed trivial hHole hQ hQ'
  obtain ⟨V'', Q'', hv, hp, h2⟩ := view_retight hDn hWFFn hS hT' hnh hQ'
  exact ⟨V'', Q'', hv, hp, (by simpa [projCtx] using h1 : ProphecyProcRedStar _ _ _ [] _ _ _ _).append h2⟩

/-- A process that acts: one real step, then `⇝*` to the next view's projection. -/
theorem view_active (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {ctx : Choreo.EvalCtx}
    {n n' M' : Choreo} {lbl : Choreo.CLabel} {r : PName} {Q : Proc} {μ : Network.PLabel}
    (hT : Choreo.TypedC F D Θ [] (ctx.fill n) T ē)
    (hRed : ChoreoRed F D (ctx.boundVariables ++ []) n lbl n')
    (hnh : NoHandle (ctx.fill n')) (hS : Same (ctx.fill n') M')
    (hStp : Choreo.SteppableA r [] ctx) (hrm : r ∈ pnChoreo (ctx.boundVariables ++ []) n)
    (hBase : ∀ {Θ' : Choreo.PCtx} {T' : Choreo.Ty} {ē' : List Effect} {Q Q' : Proc},
        (∀ t ∈ ctx.boundVariables ++ [], Choreo.TyEffNodup t) →
        Choreo.TypedC F D Θ' (ctx.boundVariables ++ []) n T' ē' →
        ProjChoreo F D hWFF hWFD r (ctx.boundVariables ++ []) n Q →
        ProjChoreo F D hWFF hWFD r (ctx.boundVariables ++ []) n' Q' →
        ∃ X, Network.ProcStep (projCEffSigs F) D_n Q μ X ∧
          ProphecyProcRedStar (projCEffSigs F) D_n (Θ' \ {r})
            (projCtx (ctx.boundVariables ++ []) r) (projTy T' r) (projEffRow ē' r) X Q')
    (hQ : ProjChoreo F D hWFF hWFD r [] (ctx.fill n) Q) :
    ∃ Y V'' Q'', Network.ProcStep (projCEffSigs F) D_n Q μ Y ∧
      IsView F D r Θ T ē M' V'' ∧ ProjChoreo F D hWFF hWFD r [] V'' Q'' ∧
      ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) [] (projTy T r) (projEffRow ē r) Y Q'' := by
  obtain ⟨Q', hQ'⟩ := proj_succ_exists hDn hT hRed hQ
  have hT' := Choreo.thm_preservation_red hWFF hWFD (by simp) ctx hT hRed
  obtain ⟨Y, hY, h1⟩ := proj_ctx_lift_step hDn hWFFn ctx (by simp) hT hRed trivial hStp hrm hBase hQ hQ'
  obtain ⟨V'', Q'', hv, hp, h2⟩ := view_retight hDn hWFFn hS hT' hnh hQ'
  exact ⟨Y, V'', Q'', hY, hv, hp,
    (by simpa [projCtx] using h1 : ProphecyProcRedStar _ _ _ [] _ _ _ _).append h2⟩

/-- The views of the redex of a `com` step are the redex itself. -/
theorem com_view {Γ : Choreo.TyCtx} {p q : PName} {c : Const} {n n' : Choreo}
    (hs : Same (.app (.com p q) (.val (.const c p))) n)
    (hRed : ChoreoRed F D Γ n (.com p q) n') :
    n = .app (.com p q) (.val (.const c p)) ∧ n' = .val (.const c q) := by
  cases hRed with
  | com _ _ c' =>
      simp [Same, Choreo.eraseAnn, Choreo.eraseAnnV] at hs
      subst hs; exact ⟨rfl, rfl⟩

theorem sel_view {Γ : Choreo.TyCtx} {p q : PName} {l : BrLabel} {m₀ n n' : Choreo}
    (hRed : ChoreoRed F D Γ n (.sel p q l) n') : n = .select p q l n' := by
  cases hRed; rfl

/-- Close a network step: the result is `⇝*`-related to fresh views, so
`net_completeness` gives the real network's step. -/
theorem view_finish (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M' : Choreo}
    {N N₁ Ñ : Network.Network} {lbl : Network.NLabel}
    (hK₁ : ∀ r, N₁.lookup r = none ↔ r ∉ Θ)
    (hRel : Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
      (fun r => (projTy T r, projEffRow ē r)) N N₁)
    (hStep : Network.NetStep (projCEffSigs F) D_n N₁ lbl Ñ)
    (hPost : ViewRel F D hWFF hWFD D_n Θ T ē M' Ñ) :
    ∃ N₂ N', Network.NetStepSilent_Star (projCEffSigs F) D_n N N₂ ∧
      Network.NetStep (projCEffSigs F) D_n N₂ lbl N' ∧ ViewRel F D hWFF hWFD D_n Θ T ē M' N' := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  have hTy : ∀ r X, Ñ.lookup r = some X → TypedN (projCEffSigs F) D_n (Θ \ {r}) [] X
      (projTy T r) (projEffRow ē r) := by
    intro r X hX
    obtain ⟨V, Q, hv, hQ, hc⟩ := hPost.2 r X hX
    exact hc.source_typed hWFFn hWFDn (by
      simpa [projCtx] using proj_type_preservation F D hWFF hWFD (by simp) D_n hDn hv.typed r Q hQ)
  obtain ⟨N₂, N', h1, h2, h3⟩ := Prophecy.net_completeness hWFFn hWFDn hRel hStep hTy
  refine ⟨N₂, N', h1, h2, fun r => ?_, fun r P hP => ?_⟩
  · rw [← hK₁, ← hStep.lookup_none_iff]
    rcases h3 r with ⟨hn, hn'⟩ | ⟨P, X, hP, hX, -⟩
    · rw [hn, hn']
    · rw [hP, hX]; simp
  · rcases h3 r with ⟨hn, -⟩ | ⟨P₀, X, hP₀, hX, hc⟩
    · rw [hP] at hn; cases hn
    · rw [hP] at hP₀; cases hP₀
      obtain ⟨V, Q, hv, hQ, hc'⟩ := hPost.2 r X hX
      exact ⟨V, Q, hv, hQ, hc.append hc'⟩

variable (F D hWFF hWFD) in
/-- Everything each view knows about a step of the official term. -/
def ViewData (r : PName) (Θ : Choreo.PCtx) (T : Choreo.Ty) (ē : List Effect)
    (ctx : Choreo.EvalCtx) (m m' : Choreo) (lbl : Choreo.CLabel) (Q : Proc) : Prop :=
  ∃ ctx' n n' lbl', IsView F D r Θ T ē (ctx.fill m) (ctx'.fill n) ∧
    ProjChoreo F D hWFF hWFD r [] (ctx'.fill n) Q ∧ eraseCtx ctx' = eraseCtx ctx ∧ Same m n ∧
    ChoreoRed F D (ctx'.boundVariables ++ []) n lbl' n' ∧ Same (ctx.fill m') (ctx'.fill n') ∧
    NoHandle (ctx'.fill n') ∧
    (lbl' = lbl ∨ ∃ t v m₀ t' v' m₀', m = .letIn t (.val v) m₀ ∧ n = .letIn t' (.val v') m₀' ∧
        lbl = .parts (pnVal (ctx.boundVariables ++ []) v) ∧
        lbl' = .parts (pnVal (ctx'.boundVariables ++ []) v') ∧ eraseAnnV v = eraseAnnV v')

variable (F D hWFF hWFD) in
/-- A network whose processes are exactly the projections of views of `M`. -/
def ViewNet (Θ : Choreo.PCtx) (T : Choreo.Ty) (ē : List Effect) (M : Choreo)
    (N₁ : Network.Network) : Prop :=
  (∀ r, N₁.lookup r = none ↔ r ∉ Θ) ∧
  ∀ r Q, N₁.lookup r = some Q → ∃ V, IsView F D r Θ T ē M V ∧ ProjChoreo F D hWFF hWFD r [] V Q

/-- A related network `⇝*`-reaches the network of the views. -/
theorem ViewRel.toViewNet {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M : Choreo}
    {N : Network.Network} (hR : ViewRel F D hWFF hWFD D_n Θ T ē M N) :
    ∃ N₁, ViewNet F D hWFF hWFD Θ T ē M N₁ ∧
      Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
        (fun r => (projTy T r, projEffRow ē r)) N N₁ := by
  obtain ⟨hkeys, hviews⟩ := hR
  obtain ⟨N₁, hK, hN₁⟩ := Network.build Θ (fun r Q => ∃ P, N.lookup r = some P ∧
      ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) [] (projTy T r) (projEffRow ē r) P Q ∧
      ∃ V, IsView F D r Θ T ē M V ∧ ProjChoreo F D hWFF hWFD r [] V Q) (by
    intro r hr
    cases hP : N.lookup r with
    | none => exact absurd ((hkeys r).mp hP) (not_not.mpr hr)
    | some P =>
        obtain ⟨V, Q, hv, hQ, hc⟩ := hviews r P hP
        exact ⟨Q, P, hP, hc, V, hv, hQ⟩)
  refine ⟨N₁, ⟨hK, fun r Q hQ => by obtain ⟨_, _, _, h⟩ := hN₁ r Q hQ; exact h⟩, fun r => ?_⟩
  cases hP : N.lookup r with
  | none => exact Or.inl ⟨rfl, (hK r).mpr ((hkeys r).mp hP)⟩
  | some P =>
      cases hQ : N₁.lookup r with
      | none => exact absurd ((hkeys r).mpr ((hK r).mp hQ)) (by simp [hP])
      | some Q =>
          obtain ⟨P', hP', hc, -⟩ := hN₁ r Q hQ
          rw [hP] at hP'; cases hP'
          exact Or.inr ⟨P, Q, rfl, rfl, hc⟩

/-- Each view's version of a step of the official term. -/
theorem views_data (hDnh : Choreo.NoHandleDefs D)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {ctx : Choreo.EvalCtx}
    {m m' : Choreo} {lbl : Choreo.CLabel} {N₁ : Network.Network}
    (hnhM : NoHandle (ctx.fill m))
    (hV : ViewNet F D hWFF hWFD Θ T ē (ctx.fill m) N₁)
    (hRed : ChoreoRed F D (ctx.boundVariables ++ []) m lbl m') :
    ∀ r Q, N₁.lookup r = some Q → ViewData F D hWFF hWFD r Θ T ē ctx m m' lbl Q := by
  have hnh' : NoHandle (ctx.fill m') := by
    obtain ⟨h1, h2⟩ := Choreo.NoHandle.fill ctx hnhM
    exact h2 _ (Choreo.NoHandle.red hDnh hRed h1)
  intro r Q hQ
  obtain ⟨V, hv, hQ⟩ := hV.2 r Q hQ
  obtain ⟨ctx', n, n', lbl', rfl, he, hs, hR', hS', hl⟩ := view_decomp hRed hnhM hv.same.symm
  exact ⟨ctx', n, n', lbl', hv, hQ, he, hs, hR', hS', hnh'.of_same hS', hl⟩

/-- A `.norm` step is invisible to the network: the views absorb it. -/
theorem viewnet_norm (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) (hDnh : Choreo.NoHandleDefs D)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {ctx : Choreo.EvalCtx}
    {m m' : Choreo} {N₁ : Network.Network}
    (hnhM : NoHandle (ctx.fill m)) (hR : ViewNet F D hWFF hWFD Θ T ē (ctx.fill m) N₁)
    (hRed : ChoreoRed F D (ctx.boundVariables ++ []) m .norm m') :
    ViewRel F D hWFF hWFD D_n Θ T ē (ctx.fill m') N₁ := by
  refine ⟨hR.1, fun r P hP => ?_⟩
  obtain ⟨V, hv, hQ⟩ := hR.2 r P hP
  obtain ⟨ctx', n, n', lbl', rfl, he, hs, hR', hS', hl⟩ := view_decomp hRed hnhM hv.same.symm
  have hl' : lbl' = .norm := by
    rcases hl with h | ⟨_, _, _, _, _, _, -, -, h3, -⟩
    · exact h
    · cases h3
  subst hl'
  obtain ⟨Q', hQ'⟩ := proj_succ_exists hDn hv.typed hR' hQ
  have h1 := projection_normal (by simp) hv.typed (.step [] ctx' n n' _ hR' (.base _ _)) hQ hQ'
    hDn hWFFn
  have hnh' : NoHandle (ctx.fill m') := by
    obtain ⟨h1, h2⟩ := Choreo.NoHandle.fill ctx hnhM
    exact h2 _ (Choreo.NoHandle.red hDnh hRed h1)
  obtain ⟨V'', Q'', hv'', hQ'', h2⟩ := view_retight hDn hWFFn hS'.symm
    (Choreo.thm_preservation_red hWFF hWFD (by simp) ctx' hv.typed hR') (hnh'.of_same hS') hQ'
  exact ⟨V'', Q'', hv'', hQ'',
    (by simpa [projCtx] using h1 : ProphecyProcRedStar _ _ _ [] _ _ _ _).append h2⟩

/-- **Weak simulation at the level of the views' network**: the projections of the
views take the matching step, and the result is again a network of views (up to
`⇝*`).  The `.tau` case steps at the process the choreography step names. -/
theorem viewnet_step (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) (hDnh : Choreo.NoHandleDefs D)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M M' : Choreo}
    {μ : Choreo.EvalLabel} {N₁ : Network.Network}
    (hM : Official F D Θ T ē M) (hR : ViewNet F D hWFF hWFD Θ T ē M N₁)
    (hStep : Choreo.ChoreoStep F D [] M μ M') :
    (∃ Ñ, Network.NetStep (projCEffSigs F) D_n N₁ μ.toNLabel Ñ ∧
      ViewRel F D hWFF hWFD D_n Θ T ē M' Ñ) ∨
    (μ = .tau ∧ (∃ (ctx : Choreo.EvalCtx) (m m' : Choreo), M = ctx.fill m ∧ M' = ctx.fill m' ∧
        ChoreoRed F D (ctx.boundVariables ++ []) m .norm m') ∧
      ViewRel F D hWFF hWFD D_n Θ T ē M' N₁) := by
  obtain ⟨hTM, hnhM, hTightM⟩ := hM
  -- an acting process has a view
  have inΘ : ∀ {ctx : Choreo.EvalCtx} {m : Choreo} {x : PName},
      Choreo.TypedC F D Θ [] (ctx.fill m) T ē → x ∈ pnChoreo (ctx.boundVariables ++ []) m → x ∈ Θ :=
    fun hT hx => (Choreo.lem_pn_in_pctx hWFF hWFD hT).1 ((Choreo.evalCtx_fill_pn [] _ _).2.2 hx)
  have lookupOf : ∀ {N₁ : Network.Network} {x : PName}, (∀ r, N₁.lookup r = none ↔ r ∉ Θ) →
      x ∈ Θ → ∃ Q, N₁.lookup x = some Q := by
    intro N₁ x hK hx
    cases h : N₁.lookup x with
    | none => exact absurd ((hK x).mp h) (not_not.mpr hx)
    | some Q => exact ⟨Q, rfl⟩
  cases hStep with
  | tau_norm p ctx m m' hRed =>
      exact Or.inr ⟨rfl, ⟨ctx, m, m', rfl, rfl, hRed⟩, viewnet_norm hDn hWFFn hDnh hnhM hR hRed⟩
  | tau p qs ctx m m' hRed hp hStp =>
      left
      have hK := hR.1
      have hData := views_data hDnh hnhM hR hRed
      obtain ⟨Qp, hQp⟩ := lookupOf hK (inΘ hTM (hRed.parts_sub_pn hp))
      obtain ⟨ctx', n, n', lbl', hv, hQ, he, hs, hR', hS', hnh', hl⟩ := hData p Qp hQp
      obtain ⟨hStp', hAg⟩ := Choreo.steppable_transport p ctx ctx' he (hTightM p) hv.tight
        (Choreo.CtxAgree.refl p []) hStp
      have hStpA := hStp'.toA (Choreo.TightC.fill p ctx' [] n hv.tight).1
      have hlbl : ∃ qs', lbl' = .parts qs' ∧ p ∈ qs' := by
        rcases hl with rfl | ⟨t, v, m₀, t', v', m₀', rfl, rfl, h3, rfl, hev⟩
        · exact ⟨qs, rfl, hp⟩
        · cases h3
          refine ⟨_, rfl, ?_⟩
          have tv := (Choreo.TightC.fill p ctx [] _ (hTightM p)).2.2.1
          have tv' := (Choreo.TightC.fill p ctx' [] _ hv.tight).2.2.1
          exact (Choreo.tightV_pn_iff p v v' hev tv tv' hAg).mp hp
      obtain ⟨qs', rfl, hp'⟩ := hlbl
      have hpn := hR'.parts_sub_pn hp'
      obtain ⟨Y, V'', Q'', hY, hv'', hQ'', hc⟩ := view_active hDn hWFFn hv.typed hR' hnh' hS'.symm
        hStpA hpn (fun hΓ' hT' hQ hQ' => (proj_parts_redex hDn hWFFn hΓ' hT' hR'
          (RetTightHole.of_noHandle (Choreo.NoHandle.fill ctx' hv.nh).1) hpn hQ hQ').1 hp') hQ
      cases hY with
      | step R R' ectx _ hRR =>
      refine ⟨_, Network.NetStep.tau p ectx R R' N₁ hQp hRR, ⟨fun r => by
        rw [Network.NetStep.lookup_none_iff (Network.NetStep.tau p ectx R R' N₁ hQp hRR) r, hK], fun r X hX => ?_⟩⟩
      by_cases hrp : r = p
      · subst hrp; rw [Finmap.lookup_insert] at hX; cases hX; exact ⟨V'', Q'', hv'', hQ'', hc⟩
      · rw [Finmap.lookup_insert_of_ne _ hrp] at hX
        obtain ⟨ctxr, nr, nr', lr, hvr, hQr, -, -, hRr, hSr, hnhr, hlr⟩ := hData r X hX
        have hparts : ∃ qs', lr = .parts qs' := by
          rcases hlr with rfl | ⟨_, _, _, _, _, _, -, -, -, rfl, -⟩
          · exact ⟨qs, rfl⟩
          · exact ⟨_, rfl⟩
        obtain ⟨qr, rfl⟩ := hparts
        exact view_passive hDn hWFFn hvr.typed hRr hnhr hSr.symm
          (fun hrm {_ _ _ _ _} hΓ' hT' hQ hQ' => (proj_parts_redex hDn hWFFn hΓ' hT' hRr
            (RetTightHole.of_noHandle (Choreo.NoHandle.fill ctxr hvr.nh).1) hrm hQ hQ').2) hQr
  | com p q ctx m m' hRed hSp hSq =>
      left
      cases hRed with
      | com _ _ c =>
      have hK := hR.1
      have hData := views_data hDnh hnhM hR (.com p q c)
      have hpm : p ∈ pnChoreo (ctx.boundVariables ++ []) (.app (.com p q) (.val (.const c p))) := by
        simp [pnChoreo, pnVal]
      have hqm : q ∈ pnChoreo (ctx.boundVariables ++ []) (.app (.com p q) (.val (.const c p))) := by
        simp [pnChoreo, pnVal]
      -- every view takes the same `com` step
      have viewCom : ∀ r Q, N₁.lookup r = some Q → ∃ ctx', IsView F D r Θ T ē
            (ctx.fill (.app (.com p q) (.val (.const c p))))
            (ctx'.fill (.app (.com p q) (.val (.const c p)))) ∧
          ProjChoreo F D hWFF hWFD r [] (ctx'.fill (.app (.com p q) (.val (.const c p)))) Q ∧
          eraseCtx ctx' = eraseCtx ctx ∧
          ChoreoRed F D (ctx'.boundVariables ++ []) (.app (.com p q) (.val (.const c p)))
            (.com p q) (.val (.const c q)) ∧
          Same (ctx.fill (.val (.const c q))) (ctx'.fill (.val (.const c q))) ∧
          NoHandle (ctx'.fill (.val (.const c q))) := by
        intro r Q hQ
        obtain ⟨ctx', n, n', lbl', hv, hQ, he, hs, hR', hS', hnh', hl⟩ := hData r Q hQ
        have : lbl' = .com p q := by
          rcases hl with h | ⟨_, _, _, _, _, _, h, -⟩
          · exact h
          · cases h
        subst this
        obtain ⟨rfl, rfl⟩ := com_view hs hR'
        exact ⟨ctx', hv, hQ, he, hR', hS', hnh'⟩
      obtain ⟨Qp, hQp⟩ := lookupOf hK (inΘ hTM hpm)
      obtain ⟨Qq, hQq⟩ := lookupOf hK (inΘ hTM hqm)
      obtain ⟨cp, hvp, hQp', hep, hRp, hSp', hnhp⟩ := viewCom p Qp hQp
      obtain ⟨cq, hvq, hQq', heq, hRq, hSq', hnhq⟩ := viewCom q Qq hQq
      have hAp := ((Choreo.steppable_transport p ctx cp hep (hTightM p) hvp.tight
        (Choreo.CtxAgree.refl p []) hSp).1).toA (Choreo.TightC.fill p cp [] _ hvp.tight).1
      have hAq := ((Choreo.steppable_transport q ctx cq heq (hTightM q) hvq.tight
        (Choreo.CtxAgree.refl q []) hSq).1).toA (Choreo.TightC.fill q cq [] _ hvq.tight).1
      obtain ⟨Y, Vp, Rp, hY, hvp'', hRp'', hcp⟩ := view_active (μ := .sendL q c) hDn hWFFn
        hvp.typed hRp hnhp hSp'.symm hAp hpm
        (fun _ _ hQ hQ' => ⟨_, .step _ _ [] _ ((proj_com_redex hQ hQ').1 rfl).2, .refl _⟩) hQp'
      obtain ⟨Z, Vq, Rq, hZ, hvq'', hRq'', hcq⟩ := view_active (μ := .recvL p c) hDn hWFFn
        hvq.typed hRq hnhq hSq'.symm hAq hqm
        (fun _ _ hQ hQ' => ⟨_, .step _ _ [] _ ((proj_com_redex hQ hQ').2.1 rfl), .refl _⟩) hQq'
      cases hY with
      | step A A' c1 _ hA =>
      cases hZ with
      | step B B' c2 _ hB =>
      refine ⟨_, Network.NetStep.com p q c1 c2 A A' B B' N₁ c hQp hQq hA hB, ⟨fun r => by
        rw [Network.NetStep.lookup_none_iff (Network.NetStep.com p q c1 c2 A A' B B' N₁ c hQp hQq hA hB) r, hK], fun r X hX => ?_⟩⟩
      by_cases hrq : r = q
      · subst hrq; rw [Finmap.lookup_insert] at hX; cases hX; exact ⟨Vq, Rq, hvq'', hRq'', hcq⟩
      · rw [Finmap.lookup_insert_of_ne _ hrq] at hX
        by_cases hrp : r = p
        · subst hrp; rw [Finmap.lookup_insert] at hX; cases hX; exact ⟨Vp, Rp, hvp'', hRp'', hcp⟩
        · rw [Finmap.lookup_insert_of_ne _ hrp] at hX
          obtain ⟨cr, hvr, hQr, -, hRr, hSr, hnhr⟩ := viewCom r X hX
          exact view_passive hDn hWFFn hvr.typed hRr hnhr hSr.symm
            (fun _ {_ _ _ _ _} _ _ hQ hQ' => by rw [(proj_com_redex (D_n := D_n) hQ hQ').2.2 hrp hrq]; exact .refl _)
            hQr
  | sel p q l ctx m m' hRed hSp hSq =>
      left
      cases hRed with
      | select _ _ _ _ =>
      have hK := hR.1
      have hData := views_data hDnh hnhM hR (.select p q l m')
      have hpm : p ∈ pnChoreo (ctx.boundVariables ++ []) (.select p q l m') := by simp [pnChoreo]
      have hqm : q ∈ pnChoreo (ctx.boundVariables ++ []) (.select p q l m') := by simp [pnChoreo]
      have viewSel : ∀ r Q, N₁.lookup r = some Q → ∃ ctx' n', IsView F D r Θ T ē
            (ctx.fill (.select p q l m')) (ctx'.fill (.select p q l n')) ∧
          ProjChoreo F D hWFF hWFD r [] (ctx'.fill (.select p q l n')) Q ∧
          eraseCtx ctx' = eraseCtx ctx ∧
          ChoreoRed F D (ctx'.boundVariables ++ []) (.select p q l n') (.sel p q l) n' ∧
          Same (ctx.fill m') (ctx'.fill n') ∧ NoHandle (ctx'.fill n') := by
        intro r Q hQ
        obtain ⟨ctx', n, n', lbl', hv, hQ, he, hs, hR', hS', hnh', hl⟩ := hData r Q hQ
        have : lbl' = .sel p q l := by
          rcases hl with h | ⟨_, _, _, _, _, _, h, -⟩
          · exact h
          · cases h
        subst this
        obtain rfl := sel_view (m₀ := m') hR'
        exact ⟨ctx', n', hv, hQ, he, hR', hS', hnh'⟩
      obtain ⟨Qp, hQp⟩ := lookupOf hK (inΘ hTM hpm)
      obtain ⟨Qq, hQq⟩ := lookupOf hK (inΘ hTM hqm)
      obtain ⟨cp, np, hvp, hQp', hep, hRp, hSp', hnhp⟩ := viewSel p Qp hQp
      obtain ⟨cq, nq, hvq, hQq', heq, hRq, hSq', hnhq⟩ := viewSel q Qq hQq
      have hAp := ((Choreo.steppable_transport p ctx cp hep (hTightM p) hvp.tight
        (Choreo.CtxAgree.refl p []) hSp).1).toA (Choreo.TightC.fill p cp [] _ hvp.tight).1
      have hAq := ((Choreo.steppable_transport q ctx cq heq (hTightM q) hvq.tight
        (Choreo.CtxAgree.refl q []) hSq).1).toA (Choreo.TightC.fill q cq [] _ hvq.tight).1
      have hpm' : p ∈ pnChoreo (cp.boundVariables ++ []) (.select p q l np) := by simp [pnChoreo]
      have hqm' : q ∈ pnChoreo (cq.boundVariables ++ []) (.select p q l nq) := by simp [pnChoreo]
      obtain ⟨Y, Vp, Rp, hY, hvp'', hRp'', hcp⟩ := view_active (μ := .selectL q l) hDn hWFFn
        hvp.typed hRp hnhp hSp'.symm hAp hpm'
        (fun _ _ hQ hQ' => ⟨_, .step _ _ [] _ ((proj_sel_redex hQ hQ').1 rfl).2, .refl _⟩) hQp'
      obtain ⟨Z, Vq, Rq, hZ, hvq'', hRq'', hcq⟩ := view_active (μ := .offerL p l) hDn hWFFn
        hvq.typed hRq hnhq hSq'.symm hAq hqm'
        (fun _ _ hQ hQ' => ⟨_, .step _ _ [] _ ((proj_sel_redex hQ hQ').2.1 rfl), .refl _⟩) hQq'
      cases hY with
      | step A A' c1 _ hA =>
      cases hZ with
      | step B B' c2 _ hB =>
      refine ⟨_, Network.NetStep.select p q c1 c2 A A' B B' N₁ l hQp hQq hA hB, ⟨fun r => by
        rw [Network.NetStep.lookup_none_iff (Network.NetStep.select p q c1 c2 A A' B B' N₁ l hQp hQq hA hB) r, hK], fun r X hX => ?_⟩⟩
      by_cases hrq : r = q
      · subst hrq; rw [Finmap.lookup_insert] at hX; cases hX; exact ⟨Vq, Rq, hvq'', hRq'', hcq⟩
      · rw [Finmap.lookup_insert_of_ne _ hrq] at hX
        by_cases hrp : r = p
        · subst hrp; rw [Finmap.lookup_insert] at hX; cases hX; exact ⟨Vp, Rp, hvp'', hRp'', hcp⟩
        · rw [Finmap.lookup_insert_of_ne _ hrp] at hX
          obtain ⟨cr, nr, hvr, hQr, -, hRr, hSr, hnhr⟩ := viewSel r X hX
          exact view_passive hDn hWFFn hvr.typed hRr hnhr hSr.symm
            (fun _ {_ _ _ _ _} _ _ hQ hQ' => by rw [(proj_sel_redex (D_n := D_n) hQ hQ').2.2 hrp hrq]; exact .refl _)
            hQr

/-- **Weak simulation** for the derivation-directed EPP (handler-free fragment).
A step of the official choreography is matched by `→τ* →μ` of the network (or by
nothing, for a `.norm` step), and the view relation is re-established. -/
theorem view_simulation (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) (hDnh : Choreo.NoHandleDefs D)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M M' : Choreo}
    {μ : Choreo.EvalLabel} {N : Network.Network}
    (hM : Official F D Θ T ē M) (hR : ViewRel F D hWFF hWFD D_n Θ T ē M N)
    (hStep : Choreo.ChoreoStep F D [] M μ M') :
    (∃ N₂ N', Network.NetStepSilent_Star (projCEffSigs F) D_n N N₂ ∧
      Network.NetStep (projCEffSigs F) D_n N₂ μ.toNLabel N' ∧
      ViewRel F D hWFF hWFD D_n Θ T ē M' N') ∨
    (μ = .tau ∧ (∃ (ctx : Choreo.EvalCtx) (m m' : Choreo), M = ctx.fill m ∧ M' = ctx.fill m' ∧
        ChoreoRed F D (ctx.boundVariables ++ []) m .norm m') ∧
      ViewRel F D hWFF hWFD D_n Θ T ē M' N) := by
  obtain ⟨N₁, hV, hRel⟩ := hR.toViewNet
  rcases viewnet_step hDn hWFFn hDnh hM hV hStep with ⟨Ñ, hNS, hPost⟩ | ⟨rfl, hW, hPost⟩
  · exact Or.inl (view_finish hDn hWFFn hV.1 hRel hNS hPost)
  · refine Or.inr ⟨rfl, hW, hR.1, fun r P hP => ?_⟩
    rcases hRel r with ⟨hn, -⟩ | ⟨P₀, X, hP₀, hX, hc⟩
    · rw [hP] at hn; cases hn
    · rw [hP] at hP₀; cases hP₀
      obtain ⟨V, Q, hv, hQ, hc'⟩ := hPost.2 r X hX
      exact ⟨V, Q, hv, hQ, hc.append hc'⟩

-- ─── the official state and the invariants ──────────────────────────────────

theorem ViewRel.of_same {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M M' : Choreo}
    {N : Network.Network} (hS : Same M M') (h : ViewRel F D hWFF hWFD D_n Θ T ē M N) :
    ViewRel F D hWFF hWFD D_n Θ T ē M' N :=
  ⟨h.1, fun r P hP => by
    obtain ⟨V, Q, hv, hQ, hc⟩ := h.2 r P hP
    exact ⟨V, Q, ⟨hv.same.trans hS, hv.typed, hv.tight, hv.nh⟩, hQ, hc⟩⟩

/-- Initially every process's view is the official term itself. -/
theorem ViewRel.init {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M : Choreo}
    {N : Network.Network} (hM : Official F D Θ T ē M) (hN : Projection F D hWFF hWFD Θ M N) :
    ViewRel F D hWFF hWFD D_n Θ T ē M N :=
  ⟨hN.lookup_none_iff, fun r P hP =>
    ⟨M, P, ⟨Same.refl M, hM.1, hM.2.2 r, hM.2.1⟩, (hN.lookup_some hP).2, .refl _⟩⟩

theorem Choreo.NoHandle.step (hDnh : Choreo.NoHandleDefs D) {M M' : Choreo}
    {μ : Choreo.EvalLabel} (h : NoHandle M) (hStep : Choreo.ChoreoStep F D [] M μ M') :
    NoHandle M' := by
  cases hStep with
  | tau _ _ ctx _ _ hRed _ _ =>
      exact (Choreo.NoHandle.fill ctx h).2 _ (Choreo.NoHandle.red hDnh hRed (Choreo.NoHandle.fill ctx h).1)
  | tau_norm _ ctx _ _ hRed =>
      exact (Choreo.NoHandle.fill ctx h).2 _ (Choreo.NoHandle.red hDnh hRed (Choreo.NoHandle.fill ctx h).1)
  | com _ _ ctx _ _ hRed _ _ =>
      exact (Choreo.NoHandle.fill ctx h).2 _ (Choreo.NoHandle.red hDnh hRed (Choreo.NoHandle.fill ctx h).1)
  | sel _ _ _ ctx _ _ hRed _ _ =>
      exact (Choreo.NoHandle.fill ctx h).2 _ (Choreo.NoHandle.red hDnh hRed (Choreo.NoHandle.fill ctx h).1)

/-- The official successor: step, then retighten at every process. -/
theorem Official.step (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (hDnh : Choreo.NoHandleDefs D) {Θ : Choreo.PCtx} {T : Choreo.Ty}
    {ē : List Effect} {M M' : Choreo} {μ : Choreo.EvalLabel}
    (hM : Official F D Θ T ē M) (hStep : Choreo.ChoreoStep F D [] M μ M') :
    Official F D Θ T ē (Choreo.retightAll Θ.toList M') := by
  have hT' := Choreo.thm_preservation hWFF hWFD (by simp) M M' μ hM.1 hStep
  refine ⟨Choreo.retightAll_typed hWFF hWFD _ hT',
    (hM.2.1.step hDnh hStep).of_same (Choreo.retightAll_same _ _).symm, fun r => ?_⟩
  by_cases hr : r ∈ Θ
  · exact Choreo.retightAll_tight hWFF hWFD _ hT' r (Finset.mem_toList.mpr hr)
  · exact Choreo.tight_of_not_mem (Choreo.retightAll_typed hWFF hWFD _ hT') hr

/-- **Weak simulation, official form**: from an official state related to `N`, a
choreography step leads to the (retightened) official successor, still related. -/
theorem view_simulation_official (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) (hDnh : Choreo.NoHandleDefs D)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M M' : Choreo}
    {μ : Choreo.EvalLabel} {N : Network.Network}
    (hM : Official F D Θ T ē M) (hR : ViewRel F D hWFF hWFD D_n Θ T ē M N)
    (hStep : Choreo.ChoreoStep F D [] M μ M') :
    Official F D Θ T ē (Choreo.retightAll Θ.toList M') ∧
    ((∃ N₂ N', Network.NetStepSilent_Star (projCEffSigs F) D_n N N₂ ∧
      Network.NetStep (projCEffSigs F) D_n N₂ μ.toNLabel N' ∧
      ViewRel F D hWFF hWFD D_n Θ T ē (Choreo.retightAll Θ.toList M') N') ∨
    (μ = .tau ∧ (∃ (ctx : Choreo.EvalCtx) (m m' : Choreo), M = ctx.fill m ∧ M' = ctx.fill m' ∧
        ChoreoRed F D (ctx.boundVariables ++ []) m .norm m') ∧
      ViewRel F D hWFF hWFD D_n Θ T ē (Choreo.retightAll Θ.toList M') N)) := by
  have hS := (Choreo.retightAll_same Θ.toList M').symm
  refine ⟨hM.step hWFF hWFD hDnh hStep, ?_⟩
  rcases view_simulation hDn hWFFn hDnh hM hR hStep with ⟨N₂, N', h1, h2, h3⟩ | ⟨h1, hW, h2⟩
  · exact Or.inl ⟨N₂, N', h1, h2, h3.of_same hS⟩
  · exact Or.inr ⟨h1, hW, h2.of_same hS⟩

end Sim

end Choreff

import Choreff.Bisim.Global
import Choreff.Bisim.Soundness

/-!
# The soundness half with one official term (handler-free)

Branch `global-tight`.  The single-term counterpart of `Bisim/Soundness.lean`: the
network is related to one official, spine-tight choreography (`GRel`), and a step of
the network is matched by a step of that choreography.

Compared with the views proof, nothing is transported between views: every process
projects the official term itself.  Full tightness is replaced by spine tightness
(`lem_chorNextStep` needs no more), and `view_retight` by `retightAll_chain`.

Handler-free for now (`NoHandle` of the official term): `redex_label` only classifies
handler-free redexes.
-/

namespace Choreff

open Choreo (ChoreoRed pnChoreo pnVal pnTy NoHandle EvalCtx AnsCtx TypedC Steppable
  SpineTight)
open Choreo (Choreo)
open Network (Proc Ty TypedN ProcDef)
open Prophecy (ProphecyProcRedStar)

section GSound

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D} {D_n : List ProcDef}

/-- **The step of an active process is at a redex of the official term**, and the
network label determines that redex (`view_activity` and `view_redex_label`, with the
view being the official term). -/
theorem g_redex_label (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) {Θ : Choreo.PCtx} {T : Choreo.Ty}
    {M : Choreo} {r : PName} {P X : Proc} {l : Network.PLabel}
    (hT : TypedC F D Θ [] M T []) (hTight : SpineTight r [] M) (hnh : NoHandle M)
    (hNF : normalForm F D [] M) (hQ : ProjChoreo F D hWFF hWFD r [] M P)
    (hStep : Network.ProcStep (projCEffSigs F) D_n P l X) :
    ∃ ctxM ΔM, M = ctxM.fill ΔM ∧ Steppable r [] ctxM ∧
      (∀ q c, l = .sendL q c → ΔM = .app (.com r q) (.val (.const c r))) ∧
      (∀ q c, l = .recvL q c → ∃ m2, ΔM = .app (.com q r) m2 ∧
        ((∃ c', m2 = .val (.const c' q)) ∨ r ∉ pnChoreo (ctxM.boundVariables ++ []) m2)) ∧
      (∀ q l₀, l = .selectL q l₀ → ∃ m, ΔM = .select r q l₀ m) ∧
      (∀ q' l₀, l = .offerL q' l₀ → (∃ m, ΔM = .select q' r l₀ m) ∨
        (∃ p'' m0 m1 m2, ΔM = .ite p'' m0 m1 m2 ∧
          r ∉ pnChoreo (ctxM.boundVariables ++ []) m0 ∧ q' ∈ Choreff.Choreo.pnCore ΔM)) ∧
      (l = .silent → ∃ ps ΔM', ChoreoRed F D (ctxM.boundVariables ++ []) ΔM (.parts ps) ΔM' ∧
        r ∈ ps) := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  have hr : r ∈ pnChoreo [] M := by
    by_contra hc
    exact (Prophecy.ProcStep.source_not_isVal hStep) (by
      rw [(lem_proj_bot hQ).mpr hc]; simp [Prophecy.IsVal])
  rcases lem_chorNextStep F D hWFF hWFD Θ M T r hT hr hTight with
    ⟨ctx, Δ, hStp, hRedex, rfl⟩ | ⟨as, v, hOK, hStack⟩
  swap
  · subst hStack
    exact absurd (proj_ansStack_isVal r as hOK hQ) (Prophecy.ProcStep.source_not_isVal hStep)
  have hNotNorm : ¬∃ m, ChoreoRed F D (ctx.boundVariables ++ []) Δ .norm m := by
    simpa [List.append_nil] using hNF ctx Δ rfl
  have hΓ : ∀ t ∈ ([] : Choreo.TyCtx), Choreo.TyEffNodup t := by simp
  obtain ⟨Θ', T', ē', -, hTΔ, hbv⟩ := Choreo.lem_effectsToContexts hWFF hWFD hΓ hT
  have hΓ' : ∀ t ∈ ctx.boundVariables ++ [], Choreo.TyEffNodup t := by
    intro t ht; simp only [List.append_nil] at ht; exact hbv t ht
  obtain ⟨Qδ, hQδ⟩ := proj_evalCtx_hole ctx hΓ hT hQ
  have hrΔ : r ∈ pnChoreo (ctx.boundVariables ++ []) Δ := by
    simpa [List.append_nil] using
      hRedex.mem_pn (by simpa [List.append_nil] using hNotNorm)
  obtain ⟨netCtx, -, hCtx⟩ := lem_proj_evalCtx (projCEffSigs F) D_n hWFDn hΓ hT
    (hStp.toA (SpineTight.fill r ctx [] Δ hTight).1) hQ
  obtain ⟨nf, hnf, hIn, -⟩ := hCtx Δ P Θ T [] hT hQ
  have hfill : P = netCtx.fill nf := by
    have := hIn hrΔ
    rwa [Network.ClosedProc.of_typed_nil
      (by simpa [projCtx] using proj_type_preservation F D hWFF hWFD hΓ D_n hDn hT r P hQ)
      0 ctx.depth] at this
  rw [ProjChoreo.inj_eq hnf hQδ] at hfill
  obtain ⟨l', δ', hδ⟩ := lem_proj_redex_to_redex hWFF hWFD hΓ' D_n hDn hTΔ
    (by simpa [List.append_nil] using hRedex) hNotNorm Qδ hQδ
  have hStep' : Network.ProcStep (projCEffSigs F) D_n P l' (netCtx.fill δ') := by
    rw [hfill]; exact .step Qδ δ' netCtx l' hδ
  have hSame := (DF.ProcStep.det hWFFn hWFDn hStep hStep' (DF.ProjChoreo.nd hQ).offerNodup).1
  have hnhΔ := (Choreo.NoHandle.fill ctx hnh).1
  refine ⟨ctx, Δ, rfl, hStp, ?_⟩
  by_cases hsil : l = .silent
  · subst hsil
    have : l' = .silent := by cases l' <;> simp [DF.SameAct] at hSame ⊢
    subst this
    exact redex_label (by simpa [List.append_nil] using hRedex) hNotNorm hnhΔ hQδ hδ
  · cases hStep with
    | step R R' ctx'' _ hRedR =>
        have hl'ne : l' ≠ .silent := by
          cases l <;> cases l' <;> simp_all [DF.SameAct]
        obtain ⟨hL1, hNV1⟩ := Prophecy.ProcRed.labelled_leaf hsil hRedR
        obtain ⟨hL2, hNV2⟩ := Prophecy.ProcRed.labelled_leaf hl'ne hδ
        have hR : R = Qδ := Prophecy.EvalCtx.leaf_unique hL1 hL2 hNV1 hNV2 ctx'' hfill
        subst hR
        exact redex_label (by simpa [List.append_nil] using hRedex) hNotNorm hnhΔ hQδ hRedR

/-- A process that does not act: its projection `⇝*`-reaches the projection of the
re-tightened successor. -/
theorem g_passive (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {ctx : Choreo.EvalCtx}
    {n n' : Choreo} {lbl : Choreo.CLabel} {r : PName} {Q : Proc}
    (hT : TypedC F D Θ [] (ctx.fill n) T ē)
    (hRed : ChoreoRed F D (ctx.boundVariables ++ []) n lbl n')
    (hHole : r ∈ pnChoreo (ctx.boundVariables ++ []) n →
      ∀ {Θ' : Choreo.PCtx} {T' : Choreo.Ty} {ē' : List Effect} {Q Q' : Proc},
        (∀ t ∈ ctx.boundVariables ++ [], Choreo.TyEffNodup t) →
        TypedC F D Θ' (ctx.boundVariables ++ []) n T' ē' →
        ProjChoreo F D hWFF hWFD r (ctx.boundVariables ++ []) n Q →
        ProjChoreo F D hWFF hWFD r (ctx.boundVariables ++ []) n' Q' →
        ProphecyProcRedStar (projCEffSigs F) D_n (Θ' \ {r})
          (projCtx (ctx.boundVariables ++ []) r) (projTy T' r) (projEffRow ē' r) Q Q')
    (hQ : ProjChoreo F D hWFF hWFD r [] (ctx.fill n) Q) :
    ∃ Q'', ProjChoreo F D hWFF hWFD r [] (Choreo.spineRetightAll Θ.toList (ctx.fill n')) Q'' ∧
      ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) [] (projTy T r) (projEffRow ē r) Q Q'' := by
  obtain ⟨Q', hQ'⟩ := proj_succ_exists hDn hT hRed hQ
  have hT' := Choreo.thm_preservation_red hWFF hWFD (by simp) ctx hT hRed
  have h1 := proj_proc_passive hDn hWFFn (by simp) hT hRed trivial hHole hQ hQ'
  obtain ⟨Q'', h2, c2⟩ := retightAll_chain hDn hWFFn hT' Θ.toList hQ'
  exact ⟨Q'', h2, (by simpa [projCtx] using h1 : ProphecyProcRedStar _ _ _ [] _ _ _ _).append c2⟩

/-- A process that acts: one real step, then `⇝*` to the projection of the
re-tightened successor. -/
theorem g_active (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {ctx : Choreo.EvalCtx}
    {n n' : Choreo} {lbl : Choreo.CLabel} {r : PName} {Q : Proc} {μ : Network.PLabel}
    (hT : TypedC F D Θ [] (ctx.fill n) T ē)
    (hRed : ChoreoRed F D (ctx.boundVariables ++ []) n lbl n')
    (hStp : Choreo.SteppableA r [] ctx) (hrm : r ∈ pnChoreo (ctx.boundVariables ++ []) n)
    (hBase : ∀ {Θ' : Choreo.PCtx} {T' : Choreo.Ty} {ē' : List Effect} {Q Q' : Proc},
        (∀ t ∈ ctx.boundVariables ++ [], Choreo.TyEffNodup t) →
        TypedC F D Θ' (ctx.boundVariables ++ []) n T' ē' →
        ProjChoreo F D hWFF hWFD r (ctx.boundVariables ++ []) n Q →
        ProjChoreo F D hWFF hWFD r (ctx.boundVariables ++ []) n' Q' →
        ∃ X, Network.ProcStep (projCEffSigs F) D_n Q μ X ∧
          ProphecyProcRedStar (projCEffSigs F) D_n (Θ' \ {r})
            (projCtx (ctx.boundVariables ++ []) r) (projTy T' r) (projEffRow ē' r) X Q')
    (hQ : ProjChoreo F D hWFF hWFD r [] (ctx.fill n) Q) :
    ∃ Y Q'', Network.ProcStep (projCEffSigs F) D_n Q μ Y ∧
      ProjChoreo F D hWFF hWFD r [] (Choreo.spineRetightAll Θ.toList (ctx.fill n')) Q'' ∧
      ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) [] (projTy T r) (projEffRow ē r) Y Q'' := by
  obtain ⟨Q', hQ'⟩ := proj_succ_exists hDn hT hRed hQ
  have hT' := Choreo.thm_preservation_red hWFF hWFD (by simp) ctx hT hRed
  obtain ⟨Y, hY, h1⟩ := proj_ctx_lift_step hDn hWFFn ctx (by simp) hT hRed trivial hStp hrm hBase hQ hQ'
  obtain ⟨Q'', h2, c2⟩ := retightAll_chain hDn hWFFn hT' Θ.toList hQ'
  exact ⟨Y, Q'', hY, h2, (by simpa [projCtx] using h1 : ProphecyProcRedStar _ _ _ [] _ _ _ _).append c2⟩

/-- **Soundness for `τ`**: a silent step of the official term's projection is matched
by a `.tau` step of the official term. -/
theorem g_soundness_tau (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N₁ Ñ : Network.Network}
    (hM : GOfficial F D Θ T [] M) (hnh : NoHandle M) (hNF : normalForm F D [] M)
    (hV : Projection F D hWFF hWFD Θ M N₁)
    (hStep : Network.NetStep (projCEffSigs F) D_n N₁ .silent Ñ) :
    ∃ M', Choreo.ChoreoStep F D [] M .tau M' ∧
      GRel F D hWFF hWFD D_n Θ T [] (Choreo.spineRetightAll Θ.toList M') Ñ := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  cases hStep with
  | tau r netCtx P P' _ hLk hRed =>
      have hQ := (hV.lookup_some hLk).2
      have hPS : Network.ProcStep (projCEffSigs F) D_n (netCtx.fill P) .silent (netCtx.fill P') :=
        .step P P' netCtx .silent hRed
      obtain ⟨ctxM, ΔM, hMeq, hStp, -, -, -, -, c4⟩ :=
        g_redex_label hDn hWFFn hM.1 (hM.2 r) hnh hNF hQ hPS
      obtain ⟨ps, ΔM', hRedM, hps⟩ := c4 rfl
      subst hMeq
      refine ⟨ctxM.fill ΔM', .tau r ps ctxM ΔM ΔM' hRedM hps hStp, fun s => by
        rw [Network.NetStep.lookup_none_iff
          (Network.NetStep.tau r netCtx P P' N₁ hLk hRed) s, hV.lookup_none_iff], fun s Y hY => ?_⟩
      by_cases hsr : s = r
      · subst hsr
        rw [Finmap.lookup_insert] at hY
        cases hY
        have hpn := hRedM.parts_sub_pn hps
        have hStpA := hStp.toA (SpineTight.fill s ctxM [] ΔM (hM.2 s)).1
        obtain ⟨Y', Q'', hY', hQ'', hc⟩ := g_active hDn hWFFn hM.1 hRedM hStpA hpn
          (fun hΓ' hT' hQa hQb => (proj_parts_redex hDn hWFFn hΓ' hT' hRedM hpn hQa hQb).1 hps) hQ
        have hdet := (DF.ProcStep.det hWFFn hWFDn hPS hY' (DF.ProjChoreo.nd hQ).offerNodup).2 rfl
        exact ⟨Q'', hQ'', hdet ▸ hc⟩
      · rw [Finmap.lookup_insert_of_ne _ hsr] at hY
        exact g_passive hDn hWFFn hM.1 hRedM
          (fun hrm {_ _ _ _ _} hΓ' hT' hQa hQb =>
            (proj_parts_redex hDn hWFFn hΓ' hT' hRedM hrm hQa hQb).2) (hV.lookup_some hY).2

end GSound

end Choreff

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
    (by simpa [List.append_nil] using hRedex) hNotNorm
    (SpineTight.fill r ctx [] Δ hTight).2 Qδ hQδ
  have hStep' : Network.ProcStep (projCEffSigs F) D_n P l' (netCtx.fill δ') := by
    rw [hfill]; exact .step Qδ δ' netCtx l' hδ
  have hSame := (DF.ProcStep.det hWFFn hWFDn hStep hStep' (DF.ProjChoreo.nd hQ).offerNodup).1
  have hnhΔ := (Choreo.NoHandle.fill ctx hnh).1
  refine ⟨ctx, Δ, rfl, hStp, ?_⟩
  by_cases hsil : l = .silent
  · subst hsil
    have : l' = .silent := by cases l' <;> simp [DF.SameAct] at hSame ⊢
    subst this
    exact redex_label_nh (by simpa [List.append_nil] using hRedex) hNotNorm hnhΔ hQδ hδ
  · cases hStep with
    | step R R' ctx'' _ hRedR =>
        have hl'ne : l' ≠ .silent := by
          cases l <;> cases l' <;> simp_all [DF.SameAct]
        obtain ⟨hL1, hNV1⟩ := Prophecy.ProcRed.labelled_leaf hsil hRedR
        obtain ⟨hL2, hNV2⟩ := Prophecy.ProcRed.labelled_leaf hl'ne hδ
        have hR : R = Qδ := Prophecy.EvalCtx.leaf_unique hL1 hL2 hNV1 hNV2 ctx'' hfill
        subst hR
        exact redex_label_nh (by simpa [List.append_nil] using hRedex) hNotNorm hnhΔ hQδ hRedR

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
          (fun hΓ' hT' hQa hQb => (proj_parts_redex hDn hWFFn hΓ' hT' hRedM
            (RetTightHole.of_noHandle (Choreo.NoHandle.fill ctxM hnh).1) hpn hQa hQb).1 hps) hQ
        have hdet := (DF.ProcStep.det hWFFn hWFDn hPS hY' (DF.ProjChoreo.nd hQ).offerNodup).2 rfl
        exact ⟨Q'', hQ'', hdet ▸ hc⟩
      · rw [Finmap.lookup_insert_of_ne _ hsr] at hY
        exact g_passive hDn hWFFn hM.1 hRedM
          (fun hrm {_ _ _ _ _} hΓ' hT' hQa hQb =>
            (proj_parts_redex hDn hWFFn hΓ' hT' hRedM
              (RetTightHole.of_noHandle (Choreo.NoHandle.fill ctxM hnh).1) hrm hQa hQb).2)
          (hV.lookup_some hY).2

/-- **Soundness for `com`**: a `com p q` step of the official term's projection is
matched by a `com p q` step of the official term. -/
theorem g_soundness_com (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N₁ Ñ : Network.Network} {p q : PName}
    (hM : GOfficial F D Θ T [] M) (hnh : NoHandle M) (hNF : normalForm F D [] M)
    (hV : Projection F D hWFF hWFD Θ M N₁)
    (hStep : Network.NetStep (projCEffSigs F) D_n N₁ (.com p q) Ñ) :
    ∃ M', Choreo.ChoreoStep F D [] M (.com p q) M' ∧
      GRel F D hWFF hWFD D_n Θ T [] (Choreo.spineRetightAll Θ.toList M') Ñ := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  cases hStep with
  | com p q ctx1 ctx2 P1 P1' P2 P2' _ c h1 h2 hRed1 hRed2 =>
      have hQp := (hV.lookup_some h1).2
      have hQq := (hV.lookup_some h2).2
      have hPS1 : Network.ProcStep (projCEffSigs F) D_n (ctx1.fill P1) (.sendL q c)
          (ctx1.fill P1') := .step _ _ _ _ hRed1
      have hPS2 : Network.ProcStep (projCEffSigs F) D_n (ctx2.fill P2) (.recvL p c)
          (ctx2.fill P2') := .step _ _ _ _ hRed2
      obtain ⟨ctxP, ΔP, hMeqP, hStpP, cs1, -, -, -, -⟩ :=
        g_redex_label hDn hWFFn hM.1 (hM.2 p) hnh hNF hQp hPS1
      obtain ⟨ctxQ, ΔQ, hMeqQ, hStpQ, -, cs2, -, -, -⟩ :=
        g_redex_label hDn hWFFn hM.1 (hM.2 q) hnh hNF hQq hPS2
      have hΔP := cs1 q c rfl
      obtain ⟨m2, hΔQ, hdisj⟩ := cs2 p c rfl
      subst hΔP
      subst hΔQ
      have hEqM : ctxP.fill (.app (.com p q) (.val (.const c p)))
          = ctxQ.fill (.app (.com p q) m2) := by rw [← hMeqP, ← hMeqQ]
      have hmain : ctxP = ctxQ ∧ m2 = .val (.const c p) := by
        rcases decomp_shared ctxP ctxQ hEqM hStpP hStpQ
            (by simp [pnChoreo, pnVal]) (by simp [pnChoreo, pnVal]) with
          ⟨rfl, hΔ⟩ | ⟨cc, hcc, hfill, hcomp⟩ | ⟨cc, hcc, hfill, hcomp⟩
        · simp only [Choreo.app.injEq] at hΔ
          exact ⟨rfl, hΔ.2.symm⟩
        · exfalso
          cases cc with
          | nil => exact hcc rfl
          | frame f rest =>
              cases f <;> simp only [EvalCtx.fill, Choreo.Frame.fill, Choreo.app.injEq,
                reduceCtorEq] at hfill
              obtain ⟨-, hval⟩ := hfill
              obtain ⟨-, hΔ⟩ := EvalCtx.fill_val hval.symm
              cases hΔ
          | ans a rest =>
              cases a <;> simp only [EvalCtx.fill, Choreo.AnsCtx.fill, reduceCtorEq] at hfill
        · exfalso
          cases cc with
          | nil => exact hcc rfl
          | frame f rest =>
              cases f <;> simp only [EvalCtx.fill, Choreo.Frame.fill, Choreo.app.injEq,
                reduceCtorEq] at hfill
              obtain ⟨-, hm2⟩ := hfill
              subst hm2
              rcases hdisj with ⟨c', hval⟩ | hnot
              · obtain ⟨-, hΔ⟩ := EvalCtx.fill_val hval
                cases hΔ
              · refine hnot ?_
                have hsub := (Choreo.evalCtx_fill_pn (ctxQ.boundVariables ++ []) rest
                  (.app (.com p q) (.val (.const c p)))).2.2
                exact hsub (by simp [pnChoreo, pnVal])
          | ans a rest =>
              cases a <;> simp only [EvalCtx.fill, Choreo.AnsCtx.fill, reduceCtorEq] at hfill
      obtain ⟨rfl, rfl⟩ := hmain
      subst hMeqP
      have hRedM : ChoreoRed F D (ctxP.boundVariables ++ []) (.app (.com p q) (.val (.const c p)))
          (.com p q) (.val (.const c q)) := .com p q c
      refine ⟨ctxP.fill (.val (.const c q)), .com p q ctxP _ _ hRedM hStpP hStpQ, fun s => by
          rw [Network.NetStep.lookup_none_iff
            (Network.NetStep.com p q ctx1 ctx2 P1 P1' P2 P2' N₁ c h1 h2 hRed1 hRed2) s,
            hV.lookup_none_iff], fun s Y hY => ?_⟩
      by_cases hsq : s = q
      · subst hsq
        rw [Finmap.lookup_insert] at hY
        cases hY
        obtain ⟨Y', Q'', hY', hQ'', hc⟩ := g_active (μ := .recvL p c) hDn hWFFn hM.1 hRedM
          (hStpQ.toA (SpineTight.fill s ctxP [] _ (hM.2 s)).1) (by simp [pnChoreo, pnVal])
          (fun _ _ hQa hQb => ⟨_, .step _ _ [] _ ((proj_com_redex hQa hQb).2.1 rfl), .refl _⟩) hQq
        have hdet := (DF.ProcStep.det hWFFn hWFDn hPS2 hY' (DF.ProjChoreo.nd hQq).offerNodup).2 rfl
        exact ⟨Q'', hQ'', hdet ▸ hc⟩
      · rw [Finmap.lookup_insert_of_ne _ hsq] at hY
        by_cases hsp : s = p
        · subst hsp
          rw [Finmap.lookup_insert] at hY
          cases hY
          obtain ⟨Y', Q'', hY', hQ'', hc⟩ := g_active (μ := .sendL q c) hDn hWFFn hM.1 hRedM
            (hStpP.toA (SpineTight.fill s ctxP [] _ (hM.2 s)).1) (by simp [pnChoreo, pnVal])
            (fun _ _ hQa hQb => ⟨_, .step _ _ [] _ ((proj_com_redex hQa hQb).1 rfl).2, .refl _⟩) hQp
          have hdet := (DF.ProcStep.det hWFFn hWFDn hPS1 hY'
            (DF.ProjChoreo.nd hQp).offerNodup).2 rfl
          exact ⟨Q'', hQ'', hdet ▸ hc⟩
        · rw [Finmap.lookup_insert_of_ne _ hsp] at hY
          exact g_passive hDn hWFFn hM.1 hRedM
            (fun _ {_ _ _ _ _} _ _ hQa hQb => by
              rw [(proj_com_redex (D_n := D_n) hQa hQb).2.2 hsp hsq]; exact .refl _)
            (hV.lookup_some hY).2

/-- **Soundness for `sel`**: a `sel p q l` step of the official term's projection is
matched by a `sel p q l` step of the official term. -/
theorem g_soundness_sel (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N₁ Ñ : Network.Network} {p q : PName}
    {l : BrLabel}
    (hM : GOfficial F D Θ T [] M) (hnh : NoHandle M) (hNF : normalForm F D [] M)
    (hV : Projection F D hWFF hWFD Θ M N₁)
    (hStep : Network.NetStep (projCEffSigs F) D_n N₁ (.sel p q l) Ñ) :
    ∃ M', Choreo.ChoreoStep F D [] M (.sel p q l) M' ∧
      GRel F D hWFF hWFD D_n Θ T [] (Choreo.spineRetightAll Θ.toList M') Ñ := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  cases hStep with
  | select p q ctx1 ctx2 P1 P1' P2 P2' _ l h1 h2 hRed1 hRed2 =>
      have hQp := (hV.lookup_some h1).2
      have hQq := (hV.lookup_some h2).2
      have hPS1 : Network.ProcStep (projCEffSigs F) D_n (ctx1.fill P1) (.selectL q l)
          (ctx1.fill P1') := .step _ _ _ _ hRed1
      have hPS2 : Network.ProcStep (projCEffSigs F) D_n (ctx2.fill P2) (.offerL p l)
          (ctx2.fill P2') := .step _ _ _ _ hRed2
      obtain ⟨ctxP, ΔP, hMeqP, hStpP, -, -, cs1, -, -⟩ :=
        g_redex_label hDn hWFFn hM.1 (hM.2 p) hnh hNF hQp hPS1
      obtain ⟨ctxQ, ΔQ, hMeqQ, hStpQ, -, -, -, cs2, -⟩ :=
        g_redex_label hDn hWFFn hM.1 (hM.2 q) hnh hNF hQq hPS2
      obtain ⟨m, hΔP⟩ := cs1 q l rfl
      subst hΔP
      have hEqM : ctxP.fill (.select p q l m) = ctxQ.fill ΔQ := by rw [← hMeqP, ← hMeqQ]
      obtain ⟨rfl, rfl⟩ := sel_positions_agree hEqM hStpP hStpQ (cs2 p l rfl)
      subst hMeqP
      have hRedM : ChoreoRed F D (ctxP.boundVariables ++ []) (.select p q l m) (.sel p q l) m :=
        .select p q l m
      refine ⟨ctxP.fill m, .sel p q l ctxP _ _ hRedM hStpP hStpQ, fun s => by
          rw [Network.NetStep.lookup_none_iff
            (Network.NetStep.select p q ctx1 ctx2 P1 P1' P2 P2' N₁ l h1 h2 hRed1 hRed2) s,
            hV.lookup_none_iff], fun s Y hY => ?_⟩
      by_cases hsq : s = q
      · subst hsq
        rw [Finmap.lookup_insert] at hY
        cases hY
        obtain ⟨Y', Q'', hY', hQ'', hc⟩ := g_active (μ := .offerL p l) hDn hWFFn hM.1 hRedM
          (hStpQ.toA (SpineTight.fill s ctxP [] _ (hM.2 s)).1) (by simp [pnChoreo])
          (fun _ _ hQa hQb => ⟨_, .step _ _ [] _ ((proj_sel_redex hQa hQb).2.1 rfl), .refl _⟩) hQq
        have hdet := (DF.ProcStep.det hWFFn hWFDn hPS2 hY' (DF.ProjChoreo.nd hQq).offerNodup).2 rfl
        exact ⟨Q'', hQ'', hdet ▸ hc⟩
      · rw [Finmap.lookup_insert_of_ne _ hsq] at hY
        by_cases hsp : s = p
        · subst hsp
          rw [Finmap.lookup_insert] at hY
          cases hY
          obtain ⟨Y', Q'', hY', hQ'', hc⟩ := g_active (μ := .selectL q l) hDn hWFFn hM.1 hRedM
            (hStpP.toA (SpineTight.fill s ctxP [] _ (hM.2 s)).1) (by simp [pnChoreo])
            (fun _ _ hQa hQb => ⟨_, .step _ _ [] _ ((proj_sel_redex hQa hQb).1 rfl).2, .refl _⟩) hQp
          have hdet := (DF.ProcStep.det hWFFn hWFDn hPS1 hY'
            (DF.ProjChoreo.nd hQp).offerNodup).2 rfl
          exact ⟨Q'', hQ'', hdet ▸ hc⟩
        · rw [Finmap.lookup_insert_of_ne _ hsp] at hY
          exact g_passive hDn hWFFn hM.1 hRedM
            (fun _ {_ _ _ _ _} _ _ hQa hQb => by
              rw [(proj_sel_redex (D_n := D_n) hQa hQb).2.2 hsp hsq]; exact .refl _)
            (hV.lookup_some hY).2

/-- The projection of the official term is `SelectCoherent` (`net_soundness`'s
premise): the selecting and the offering process agree on the redex. -/
theorem g_selectCoherent (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N₁ : Network.Network}
    (hM : GOfficial F D Θ T [] M) (hnh : NoHandle M) (hNF : normalForm F D [] M)
    (hV : Projection F D hWFF hWFD Θ M N₁) :
    Prophecy.SelectCoherent (projCEffSigs F) D_n N₁ := by
  intro p q l X Y ctx brs hX hSel hQ
  have hQq := (hV.lookup_some hQ).2
  have hQp := (hV.lookup_some hX).2
  have hne : brs ≠ [] := (Bisim.ProjChoreo.ne hQq).offer_ne rfl
  obtain ⟨⟨l', body⟩, hmem⟩ := List.exists_mem_of_ne_nil brs hne
  have hStepQ : Network.ProcStep (projCEffSigs F) D_n (ctx.fill (.offer p brs)) (.offerL p l')
      (ctx.fill body) := .step _ _ ctx _ (.offer p l' brs body hmem)
  obtain ⟨ctxP, ΔP, hMeqP, hStpP, -, -, cs1, -, -⟩ :=
    g_redex_label hDn hWFFn hM.1 (hM.2 p) hnh hNF hQp hSel
  obtain ⟨m, rfl⟩ := cs1 q l rfl
  obtain ⟨ctxQ, ΔQ, hMeqQ, hStpQ, -, -, -, cs2, -⟩ :=
    g_redex_label hDn hWFFn hM.1 (hM.2 q) hnh hNF hQq hStepQ
  have hEqM : ctxP.fill (.select p q l m) = ctxQ.fill ΔQ := by rw [← hMeqP, ← hMeqQ]
  obtain ⟨-, hΔQ⟩ := sel_positions_agree hEqM hStpP hStpQ (cs2 p l' rfl)
  rcases cs2 p l' rfl with ⟨m2, hsel⟩ | ⟨p'', m0, m1, m2, hite, -, -⟩
  · rw [hΔQ] at hsel
    simp only [Choreo.select.injEq] at hsel
    obtain ⟨-, -, rfl, -⟩ := hsel
    exact List.mem_map_of_mem hmem
  · rw [hΔQ] at hite; simp at hite

/-- Any step of the official term's projection is matched by a choreography step. -/
theorem g_soundness (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N₁ Ñ : Network.Network}
    {μ : Network.NLabel}
    (hM : GOfficial F D Θ T [] M) (hnh : NoHandle M) (hNF : normalForm F D [] M)
    (hV : Projection F D hWFF hWFD Θ M N₁)
    (hStep : Network.NetStep (projCEffSigs F) D_n N₁ μ Ñ) :
    ∃ (μc : Choreo.EvalLabel) (M' : Choreo), μc.toNLabel = μ ∧
      Choreo.ChoreoStep F D [] M μc M' ∧
      GRel F D hWFF hWFD D_n Θ T [] (Choreo.spineRetightAll Θ.toList M') Ñ := by
  cases μ with
  | silent =>
      obtain ⟨M', h1, h2⟩ := g_soundness_tau hDn hWFFn hM hnh hNF hV hStep
      exact ⟨.tau, M', rfl, h1, h2⟩
  | com p q =>
      obtain ⟨M', h1, h2⟩ := g_soundness_com hDn hWFFn hM hnh hNF hV hStep
      exact ⟨.com p q, M', rfl, h1, h2⟩
  | sel p q l =>
      obtain ⟨M', h1, h2⟩ := g_soundness_sel hDn hWFFn hM hnh hNF hV hStep
      exact ⟨.sel p q l, M', rfl, h1, h2⟩

/-- The projection network is related to its choreography. -/
theorem GRel.ofProjection {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M : Choreo}
    {N₁ : Network.Network} (hV : Projection F D hWFF hWFD Θ M N₁) :
    GRel F D hWFF hWFD D_n Θ T ē M N₁ :=
  ⟨hV.lookup_none_iff, fun r P hP => ⟨P, (hV.lookup_some hP).2, .refl _⟩⟩

/-- A related network `⇝*`-reaches the projection network, pointwise. -/
theorem GRel.toStar {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M : Choreo}
    {N N₁ : Network.Network} (hR : GRel F D hWFF hWFD D_n Θ T ē M N)
    (hV : Projection F D hWFF hWFD Θ M N₁) :
    Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
      (fun r => (projTy T r, projEffRow ē r)) N N₁ := by
  intro r
  cases hN : N.lookup r with
  | none => exact Or.inl ⟨rfl, (hV.lookup_none_iff r).mpr ((hR.1 r).mp hN)⟩
  | some P =>
      obtain ⟨Q, hQ, hc⟩ := hR.2 r P hN
      have hr : r ∈ Θ := by
        by_contra h; rw [(hR.1 r).mpr h] at hN; cases hN
      obtain ⟨Q₁, hQ₁⟩ := hV.exists_lookup hr
      obtain rfl := ProjChoreo.inj_eq hQ (hV.lookup_some hQ₁).2
      exact Or.inr ⟨P, Q, rfl, hQ₁, hc⟩

/-- A related official term has a projection network. -/
theorem GRel.projection {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M : Choreo}
    {N : Network.Network} (hR : GRel F D hWFF hWFD D_n Θ T ē M N) :
    ∃ N₁, Projection F D hWFF hWFD Θ M N₁ :=
  Projection.exists Θ (fun r hr => by
    cases hN : N.lookup r with
    | none => exact absurd ((hR.1 r).mp hN) (not_not.mpr hr)
    | some P => obtain ⟨Q, hQ, -⟩ := hR.2 r P hN; exact ⟨Q, hQ⟩)

/-- **Soundness, one official term (handler-free)**: a step of a related network is
matched by a choreography step, or (silent) absorbed.  The side conditions are
`net_soundness`'s: the step's result is typed, and offers in evaluation position have
distinct labels. -/
theorem g_soundness_rel (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N N' : Network.Network}
    {μ : Network.NLabel}
    (hM : GOfficial F D Θ T [] M) (hnh : NoHandle M) (hNF : normalForm F D [] M)
    (hR : GRel F D hWFF hWFD D_n Θ T [] M N)
    (hStep : Network.NetStep (projCEffSigs F) D_n N μ N')
    (hTy : ∀ r P, N'.lookup r = some P →
      TypedN (projCEffSigs F) D_n (Θ \ {r}) [] P (projTy T r) (projEffRow [] r))
    (hNodup : ∀ r P, N.lookup r = some P → Prophecy.OfferNodup P) :
    (μ = .silent ∧ GRel F D hWFF hWFD D_n Θ T [] M N') ∨
    ∃ (μc : Choreo.EvalLabel) (M' : Choreo), μc.toNLabel = μ ∧
      Choreo.ChoreoStep F D [] M μc M' ∧
      GRel F D hWFF hWFD D_n Θ T [] (Choreo.spineRetightAll Θ.toList M') N' := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  obtain ⟨N₁, hV⟩ := hR.projection
  have hCoh := g_selectCoherent hDn hWFFn hM hnh hNF hV
  rcases Prophecy.net_soundness hWFFn hWFDn (hR.toStar hV) hStep hTy hNodup hCoh with
    ⟨rfl, hStar⟩ | ⟨Ñ, hNS, hStar⟩
  · exact Or.inl ⟨rfl, GRel.pre hStar (GRel.ofProjection hV)⟩
  · obtain ⟨μc, M', hlbl, hstep, hrel⟩ := g_soundness hDn hWFFn hM hnh hNF hV hNS
    exact Or.inr ⟨μc, M', hlbl, hstep, GRel.pre hStar hrel⟩

end GSound

end Choreff

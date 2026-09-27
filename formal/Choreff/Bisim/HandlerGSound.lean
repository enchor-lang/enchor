import Choreff.Bisim.GlobalBisim
import Choreff.Bisim.GlobalRet

/-!
# The soundness half with handlers, plain `GRel` (branch `handler-muoffer`)

With the recursive offer `μk.P` an outside observer of a handler never moves on its own:
its projection is `μk.(⟦eff⟧ ⊔ ⟦ret⟧)`, which steps only together with an offer (`muOffer`),
or, when neither clause mentions it, `μk.⊥ ↦ ⊥` (`muBot`).  On a spine-tight official term
the second is impossible (`admin_silent_absurd`: spine tightness keeps a slack observer out of
the handler), and the first cannot meet a selection (`sel_vs_admin`).  So every network step
of the official term's projection is matched by one step of the official term, as in the
handler-free `GlobalSound.lean` — no network-ahead relation (compare the superseded
`HandlerSound.lean`, from which `g_redex_label_h`, `tight_successor_at`, the `com`/`sel` cases
and `sel_vs_admin` are adapted).

A `.parts` step's successor is its *tight* successor (`TightSucc`: an early return lands on a
`let` whose annotation has the absent processes erased), exactly as on the completeness side
(`global_simulation_tight`).
-/

namespace Choreff

open Choreo (ChoreoRed pnChoreo pnVal pnTy EvalCtx AnsCtx TypedC Steppable SpineTight
  pnCHandler HSlack)
open Choreo (Choreo)
open Network (Proc Ty TypedN ProcDef)
open Prophecy (ProphecyProcRedStar)

section GSoundH

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D} {D_n : List ProcDef}

/-- **An outside observer of a tight handler has no silent step.**  Its projection is
`μk. (⟦eff⟧ ⊔ ⟦ret⟧)` (or `⊥`); spine tightness makes it take part in a clause
(`admin_involved`), so the merge is an offer and only `muOffer` (labelled) applies. -/
theorem admin_silent_absurd (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t) {Δ : Choreo}
    {T : Choreo.Ty} {ē : List Effect} {r : PName} {Q X : Proc}
    {FSig : List Network.EffSig} {Dn : List ProcDef}
    (hT : TypedC F D Θ Γ Δ T ē) (hTight : SpineTight r Γ Δ) (hAd : AdminAt Γ r Δ)
    (hQ : ProjChoreo F D hWFF hWFD r Γ Δ Q) (hRed : Network.ProcRed FSig Dn Q .silent X) :
    False := by
  obtain ⟨m, H, rfl, hpar, hm⟩ := hAd
  cases hQ with
  | handle_in _ _ _ _ _ hps _ _ => exact hpar hps
  | handle_bot _ _ _ _ _ => cases hRed
  | handle_handler _ _ _ _ _ _ hpn hh =>
      have hin : r ∈ pnCHandler Γ H := by
        simp only [Finset.mem_union] at hpn; exact hpn.resolve_left hm
      have hinv := admin_involved hWFF hWFD hΓ hT hTight hpar hin
      cases hh with
      | mk _ eff tx tk tr eb rb bodyEff bodyRet merged hEb hRb hMerge =>
      simp only [Choreo.CHandler.contVarTy, Choreo.CHandler.effVarTy, Choreo.CHandler.effBody,
        Choreo.CHandler.retVarTy, Choreo.CHandler.retBody] at hinv
      cases hRed with
      | muBot _ =>
          generalize hB : Network.shiftProc 0 1 bodyRet = B at hMerge
          cases hMerge with
          | merge_bot =>
              have hR : bodyRet = .val .bot := Network.shiftProc_eq_bot_iff.mp hB
              rcases hinv with h | h
              · exact (lem_proj_bot hEb).mp rfl h
              · exact (lem_proj_bot hRb).mp hR h

/-- **`g_redex_label` with handlers.**  As before, except that an offer may come from an
outside observer's recursive offer (`AdminAt`, with the partner in the handler), and the
projection is exposed as a network context around the projection of the redex.  A silent
step is never administrative: spine tightness makes the observer's `μ` an offer. -/
theorem g_redex_label_h (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) {Θ : Choreo.PCtx} {T : Choreo.Ty}
    {M : Choreo} {r : PName} {P X : Proc} {l : Network.PLabel}
    (hT : TypedC F D Θ [] M T []) (hTight : SpineTight r [] M)
    (hNF : normalForm F D [] M) (hQ : ProjChoreo F D hWFF hWFD r [] M P)
    (hStep : Network.ProcStep (projCEffSigs F) D_n P l X) :
    ∃ ctxM ΔM, M = ctxM.fill ΔM ∧ Steppable r [] ctxM ∧
      r ∈ pnChoreo (ctxM.boundVariables ++ []) ΔM ∧
      (∃ (netCtx : Network.EvalCtx) (Qδ : Proc), P = netCtx.fill Qδ ∧
        ProjChoreo F D hWFF hWFD r (ctxM.boundVariables ++ []) ΔM Qδ) ∧
      (∀ q c, l = .sendL q c → ΔM = .app (.com r q) (.val (.const c r))) ∧
      (∀ q c, l = .recvL q c → ∃ m2, ΔM = .app (.com q r) m2 ∧
        ((∃ c', m2 = .val (.const c' q)) ∨ r ∉ pnChoreo (ctxM.boundVariables ++ []) m2)) ∧
      (∀ q l₀, l = .selectL q l₀ → ∃ m, ΔM = .select r q l₀ m) ∧
      (∀ q' l₀, l = .offerL q' l₀ → (∃ m, ΔM = .select q' r l₀ m) ∨
        (∃ p'' m0 m1 m2, ΔM = .ite p'' m0 m1 m2 ∧
          r ∉ pnChoreo (ctxM.boundVariables ++ []) m0 ∧ q' ∈ Choreff.Choreo.pnCore ΔM) ∨
        (AdminAt (ctxM.boundVariables ++ []) r ΔM ∧ q' ∈ Choreff.Choreo.pnCore ΔM)) ∧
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
  have hTightΔ := (SpineTight.fill r ctx [] Δ hTight).2
  obtain ⟨l', δ', hδ⟩ := lem_proj_redex_to_redex hWFF hWFD hΓ' D_n hDn hTΔ
    (by simpa [List.append_nil] using hRedex) hNotNorm hTightΔ Qδ hQδ
  have hStep' : Network.ProcStep (projCEffSigs F) D_n P l' (netCtx.fill δ') := by
    rw [hfill]; exact .step Qδ δ' netCtx l' hδ
  have hSame := (DF.ProcStep.det hWFFn hWFDn hStep hStep' (DF.ProjChoreo.nd hQ).offerNodup).1
  refine ⟨ctx, Δ, rfl, hStp, hrΔ, ⟨netCtx, Qδ, hfill, hQδ⟩, ?_⟩
  by_cases hsil : l = .silent
  · subst hsil
    have : l' = .silent := by cases l' <;> simp [DF.SameAct] at hSame ⊢
    subst this
    obtain ⟨c1, c2, c3, c4, c5⟩ := redex_label (by simpa [List.append_nil] using hRedex) hNotNorm hQδ hδ
    exact ⟨c1, c2, c3, c4, fun h => (c5 h).resolve_right fun hAd =>
      admin_silent_absurd hWFF hWFD hΓ' hTΔ hTightΔ hAd hQδ hδ⟩
  · cases hStep with
    | step R R' ctx'' _ hRedR =>
        have hl'ne : l' ≠ .silent := by
          cases l <;> cases l' <;> simp_all [DF.SameAct]
        obtain ⟨hL1, hNV1⟩ := Prophecy.ProcRed.labelled_leaf hsil hRedR
        obtain ⟨hL2, hNV2⟩ := Prophecy.ProcRed.labelled_leaf hl'ne hδ
        have hR : R = Qδ := Prophecy.EvalCtx.leaf_unique hL1 hL2 hNV1 hNV2 ctx'' hfill
        subst hR
        obtain ⟨c1, c2, c3, c4, -⟩ := redex_label (by simpa [List.append_nil] using hRedex) hNotNorm hQδ hRedR
        exact ⟨c1, c2, c3, c4, fun h => absurd h hsil⟩

/-- **The tight successor of a `.parts` step, with the network step at a chosen
participant.**  `tight_successor`'s τ case, for catch-up: the process whose run is being
consumed is the one that steps. -/
theorem tight_successor_at (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {ctx : EvalCtx} {m m' : Choreo}
    {qs : Finset PName} {p : PName}
    (hM : GOfficial F D Θ T ē (ctx.fill m))
    (hRed : ChoreoRed F D (ctx.boundVariables ++ []) m (.parts qs) m') (hp : p ∈ qs)
    (hStp : Steppable p [] ctx) :
    ∃ Mt, TightSucc (ctx.fill m) (ctx.fill m') Mt ∧ TypedC F D Θ [] Mt T ē ∧
      (∀ r Q, ProjChoreo F D hWFF hWFD r [] (ctx.fill m) Q →
        ∃ Q', ProjChoreo F D hWFF hWFD r [] Mt Q') ∧
      ∀ N₁ N₂, Projection F D hWFF hWFD Θ (ctx.fill m) N₁ → Projection F D hWFF hWFD Θ Mt N₂ →
        ∃ P Y, N₁.lookup p = some P ∧ Network.ProcStep (projCEffSigs F) D_n P .silent Y ∧
          Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
            (fun r => (projTy T r, projEffRow ē r)) (N₁.insert p Y) N₂ := by
  have hps : pnChoreo [] (ctx.fill m) ⊆ Θ := (Choreo.lem_pn_in_pctx hWFF hWFD hM.1).1
  have hStep : Choreo.ChoreoStep F D [] (ctx.fill m) .tau (ctx.fill m') :=
    .tau p qs ctx m m' hRed hp hStp
  have hT' := Choreo.thm_preservation hWFF hWFD (by simp) _ _ _ hM.1 hStep
  have hStpA := hStp.toA (SpineTight.fill p ctx [] m (hM.2 p)).1
  by_cases hRT : RetTightHole (ctx.boundVariables ++ []) m (.parts qs) m'
  · exact ⟨ctx.fill m', Or.inl rfl, hT',
      fun r Q hQ => proj_step_preserves (by simp) hDn.2.1 hM.1 hStep hQ,
      fun N₁ N₂ h1 h2 => projection_completeness_parts_at hDn hWFFn hM.1 hRed hRT hp hStpA
        h1 h2 hps⟩
  · simp only [RetTightHole, not_forall] at hRT
    obtain ⟨hd, m0, rfl, rfl, hCond, hlbl, -⟩ := hRT
    injection hlbl with hq
    subst hq
    have hΓ : ∀ t ∈ ([] : Choreo.TyCtx), Choreo.TyEffNodup t := by simp
    have hHT := Choreo.retEarly_tight_holeTyped hWFF hWFD (G := ctx.boundVariables ++ []) hCond
    have hTt := Choreo.fill_holeTyped hWFF hWFD hΓ ctx hM.1 hHT
    refine ⟨_, Or.inr ⟨ctx, hd, m0, rfl, rfl, rfl⟩, hTt, ?_,
      fun N₁ N₂ h1 h2 => projection_completeness_retEarly hDn hWFFn hM.1 hCond hp hStpA h1 h2 hps⟩
    intro r Q hQ
    obtain ⟨Qh, hQh⟩ := proj_evalCtx_hole ctx hΓ hM.1 hQ
    obtain ⟨Θ', T', ē', -, hTm, hbvNd⟩ := Choreo.lem_effectsToContexts hWFF hWFD hΓ hM.1
    have hΓ' : ∀ t ∈ ctx.boundVariables ++ [], Choreo.TyEffNodup t := by
      intro t ht
      rcases List.mem_append.mp ht with h | h
      exacts [hbvNd t h, by simp at h]
    have hRedE := Choreo.ChoreoRed.retEarly (F := F) (D := D) hd m0 hCond
    obtain ⟨Ql, hQl⟩ := (proj_red_preserves hΓ' hDn.2.1 hTm hRedE hQh).1
    have hTl := Choreo.lem_preservationSmall F D hWFF hWFD hΓ' _ _ _ hTm hRedE
    obtain ⟨Qt, hQt⟩ := proj_letIn_eraseAll_exists hΓ' hTl
      (Choreo.absentOf (ctx.boundVariables ++ []) hd m0)
      (fun q hq => by simpa [Choreo.absentOf] using (List.mem_filter.mp hq).2) hQl
    exact (proj_evalCtx_congr ctx hΓ hM.1 hQ hQt (pn_retEarly_tight_sub _)).1

/-- **A selection cannot meet an administrative offer.**  If `p` is at `select p q l •` and
`q` is at an outside observer's handler that `p` takes part in, while `q` has no part in the
handled body, the two positions are not related by `decomp_shared`: equal (a select is not
a handle), `q` inside the select (blocked), or the select inside the handled body (then `q`
would be in it). -/
theorem sel_vs_admin {ctxP ctxQ : EvalCtx} {m' mH : Choreo} {H : Choreo.CHandler}
    {p q : PName} {l : BrLabel}
    (hEq : ctxP.fill (.select p q l m') = ctxQ.fill (.handle mH H))
    (hStpP : Steppable p [] ctxP) (hStpQ : Steppable q [] ctxQ)
    (hqm : q ∉ pnChoreo (ctxQ.boundVariables ++ []) mH)
    (hpH : p ∈ pnChoreo (ctxQ.boundVariables ++ []) (.handle mH H)) : False := by
  rcases decomp_shared ctxP ctxQ hEq hStpP hStpQ (by simp [pnChoreo]) hpH with
    ⟨rfl, hΔ⟩ | ⟨cc, hcc, hfill, hcomp⟩ | ⟨cc, hcc, hfill, hcomp⟩
  · cases hΔ
  · cases cc with
    | nil => exact hcc rfl
    | frame f rest =>
        cases f <;> simp only [EvalCtx.fill, Choreo.Frame.fill, reduceCtorEq] at hfill
    | ans a rest =>
        cases a <;>
          simp only [EvalCtx.fill, Choreo.AnsCtx.fill, reduceCtorEq,
            Choreo.select.injEq] at hfill
        obtain ⟨rfl, rfl, rfl, -⟩ := hfill
        subst hcomp
        cases Choreo.Steppable.comp_right ctxP hStpQ with
        | ans _ _ _ hb _ => exact hb (by simp [Choreo.AnsCtx.blk])
  · cases cc with
    | nil => exact hcc rfl
    | frame f rest =>
        cases f <;>
          simp only [EvalCtx.fill, Choreo.Frame.fill, reduceCtorEq, Choreo.handle.injEq] at hfill
        obtain ⟨hm, rfl⟩ := hfill
        refine hqm ?_
        have hsub := (Choreo.evalCtx_fill_pn (ctxQ.boundVariables ++ []) rest
          (.select p q l m')).2.2
        rw [hm]
        exact hsub (by simp [pnChoreo])
    | ans a rest =>
        cases a <;> simp only [EvalCtx.fill, Choreo.AnsCtx.fill, reduceCtorEq] at hfill

/-- **Soundness for `com`**: a `com p q` step of the official term's projection is
matched by a `com p q` step of the official term. -/
theorem g_soundness_com_h (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N₁ Ñ : Network.Network} {p q : PName}
    (hM : GOfficial F D Θ T [] M) (hNF : normalForm F D [] M)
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
      obtain ⟨ctxP, ΔP, hMeqP, hStpP, -, -, cs1, -, -, -, -⟩ :=
        g_redex_label_h hDn hWFFn hM.1 (hM.2 p) hNF hQp hPS1
      obtain ⟨ctxQ, ΔQ, hMeqQ, hStpQ, -, -, -, cs2, -, -, -⟩ :=
        g_redex_label_h hDn hWFFn hM.1 (hM.2 q) hNF hQq hPS2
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
theorem g_soundness_sel_h (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N₁ Ñ : Network.Network} {p q : PName}
    {l : BrLabel}
    (hM : GOfficial F D Θ T [] M) (hNF : normalForm F D [] M)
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
      obtain ⟨ctxP, ΔP, hMeqP, hStpP, -, -, -, -, cs1, -, -⟩ :=
        g_redex_label_h hDn hWFFn hM.1 (hM.2 p) hNF hQp hPS1
      obtain ⟨ctxQ, ΔQ, hMeqQ, hStpQ, -, -, -, -, -, cs2, -⟩ :=
        g_redex_label_h hDn hWFFn hM.1 (hM.2 q) hNF hQq hPS2
      obtain ⟨m, hΔP⟩ := cs1 q l rfl
      subst hΔP
      have hEqM : ctxP.fill (.select p q l m) = ctxQ.fill ΔQ := by rw [← hMeqP, ← hMeqQ]
      have cs2' := (cs2 p l rfl).imp_right (fun h => h.resolve_right (by
        rintro ⟨⟨mH, H, rfl, -, hqm⟩, hpH⟩
        exact sel_vs_admin hEqM hStpP hStpQ hqm (Choreff.Choreo.pnCore_sub _ _ hpH)))
      obtain ⟨rfl, rfl⟩ := sel_positions_agree hEqM hStpP hStpQ cs2'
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
theorem g_selectCoherent_h (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N₁ : Network.Network}
    (hM : GOfficial F D Θ T [] M) (hNF : normalForm F D [] M)
    (hV : Projection F D hWFF hWFD Θ M N₁) :
    Prophecy.SelectCoherent (projCEffSigs F) D_n N₁ := by
  intro p q l X Y ctx brs hX hSel hQ
  have hQq := (hV.lookup_some hQ).2
  have hQp := (hV.lookup_some hX).2
  have hne : brs ≠ [] := (Bisim.ProjChoreo.ne hQq).offer_ne rfl
  obtain ⟨⟨l', body⟩, hmem⟩ := List.exists_mem_of_ne_nil brs hne
  have hStepQ : Network.ProcStep (projCEffSigs F) D_n (ctx.fill (.offer p brs)) (.offerL p l')
      (ctx.fill body) := .step _ _ ctx _ (.offer p l' brs body hmem)
  obtain ⟨ctxP, ΔP, hMeqP, hStpP, -, -, -, -, cs1, -, -⟩ :=
    g_redex_label_h hDn hWFFn hM.1 (hM.2 p) hNF hQp hSel
  obtain ⟨m, rfl⟩ := cs1 q l rfl
  obtain ⟨ctxQ, ΔQ, hMeqQ, hStpQ, -, -, -, -, -, cs2, -⟩ :=
    g_redex_label_h hDn hWFFn hM.1 (hM.2 q) hNF hQq hStepQ
  have hEqM : ctxP.fill (.select p q l m) = ctxQ.fill ΔQ := by rw [← hMeqP, ← hMeqQ]
  have cs2' := (cs2 p l' rfl).imp_right (fun h => h.resolve_right (by
    rintro ⟨⟨mH, H, rfl, -, hqm⟩, hpH⟩
    exact sel_vs_admin hEqM hStpP hStpQ hqm (Choreff.Choreo.pnCore_sub _ _ hpH)))
  obtain ⟨-, hΔQ⟩ := sel_positions_agree hEqM hStpP hStpQ cs2'
  rcases cs2' with ⟨m2, hsel⟩ | ⟨p'', m0, m1, m2, hite, -, -⟩
  · rw [hΔQ] at hsel
    simp only [Choreo.select.injEq] at hsel
    obtain ⟨-, -, rfl, -⟩ := hsel
    exact List.mem_map_of_mem hmem
  · rw [hΔQ] at hite; simp at hite


/-- **Soundness for `τ`**: a silent step of the official term's projection is matched by a
`.tau` step of the official term, related at its tight successor. -/
theorem g_soundness_tau_h (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N₁ Ñ : Network.Network}
    (hM : GOfficial F D Θ T [] M) (hNF : normalForm F D [] M)
    (hV : Projection F D hWFF hWFD Θ M N₁)
    (hStep : Network.NetStep (projCEffSigs F) D_n N₁ .silent Ñ) :
    ∃ M' Mt, Choreo.ChoreoStep F D [] M .tau M' ∧ TightSucc M M' Mt ∧
      TypedC F D Θ [] Mt T [] ∧
      GRel F D hWFF hWFD D_n Θ T [] (Choreo.spineRetightAll Θ.toList Mt) Ñ := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  cases hStep with
  | tau r netCtx P P' _ hLk hRed =>
      have hQ := (hV.lookup_some hLk).2
      have hPS : Network.ProcStep (projCEffSigs F) D_n (netCtx.fill P) .silent (netCtx.fill P') :=
        .step P P' netCtx .silent hRed
      obtain ⟨ctxM, ΔM, hMeq, hStp, -, -, -, -, -, -, c5⟩ :=
        g_redex_label_h hDn hWFFn hM.1 (hM.2 r) hNF hQ hPS
      obtain ⟨ps, ΔM', hRedM, hps⟩ := c5 rfl
      subst hMeq
      obtain ⟨Mt, hS, hTt, hProj, hComp⟩ := tight_successor_at hDn hWFFn hM hRedM hps hStp
      obtain ⟨N₂, hV₂⟩ := Projection.exists (M := Mt) Θ (fun s hs => by
        obtain ⟨Ps, hPs⟩ := hV.exists_lookup hs
        exact hProj s Ps (hV.lookup_some hPs).2)
      obtain ⟨P0, Y, hL0, hY, hStar⟩ := hComp N₁ N₂ hV hV₂
      rw [hLk] at hL0
      cases hL0
      have hdet := (DF.ProcStep.det hWFFn hWFDn hPS hY (DF.ProjChoreo.nd hQ).offerNodup).2 rfl
      subst hdet
      refine ⟨ctxM.fill ΔM', Mt, .tau r ps ctxM ΔM ΔM' hRedM hps hStp, hS, hTt, ?_⟩
      exact GRel.retightAll hDn hWFFn hTt (GRel.pre hStar (GRel.ofProjection hV₂))

/-- **Soundness with handlers, official projection**: any step of the official term's
projection is matched by a choreography step, related at its tight successor. -/
theorem g_soundness_h (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N₁ Ñ : Network.Network}
    {μ : Network.NLabel}
    (hM : GOfficial F D Θ T [] M) (hNF : normalForm F D [] M)
    (hV : Projection F D hWFF hWFD Θ M N₁)
    (hStep : Network.NetStep (projCEffSigs F) D_n N₁ μ Ñ) :
    ∃ (μc : Choreo.EvalLabel) (M' Mt : Choreo), μc.toNLabel = μ ∧
      Choreo.ChoreoStep F D [] M μc M' ∧ TightSucc M M' Mt ∧ TypedC F D Θ [] Mt T [] ∧
      GRel F D hWFF hWFD D_n Θ T [] (Choreo.spineRetightAll Θ.toList Mt) Ñ := by
  cases μ with
  | silent =>
      obtain ⟨M', Mt, h1, h2, h3, h4⟩ := g_soundness_tau_h hDn hWFFn hM hNF hV hStep
      exact ⟨.tau, M', Mt, rfl, h1, h2, h3, h4⟩
  | com p q =>
      obtain ⟨M', h1, h2⟩ := g_soundness_com_h hDn hWFFn hM hNF hV hStep
      exact ⟨.com p q, M', M', rfl, h1, Or.inl rfl,
        Choreo.thm_preservation hWFF hWFD (by simp) _ _ _ hM.1 h1, h2⟩
  | sel p q l =>
      obtain ⟨M', h1, h2⟩ := g_soundness_sel_h hDn hWFFn hM hNF hV hStep
      exact ⟨.sel p q l, M', M', rfl, h1, Or.inl rfl,
        Choreo.thm_preservation hWFF hWFD (by simp) _ _ _ hM.1 h1, h2⟩

/-- **Soundness with handlers**: a step of a related network is matched by a choreography
step (related at its tight successor), or, silent, absorbed.  The side conditions are
`net_soundness`'s: the step's result is typed, and offers in evaluation position have
distinct labels. -/
theorem g_soundness_rel_h (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N N' : Network.Network}
    {μ : Network.NLabel}
    (hM : GOfficial F D Θ T [] M) (hNF : normalForm F D [] M)
    (hR : GRel F D hWFF hWFD D_n Θ T [] M N)
    (hStep : Network.NetStep (projCEffSigs F) D_n N μ N')
    (hTy : ∀ r P, N'.lookup r = some P →
      TypedN (projCEffSigs F) D_n (Θ \ {r}) [] P (projTy T r) (projEffRow [] r))
    (hNodup : ∀ r P, N.lookup r = some P → Prophecy.OfferNodup P) :
    (μ = .silent ∧ GRel F D hWFF hWFD D_n Θ T [] M N') ∨
    ∃ (μc : Choreo.EvalLabel) (M' Mt : Choreo), μc.toNLabel = μ ∧
      Choreo.ChoreoStep F D [] M μc M' ∧ TightSucc M M' Mt ∧ TypedC F D Θ [] Mt T [] ∧
      GRel F D hWFF hWFD D_n Θ T [] (Choreo.spineRetightAll Θ.toList Mt) N' := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  obtain ⟨N₁, hV⟩ := hR.projection
  have hCoh := g_selectCoherent_h hDn hWFFn hM hNF hV
  rcases Prophecy.net_soundness hWFFn hWFDn (hR.toStar hV) hStep hTy hNodup hCoh with
    ⟨rfl, hStar⟩ | ⟨Ñ, hNS, hStar⟩
  · exact Or.inl ⟨rfl, GRel.pre hStar (GRel.ofProjection hV)⟩
  · obtain ⟨μc, M', Mt, hlbl, hstep, hS, hTt, hrel⟩ := g_soundness_h hDn hWFFn hM hNF hV hNS
    exact Or.inr ⟨μc, M', Mt, hlbl, hstep, hS, hTt, GRel.pre hStar hrel⟩

end GSoundH

end Choreff

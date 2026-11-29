import Choreff.Bisim.Nodup
import Choreff.Bisim.OfferNe
import Choreff.Bisim.Relation
import Choreff.Network.Determinism
import Choreff.Projection.RedexToRedex
import Choreff.Prophecy.Soundness.Net

/-!
# Projection soundness

With the recursive offer `fix k. &_q{…}` an outside observer of a handler never moves on
its own: its projection is `fix k. (⟦eff⟧ ⊔ ⟦ret⟧)`, which steps only together with an offer
(`fixOffer`), and that offer cannot meet a selection (`sel_vs_admin`).  So every network step
of a choreography's projection is matched by one step of the choreography, with no
network-ahead relation.  That is **projection soundness**, `projection_soundness`;
`weak_bisim_sound` extends it to any related network through `Prophecy.soundness`.

A step's successor is the step's own result: an early return's `let` is already tight
(`stepRetTight_of_typed`).
-/

namespace Choreff

open Choreo (ChoreoRed pnCExp pnVal pnTy EvalCtx AnsCtx TypedC Steppable SpineTight
  pnCHandler HandlerAbsent)
open Choreo (CExp)
open Network (Exp Ty TypedN ProcDef)
open Prophecy (ProphecyProcRedStar)

section ProjSound

variable {𝔽 : List Choreo.CEffSig} {𝔻 : List Choreo.CProcDef} {𝔻n : List ProcDef}

/-- **An outside observer of a handler has no silent step.**  Its projection is the
recursive offer `fix k. (⟦eff⟧ ⊔ ⟦ret⟧)` (or `⊥`), and only `fixOffer` (labelled) moves it. -/
theorem admin_silent_absurd {Γ : Choreo.TyCtx} {Δ : CExp} {r : PName} {Q X : Exp}
    {𝔽n : List Network.EffSig} {𝔻n : List ProcDef} (hAd : AdminAt Γ r Δ)
    (hQ : ProjCExp 𝔽 𝔻 r Γ Δ Q) (hRed : Network.ProcRed 𝔽n 𝔻n Q .ε X) :
    False := by
  obtain ⟨M, H, rfl, hpar, hm⟩ := hAd
  cases hQ with
  | handle_in _ _ _ _ _ hps _ _ => exact hpar hps
  | handle_bot _ _ _ _ _ => cases hRed
  | handle_handler _ _ _ _ _ _ _ hh =>
      -- the observer's recursive offer moves only on an offer
      cases hh with
      | mk => cases hRed

/-- **A step of a projection comes from a redex.**  At a normal form, a step of `r`'s
projection comes from a redex of `M` that `r` takes part in; an offer may also come from an
outside observer's recursive offer (`AdminAt`, with the partner in the handler), and the
projection is exposed as a network context around the projection of the redex.  A silent
step is never administrative: the observer's `fix` moves only on an offer. -/
theorem proj_redex_label (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hWFFn : Network.WFEffSigs (projCEffSigs 𝔽)) {Θ : Choreo.PCtx} {T : Choreo.Ty}
    {M : CExp} {r : PName} {P X : Exp} {a : Network.Action}
    (hT : TypedC 𝔽 𝔻 Θ [] M T ∅) (hNF : NormalForm 𝔽 𝔻 [] M) (hQ : ProjCExp 𝔽 𝔻 r [] M P)
    (hStep : Network.ProcStep (projCEffSigs 𝔽) 𝔻n P a X) :
    ∃ ℰM ΔM, M = ℰM.fill ΔM ∧ Steppable r [] ℰM ∧
      r ∈ pnCExp (ℰM.boundVariables ++ []) ΔM ∧
      (∃ (ℰn : Network.EvalCtx) (Qδ : Exp), P = ℰn.fill Qδ ∧
        ProjCExp 𝔽 𝔻 r (ℰM.boundVariables ++ []) ΔM Qδ) ∧
      (∀ q c, a = .send q c → ΔM = .app (.com r q) (.val (.const c r))) ∧
      (∀ q c, a = .recv q c → ∃ M₂, ΔM = .app (.com q r) M₂ ∧
        ((∃ c', M₂ = .val (.const c' q)) ∨ r ∉ pnCExp (ℰM.boundVariables ++ []) M₂)) ∧
      (∀ q l₀, a = .select q l₀ → ∃ m, ΔM = .select r q l₀ m) ∧
      (∀ q' l₀, a = .offer q' l₀ → (∃ m, ΔM = .select q' r l₀ m) ∨
        (∃ p'' M₀ M₁ M₂, ΔM = .ite p'' M₀ M₁ M₂ ∧
          r ∉ pnCExp (ℰM.boundVariables ++ []) M₀ ∧ q' ∈ Choreff.Choreo.pnCore ΔM) ∨
        (AdminAt (ℰM.boundVariables ++ []) r ΔM ∧ q' ∈ Choreff.Choreo.pnCore ΔM)) ∧
      (a = .ε → ∃ ps ΔM', ChoreoRed 𝔽 𝔻 (ℰM.boundVariables ++ []) ΔM (.parts ps) ΔM' ∧
        r ∈ ps) := by
  have hWFDn := proj_wfProcDefs hWFF hWFD hDn
  have hTight := hT.spineTight hWFF hWFD r
  have hr : r ∈ pnCExp [] M := by
    by_contra hc
    exact (Prophecy.ProcStep.source_not_isVal hStep) (by
      rw [(ProjCExp.eq_bot_iff hQ).mpr hc]; simp [Prophecy.IsVal])
  rcases Choreo.TypedC.next_step 𝔽 𝔻 hWFF hWFD Θ M T r hT hr hTight with
    ⟨ℰ, Δ, hStp, hRedex, rfl⟩ | ⟨𝒜s, V, hStps, hStack⟩
  swap
  · subst hStack
    exact absurd (proj_ansStack_isVal r 𝒜s hStps hQ) (Prophecy.ProcStep.source_not_isVal hStep)
  have hNotNorm : ¬∃ m, ChoreoRed 𝔽 𝔻 (ℰ.boundVariables ++ []) Δ .ε m := by
    simpa [List.append_nil] using hNF ℰ Δ rfl
  have hΓ : Choreo.WFTyCtx [] := by simp
  obtain ⟨Θ', T', ē', -, hTΔ, hbv⟩ := Choreo.TypedC.decompose_fill hWFF hWFD hΓ hT
  have hΓ' : Choreo.WFTyCtx (ℰ.boundVariables ++ []) :=
    Choreo.WFTyCtx.append hbv Choreo.WFTyCtx.nil
  obtain ⟨Qδ, hQδ⟩ := proj_evalCtx_hole hWFF hWFD ℰ hΓ hT hQ
  have hrΔ : r ∈ pnCExp (ℰ.boundVariables ++ []) Δ := by
    simpa [List.append_nil] using
      hRedex.mem_pn (by simpa [List.append_nil] using hNotNorm)
  obtain ⟨ℰn, -, hCtx⟩ := proj_evalCtx hWFF hWFD (projCEffSigs 𝔽) 𝔻n hWFDn hΓ hT
    hStp hQ
  obtain ⟨nf, hnf, hIn, -⟩ := hCtx Δ P Θ T ∅ hT hQ
  have hfill : P = ℰn.fill nf := by
    have := hIn hrΔ
    rwa [Network.ClosedExp.of_typed_nil
      (by simpa [projCtx] using proj_type_preservation 𝔽 𝔻 hWFF hWFD hΓ 𝔻n hDn hT r P hQ)
      0 ℰ.depth] at this
  rw [ProjCExp.inj_eq hnf hQδ] at hfill
  obtain ⟨a', δ', hδ⟩ := proj_redex_to_redex hWFF hWFD hΓ' 𝔻n hDn hTΔ
    (by simpa [List.append_nil] using hRedex) hNotNorm Qδ hQδ
  have hStep' : Network.ProcStep (projCEffSigs 𝔽) 𝔻n P a' (ℰn.fill δ') := by
    rw [hfill]; exact .step Qδ δ' ℰn a' hδ
  have hSame := (Network.ProcStep.det hWFFn hWFDn hStep hStep' (Bisim.ProjCExp.nd hQ).offerNodup).1
  refine ⟨ℰ, Δ, rfl, hStp, hrΔ, ⟨ℰn, Qδ, hfill, hQδ⟩, ?_⟩
  by_cases hsil : a = .ε
  · subst hsil
    have : a' = .ε := by cases a' <;> simp [Network.SameAct] at hSame ⊢
    subst this
    obtain ⟨c1, c2, c3, c4, c5⟩ := redex_label (by simpa [List.append_nil] using hRedex) hNotNorm hQδ hδ
    exact ⟨c1, c2, c3, c4, fun h => (c5 h).resolve_right fun hAd =>
      admin_silent_absurd hAd hQδ hδ⟩
  · cases hStep with
    | step R R' ℰ'' _ hRedR =>
        have hl'ne : a' ≠ .ε := by
          cases a <;> cases a' <;> simp_all [Network.SameAct]
        obtain ⟨hL1, hNV1⟩ := Prophecy.ProcRed.labelled_leaf hsil hRedR
        obtain ⟨hL2, hNV2⟩ := Prophecy.ProcRed.labelled_leaf hl'ne hδ
        have hR : R = Qδ := Prophecy.EvalCtx.leaf_unique hL1 hL2 hNV1 hNV2 ℰ'' hfill
        subst hR
        obtain ⟨c1, c2, c3, c4, -⟩ := redex_label (by simpa [List.append_nil] using hRedex) hNotNorm hQδ hRedR
        exact ⟨c1, c2, c3, c4, fun h => absurd h hsil⟩

/-- **The successor of a `.parts` step, with the network step at a chosen participant**,
for catch-up: the process whose run is being consumed is the one that steps. -/
theorem successor_at (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hWFFn : Network.WFEffSigs (projCEffSigs 𝔽))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : EffSet} {ℰ : EvalCtx} {M M' : CExp}
    {qs : Finset PName} {p : PName}
    (hM : Choreo.TypedC 𝔽 𝔻 Θ [] (ℰ.fill M) T ē)
    (hRed : ChoreoRed 𝔽 𝔻 (ℰ.boundVariables ++ []) M (.parts qs) M') (hp : p ∈ qs)
    (hStp : Steppable p [] ℰ) :
    TypedC 𝔽 𝔻 Θ [] (ℰ.fill M') T ē ∧
      (∀ r Q, ProjCExp 𝔽 𝔻 r [] (ℰ.fill M) Q →
        ∃ Q', ProjCExp 𝔽 𝔻 r [] (ℰ.fill M') Q') ∧
      ∀ 𝒩₁ 𝒩₂, Projection 𝔽 𝔻 (ℰ.fill M) 𝒩₁ →
        Projection 𝔽 𝔻 (ℰ.fill M') 𝒩₂ →
        ∃ Y, Network.ProcStep (projCEffSigs 𝔽) 𝔻n (𝒩₁ p) .ε Y ∧
          Prophecy.NetProphecyStar (projCEffSigs 𝔽) 𝔻n (fun r => Θ \ {r})
            (fun r => (projTy T r, projEffSet ē r)) (Function.update 𝒩₁ p Y) 𝒩₂ := by
  have hStep : Choreo.ChoreoStep 𝔽 𝔻 [] (ℰ.fill M) .tau (ℰ.fill M') :=
    .tau p qs ℰ M M' hRed hp hStp
  have hT' := Choreo.ChoreoStep.preservation hWFF hWFD (by simp) _ _ _ hM hStep
  have hStpA := hStp
  exact ⟨hT', fun r Q hQ => proj_step_preserves hWFF hWFD (by simp) hDn.2.1 hM hStep hQ,
    fun 𝒩₁ 𝒩₂ h1 h2 => projection_completeness_parts_at hWFF hWFD hDn hWFFn hM hRed
      (stepRetTight_of_typed (M' := ℰ.fill M') hWFF hWFD hM ℰ M M' _ rfl rfl) hp hStpA
      h1 h2⟩

/-- **A selection cannot meet an administrative offer.**  If `p` is at `select p q l •` and
`q` is at an outside observer's handler that `p` takes part in, while `q` has no part in the
handled body, the two positions are not related by `decomp_shared`: equal (a select is not
a handle), `q` inside the select (blocked), or the select inside the handled body (then `q`
would be in it). -/
theorem sel_vs_admin {ℰP ℰQ : EvalCtx} {M' mH : CExp} {H : Choreo.CHandler}
    {p q : PName} {l : BrLabel}
    (hEq : ℰP.fill (.select p q l M') = ℰQ.fill (.handle mH H))
    (hStpP : Steppable p [] ℰP) (hStpQ : Steppable q [] ℰQ)
    (hqm : q ∉ pnCExp (ℰQ.boundVariables ++ []) mH)
    (hpH : p ∈ pnCExp (ℰQ.boundVariables ++ []) (.handle mH H)) : False := by
  rcases decomp_shared ℰP ℰQ hEq hStpP hStpQ (by simp [pnCExp]) hpH with
    ⟨rfl, hΔ⟩ | ⟨cc, hcc, hfill, hcomp⟩ | ⟨cc, hcc, hfill, hcomp⟩
  · cases hΔ
  · cases cc with
    | nil => exact hcc rfl
    | frame ℱ rest =>
        cases ℱ <;> simp only [EvalCtx.fill, Choreo.Frame.fill, reduceCtorEq] at hfill
    | ans 𝒜 rest =>
        cases 𝒜 <;>
          simp only [EvalCtx.fill, Choreo.AnsCtx.fill, reduceCtorEq,
            CExp.select.injEq] at hfill
        obtain ⟨rfl, rfl, rfl, -⟩ := hfill
        subst hcomp
        cases Choreo.Steppable.comp_right ℰP hStpQ with
        | ans _ _ _ hb _ => exact hb (by simp [Choreo.AnsCtx.pn])
  · cases cc with
    | nil => exact hcc rfl
    | frame ℱ rest =>
        cases ℱ <;>
          simp only [EvalCtx.fill, Choreo.Frame.fill, reduceCtorEq, CExp.handle.injEq] at hfill
        obtain ⟨hm, rfl⟩ := hfill
        refine hqm ?_
        have hsub := (Choreo.evalCtx_fill_pn (ℰQ.boundVariables ++ []) rest
          (.select p q l M')).2.2
        rw [hm]
        exact hsub (by simp [pnCExp])
    | ans 𝒜 rest =>
        cases 𝒜 <;> simp only [EvalCtx.fill, Choreo.AnsCtx.fill, reduceCtorEq] at hfill

/-- **Projection soundness for `com`**: a `com p q` step of the choreography's projection is
matched by a `com p q` step of the choreography. -/
theorem projection_soundness_com (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hWFFn : Network.WFEffSigs (projCEffSigs 𝔽))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : CExp} {𝒩₁ Ñ : Network.Network} {p q : PName}
    (hM : Choreo.TypedC 𝔽 𝔻 Θ [] M T ∅) (hNF : NormalForm 𝔽 𝔻 [] M)
    (hProj : Projection 𝔽 𝔻 M 𝒩₁)
    (hStep : Network.NetStep (projCEffSigs 𝔽) 𝔻n 𝒩₁ (.com p q) Ñ) :
    ∃ M', Choreo.ChoreoStep 𝔽 𝔻 [] M (.com p q) M' ∧
      ProjRel 𝔽 𝔻 𝔻n Θ T ∅ M' Ñ := by
  have hWFDn := proj_wfProcDefs hWFF hWFD hDn
  cases hStep with
  | com p q ℰ₁ ℰ₂ P1 P1' P2 P2' _ c h1 h2 hRed1 hRed2 =>
      have hQp : ProjCExp 𝔽 𝔻 p [] M (ℰ₁.fill P1) := h1 ▸ hProj p
      have hQq : ProjCExp 𝔽 𝔻 q [] M (ℰ₂.fill P2) := h2 ▸ hProj q
      have hPS1 : Network.ProcStep (projCEffSigs 𝔽) 𝔻n (ℰ₁.fill P1) (.send q c)
          (ℰ₁.fill P1') := .step _ _ _ _ hRed1
      have hPS2 : Network.ProcStep (projCEffSigs 𝔽) 𝔻n (ℰ₂.fill P2) (.recv p c)
          (ℰ₂.fill P2') := .step _ _ _ _ hRed2
      obtain ⟨ℰP, ΔP, hMeqP, hStpP, -, -, cs1, -, -, -, -⟩ :=
        proj_redex_label hWFF hWFD hDn hWFFn hM hNF hQp hPS1
      obtain ⟨ℰQ, ΔQ, hMeqQ, hStpQ, -, -, -, cs2, -, -, -⟩ :=
        proj_redex_label hWFF hWFD hDn hWFFn hM hNF hQq hPS2
      have hΔP := cs1 q c rfl
      obtain ⟨M₂, hΔQ, hdisj⟩ := cs2 p c rfl
      subst hΔP
      subst hΔQ
      have hEqM : ℰP.fill (.app (.com p q) (.val (.const c p)))
          = ℰQ.fill (.app (.com p q) M₂) := by rw [← hMeqP, ← hMeqQ]
      have hmain : ℰP = ℰQ ∧ M₂ = .val (.const c p) := by
        rcases decomp_shared ℰP ℰQ hEqM hStpP hStpQ
            (by simp [pnCExp, pnVal]) (by simp [pnCExp, pnVal]) with
          ⟨rfl, hΔ⟩ | ⟨cc, hcc, hfill, hcomp⟩ | ⟨cc, hcc, hfill, hcomp⟩
        · simp only [CExp.app.injEq] at hΔ
          exact ⟨rfl, hΔ.2.symm⟩
        · exfalso
          cases cc with
          | nil => exact hcc rfl
          | frame ℱ rest =>
              cases ℱ <;> simp only [EvalCtx.fill, Choreo.Frame.fill, CExp.app.injEq,
                reduceCtorEq] at hfill
              obtain ⟨-, hval⟩ := hfill
              obtain ⟨-, hΔ⟩ := EvalCtx.fill_val hval.symm
              cases hΔ
          | ans 𝒜 rest =>
              cases 𝒜 <;> simp only [EvalCtx.fill, Choreo.AnsCtx.fill, reduceCtorEq] at hfill
        · exfalso
          cases cc with
          | nil => exact hcc rfl
          | frame ℱ rest =>
              cases ℱ <;> simp only [EvalCtx.fill, Choreo.Frame.fill, CExp.app.injEq,
                reduceCtorEq] at hfill
              obtain ⟨-, hm2⟩ := hfill
              subst hm2
              rcases hdisj with ⟨c', hval⟩ | hnot
              · obtain ⟨-, hΔ⟩ := EvalCtx.fill_val hval
                cases hΔ
              · refine hnot ?_
                have hsub := (Choreo.evalCtx_fill_pn (ℰQ.boundVariables ++ []) rest
                  (.app (.com p q) (.val (.const c p)))).2.2
                exact hsub (by simp [pnCExp, pnVal])
          | ans 𝒜 rest =>
              cases 𝒜 <;> simp only [EvalCtx.fill, Choreo.AnsCtx.fill, reduceCtorEq] at hfill
      obtain ⟨rfl, rfl⟩ := hmain
      subst hMeqP
      have hRedM : ChoreoRed 𝔽 𝔻 (ℰP.boundVariables ++ []) (.app (.com p q) (.val (.const c p)))
          (.com p q) (.val (.const c q)) := .com p q c
      refine ⟨ℰP.fill (.val (.const c q)), .com p q ℰP _ _ hRedM hStpP hStpQ, fun s => ?_⟩
      by_cases hsq : s = q
      · subst hsq
        rw [Function.update_self]
        obtain ⟨Y', Q'', hY', hQ'', hc⟩ := proj_step_active hWFF hWFD (a' := .recv p c) hDn hWFFn hM hRedM
          hStpQ (by simp [pnCExp, pnVal])
          (fun _ _ hQa hQb => ⟨_, .step _ _ [] _ ((proj_com_redex hQa hQb).2.1 rfl), .refl⟩) hQq
        have hdet := (Network.ProcStep.det hWFFn hWFDn hPS2 hY' (Bisim.ProjCExp.nd hQq).offerNodup).2 rfl
        exact ⟨Q'', hQ'', hdet ▸ hc⟩
      · rw [Function.update_of_ne hsq]
        by_cases hsp : s = p
        · subst hsp
          rw [Function.update_self]
          obtain ⟨Y', Q'', hY', hQ'', hc⟩ := proj_step_active hWFF hWFD (a' := .send q c) hDn hWFFn hM hRedM
            hStpP (by simp [pnCExp, pnVal])
            (fun _ _ hQa hQb => ⟨_, .step _ _ [] _ ((proj_com_redex hQa hQb).1 rfl).2, .refl⟩) hQp
          have hdet := (Network.ProcStep.det hWFFn hWFDn hPS1 hY'
            (Bisim.ProjCExp.nd hQp).offerNodup).2 rfl
          exact ⟨Q'', hQ'', hdet ▸ hc⟩
        · rw [Function.update_of_ne hsp]
          exact proj_step_passive hWFF hWFD hDn hWFFn hM hRedM
            (fun _ {_ _ _ _ _} _ _ hQa hQb => by
              rw [(proj_com_redex (𝔻n := 𝔻n) hQa hQb).2.2 hsp hsq])
            (hProj s)


/-- **Projection soundness for `sel`**: a `sel p q l` step of the choreography's projection is
matched by a `sel p q l` step of the choreography. -/
theorem projection_soundness_sel (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hWFFn : Network.WFEffSigs (projCEffSigs 𝔽))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : CExp} {𝒩₁ Ñ : Network.Network} {p q : PName}
    {l : BrLabel}
    (hM : Choreo.TypedC 𝔽 𝔻 Θ [] M T ∅) (hNF : NormalForm 𝔽 𝔻 [] M)
    (hProj : Projection 𝔽 𝔻 M 𝒩₁)
    (hStep : Network.NetStep (projCEffSigs 𝔽) 𝔻n 𝒩₁ (.select p q l) Ñ) :
    ∃ M', Choreo.ChoreoStep 𝔽 𝔻 [] M (.select p q l) M' ∧
      ProjRel 𝔽 𝔻 𝔻n Θ T ∅ M' Ñ := by
  have hWFDn := proj_wfProcDefs hWFF hWFD hDn
  cases hStep with
  | select p q ℰ₁ ℰ₂ P1 P1' P2 P2' _ l h1 h2 hRed1 hRed2 =>
      have hQp : ProjCExp 𝔽 𝔻 p [] M (ℰ₁.fill P1) := h1 ▸ hProj p
      have hQq : ProjCExp 𝔽 𝔻 q [] M (ℰ₂.fill P2) := h2 ▸ hProj q
      have hPS1 : Network.ProcStep (projCEffSigs 𝔽) 𝔻n (ℰ₁.fill P1) (.select q l)
          (ℰ₁.fill P1') := .step _ _ _ _ hRed1
      have hPS2 : Network.ProcStep (projCEffSigs 𝔽) 𝔻n (ℰ₂.fill P2) (.offer p l)
          (ℰ₂.fill P2') := .step _ _ _ _ hRed2
      obtain ⟨ℰP, ΔP, hMeqP, hStpP, -, -, -, -, cs1, -, -⟩ :=
        proj_redex_label hWFF hWFD hDn hWFFn hM hNF hQp hPS1
      obtain ⟨ℰQ, ΔQ, hMeqQ, hStpQ, -, -, -, -, -, cs2, -⟩ :=
        proj_redex_label hWFF hWFD hDn hWFFn hM hNF hQq hPS2
      obtain ⟨m, hΔP⟩ := cs1 q l rfl
      subst hΔP
      have hEqM : ℰP.fill (.select p q l m) = ℰQ.fill ΔQ := by rw [← hMeqP, ← hMeqQ]
      have cs2' := (cs2 p l rfl).imp_right (fun h => h.resolve_right (by
        rintro ⟨⟨mH, H, rfl, -, hqm⟩, hpH⟩
        exact sel_vs_admin hEqM hStpP hStpQ hqm (Choreff.Choreo.pnCore_sub _ _ hpH)))
      obtain ⟨rfl, rfl⟩ := sel_positions_agree hEqM hStpP hStpQ cs2'
      subst hMeqP
      have hRedM : ChoreoRed 𝔽 𝔻 (ℰP.boundVariables ++ []) (.select p q l m) (.select p q l) m :=
        .select p q l m
      refine ⟨ℰP.fill m, .sel p q l ℰP _ _ hRedM hStpP hStpQ, fun s => ?_⟩
      by_cases hsq : s = q
      · subst hsq
        rw [Function.update_self]
        obtain ⟨Y', Q'', hY', hQ'', hc⟩ := proj_step_active hWFF hWFD (a' := .offer p l) hDn hWFFn hM hRedM
          hStpQ (by simp [pnCExp])
          (fun _ _ hQa hQb => ⟨_, .step _ _ [] _ ((proj_sel_redex hQa hQb).2.1 rfl), .refl⟩) hQq
        have hdet := (Network.ProcStep.det hWFFn hWFDn hPS2 hY' (Bisim.ProjCExp.nd hQq).offerNodup).2 rfl
        exact ⟨Q'', hQ'', hdet ▸ hc⟩
      · rw [Function.update_of_ne hsq]
        by_cases hsp : s = p
        · subst hsp
          rw [Function.update_self]
          obtain ⟨Y', Q'', hY', hQ'', hc⟩ := proj_step_active hWFF hWFD (a' := .select q l) hDn hWFFn hM hRedM
            hStpP (by simp [pnCExp])
            (fun _ _ hQa hQb => ⟨_, .step _ _ [] _ ((proj_sel_redex hQa hQb).1 rfl).2, .refl⟩) hQp
          have hdet := (Network.ProcStep.det hWFFn hWFDn hPS1 hY'
            (Bisim.ProjCExp.nd hQp).offerNodup).2 rfl
          exact ⟨Q'', hQ'', hdet ▸ hc⟩
        · rw [Function.update_of_ne hsp]
          exact proj_step_passive hWFF hWFD hDn hWFFn hM hRedM
            (fun _ {_ _ _ _ _} _ _ hQa hQb => by
              rw [(proj_sel_redex (𝔻n := 𝔻n) hQa hQb).2.2 hsp hsq])
            (hProj s)


/-- The projection of the choreography is `SelectCoherent` (`net_soundness`'s
premise): the selecting and the offering process agree on the redex. -/
theorem proj_selectCoherent (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hWFFn : Network.WFEffSigs (projCEffSigs 𝔽))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : CExp} {𝒩₁ : Network.Network}
    (hM : Choreo.TypedC 𝔽 𝔻 Θ [] M T ∅) (hNF : NormalForm 𝔽 𝔻 [] M)
    (hProj : Projection 𝔽 𝔻 M 𝒩₁) :
    Prophecy.SelectCoherent (projCEffSigs 𝔽) 𝔻n 𝒩₁ := by
  intro p q l Y ℰ brs hSel hQ
  have hQq : ProjCExp 𝔽 𝔻 q [] M (ℰ.fill (.offer p brs)) := hQ ▸ hProj q
  have hQp := hProj p
  have hne : brs ≠ [] := (Bisim.ProjCExp.ne hQq).offer_ne rfl
  obtain ⟨⟨l', body⟩, hmem⟩ := List.exists_mem_of_ne_nil brs hne
  have hStepQ : Network.ProcStep (projCEffSigs 𝔽) 𝔻n (ℰ.fill (.offer p brs)) (.offer p l')
      (ℰ.fill body) := .step _ _ ℰ _ (.offer p l' brs body hmem)
  obtain ⟨ℰP, ΔP, hMeqP, hStpP, -, -, -, -, cs1, -, -⟩ :=
    proj_redex_label hWFF hWFD hDn hWFFn hM hNF hQp hSel
  obtain ⟨m, rfl⟩ := cs1 q l rfl
  obtain ⟨ℰQ, ΔQ, hMeqQ, hStpQ, -, -, -, -, -, cs2, -⟩ :=
    proj_redex_label hWFF hWFD hDn hWFFn hM hNF hQq hStepQ
  have hEqM : ℰP.fill (.select p q l m) = ℰQ.fill ΔQ := by rw [← hMeqP, ← hMeqQ]
  have cs2' := (cs2 p l' rfl).imp_right (fun h => h.resolve_right (by
    rintro ⟨⟨mH, H, rfl, -, hqm⟩, hpH⟩
    exact sel_vs_admin hEqM hStpP hStpQ hqm (Choreff.Choreo.pnCore_sub _ _ hpH)))
  obtain ⟨-, hΔQ⟩ := sel_positions_agree hEqM hStpP hStpQ cs2'
  rcases cs2' with ⟨M₂, hsel⟩ | ⟨p'', M₀, M₁, M₂, hite, -, -⟩
  · rw [hΔQ] at hsel
    simp only [CExp.select.injEq] at hsel
    obtain ⟨-, -, rfl, -⟩ := hsel
    exact List.mem_map_of_mem hmem
  · rw [hΔQ] at hite; simp at hite


/-- **Projection soundness for `τ`**: a silent step of the choreography's projection is matched by a
`.tau` step of the choreography, related at its successor. -/
theorem projection_soundness_tau (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hWFFn : Network.WFEffSigs (projCEffSigs 𝔽))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : CExp} {𝒩₁ Ñ : Network.Network}
    (hM : Choreo.TypedC 𝔽 𝔻 Θ [] M T ∅) (hNF : NormalForm 𝔽 𝔻 [] M)
    (hProj : Projection 𝔽 𝔻 M 𝒩₁)
    (hStep : Network.NetStep (projCEffSigs 𝔽) 𝔻n 𝒩₁ .tau Ñ) :
    ∃ M', Choreo.ChoreoStep 𝔽 𝔻 [] M .tau M' ∧ ProjRel 𝔽 𝔻 𝔻n Θ T ∅ M' Ñ := by
  have hWFDn := proj_wfProcDefs hWFF hWFD hDn
  cases hStep with
  | tau r ℰn P P' _ hLk hRed =>
      have hQ : ProjCExp 𝔽 𝔻 r [] M (ℰn.fill P) := hLk ▸ hProj r
      have hPS : Network.ProcStep (projCEffSigs 𝔽) 𝔻n (ℰn.fill P) .ε (ℰn.fill P') :=
        .step P P' ℰn .ε hRed
      obtain ⟨ℰM, ΔM, hMeq, hStp, -, -, -, -, -, -, c5⟩ :=
        proj_redex_label hWFF hWFD hDn hWFFn hM hNF hQ hPS
      obtain ⟨ps, ΔM', hRedM, hps⟩ := c5 rfl
      subst hMeq
      obtain ⟨-, hSucc, hComp⟩ := successor_at hWFF hWFD hDn hWFFn hM hRedM hps hStp
      obtain ⟨𝒩₂, hProj₂⟩ := Projection.exists (M := ℰM.fill ΔM') (fun s => hSucc s _ (hProj s))
      obtain ⟨Y, hY, hStar⟩ := hComp 𝒩₁ 𝒩₂ hProj hProj₂
      rw [hLk] at hY
      have hdet := (Network.ProcStep.det hWFFn hWFDn hPS hY (Bisim.ProjCExp.nd hQ).offerNodup).2 rfl
      subst hdet
      exact ⟨ℰM.fill ΔM', .tau r ps ℰM ΔM ΔM' hRedM hps hStp,
        ProjRel.pre hStar (ProjRel.ofProjection hProj₂)⟩

/-- **Projection Theorem, soundness** (Theorem 6).  If `⟦M⟧ →μ 𝒩'` for a typed,
closed `M` in normal form, then `M →μ M'` with `𝒩' ⇝* ⟦M'⟧` pointwise (`ProjRel`).

The `⇝*` is needed: an early handler return at a participant with no part left in the
body is matched by `retEarly`, which peels the `handle` into a `let` for every participant;
those still in the body catch up by `handleRet`.  The normal-form hypothesis is discharged
downstream by normalization and `Prophecy.soundness` (`weak_bisim_sound`). -/
theorem projection_soundness (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hWFFn : Network.WFEffSigs (projCEffSigs 𝔽))
    {Θ : Choreo.PCtx} {τ : Choreo.Ty} {M : CExp} {𝒩₁ Ñ : Network.Network}
    {μ : Observable}
    (hM : Choreo.TypedC 𝔽 𝔻 Θ [] M τ ∅) (hNF : NormalForm 𝔽 𝔻 [] M)
    (hProj : Projection 𝔽 𝔻 M 𝒩₁)
    (hStep : Network.NetStep (projCEffSigs 𝔽) 𝔻n 𝒩₁ μ Ñ) :
    ∃ M' : CExp,
      Choreo.ChoreoStep 𝔽 𝔻 [] M μ M' ∧ ProjRel 𝔽 𝔻 𝔻n Θ τ ∅ M' Ñ := by
  cases μ with
  | tau =>
      obtain ⟨M', h1, h2⟩ := projection_soundness_tau hWFF hWFD hDn hWFFn hM hNF hProj hStep
      exact ⟨M', h1, h2⟩
  | com p q =>
      obtain ⟨M', h1, h2⟩ := projection_soundness_com hWFF hWFD hDn hWFFn hM hNF hProj hStep
      exact ⟨M', h1, h2⟩
  | select p q l =>
      obtain ⟨M', h1, h2⟩ := projection_soundness_sel hWFF hWFD hDn hWFFn hM hNF hProj hStep
      exact ⟨M', h1, h2⟩

end ProjSound

end Choreff

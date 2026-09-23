import Choreff.Bisim.Simulation
import Choreff.Steps
import Choreff.DF.Determinism

/-!
# Towards the soundness half (handler-free)

A network step of a network of *views* must be matched by a choreography step.
This file builds the pieces:

* `normalForm_of_same`, `redexAt_transport`: normal forms and redexes are
  shape-invariant, so they move between the official term and any view.
* `proj_ansStack_isVal`: a stack of answering contexts around a value projects to
  a network value at every process the stack does not mention — such a process is
  stuck, so an active process really has a redex (`view_activity`).
-/

namespace Choreff

open Choreo (Choreo ChoreoRed pnChoreo pnVal pnTy Same NoHandle TightC eraseCtx eraseAnnV
  EvalCtx AnsCtx TypedC Steppable)
open Network (Proc Ty TypedN ProcDef)
open Prophecy (ProphecyProcRedStar)

section Sound

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D} {D_n : List ProcDef}

/-- Normal forms are shape-invariant in the handler-free fragment: the `commute`
side condition only ever looks at `handle` frames. -/
theorem normalForm_of_same {M V : Choreo} (hnh : NoHandle M) (hs : Same M V)
    (h : normalForm F D [] M) : normalForm F D [] V := by
  intro ctx Δ hV ⟨Δ', hRed⟩
  subst hV
  obtain ⟨ctx', Δ₀, hM, he, hsΔ⟩ := Choreo.Same.decomp ctx (V := M) hs.symm
  obtain ⟨lbl', Δ₀', hR', -, hl⟩ := Choreo.red_transport (Γ' := ctx'.boundVariables ++ [])
    hRed (Choreo.NoHandle.fill ctx (hnh.of_same hs)).1 hsΔ
  have : lbl' = .norm := by
    rcases hl with h' | ⟨_, _, _, _, _, _, -, -, h3, -⟩
    · exact h'
    · cases h3
  subst this
  exact h ctx' Δ₀ hM ⟨Δ₀', hR'⟩

/-- A redex is a redex in every view. -/
theorem redexAt_transport {Γ Γ' : Choreo.TyCtx} {r : PName} {Δ Δ' : Choreo}
    (hs : Same Δ Δ') (hnh : NoHandle Δ) (ht : TightC r Γ Δ) (ht' : TightC r Γ' Δ')
    (ha : Choreo.CtxAgree r Γ Γ') (h : redexAt F D Γ r Δ) : redexAt F D Γ' r Δ' := by
  cases h with
  | norm _ Δ₂ hRed =>
      obtain ⟨lbl', Δ₂', hR', -, hl⟩ := Choreo.red_transport (Γ' := Γ') hRed hnh hs
      have : lbl' = .norm := by
        rcases hl with h' | ⟨_, _, _, _, _, _, -, -, h3, -⟩
        · exact h'
        · cases h3
      subst this
      exact .norm _ _ hR'
  | step _ Δ₂ lbl hRed hp =>
      obtain ⟨lbl', Δ₂', hR', -, hl⟩ := Choreo.red_transport (Γ' := Γ') hRed hnh hs
      rcases hl with rfl | ⟨t, v, m₀, t', v', m₀', rfl, rfl, h3, rfl, hev⟩
      · exact .step _ _ _ hR' hp
      · refine .step _ _ _ hR' ?_
        cases h3
        simp only [pnLbl] at hp ⊢
        exact (Choreo.tightV_pn_iff r v v' hev ht.2.1 ht'.2.1 ha).mp hp
  | ite p' m m1 m2 hp =>
      rcases Δ' with _ | _ | _ | ⟨p'', m', m1', m2'⟩ | _ | _ | _ | _ <;>
        simp [Same, Choreo.eraseAnn] at hs
      obtain ⟨rfl, h0, h1, h2⟩ := hs
      refine .ite p' m' m1' m2' ?_
      simp only [Finset.mem_sdiff, Finset.mem_union] at hp ⊢
      simp only [TightC] at ht ht'
      refine ⟨?_, ?_⟩
      · rcases hp.1 with h | h
        · exact Or.inl ((Choreo.tight_pn_iff r m1 m1' h1 ht.2.1 ht'.2.1 ha).mp h)
        · exact Or.inr ((Choreo.tight_pn_iff r m2 m2' h2 ht.2.2 ht'.2.2 ha).mp h)
      · exact fun hc => hp.2 ((Choreo.tight_pn_iff r m m' h0 ht.1 ht'.1 ha).mpr hc)
  | handle => simp [NoHandle] at hnh
  | app_com_recv q m2 hp =>
      rcases Δ' with _ | ⟨v', m2'⟩ | _ | _ | _ | _ | _ | _ <;> simp [Same, Choreo.eraseAnn] at hs
      obtain ⟨hv, hm⟩ := hs
      cases v' <;> simp [Choreo.eraseAnnV] at hv
      obtain ⟨rfl, rfl⟩ := hv
      exact .app_com_recv _ _ (fun hc =>
        hp ((Choreo.tight_pn_iff r m2 m2' hm ht.2 ht'.2 ha).mpr hc))

theorem isVal_of_shift {P : Proc} {c d : Nat} (h : Prophecy.IsVal (Network.shiftProc c d P)) :
    Prophecy.IsVal P := by
  cases P <;> simp [Network.shiftProc, Prophecy.IsVal] at h ⊢

/-- A stack of answering contexts that does not mention `r`, around a value,
projects to a network value: `r` is stuck there. -/
theorem proj_ansStack_isVal (r : PName) : ∀ (as : List AnsCtx) {Γ : Choreo.TyCtx}
    {v : Choreo.Val} {P : Proc}, AnsCtxsOK r Γ as →
    ProjChoreo F D hWFF hWFD r Γ (as.foldr (fun a acc => a.fill acc) (.val v)) P →
    Prophecy.IsVal P
  | [], Γ, v, P, _, hP => by
      cases hP with
      | val => simp [Prophecy.IsVal]
  | a :: rest, Γ, v, P, hOK, hP => by
      cases a with
      | letA t m =>
          simp only [AnsCtx.fill, List.foldr_cons] at hP
          simp only [AnsCtxsOK, AnsCtx.pn, AnsCtx.binders, List.singleton_append,
            Finset.mem_union, not_or] at hOK
          cases hP with
          | letIn_in _ _ _ _ _ _ hp _ _ => exact absurd hp (by simp [hOK.1.1, hOK.1.2])
          | letIn_obs _ _ _ _ _ _ h2 =>
              exact isVal_of_shift (proj_ansStack_isVal r rest hOK.2 h2)
      | selA q q' l =>
          simp only [AnsCtx.fill, List.foldr_cons] at hP
          simp only [AnsCtxsOK, AnsCtx.pn, AnsCtx.binders, List.nil_append,
            Finset.mem_insert, Finset.mem_singleton, not_or] at hOK
          cases hP with
          | select_sender _ _ _ _ _ _ h => exact absurd rfl hOK.1.1
          | select_receiver _ _ _ _ _ _ h => exact absurd rfl hOK.1.2
          | select_obs _ _ _ _ _ _ _ _ h => exact proj_ansStack_isVal r rest hOK.2 h

/-- An active process really has a redex: in the view, and (by transport) in the
official term, at corresponding positions. -/
theorem view_activity {Θ : Choreo.PCtx} {T : Choreo.Ty} {M V : Choreo} {r : PName}
    {P X : Proc} {l : Network.PLabel}
    (hM : Official F D Θ T [] M) (hNF : normalForm F D [] M)
    (hv : IsView F D r Θ T [] M V) (hQ : ProjChoreo F D hWFF hWFD r [] V P)
    (hStep : Network.ProcStep (projCEffSigs F) D_n P l X) :
    ∃ ctxV ΔV ctxM ΔM, V = ctxV.fill ΔV ∧ M = ctxM.fill ΔM ∧
      eraseCtx ctxM = eraseCtx ctxV ∧ Same ΔV ΔM ∧
      Steppable r [] ctxV ∧ Steppable r [] ctxM ∧
      redexAt F D ctxV.boundVariables r ΔV ∧ redexAt F D ctxM.boundVariables r ΔM ∧
      Choreo.CtxAgree r (ctxV.boundVariables ++ []) (ctxM.boundVariables ++ []) := by
  have hr : r ∈ pnChoreo [] V := by
    by_contra hc
    exact (Prophecy.ProcStep.source_not_isVal hStep) (by
      rw [(lem_proj_bot hQ).mpr hc]; simp [Prophecy.IsVal])
  rcases lem_chorNextStep F D hWFF hWFD Θ V T r hv.typed hr hv.tight with
    ⟨ctxV, ΔV, hStp, hRedex, rfl⟩ | ⟨as, v, hOK, hStack⟩
  · obtain ⟨ctxM, ΔM, hMf, he, hsΔ⟩ := Choreo.Same.decomp ctxV hv.same
    obtain ⟨hStpM, hAg⟩ := Choreo.steppable_transport r ctxV ctxM he hv.tight
      (by rw [← hMf]; exact hM.2.2 r) (Choreo.CtxAgree.refl r []) hStp
    refine ⟨ctxV, ΔV, ctxM, ΔM, rfl, hMf, he, hsΔ, hStp, hStpM, hRedex, ?_, hAg⟩
    have htV := (Choreo.TightC.fill r ctxV [] ΔV hv.tight).2
    have htM := (Choreo.TightC.fill r ctxM [] ΔM (by rw [← hMf]; exact hM.2.2 r)).2
    simp only [List.append_nil] at htV htM hAg
    exact redexAt_transport hsΔ (Choreo.NoHandle.fill ctxV hv.nh).1 htV htM hAg hRedex
  · subst hStack
    exact absurd (proj_ansStack_isVal r as hOK hQ) (Prophecy.ProcStep.source_not_isVal hStep)

end Sound

end Choreff

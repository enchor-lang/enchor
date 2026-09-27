import Choreff.Bisim.Simulation
import Choreff.Steps
import Choreff.DF.Determinism
import Choreff.DF.Nodup
import Choreff.Bisim.OfferNe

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

open Choreo (ChoreoRed pnChoreo pnVal pnTy Same NoHandle TightC eraseCtx eraseAnnV
  EvalCtx AnsCtx TypedC Steppable)
open Choreo (Choreo)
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
  rcases lem_chorNextStep F D hWFF hWFD Θ V T r hv.typed hr (hv.tight.toSpine hv.nh) with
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

-- ─── comparing two decompositions of the same term ──────────────────────────

theorem Choreo.Frame.fill_inj {f1 f2 : Choreo.Frame} {X Y : Choreo}
    (h : f1.fill X = f2.fill Y) : f1 = f2 ∧ X = Y := by
  cases f1 <;> cases f2 <;> simp_all [Choreo.Frame.fill]

theorem Choreo.AnsCtx.fill_inj {a1 a2 : AnsCtx} {X Y : Choreo}
    (h : a1.fill X = a2.fill Y) : a1 = a2 ∧ X = Y := by
  cases a1 <;> cases a2 <;> simp_all [AnsCtx.fill]

/-- A frame and an answering context can only meet at a `let`: the frame's hole is
the bound term, the answering context's hole is the body. -/
theorem Choreo.frame_ans_fill {f : Choreo.Frame} {a : AnsCtx} {X Y : Choreo}
    (h : f.fill X = a.fill Y) : ∃ t, f = .letL t Y ∧ a = .letA t X := by
  cases f <;> cases a <;> simp only [Choreo.Frame.fill, AnsCtx.fill, reduceCtorEq,
    Choreo.letIn.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨_, rfl, rfl⟩

/-- Two steppable decompositions of the same choreography, each of whose redexes
mentions the *other* decomposition's process, sit at the same position or one
inside the other.  The only way two evaluation positions diverge is a `let`
(bound term vs. body), and there the answering context blocks the process whose
redex lies in the bound term. -/
theorem decomp_shared : ∀ (ctx1 ctx2 : EvalCtx) {Γ : Choreo.TyCtx} {Δ1 Δ2 : Choreo}
    {p q : PName}, ctx1.fill Δ1 = ctx2.fill Δ2 → Steppable p Γ ctx1 → Steppable q Γ ctx2 →
    q ∈ pnChoreo (ctx1.boundVariables ++ Γ) Δ1 → p ∈ pnChoreo (ctx2.boundVariables ++ Γ) Δ2 →
    (ctx1 = ctx2 ∧ Δ1 = Δ2) ∨ (∃ c : EvalCtx, c ≠ .nil ∧ Δ1 = c.fill Δ2 ∧ ctx2 = ctx1.comp c) ∨
      (∃ c : EvalCtx, c ≠ .nil ∧ Δ2 = c.fill Δ1 ∧ ctx1 = ctx2.comp c)
  | .nil, ctx2, _, _, _, _, _, hEq, _, _, _, _ => by
      cases ctx2 with
      | nil => exact Or.inl ⟨rfl, by simpa [EvalCtx.fill] using hEq⟩
      | frame f rest =>
          exact Or.inr (Or.inl ⟨.frame f rest, by simp, by simpa [EvalCtx.fill] using hEq, rfl⟩)
      | ans a rest =>
          exact Or.inr (Or.inl ⟨.ans a rest, by simp, by simpa [EvalCtx.fill] using hEq, rfl⟩)
  | .frame f rest, .nil, _, _, _, _, _, hEq, _, _, _, _ =>
      Or.inr (Or.inr ⟨.frame f rest, by simp, by simpa [EvalCtx.fill] using hEq.symm, rfl⟩)
  | .ans a rest, .nil, _, _, _, _, _, hEq, _, _, _, _ =>
      Or.inr (Or.inr ⟨.ans a rest, by simp, by simpa [EvalCtx.fill] using hEq.symm, rfl⟩)
  | .frame f1 rest1, .frame f2 rest2, Γ, Δ1, Δ2, p, q, hEq, hs1, hs2, hq1, hp2 => by
      obtain ⟨rfl, hEq'⟩ := Choreo.Frame.fill_inj (by simpa [EvalCtx.fill] using hEq)
      cases hs1 with | frame _ _ _ hs1 =>
      cases hs2 with | frame _ _ _ hs2 =>
      rcases decomp_shared rest1 rest2 hEq' hs1 hs2
          (by simpa [EvalCtx.boundVariables] using hq1)
          (by simpa [EvalCtx.boundVariables] using hp2) with
        ⟨rfl, rfl⟩ | ⟨c, hc, hf, hcomp⟩ | ⟨c, hc, hf, hcomp⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨c, hc, hf, by simp [EvalCtx.comp, hcomp]⟩)
      · exact Or.inr (Or.inr ⟨c, hc, hf, by simp [EvalCtx.comp, hcomp]⟩)
  | .ans a1 rest1, .ans a2 rest2, Γ, Δ1, Δ2, p, q, hEq, hs1, hs2, hq1, hp2 => by
      obtain ⟨rfl, hEq'⟩ := Choreo.AnsCtx.fill_inj (by simpa [EvalCtx.fill] using hEq)
      cases hs1 with | ans _ _ _ hb1 hs1 =>
      cases hs2 with | ans _ _ _ hb2 hs2 =>
      have hbv : ∀ (rest : EvalCtx) (Δ : Choreo),
          pnChoreo ((EvalCtx.ans a1 rest).boundVariables ++ Γ) Δ
            = pnChoreo (rest.boundVariables ++ (a1.binders ++ Γ)) Δ := by
        intro rest Δ
        cases a1 <;> simp [EvalCtx.boundVariables, AnsCtx.binders]
      rw [hbv rest1 Δ1] at hq1
      rw [hbv rest2 Δ2] at hp2
      rcases decomp_shared rest1 rest2 hEq' hs1 hs2 hq1 hp2 with
        ⟨rfl, rfl⟩ | ⟨c, hc, hf, hcomp⟩ | ⟨c, hc, hf, hcomp⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨c, hc, hf, by simp [EvalCtx.comp, hcomp]⟩)
      · exact Or.inr (Or.inr ⟨c, hc, hf, by simp [EvalCtx.comp, hcomp]⟩)
  | .frame f1 rest1, .ans a2 rest2, Γ, Δ1, Δ2, p, q, hEq, hs1, hs2, hq1, hp2 => by
      exfalso
      obtain ⟨t, rfl, rfl⟩ := Choreo.frame_ans_fill (by simpa [EvalCtx.fill] using hEq)
      cases hs2 with | ans _ _ _ hb2 _ =>
      refine hb2 ?_
      simp only [AnsCtx.blk]
      exact (Choreo.evalCtx_fill_pn Γ rest1 Δ1).2.2
        (by simpa [EvalCtx.boundVariables] using hq1)
  | .ans a1 rest1, .frame f2 rest2, Γ, Δ1, Δ2, p, q, hEq, hs1, hs2, hq1, hp2 => by
      exfalso
      obtain ⟨t, rfl, rfl⟩ := Choreo.frame_ans_fill (by simpa [EvalCtx.fill] using hEq.symm)
      cases hs1 with | ans _ _ _ hb1 _ =>
      refine hb1 ?_
      simp only [AnsCtx.blk]
      exact (Choreo.evalCtx_fill_pn Γ rest2 Δ2).2.2
        (by simpa [EvalCtx.boundVariables] using hp2)

-- ─── the partner of an offer really occurs in the choreography ──────────────

namespace Choreo

-- Participants that occur *syntactically*, ignoring type annotations.
mutual
  def pnCoreV : Val → Finset PName
    | .var _      => ∅
    | .lam _ b    => pnCore b
    | .com p q    => {p, q}
    | .const _ p  => {p}

  def pnCore : Choreo → Finset PName
    | .val v           => pnCoreV v
    | .app v m         => pnCoreV v ∪ pnCore m
    | .letIn _ m1 m2   => pnCore m1 ∪ pnCore m2
    | .ite p m m1 m2   => {p} ∪ pnCore m ∪ pnCore m1 ∪ pnCore m2
    | .select p q _ m  => {p, q} ∪ pnCore m
    | .handle m h      => pnCore m ∪ pnCoreH h
    | .raise eff v     => pnEff eff ∪ pnCoreV v
    | .call _ ps       => ps.toFinset

  def pnCoreH : CHandler → Finset PName
    | .mk eff _ _ be _ br => pnEff eff ∪ pnCore be ∪ pnCore br
end

mutual
  theorem pnCoreV_sub : ∀ (V : Val) (Γ : TyCtx), pnCoreV V ⊆ pnVal Γ V
    | .var _, _ => by simp [pnCoreV]
    | .lam t b, Γ => by
        simp only [pnCoreV, pnVal]
        exact fun x hx => Finset.mem_union_right _ (pnCore_sub b (t :: Γ) hx)
    | .com _ _, _ => by simp [pnCoreV, pnVal]
    | .const _ _, _ => by simp [pnCoreV, pnVal]

  theorem pnCore_sub : ∀ (M : Choreo) (Γ : TyCtx), pnCore M ⊆ pnChoreo Γ M
    | .val v, Γ => by simp only [pnCore, pnChoreo]; exact pnCoreV_sub v Γ
    | .app v m, Γ => by
        intro x hx
        simp only [pnCore, Finset.mem_union] at hx
        simp only [pnChoreo, Finset.mem_union]
        rcases hx with h | h
        exacts [Or.inl (pnCoreV_sub v Γ h), Or.inr (pnCore_sub m Γ h)]
    | .letIn t m1 m2, Γ => by
        intro x hx
        simp only [pnCore, Finset.mem_union] at hx
        simp only [pnChoreo, Finset.mem_union]
        rcases hx with h | h
        exacts [Or.inl (Or.inr (pnCore_sub m1 Γ h)), Or.inr (pnCore_sub m2 (t :: Γ) h)]
    | .ite p m m1 m2, Γ => by
        intro x hx
        simp only [pnCore, Finset.mem_union] at hx
        simp only [pnChoreo, Finset.mem_union]
        rcases hx with ((h | h) | h) | h
        exacts [Or.inl (Or.inl (Or.inl h)), Or.inl (Or.inl (Or.inr (pnCore_sub m Γ h))),
          Or.inl (Or.inr (pnCore_sub m1 Γ h)), Or.inr (pnCore_sub m2 Γ h)]
    | .select p q l m, Γ => by
        intro x hx
        simp only [pnCore, Finset.mem_union] at hx
        simp only [pnChoreo, Finset.mem_union]
        rcases hx with h | h
        exacts [Or.inl h, Or.inr (pnCore_sub m Γ h)]
    | .handle m h, Γ => by
        intro x hx
        simp only [pnCore, Finset.mem_union] at hx
        simp only [pnChoreo, Finset.mem_union]
        rcases hx with h' | h'
        exacts [Or.inl (pnCore_sub m Γ h'), Or.inr (pnCoreH_sub h Γ h')]
    | .raise eff v, Γ => by
        intro x hx
        simp only [pnCore, Finset.mem_union] at hx
        simp only [pnChoreo, Finset.mem_union]
        rcases hx with h | h
        exacts [Or.inl h, Or.inr (pnCoreV_sub v Γ h)]
    | .call f ps, Γ => by simp [pnCore, pnChoreo]

  theorem pnCoreH_sub : ∀ (h : CHandler) (Γ : TyCtx), pnCoreH h ⊆ pnCHandler Γ h
    | .mk eff tx tk be tr br, Γ => by
        intro x hx
        simp only [pnCoreH, Finset.mem_union] at hx
        simp only [pnCHandler, Finset.mem_union]
        rcases hx with (h | h) | h
        exacts [Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))),
          Or.inl (Or.inl (Or.inr (pnCore_sub be (tk :: tx :: Γ) h))),
          Or.inr (pnCore_sub br (tr :: Γ) h)]
end

mutual
  theorem pnCoreV_eraseAnn : ∀ (V : Val), pnCoreV (eraseAnnV V) = pnCoreV V
    | .var _ => rfl
    | .lam _ b => by simp only [eraseAnnV, pnCoreV]; exact pnCore_eraseAnn b
    | .com _ _ => rfl
    | .const _ _ => rfl

  theorem pnCore_eraseAnn : ∀ (M : Choreo), pnCore (eraseAnn M) = pnCore M
    | .val v => by simp only [eraseAnn, pnCore]; exact pnCoreV_eraseAnn v
    | .app v m => by simp only [eraseAnn, pnCore, pnCoreV_eraseAnn, pnCore_eraseAnn]
    | .letIn _ m1 m2 => by simp only [eraseAnn, pnCore, pnCore_eraseAnn]
    | .ite _ m m1 m2 => by simp only [eraseAnn, pnCore, pnCore_eraseAnn]
    | .select _ _ _ m => by simp only [eraseAnn, pnCore, pnCore_eraseAnn]
    | .handle m h => by simp only [eraseAnn, pnCore, pnCore_eraseAnn, pnCoreH_eraseAnn]
    | .raise _ v => by simp only [eraseAnn, pnCore, pnCoreV_eraseAnn]
    | .call _ _ => rfl

  theorem pnCoreH_eraseAnn : ∀ (h : CHandler), pnCoreH (eraseAnnH h) = pnCoreH h
    | .mk _ _ _ be _ br => by simp only [eraseAnnH, pnCoreH, pnCore_eraseAnn]
end

theorem pnCore_same {M M' : Choreo} (h : Same M M') : pnCore M = pnCore M' := by
  rw [← pnCore_eraseAnn M, ← pnCore_eraseAnn M', h]

end Choreo

/-- The partner of an `offer` in a projection is a participant of the choreography. -/
theorem proj_offer_partner {r : PName} : ∀ {Γ : Choreo.TyCtx} {M : Choreo} {P : Proc}
    {q' : PName} {brs : List (BrLabel × Proc)},
    ProjChoreo F D hWFF hWFD r Γ M P → P = .offer q' brs → q' ∈ Choreff.Choreo.pnCore M
  | _, _, _, _, _, .val _ _ _ _, h => by cases h
  | _, _, _, _, _, .app_in _ _ _ _ _ _ _ _, h => by cases h
  | _, _, _, _, _, .app_bot _ _ _ _ _ _ _ _, h => by cases h
  | _, _, _, _, _, .letIn_in _ _ _ _ _ _ _ _ _, h => by cases h
  | _, _, _, q', brs, .letIn_obs _ _ _ _ _ _ h2, h => by
      subst h
      have := proj_offer_partner h2 (q' := q') (brs := Network.shiftBrs 0 1 brs) rfl
      simp only [Choreff.Choreo.pnCore, Finset.mem_union]
      exact Or.inr this
  | _, _, _, _, _, .ite_owner _ _ _ _ _ _ _ _ _ _, h => by cases h
  | _, _, _, _, _, .ite_obs_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, h => by cases h
  | _, _, _, q', _, .ite_obs_out _ _ _ _ _ _ _ _ _ _ h1 _ hMerge, h => by
      subst h
      cases hMerge with
      | merge_offer bs1 bs2 =>
          have := proj_offer_partner h1 (q' := q') (brs := bs1) rfl
          simp only [Choreff.Choreo.pnCore, Finset.mem_union]
          exact Or.inl (Or.inr this)
  | _, _, _, _, _, .select_sender _ _ _ _ _ _ _, h => by cases h
  | _, _, _, _, _, .select_receiver _ _ _ _ _ _ _, h => by
      cases h
      simp [Choreff.Choreo.pnCore]
  | _, _, _, _, _, .select_obs _ _ _ _ _ _ _ _ hM, h => by
      have := proj_offer_partner hM h
      simp only [Choreff.Choreo.pnCore, Finset.mem_union]
      exact Or.inr this
  | _, _, _, _, _, .handle_in _ _ _ _ _ _ _ _, h => by cases h
  | _, _, _, _, _, .handle_handler _ _ _ _ _ _ _ hh, h => by cases hh; cases h
  | _, _, _, _, _, .handle_bot _ _ _ _ _, h => by cases h
  | _, _, _, _, _, .raise_in _ _ _ _ _ _ _, h => by cases h
  | _, _, _, _, _, .raise_bot _ _ _ _ _, h => by cases h
  | _, _, _, _, _, .call_in _ _ _ _ _, h => by cases h
  | _, _, _, _, _, .call_bot _ _ _ _, h => by cases h

-- ─── what a redex's projection can do ───────────────────────────────────────

/-- `r` sees a handler it observes from outside (not a parameter) and has no part in the
handled body: its projection `(fix …) ⊥` may unroll at once, with no choreography step
to match — an *administrative* step (branch `handler-tight`). -/
def AdminAt (Γ : Choreo.TyCtx) (r : PName) (Δ : Choreo) : Prop :=
  ∃ m H, Δ = .handle m H ∧ r ∉ H.eff.params ∧ r ∉ pnChoreo Γ m

theorem ProcRed.handle_silent {A X : Proc} {h : Network.Handler} {l : Network.PLabel}
    (hR : Network.ProcRed (projCEffSigs F) D_n (.handle A h) l X) : l = .silent := by
  cases hR <;> rfl

theorem ProcRed.fix_silent {tf t : Network.Ty} {B A X : Proc} {l : Network.PLabel}
    (hR : Network.ProcRed (projCEffSigs F) D_n (.app (.val (.fix tf t B)) A) l X) :
    l = .silent := by
  cases hR <;> rfl

/-- The label of a network step of a projected redex determines the redex.  A silent step
is a `.parts` step at `r`, or an administrative step (`AdminAt`). -/
theorem redex_label {Γ : Choreo.TyCtx} {r : PName} {Δ : Choreo} {Q Q₀ : Proc}
    {l : Network.PLabel}
    (hRedex : redexAt F D Γ r Δ) (hNotNorm : ¬∃ M, ChoreoRed F D Γ Δ .norm M)
    (hQ : ProjChoreo F D hWFF hWFD r Γ Δ Q)
    (hRed : Network.ProcRed (projCEffSigs F) D_n Q l Q₀) :
    (∀ q c, l = .sendL q c → Δ = .app (.com r q) (.val (.const c r))) ∧
    (∀ q c, l = .recvL q c → ∃ m2, Δ = .app (.com q r) m2 ∧
      ((∃ c', m2 = .val (.const c' q)) ∨ r ∉ pnChoreo Γ m2)) ∧
    (∀ q l₀, l = .selectL q l₀ → ∃ m, Δ = .select r q l₀ m) ∧
    (∀ q' l₀, l = .offerL q' l₀ → (∃ m, Δ = .select q' r l₀ m) ∨
      (∃ p'' m0 m1 m2, Δ = .ite p'' m0 m1 m2 ∧ r ∉ pnChoreo Γ m0 ∧
        q' ∈ Choreff.Choreo.pnCore Δ) ∨
      (AdminAt Γ r Δ ∧ q' ∈ Choreff.Choreo.pnCore Δ)) ∧
    (l = .silent → (∃ ps Δ', ChoreoRed F D Γ Δ (.parts ps) Δ' ∧ r ∈ ps) ∨ AdminAt Γ r Δ) := by
  -- a handler redex at a parameter: the projection is a `handle`, whose steps are silent
  have handleCase : ∀ {m : Choreo} {h : Choreo.CHandler} {ps : Finset PName} {Δ' : Choreo},
      Δ = .handle m h → r ∈ h.eff.params → ChoreoRed F D Γ Δ (.parts ps) Δ' → r ∈ ps →
      (∀ q c, l = .sendL q c → Δ = .app (.com r q) (.val (.const c r))) ∧
      (∀ q c, l = .recvL q c → ∃ m2, Δ = .app (.com q r) m2 ∧
        ((∃ c', m2 = .val (.const c' q)) ∨ r ∉ pnChoreo Γ m2)) ∧
      (∀ q l₀, l = .selectL q l₀ → ∃ m, Δ = .select r q l₀ m) ∧
      (∀ q' l₀, l = .offerL q' l₀ → (∃ m, Δ = .select q' r l₀ m) ∨
        (∃ p'' m0 m1 m2, Δ = .ite p'' m0 m1 m2 ∧ r ∉ pnChoreo Γ m0 ∧
          q' ∈ Choreff.Choreo.pnCore Δ) ∨
      (AdminAt Γ r Δ ∧ q' ∈ Choreff.Choreo.pnCore Δ)) ∧
      (l = .silent → (∃ ps Δ', ChoreoRed F D Γ Δ (.parts ps) Δ' ∧ r ∈ ps) ∨ AdminAt Γ r Δ) := by
    intro m h ps Δ' hΔ hpar hR hps
    subst hΔ
    have hsil : l = .silent := by
      cases hQ with
      | handle_in _ _ _ _ _ _ _ _ => exact ProcRed.handle_silent hRed
      | handle_handler _ _ _ _ hn _ _ _ => exact absurd hpar hn
      | handle_bot _ _ _ hn _ => exact absurd hpar hn
    subst hsil
    exact ⟨(by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩),
      fun _ => Or.inl ⟨ps, Δ', hR, hps⟩⟩
  cases hRedex with
  | norm _ Δ' h => exact absurd ⟨Δ', h⟩ hNotNorm
  | step _ Δ' lbl hRedC hp =>
      have hOrig := hRedC
      cases hRedC with
      | com p q c =>
          simp only [pnLbl, Finset.mem_insert, Finset.mem_singleton] at hp
          cases hQ with
          | app_in _ _ _ _ _ _ h1 h2 =>
              cases h1 with
              | com_send _ _ hne =>
                  cases h2 with
                  | val _ _ _ hv =>
                      cases hv with
                      | const_in =>
                          cases hRed
                          exact ⟨(by rintro _ _ ⟨⟩; rfl), (by rintro _ _ ⟨⟩),
                            (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro ⟨⟩)⟩
                      | const_bot _ _ _ hne2 => exact absurd rfl hne2
              | com_recv _ _ hne =>
                  cases h2 with
                  | val _ _ _ hv =>
                      cases hv with
                      | const_in => exact absurd rfl hne
                      | const_bot _ _ _ _ =>
                          cases hRed
                          exact ⟨(by rintro _ _ ⟨⟩),
                            (by rintro _ _ ⟨⟩; exact ⟨_, rfl, Or.inl ⟨_, rfl⟩⟩),
                            (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro ⟨⟩)⟩
              | com_bot _ _ _ hq hr =>
                  rcases hp with rfl | rfl
                  exacts [absurd rfl hq, absurd rfl hr]
          | app_bot _ _ _ _ _ hpn _ _ =>
              exact absurd (by simp only [pnChoreo, pnVal, Finset.mem_union,
                Finset.mem_insert, Finset.mem_singleton]; tauto) hpn
      | select p q l₀ m =>
          simp only [pnLbl, Finset.mem_insert, Finset.mem_singleton] at hp
          cases hQ with
          | select_sender _ _ _ _ _ hne h =>
              cases hRed
              exact ⟨(by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩),
                (by rintro _ _ ⟨⟩; exact ⟨_, rfl⟩), (by rintro _ _ ⟨⟩), (by rintro ⟨⟩)⟩
          | select_receiver _ _ _ _ _ hne h =>
              cases hRed with
              | offer _ _ _ _ hmem =>
                  simp only [List.mem_singleton, Prod.mk.injEq] at hmem
                  obtain ⟨rfl, -⟩ := hmem
                  exact ⟨(by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩),
                    (by rintro _ _ ⟨⟩; exact Or.inl ⟨_, rfl⟩), (by rintro ⟨⟩)⟩
          | select_obs _ _ _ _ _ _ hq hr h =>
              rcases hp with rfl | rfl
              exacts [absurd rfl hq, absurd rfl hr]
      | app ty body m' => exact absurd ⟨_, .app ty body m'⟩ hNotNorm
      | commute f a m hCond => exact absurd ⟨_, .commute f a m hCond⟩ hNotNorm
      | letVal ty v m =>
          have hsil : l = .silent ∧ r ∈ pnVal Γ v := by
            simp only [pnLbl] at hp
            cases hQ with
            | letIn_in _ _ _ _ _ _ _ h1 h2 =>
                cases h1 with
                | val _ _ _ _ => cases hRed; exact ⟨rfl, hp⟩
            | letIn_obs _ _ _ _ _ hpn _ =>
                exact absurd (Or.inr (by simpa [pnChoreo] using hp)) hpn
          obtain ⟨rfl, hv⟩ := hsil
          exact ⟨(by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩),
            fun _ => Or.inl ⟨_, _, hOrig, by simpa [pnLbl] using hp⟩⟩
      | ifTrue p mt me =>
          simp only [pnLbl, Finset.mem_singleton] at hp
          subst hp
          have : l = .silent := by
            cases hQ with
            | ite_owner _ _ _ _ _ _ _ h0 _ _ =>
                cases h0 with
                | val _ _ _ hv =>
                    cases hv with
                    | const_in => cases hRed; rfl
                    | const_bot _ _ _ hne => exact absurd rfl hne
            | ite_obs_in _ _ _ _ _ _ _ _ _ _ hne _ _ _ _ => exact absurd rfl hne
            | ite_obs_out _ _ _ _ _ _ _ _ _ hne _ _ _ => exact absurd rfl hne
          subst this
          exact ⟨(by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩),
            fun _ => Or.inl ⟨_, _, hOrig, by simpa [pnLbl] using hp⟩⟩
      | ifFalse p mt me =>
          simp only [pnLbl, Finset.mem_singleton] at hp
          subst hp
          have : l = .silent := by
            cases hQ with
            | ite_owner _ _ _ _ _ _ _ h0 _ _ =>
                cases h0 with
                | val _ _ _ hv =>
                    cases hv with
                    | const_in => cases hRed; rfl
                    | const_bot _ _ _ hne => exact absurd rfl hne
            | ite_obs_in _ _ _ _ _ _ _ _ _ _ hne _ _ _ _ => exact absurd rfl hne
            | ite_obs_out _ _ _ _ _ _ _ _ _ hne _ _ _ => exact absurd rfl hne
          subst this
          exact ⟨(by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩),
            fun _ => Or.inl ⟨_, _, hOrig, by simpa [pnLbl] using hp⟩⟩
      | def_ f ps qs t ē body hmem hlen hnd =>
          have : l = .silent := by
            cases hQ with
            | call_in _ _ _ _ _ => cases hRed; rfl
            | call_bot _ _ _ hfind =>
                exact absurd hRed (by intro h; cases h)
          subst this
          exact ⟨(by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩),
            fun _ => Or.inl ⟨_, _, hOrig, by simpa [pnLbl] using hp⟩⟩
      | handle sig ctx h v _ _ _ =>
          exact handleCase rfl (by simpa [pnLbl] using hp) hOrig hp
      | return_ h v =>
          exact handleCase rfl (by simpa [pnLbl] using hp) hOrig hp
      | retEarly h m _ =>
          have hp' := hp
          simp only [pnLbl, Finset.mem_sdiff, List.mem_toFinset] at hp'
          exact handleCase rfl hp'.1 hOrig hp
  | ite p' m m1 m2 hp =>
      simp only [Finset.mem_sdiff, Finset.mem_union] at hp
      have : ∃ q l₀ brs, l = .offerL q l₀ ∧ Q = .offer q brs := by
        cases hQ with
        | ite_owner _ _ _ _ _ _ _ h0 h1 h2 =>
            rw [(lem_proj_bot h0).mpr hp.2] at hRed
            cases hRed
        | ite_obs_in _ _ _ _ _ _ _ _ hpM _ _ _ _ _ _ => exact absurd hpM hp.2
        | ite_obs_out _ _ _ _ _ _ _ _ _ _ _ _ hMerge =>
            cases hMerge with
            | merge_bot => exact absurd hRed (by intro h; cases h)
            | merge_offer _ _ _ _ _ _ => cases hRed; exact ⟨_, _, _, rfl, rfl⟩
      obtain ⟨q, l₀, brs, hoff, hQoff⟩ := this
      subst hoff
      refine ⟨(by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), ?_, (by rintro ⟨⟩)⟩
      rintro q'' l'' ⟨⟩
      exact Or.inr (Or.inl ⟨p', m, m1, m2, rfl, hp.2, proj_offer_partner hQ hQoff⟩)
  | handle m H hp =>
      simp only [Finset.mem_sdiff] at hp
      by_cases hpar : r ∈ H.eff.params
      · -- a parameter with no part in the body: `retEarly`
        have hCond : ¬ (H.eff.params.toFinset ⊆ pnChoreo Γ m) :=
          fun hs => hp.2 (hs (List.mem_toFinset.mpr hpar))
        exact handleCase rfl hpar (.retEarly H m hCond)
          (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hpar, hp.2⟩)
      · -- an outside observer: its recursive offer moves on its own (`muBot`) or on an
        -- offer (`muOffer`) from a partner in one of the clauses, neither matched by this
        -- redex (branch `handler-muoffer`)
        cases hQ with
        | handle_in _ _ _ _ _ hps _ _ => exact absurd hps hpar
        | handle_bot _ _ _ _ hn =>
            exact absurd (Finset.mem_union.mpr (Or.inr hp.1)) hn
        | handle_handler _ _ _ _ _ _ _ hh =>
            cases hh with
            | mk _ eff tx tk tr eb rb bodyEff bodyRet merged hEb hRb hMerge =>
            have hAd : AdminAt Γ r (.handle m (.mk eff tx tk eb tr rb)) :=
              ⟨m, _, rfl, hpar, hp.2⟩
            cases hRed with
            | muBot _ =>
                exact ⟨(by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩),
                  (by rintro _ _ ⟨⟩), fun _ => Or.inr hAd⟩
            | muOffer _ q' l₀ brs body _ =>
                have hq' : q' ∈ Choreff.Choreo.pnCore (.handle m (.mk eff tx tk eb tr rb)) := by
                  generalize hB : Network.shiftProc 0 1 bodyRet = B at hMerge
                  cases hMerge with
                  | merge_offer bs1 bs2 _ _ _ _ =>
                      have := proj_offer_partner hEb rfl
                      simp only [Choreff.Choreo.pnCore, Choreff.Choreo.pnCoreH, Finset.mem_union]
                      tauto
                refine ⟨(by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), ?_, (by rintro ⟨⟩)⟩
                rintro q'' l'' ⟨⟩
                exact Or.inr (Or.inr ⟨hAd, hq'⟩)
  | app_com_recv q m2 hpm =>
      have : ∃ c, l = .recvL q c := by
        cases hQ with
        | app_in _ _ _ _ _ _ h1 h2 =>
            cases h1 with
            | com_send _ _ hne => exact absurd rfl hne
            | com_recv _ _ hne =>
                rw [(lem_proj_bot h2).mpr hpm] at hRed
                cases hRed; exact ⟨_, rfl⟩
            | com_bot _ _ _ _ hr => exact absurd rfl hr
        | app_bot _ _ _ _ _ hpn _ _ =>
            exact absurd (Or.inl (by simp [pnVal])) hpn
      obtain ⟨c, rfl⟩ := this
      exact ⟨(by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩; exact ⟨m2, rfl, Or.inr hpm⟩),
        (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro ⟨⟩)⟩

/-- `redex_label` for a handler-free redex: no administrative steps. -/
theorem redex_label_nh {Γ : Choreo.TyCtx} {r : PName} {Δ : Choreo} {Q Q₀ : Proc}
    {l : Network.PLabel}
    (hRedex : redexAt F D Γ r Δ) (hNotNorm : ¬∃ M, ChoreoRed F D Γ Δ .norm M)
    (hnh : NoHandle Δ) (hQ : ProjChoreo F D hWFF hWFD r Γ Δ Q)
    (hRed : Network.ProcRed (projCEffSigs F) D_n Q l Q₀) :
    (∀ q c, l = .sendL q c → Δ = .app (.com r q) (.val (.const c r))) ∧
    (∀ q c, l = .recvL q c → ∃ m2, Δ = .app (.com q r) m2 ∧
      ((∃ c', m2 = .val (.const c' q)) ∨ r ∉ pnChoreo Γ m2)) ∧
    (∀ q l₀, l = .selectL q l₀ → ∃ m, Δ = .select r q l₀ m) ∧
    (∀ q' l₀, l = .offerL q' l₀ → (∃ m, Δ = .select q' r l₀ m) ∨
      (∃ p'' m0 m1 m2, Δ = .ite p'' m0 m1 m2 ∧ r ∉ pnChoreo Γ m0 ∧
        q' ∈ Choreff.Choreo.pnCore Δ)) ∧
    (l = .silent → ∃ ps Δ', ChoreoRed F D Γ Δ (.parts ps) Δ' ∧ r ∈ ps) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := redex_label hRedex hNotNorm hQ hRed
  have hNA : ¬ AdminAt Γ r Δ := by rintro ⟨m, H, rfl, -, -⟩; exact hnh
  exact ⟨c1, c2, c3, fun q' l₀ h => ((c4 q' l₀ h).imp_right fun h' =>
      h'.resolve_right fun h'' => hNA h''.1),
    fun hs => (c5 hs).resolve_right hNA⟩

-- ─── from a network step to the official term's redex ───────────────────────

theorem redexAt.mem_pn {Γ : Choreo.TyCtx} {r : PName} {Δ : Choreo}
    (h : redexAt F D Γ r Δ) (hNotNorm : ¬∃ M, ChoreoRed F D Γ Δ .norm M) :
    r ∈ pnChoreo Γ Δ := by
  cases h with
  | norm _ Δ' h => exact absurd ⟨Δ', h⟩ hNotNorm
  | step _ Δ' lbl hRed hp =>
      cases hRed with
      | com p q c =>
          simp only [pnLbl, Finset.mem_insert, Finset.mem_singleton] at hp
          simp only [pnChoreo, pnVal, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton]
          tauto
      | select p q l m =>
          simp only [pnLbl, Finset.mem_insert, Finset.mem_singleton] at hp
          simp only [pnChoreo, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          tauto
      | app ty body m' => exact absurd ⟨_, .app ty body m'⟩ hNotNorm
      | commute f a m hC => exact absurd ⟨_, .commute f a m hC⟩ hNotNorm
      | letVal ty v m => simp only [pnLbl] at hp; simp only [pnChoreo, Finset.mem_union]; tauto
      | ifTrue p mt me => simp only [pnLbl, Finset.mem_singleton] at hp; simp [pnChoreo, hp]
      | ifFalse p mt me => simp only [pnLbl, Finset.mem_singleton] at hp; simp [pnChoreo, hp]
      | def_ f ps qs t ē body _ _ _ => simpa [pnLbl, pnChoreo] using hp
      | handle =>
          simp only [pnLbl] at hp
          simp only [pnChoreo, Finset.mem_union]
          exact Or.inr (Choreo.pnEff_sub_pnCHandler Γ _ (by simpa [Choreo.pnEff] using hp))
      | return_ =>
          simp only [pnLbl] at hp
          simp only [pnChoreo, Finset.mem_union]
          exact Or.inr (Choreo.pnEff_sub_pnCHandler Γ _ (by simpa [Choreo.pnEff] using hp))
      | retEarly h m _ =>
          simp only [pnLbl, Finset.mem_sdiff] at hp
          simp only [pnChoreo, Finset.mem_union]
          exact Or.inr (Choreo.pnEff_sub_pnCHandler Γ _ (by simpa [Choreo.pnEff] using hp.1))
  | ite p' m m1 m2 hp =>
      simp only [Finset.mem_sdiff, Finset.mem_union] at hp
      simp only [pnChoreo, Finset.mem_union]
      tauto
  | handle m H hp =>
      simp only [Finset.mem_sdiff] at hp
      simp only [pnChoreo, Finset.mem_union]
      exact Or.inr hp.1
  | app_com_recv q m2 hp => simp [pnChoreo, pnVal]

/-- A filled context that is a value is the empty context. -/
theorem EvalCtx.fill_val {ctx : EvalCtx} {Δ : Choreo} {v : Choreo.Val}
    (h : ctx.fill Δ = .val v) : ctx = .nil ∧ Δ = .val v := by
  cases ctx with
  | nil => exact ⟨rfl, by simpa [EvalCtx.fill] using h⟩
  | frame f rest => cases f <;> simp [EvalCtx.fill, Choreo.Frame.fill] at h
  | ans a rest => cases a <;> simp [EvalCtx.fill, Choreo.AnsCtx.fill] at h

/-- **The step of an active process is at a redex of the official term**, and the
network label determines that redex. -/
theorem view_redex_label (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) {Θ : Choreo.PCtx} {T : Choreo.Ty}
    {M V : Choreo} {r : PName} {P X : Proc} {l : Network.PLabel}
    (hM : Official F D Θ T [] M) (hNF : normalForm F D [] M)
    (hv : IsView F D r Θ T [] M V) (hQ : ProjChoreo F D hWFF hWFD r [] V P)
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
  obtain ⟨ctxV, ΔV, ctxM, ΔM, rfl, hMf, he, hsΔ, hStpV, hStpM, hRedexV, hRedexM, hAg⟩ :=
    view_activity hM hNF hv hQ hStep
  have hNFV : normalForm F D [] (ctxV.fill ΔV) := normalForm_of_same hM.2.1 hv.same.symm hNF
  have hNotNorm : ¬∃ m, ChoreoRed F D (ctxV.boundVariables ++ []) ΔV .norm m := by
    simpa [List.append_nil] using hNFV ctxV ΔV rfl
  have hΓ : ∀ t ∈ ([] : Choreo.TyCtx), Choreo.TyEffNodup t := by simp
  obtain ⟨Θ', T', ē', -, hTΔ, hbv⟩ := Choreo.lem_effectsToContexts hWFF hWFD hΓ hv.typed
  have hΓ' : ∀ t ∈ ctxV.boundVariables ++ [], Choreo.TyEffNodup t := by
    intro t ht; simp only [List.append_nil] at ht; exact hbv t ht
  obtain ⟨Qδ, hQδ⟩ := proj_evalCtx_hole ctxV hΓ hv.typed hQ
  have hrΔ : r ∈ pnChoreo (ctxV.boundVariables ++ []) ΔV := by
    simpa [List.append_nil] using
      hRedexV.mem_pn (by simpa [List.append_nil] using hNotNorm)
  obtain ⟨netCtx, -, hCtx⟩ := lem_proj_evalCtx (projCEffSigs F) D_n hWFDn hΓ hv.typed
    (hStpV.toA (Choreo.TightC.fill r ctxV [] ΔV hv.tight).1) hQ
  obtain ⟨nf, hnf, hIn, -⟩ := hCtx ΔV P Θ T [] hv.typed hQ
  have hfill : P = netCtx.fill nf := by
    have := hIn hrΔ
    rwa [Network.ClosedProc.of_typed_nil
      (by simpa [projCtx] using proj_type_preservation F D hWFF hWFD hΓ D_n hDn hv.typed r P hQ)
      0 ctxV.depth] at this
  rw [ProjChoreo.inj_eq hnf hQδ] at hfill
  obtain ⟨l', δ', hδ⟩ := lem_proj_redex_to_redex hWFF hWFD hΓ' D_n hDn hTΔ
    (by simpa [List.append_nil] using hRedexV) hNotNorm
    (Choreo.TightC.toSpine (Choreo.TightC.fill r ctxV [] ΔV hv.tight).2
      (Choreo.NoHandle.fill ctxV hv.nh).1) Qδ hQδ
  have hStep' : Network.ProcStep (projCEffSigs F) D_n P l' (netCtx.fill δ') := by
    rw [hfill]; exact .step Qδ δ' netCtx l' hδ
  have hSame := (DF.ProcStep.det hWFFn hWFDn hStep hStep' (DF.ProjChoreo.nd hQ).offerNodup).1
  -- the classification, at the label that was actually fired
  have hcl : (∀ q c, l = .sendL q c → ΔV = .app (.com r q) (.val (.const c r))) ∧
      (∀ q c, l = .recvL q c → ∃ m2, ΔV = .app (.com q r) m2 ∧
        ((∃ c', m2 = .val (.const c' q)) ∨ r ∉ pnChoreo (ctxV.boundVariables ++ []) m2)) ∧
      (∀ q l₀, l = .selectL q l₀ → ∃ m, ΔV = .select r q l₀ m) ∧
      (∀ q' l₀, l = .offerL q' l₀ → (∃ m, ΔV = .select q' r l₀ m) ∨
        (∃ p'' m0 m1 m2, ΔV = .ite p'' m0 m1 m2 ∧
          r ∉ pnChoreo (ctxV.boundVariables ++ []) m0 ∧ q' ∈ Choreff.Choreo.pnCore ΔV)) ∧
      (l = .silent → ∃ ps ΔV', ChoreoRed F D (ctxV.boundVariables ++ []) ΔV (.parts ps) ΔV' ∧
        r ∈ ps) := by
    by_cases hsil : l = .silent
    · subst hsil
      have : l' = .silent := by cases l' <;> simp [DF.SameAct] at hSame ⊢
      subst this
      exact redex_label_nh (by simpa [List.append_nil] using hRedexV) hNotNorm
        (Choreo.NoHandle.fill ctxV hv.nh).1 hQδ hδ
    · cases hStep with
      | step R R' ctx'' _ hRedR =>
          have hl'ne : l' ≠ .silent := by
            cases l <;> cases l' <;> simp_all [DF.SameAct]
          obtain ⟨hL1, hNV1⟩ := Prophecy.ProcRed.labelled_leaf hsil hRedR
          obtain ⟨hL2, hNV2⟩ := Prophecy.ProcRed.labelled_leaf hl'ne hδ
          have hR : R = Qδ := Prophecy.EvalCtx.leaf_unique hL1 hL2 hNV1 hNV2 ctx'' hfill
          subst hR
          exact redex_label_nh (by simpa [List.append_nil] using hRedexV) hNotNorm
            (Choreo.NoHandle.fill ctxV hv.nh).1 hQδ hRedR
  obtain ⟨c1, c2, c3, c5, c4⟩ := hcl
  have htV := (Choreo.TightC.fill r ctxV [] ΔV hv.tight).2
  have htM := (Choreo.TightC.fill r ctxM [] ΔM (by rw [← hMf]; exact hM.2.2 r)).2
  refine ⟨ctxM, ΔM, hMf, hStpM, ?_, ?_, ?_, ?_, ?_⟩
  · rintro q c rfl
    have := c1 _ _ rfl
    subst this
    rcases ΔM with _ | ⟨v', m'⟩ | _ | _ | _ | _ | _ | _ <;>
      simp [Same, Choreo.eraseAnn] at hsΔ
    obtain ⟨hv1, hm1⟩ := hsΔ
    cases v' <;> simp [Choreo.eraseAnnV] at hv1
    rcases m' with ⟨w⟩ | _ | _ | _ | _ | _ | _ | _ <;> simp [Choreo.eraseAnn] at hm1
    cases w <;> simp [Choreo.eraseAnnV] at hm1
    obtain ⟨rfl, rfl⟩ := hv1
    obtain ⟨rfl, rfl⟩ := hm1
    rfl
  · rintro q c rfl
    obtain ⟨m2, hΔ, hdisj⟩ := c2 _ _ rfl
    subst hΔ
    rcases ΔM with _ | ⟨v', m'⟩ | _ | _ | _ | _ | _ | _ <;>
      simp [Same, Choreo.eraseAnn] at hsΔ
    obtain ⟨hv1, hm1⟩ := hsΔ
    cases v' <;> simp [Choreo.eraseAnnV] at hv1
    obtain ⟨rfl, rfl⟩ := hv1
    refine ⟨m', rfl, ?_⟩
    rcases hdisj with ⟨c', rfl⟩ | hnot
    · rcases m' with ⟨w⟩ | _ | _ | _ | _ | _ | _ | _ <;> simp [Choreo.eraseAnn] at hm1
      cases w <;> simp [Choreo.eraseAnnV] at hm1
      obtain ⟨rfl, rfl⟩ := hm1
      exact Or.inl ⟨_, rfl⟩
    · refine Or.inr (fun hc => hnot ?_)
      simp only [List.append_nil, TightC] at htV htM
      exact by
        simpa [List.append_nil] using
          (Choreo.tight_pn_iff r m2 m' hm1 htV.2 htM.2 (by simpa using hAg)).mpr
            (by simpa [List.append_nil] using hc)
  · rintro q l₀ rfl
    obtain ⟨m, hΔ⟩ := c3 _ _ rfl
    subst hΔ
    rcases ΔM with _ | _ | _ | _ | ⟨p'', q'', l'', m''⟩ | _ | _ | _ <;>
      simp [Same, Choreo.eraseAnn] at hsΔ
    obtain ⟨rfl, rfl, rfl, -⟩ := hsΔ
    exact ⟨m'', rfl⟩
  · rintro q' l₀ rfl
    rcases c5 _ _ rfl with ⟨m, hΔ⟩ | ⟨p'', m0, m1, m2, hΔ, hnot, hcore⟩
    · subst hΔ
      rcases ΔM with _ | _ | _ | _ | ⟨a, b, c, d⟩ | _ | _ | _ <;>
        simp [Same, Choreo.eraseAnn] at hsΔ
      obtain ⟨rfl, rfl, rfl, -⟩ := hsΔ
      exact Or.inl ⟨d, rfl⟩
    · subst hΔ
      rcases ΔM with _ | _ | _ | ⟨a, b0, b1, b2⟩ | _ | _ | _ | _ <;>
        simp [Same, Choreo.eraseAnn] at hsΔ
      obtain ⟨rfl, h0, h1, h2⟩ := hsΔ
      simp only [TightC] at htV htM
      refine Or.inr ⟨_, b0, b1, b2, rfl, fun hc => hnot ?_, ?_⟩
      · exact by
          simpa [List.append_nil] using
            (Choreo.tight_pn_iff r m0 b0 h0 htV.1 htM.1 (by simpa using hAg)).mpr
              (by simpa [List.append_nil] using hc)
      · rw [← Choreff.Choreo.pnCore_same (M := Choreo.ite p'' m0 m1 m2)
          (M' := Choreo.ite p'' b0 b1 b2) (by simp [Same, Choreo.eraseAnn, h0, h1, h2])]
        exact hcore
  · rintro rfl
    obtain ⟨ps, ΔV', hRedV, hps⟩ := c4 rfl
    obtain ⟨lbl', ΔM', hRedM, -, hl⟩ := Choreo.red_transport
      (Γ' := ctxM.boundVariables ++ []) hRedV (Choreo.NoHandle.fill ctxV hv.nh).1 hsΔ
    rcases hl with rfl | ⟨t, v, m₀, t', v', m₀', hΔV, hΔM, h3, rfl, hev⟩
    · exact ⟨ps, ΔM', hRedM, hps⟩
    · refine ⟨_, ΔM', hRedM, ?_⟩
      cases h3
      rw [hΔV] at htV
      rw [hΔM] at htM
      simp only [List.append_nil, TightC] at htV htM
      exact by
        simpa [List.append_nil] using
          (Choreo.tightV_pn_iff r v v' hev htV.2.1 htM.2.1 (by simpa using hAg)).mp
            (by simpa [List.append_nil] using hps)

-- ─── soundness: a silent network step ───────────────────────────────────────

/-- **Soundness for `τ`**: a silent step of the views' network is matched by a
`.tau` step of the official choreography, and the relation is re-established. -/
theorem view_soundness_tau (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) (hDnh : Choreo.NoHandleDefs D)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N₁ Ñ : Network.Network}
    (hM : Official F D Θ T [] M) (hNF : normalForm F D [] M)
    (hV : ViewNet F D hWFF hWFD Θ T [] M N₁)
    (hStep : Network.NetStep (projCEffSigs F) D_n N₁ .silent Ñ) :
    ∃ M', Choreo.ChoreoStep F D [] M .tau M' ∧ ViewRel F D hWFF hWFD D_n Θ T [] M' Ñ := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  cases hStep with
  | tau r netCtx P P' _ hLk hRed =>
      obtain ⟨V, hv, hQ⟩ := hV.2 r _ hLk
      have hPS : Network.ProcStep (projCEffSigs F) D_n (netCtx.fill P) .silent (netCtx.fill P') :=
        .step P P' netCtx .silent hRed
      obtain ⟨ctxM, ΔM, hMeq, hStp, -, -, -, -, c4⟩ :=
        view_redex_label hDn hWFFn hM hNF hv hQ hPS
      obtain ⟨ps, ΔM', hRedM, hps⟩ := c4 rfl
      subst hMeq
      have hnh' : NoHandle (ctxM.fill ΔM') := by
        obtain ⟨h1, h2⟩ := Choreo.NoHandle.fill ctxM hM.2.1
        exact h2 _ (Choreo.NoHandle.red hDnh hRedM h1)
      refine ⟨ctxM.fill ΔM', .tau r ps ctxM ΔM ΔM' hRedM hps hStp, fun s => by
        rw [Network.NetStep.lookup_none_iff
          (Network.NetStep.tau r netCtx P P' N₁ hLk hRed) s, hV.1], fun s Y hY => ?_⟩
      by_cases hsr : s = r
      · subst hsr
        rw [Finmap.lookup_insert] at hY
        cases hY
        -- the acting process: its own view takes the same step
        obtain ⟨ctxV, n, n', lbl', rfl, he, hsn, hRn, hSn, hl⟩ :=
          view_decomp hRedM hM.2.1 hv.same.symm
        obtain ⟨hStpV, hAg⟩ := Choreo.steppable_transport s ctxM ctxV he
          (hM.2.2 s) hv.tight (Choreo.CtxAgree.refl s []) hStp
        have hStpA := hStpV.toA (Choreo.TightC.fill s ctxV [] n hv.tight).1
        have hpartsl : ∃ qs', lbl' = .parts qs' ∧ s ∈ qs' := by
          rcases hl with rfl | ⟨t, v, m₀, t', v', m₀', hΔM, hn, h3, rfl, hev⟩
          · exact ⟨ps, rfl, hps⟩
          · cases h3
            refine ⟨_, rfl, ?_⟩
            have htM := (Choreo.TightC.fill s ctxM [] _ (hM.2.2 s)).2
            have htV := (Choreo.TightC.fill s ctxV [] _ hv.tight).2
            rw [hΔM] at htM
            rw [hn] at htV
            simp only [List.append_nil, TightC] at htM htV
            exact by
              simpa using (Choreo.tightV_pn_iff s v v' hev htM.2.1 htV.2.1
                (by simpa using hAg)).mp (by simpa using hps)
        obtain ⟨qs', rfl, hs'⟩ := hpartsl
        have hpn := hRn.parts_sub_pn hs'
        obtain ⟨Y', V'', Q'', hY', hv'', hQ'', hc⟩ := view_active hDn hWFFn hv.typed hRn
          (hnh'.of_same hSn) hSn.symm hStpA hpn
          (fun hΓ' hT' hQa hQb => (proj_parts_redex hDn hWFFn hΓ' hT' hRn
            (RetTightHole.of_noHandle (Choreo.NoHandle.fill ctxV hv.nh).1) hpn hQa hQb).1 hs') hQ
        have hdet := (DF.ProcStep.det hWFFn hWFDn hPS hY' (DF.ProjChoreo.nd hQ).offerNodup).2 rfl
        exact ⟨V'', Q'', hv'', hQ'', hdet ▸ hc⟩
      · rw [Finmap.lookup_insert_of_ne _ hsr] at hY
        obtain ⟨Vs, hvs, hQs⟩ := hV.2 s Y hY
        obtain ⟨ctxV, n, n', lbl', rfl, he, hsn, hRn, hSn, hl⟩ :=
          view_decomp hRedM hM.2.1 hvs.same.symm
        obtain ⟨qs', rfl⟩ : ∃ qs', lbl' = .parts qs' := by
          rcases hl with rfl | ⟨_, _, _, _, _, _, -, -, -, rfl, -⟩
          · exact ⟨ps, rfl⟩
          · exact ⟨_, rfl⟩
        exact view_passive hDn hWFFn hvs.typed hRn (hnh'.of_same hSn) hSn.symm
          (fun hrm {_ _ _ _ _} hΓ' hT' hQa hQb =>
            (proj_parts_redex hDn hWFFn hΓ' hT' hRn
              (RetTightHole.of_noHandle (Choreo.NoHandle.fill ctxV hvs.nh).1) hrm hQa hQb).2) hQs

-- ─── soundness: a communication step ────────────────────────────────────────

/-- **Soundness for `com`**: a `com p q` step of the views' network is matched by
a `com p q` step of the official choreography. -/
theorem view_soundness_com (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) (hDnh : Choreo.NoHandleDefs D)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N₁ Ñ : Network.Network} {p q : PName}
    (hM : Official F D Θ T [] M) (hNF : normalForm F D [] M)
    (hV : ViewNet F D hWFF hWFD Θ T [] M N₁)
    (hStep : Network.NetStep (projCEffSigs F) D_n N₁ (.com p q) Ñ) :
    ∃ M', Choreo.ChoreoStep F D [] M (.com p q) M' ∧
      ViewRel F D hWFF hWFD D_n Θ T [] M' Ñ := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  cases hStep with
  | com p q ctx1 ctx2 P1 P1' P2 P2' _ c h1 h2 hRed1 hRed2 =>
      obtain ⟨Vp, hvp, hQp⟩ := hV.2 p _ h1
      obtain ⟨Vq, hvq, hQq⟩ := hV.2 q _ h2
      have hPS1 : Network.ProcStep (projCEffSigs F) D_n (ctx1.fill P1) (.sendL q c)
          (ctx1.fill P1') := .step _ _ _ _ hRed1
      have hPS2 : Network.ProcStep (projCEffSigs F) D_n (ctx2.fill P2) (.recvL p c)
          (ctx2.fill P2') := .step _ _ _ _ hRed2
      obtain ⟨ctxP, ΔP, hMeqP, hStpP, cs1, -, -, -, -⟩ :=
        view_redex_label hDn hWFFn hM hNF hvp hQp hPS1
      obtain ⟨ctxQ, ΔQ, hMeqQ, hStpQ, -, cs2, -, -, -⟩ :=
        view_redex_label hDn hWFFn hM hNF hvq hQq hPS2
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
        · -- the `q`-redex strictly inside the `p`-redex: only a value is there
          exfalso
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
        · -- the `p`-redex strictly inside the `q`-redex: it puts `q` into `m2`
          exfalso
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
      have hStpQ' : Steppable q [] ctxP := hStpQ
      have hRedM : ChoreoRed F D (ctxP.boundVariables ++ []) (.app (.com p q) (.val (.const c p)))
          (.com p q) (.val (.const c q)) := .com p q c
      have hnh' : NoHandle (ctxP.fill (.val (.const c q))) := by
        obtain ⟨hh1, hh2⟩ := Choreo.NoHandle.fill ctxP hM.2.1
        exact hh2 _ (Choreo.NoHandle.red hDnh hRedM hh1)
      refine ⟨ctxP.fill (.val (.const c q)),
        .com p q ctxP _ _ hRedM hStpP hStpQ', fun s => by
          rw [Network.NetStep.lookup_none_iff
            (Network.NetStep.com p q ctx1 ctx2 P1 P1' P2 P2' N₁ c h1 h2 hRed1 hRed2) s,
            hV.1], fun s Y hY => ?_⟩
      -- each process's view takes the same `com` step
      have viewStep : ∀ (s : PName) (Vs : Choreo) (Qs : Proc),
          IsView F D s Θ T [] (ctxP.fill (.app (.com p q) (.val (.const c p)))) Vs →
          ProjChoreo F D hWFF hWFD s [] Vs Qs →
          ∃ ctxV, Vs = ctxV.fill (.app (.com p q) (.val (.const c p))) ∧
            eraseCtx ctxV = eraseCtx ctxP ∧
            Same (ctxP.fill (.val (.const c q))) (ctxV.fill (.val (.const c q))) := by
        intro s Vs Qs hvs _
        obtain ⟨ctxV, n, n', lbl', rfl, he, hsn, hRn, hSn, hl⟩ :=
          view_decomp hRedM hM.2.1 hvs.same.symm
        have : lbl' = .com p q := by
          rcases hl with h | ⟨_, _, _, _, _, _, -, -, h3, -⟩
          · exact h
          · cases h3
        subst this
        obtain ⟨rfl, rfl⟩ := com_view hsn hRn
        exact ⟨ctxV, rfl, he, hSn⟩
      by_cases hsq : s = q
      · subst hsq
        rw [Finmap.lookup_insert] at hY
        cases hY
        obtain ⟨ctxV, rfl, he, hSn⟩ := viewStep s Vq _ hvq hQq
        obtain ⟨hStpV, -⟩ := Choreo.steppable_transport s ctxP ctxV he (hM.2.2 s) hvq.tight
          (Choreo.CtxAgree.refl s []) hStpQ'
        obtain ⟨Y', V'', Q'', hY', hv'', hQ'', hc⟩ := view_active (μ := .recvL p c) hDn hWFFn
          hvq.typed (.com p s c) (hnh'.of_same hSn) hSn.symm
          (hStpV.toA (Choreo.TightC.fill s ctxV [] _ hvq.tight).1) (by simp [pnChoreo, pnVal])
          (fun _ _ hQa hQb => ⟨_, .step _ _ [] _ ((proj_com_redex hQa hQb).2.1 rfl), .refl _⟩) hQq
        have hdet := (DF.ProcStep.det hWFFn hWFDn hPS2 hY' (DF.ProjChoreo.nd hQq).offerNodup).2 rfl
        exact ⟨V'', Q'', hv'', hQ'', hdet ▸ hc⟩
      · rw [Finmap.lookup_insert_of_ne _ hsq] at hY
        by_cases hsp : s = p
        · subst hsp
          rw [Finmap.lookup_insert] at hY
          cases hY
          obtain ⟨ctxV, rfl, he, hSn⟩ := viewStep s Vp _ hvp hQp
          obtain ⟨hStpV, -⟩ := Choreo.steppable_transport s ctxP ctxV he (hM.2.2 s) hvp.tight
            (Choreo.CtxAgree.refl s []) hStpP
          obtain ⟨Y', V'', Q'', hY', hv'', hQ'', hc⟩ := view_active (μ := .sendL q c) hDn hWFFn
            hvp.typed (.com s q c) (hnh'.of_same hSn) hSn.symm
            (hStpV.toA (Choreo.TightC.fill s ctxV [] _ hvp.tight).1) (by simp [pnChoreo, pnVal])
            (fun _ _ hQa hQb => ⟨_, .step _ _ [] _ ((proj_com_redex hQa hQb).1 rfl).2, .refl _⟩) hQp
          have hdet := (DF.ProcStep.det hWFFn hWFDn hPS1 hY'
            (DF.ProjChoreo.nd hQp).offerNodup).2 rfl
          exact ⟨V'', Q'', hv'', hQ'', hdet ▸ hc⟩
        · rw [Finmap.lookup_insert_of_ne _ hsp] at hY
          obtain ⟨Vs, hvs, hQs⟩ := hV.2 s Y hY
          obtain ⟨ctxV, rfl, he, hSn⟩ := viewStep s Vs Y hvs hQs
          exact view_passive hDn hWFFn hvs.typed (.com p q c) (hnh'.of_same hSn) hSn.symm
            (fun _ {_ _ _ _ _} _ _ hQa hQb => by
              rw [(proj_com_redex (D_n := D_n) hQa hQb).2.2 hsp hsq]; exact .refl _) hQs


-- ─── soundness: a selection step ────────────────────────────────────────────

theorem Choreo.Steppable.comp_right {r : PName} : ∀ (c1 : EvalCtx) {Γ : Choreo.TyCtx}
    {c2 : EvalCtx}, Steppable r Γ (c1.comp c2) → Steppable r (c1.boundVariables ++ Γ) c2
  | .nil, _, _, h => by simpa [EvalCtx.comp, EvalCtx.boundVariables] using h
  | .frame f rest, Γ, c2, h => by
      cases h with
      | frame _ _ _ hs => simpa [EvalCtx.boundVariables] using Choreo.Steppable.comp_right rest hs
  | .ans a rest, Γ, c2, h => by
      cases h with
      | ans _ _ _ hb hs =>
          have := Choreo.Steppable.comp_right rest hs
          cases a <;> simpa [EvalCtx.boundVariables, Choreo.AnsCtx.binders] using this

/-- The sender's and the receiver's positions for a selection agree: `q`'s redex is
the very `select` that `p` fires. -/
theorem sel_positions_agree {ctxP ctxQ : EvalCtx} {ΔQ m : Choreo} {p q : PName} {l l₀ : BrLabel}
    (hEqM : ctxP.fill (.select p q l m) = ctxQ.fill ΔQ)
    (hStpP : Steppable p [] ctxP) (hStpQ : Steppable q [] ctxQ)
    (cs2 : (∃ m2, ΔQ = .select p q l₀ m2) ∨
      (∃ p'' m0 m1 m2, ΔQ = .ite p'' m0 m1 m2 ∧
        q ∉ pnChoreo (ctxQ.boundVariables ++ []) m0 ∧ p ∈ Choreff.Choreo.pnCore ΔQ)) :
    ctxP = ctxQ ∧ ΔQ = .select p q l m := by
  have hpinQ : p ∈ pnChoreo (ctxQ.boundVariables ++ []) ΔQ := by
    rcases cs2 with ⟨m2, rfl⟩ | ⟨p'', m0, m1, m2, rfl, -, hcore⟩
    · simp [pnChoreo]
    · exact Choreff.Choreo.pnCore_sub _ _ hcore
  rcases decomp_shared ctxP ctxQ hEqM hStpP hStpQ (by simp [pnChoreo]) hpinQ with
    ⟨rfl, hΔ⟩ | ⟨cc, hcc, hfill, hcomp⟩ | ⟨cc, hcc, hfill, hcomp⟩
  · exact ⟨rfl, hΔ.symm⟩
  · -- `q`'s redex strictly inside `select p q l •`: `q` is blocked there
    exfalso
    cases cc with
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
  · -- `p`'s redex strictly inside `q`'s
    exfalso
    rcases cs2 with ⟨m2, rfl⟩ | ⟨p'', m0, m1, m2, rfl, hnot, -⟩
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
          cases Choreo.Steppable.comp_right ctxQ hStpP with
          | ans _ _ _ hb _ => exact hb (by simp [Choreo.AnsCtx.blk])
    · cases cc with
      | nil => exact hcc rfl
      | frame f rest =>
          cases f <;>
            simp only [EvalCtx.fill, Choreo.Frame.fill, reduceCtorEq,
              Choreo.ite.injEq] at hfill
          obtain ⟨rfl, hm0, rfl, rfl⟩ := hfill
          subst hcomp
          refine hnot ?_
          have hsub := (Choreo.evalCtx_fill_pn (ctxQ.boundVariables ++ []) rest
            (.select p q l m)).2.2
          rw [hm0]
          exact hsub (by simp [pnChoreo])
      | ans a rest =>
          cases a <;>
            simp only [EvalCtx.fill, Choreo.AnsCtx.fill, reduceCtorEq] at hfill

/-- **Soundness for `sel`**: a `sel p q l` step of the views' network is matched by
a `sel p q l` step of the official choreography. -/
theorem view_soundness_sel (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) (hDnh : Choreo.NoHandleDefs D)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N₁ Ñ : Network.Network} {p q : PName}
    {l : BrLabel}
    (hM : Official F D Θ T [] M) (hNF : normalForm F D [] M)
    (hV : ViewNet F D hWFF hWFD Θ T [] M N₁)
    (hStep : Network.NetStep (projCEffSigs F) D_n N₁ (.sel p q l) Ñ) :
    ∃ M', Choreo.ChoreoStep F D [] M (.sel p q l) M' ∧
      ViewRel F D hWFF hWFD D_n Θ T [] M' Ñ := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  cases hStep with
  | select p q ctx1 ctx2 P1 P1' P2 P2' _ l h1 h2 hRed1 hRed2 =>
      obtain ⟨Vp, hvp, hQp⟩ := hV.2 p _ h1
      obtain ⟨Vq, hvq, hQq⟩ := hV.2 q _ h2
      have hPS1 : Network.ProcStep (projCEffSigs F) D_n (ctx1.fill P1) (.selectL q l)
          (ctx1.fill P1') := .step _ _ _ _ hRed1
      have hPS2 : Network.ProcStep (projCEffSigs F) D_n (ctx2.fill P2) (.offerL p l)
          (ctx2.fill P2') := .step _ _ _ _ hRed2
      obtain ⟨ctxP, ΔP, hMeqP, hStpP, -, -, cs1, -, -⟩ :=
        view_redex_label hDn hWFFn hM hNF hvp hQp hPS1
      obtain ⟨ctxQ, ΔQ, hMeqQ, hStpQ, -, -, -, cs2, -⟩ :=
        view_redex_label hDn hWFFn hM hNF hvq hQq hPS2
      obtain ⟨m, hΔP⟩ := cs1 q l rfl
      subst hΔP
      have hEqM : ctxP.fill (.select p q l m) = ctxQ.fill ΔQ := by rw [← hMeqP, ← hMeqQ]
      have hmain := sel_positions_agree hEqM hStpP hStpQ (cs2 p l rfl)
      obtain ⟨rfl, rfl⟩ := hmain
      subst hMeqP
      have hRedM : ChoreoRed F D (ctxP.boundVariables ++ []) (.select p q l m) (.sel p q l) m :=
        .select p q l m
      have hnh' : NoHandle (ctxP.fill m) := by
        obtain ⟨hh1, hh2⟩ := Choreo.NoHandle.fill ctxP hM.2.1
        exact hh2 _ (Choreo.NoHandle.red hDnh hRedM hh1)
      refine ⟨ctxP.fill m, .sel p q l ctxP _ _ hRedM hStpP hStpQ, fun s => by
          rw [Network.NetStep.lookup_none_iff
            (Network.NetStep.select p q ctx1 ctx2 P1 P1' P2 P2' N₁ l h1 h2 hRed1 hRed2) s,
            hV.1], fun s Y hY => ?_⟩
      have viewStep : ∀ (s : PName) (Vs : Choreo) (Qs : Proc),
          IsView F D s Θ T [] (ctxP.fill (.select p q l m)) Vs →
          ProjChoreo F D hWFF hWFD s [] Vs Qs →
          ∃ ctxV m', Vs = ctxV.fill (.select p q l m') ∧ eraseCtx ctxV = eraseCtx ctxP ∧
            Same (ctxP.fill m) (ctxV.fill m') := by
        intro s Vs Qs hvs _
        obtain ⟨ctxV, n, n', lbl', rfl, he, hsn, hRn, hSn, hl⟩ :=
          view_decomp hRedM hM.2.1 hvs.same.symm
        have : lbl' = .sel p q l := by
          rcases hl with h | ⟨_, _, _, _, _, _, -, -, h3, -⟩
          · exact h
          · cases h3
        subst this
        obtain rfl := sel_view (m₀ := m) hRn
        exact ⟨ctxV, n', rfl, he, hSn⟩
      by_cases hsq : s = q
      · subst hsq
        rw [Finmap.lookup_insert] at hY
        cases hY
        obtain ⟨ctxV, m', rfl, he, hSn⟩ := viewStep s Vq _ hvq hQq
        obtain ⟨hStpV, -⟩ := Choreo.steppable_transport s ctxP ctxV he (hM.2.2 s) hvq.tight
          (Choreo.CtxAgree.refl s []) hStpQ
        obtain ⟨Y', V'', Q'', hY', hv'', hQ'', hc⟩ := view_active (μ := .offerL p l) hDn hWFFn
          hvq.typed (.select p s l m') (hnh'.of_same hSn) hSn.symm
          (hStpV.toA (Choreo.TightC.fill s ctxV [] _ hvq.tight).1) (by simp [pnChoreo])
          (fun _ _ hQa hQb => ⟨_, .step _ _ [] _ ((proj_sel_redex hQa hQb).2.1 rfl), .refl _⟩) hQq
        have hdet := (DF.ProcStep.det hWFFn hWFDn hPS2 hY' (DF.ProjChoreo.nd hQq).offerNodup).2 rfl
        exact ⟨V'', Q'', hv'', hQ'', hdet ▸ hc⟩
      · rw [Finmap.lookup_insert_of_ne _ hsq] at hY
        by_cases hsp : s = p
        · subst hsp
          rw [Finmap.lookup_insert] at hY
          cases hY
          obtain ⟨ctxV, m', rfl, he, hSn⟩ := viewStep s Vp _ hvp hQp
          obtain ⟨hStpV, -⟩ := Choreo.steppable_transport s ctxP ctxV he (hM.2.2 s) hvp.tight
            (Choreo.CtxAgree.refl s []) hStpP
          obtain ⟨Y', V'', Q'', hY', hv'', hQ'', hc⟩ := view_active (μ := .selectL q l) hDn hWFFn
            hvp.typed (.select s q l m') (hnh'.of_same hSn) hSn.symm
            (hStpV.toA (Choreo.TightC.fill s ctxV [] _ hvp.tight).1) (by simp [pnChoreo])
            (fun _ _ hQa hQb => ⟨_, .step _ _ [] _ ((proj_sel_redex hQa hQb).1 rfl).2, .refl _⟩) hQp
          have hdet := (DF.ProcStep.det hWFFn hWFDn hPS1 hY'
            (DF.ProjChoreo.nd hQp).offerNodup).2 rfl
          exact ⟨V'', Q'', hv'', hQ'', hdet ▸ hc⟩
        · rw [Finmap.lookup_insert_of_ne _ hsp] at hY
          obtain ⟨Vs, hvs, hQs⟩ := hV.2 s Y hY
          obtain ⟨ctxV, m', rfl, he, hSn⟩ := viewStep s Vs Y hvs hQs
          exact view_passive hDn hWFFn hvs.typed (.select p q l m') (hnh'.of_same hSn) hSn.symm
            (fun _ {_ _ _ _ _} _ _ hQa hQb => by
              rw [(proj_sel_redex (D_n := D_n) hQa hQb).2.2 hsp hsq]; exact .refl _) hQs

-- ─── select coherence of a views network ────────────────────────────────────

/-- The views' network is `SelectCoherent`: if `p` can select `l` towards `q` and
`q` is offering to `p`, then `l` is one of `q`'s branches.  This is the premise
`net_soundness` needs, and it is exactly the position agreement above. -/
theorem viewnet_selectCoherent (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N₁ : Network.Network}
    (hM : Official F D Θ T [] M) (hNF : normalForm F D [] M)
    (hV : ViewNet F D hWFF hWFD Θ T [] M N₁) :
    Prophecy.SelectCoherent (projCEffSigs F) D_n N₁ := by
  intro p q l X Y ctx brs hX hSel hQ
  obtain ⟨Vq, hvq, hQq⟩ := hV.2 q _ hQ
  obtain ⟨Vp, hvp, hQp⟩ := hV.2 p _ hX
  -- `q`'s offer has a branch, so `q` can take an offer step
  have hne : brs ≠ [] := (Bisim.ProjChoreo.ne hQq).offer_ne rfl
  obtain ⟨⟨l', body⟩, hmem⟩ := List.exists_mem_of_ne_nil brs hne
  have hStepQ : Network.ProcStep (projCEffSigs F) D_n (ctx.fill (.offer p brs)) (.offerL p l')
      (ctx.fill body) := .step _ _ ctx _ (.offer p l' brs body hmem)
  obtain ⟨ctxP, ΔP, hMeqP, hStpP, -, -, cs1, -, -⟩ :=
    view_redex_label hDn hWFFn hM hNF hvp hQp hSel
  obtain ⟨m, rfl⟩ := cs1 q l rfl
  obtain ⟨ctxQ, ΔQ, hMeqQ, hStpQ, -, -, -, cs2, -⟩ :=
    view_redex_label hDn hWFFn hM hNF hvq hQq hStepQ
  have hEqM : ctxP.fill (.select p q l m) = ctxQ.fill ΔQ := by rw [← hMeqP, ← hMeqQ]
  obtain ⟨-, hΔQ⟩ := sel_positions_agree hEqM hStpP hStpQ (cs2 p l' rfl)
  -- the fired label is `q`'s own branch label
  rcases cs2 p l' rfl with ⟨m2, hsel⟩ | ⟨p'', m0, m1, m2, hite, -, -⟩
  · rw [hΔQ] at hsel
    simp only [Choreo.select.injEq] at hsel
    obtain ⟨-, -, rfl, -⟩ := hsel
    exact List.mem_map_of_mem hmem
  · rw [hΔQ] at hite; simp at hite

-- ─── the soundness half ─────────────────────────────────────────────────────

/-- Any step of the views' network is matched by a choreography step. -/
theorem view_soundness (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) (hDnh : Choreo.NoHandleDefs D)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N₁ Ñ : Network.Network}
    {μ : Network.NLabel}
    (hM : Official F D Θ T [] M) (hNF : normalForm F D [] M)
    (hV : ViewNet F D hWFF hWFD Θ T [] M N₁)
    (hStep : Network.NetStep (projCEffSigs F) D_n N₁ μ Ñ) :
    ∃ (μc : Choreo.EvalLabel) (M' : Choreo), μc.toNLabel = μ ∧
      Choreo.ChoreoStep F D [] M μc M' ∧ ViewRel F D hWFF hWFD D_n Θ T [] M' Ñ := by
  cases μ with
  | silent =>
      obtain ⟨M', h1, h2⟩ := view_soundness_tau hDn hWFFn hDnh hM hNF hV hStep
      exact ⟨.tau, M', rfl, h1, h2⟩
  | com p q =>
      obtain ⟨M', h1, h2⟩ := view_soundness_com hDn hWFFn hDnh hM hNF hV hStep
      exact ⟨.com p q, M', rfl, h1, h2⟩
  | sel p q l =>
      obtain ⟨M', h1, h2⟩ := view_soundness_sel hDn hWFFn hDnh hM hNF hV hStep
      exact ⟨.sel p q l, M', rfl, h1, h2⟩

/-- A network that `⇝*`-reaches a views network is itself related. -/
theorem ViewNet.toViewRel {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo}
    {N N₁ : Network.Network} (hV : ViewNet F D hWFF hWFD Θ T [] M N₁)
    (hStar : Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
      (fun r => (projTy T r, projEffRow [] r)) N N₁) :
    ViewRel F D hWFF hWFD D_n Θ T [] M N := by
  refine ⟨fun r => ?_, fun r P hP => ?_⟩
  · rcases hStar r with ⟨hn, hn'⟩ | ⟨P, Q, hP, hQ, -⟩
    · simp [hn, (hV.1 r).mp hn']
    · simp only [hP, reduceCtorEq, false_iff, not_not]
      exact Classical.byContradiction fun hc => by simp [(hV.1 r).mpr hc] at hQ
  · rcases hStar r with ⟨hn, -⟩ | ⟨P₀, Q, hP₀, hQ, hc⟩
    · rw [hP] at hn; cases hn
    · rw [hP] at hP₀; cases hP₀
      obtain ⟨V, hv, hQv⟩ := hV.2 r Q hQ
      exact ⟨V, Q, hv, hQv, hc⟩

theorem ViewRel.of_star {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo}
    {N Ñ : Network.Network}
    (hStar : Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
      (fun r => (projTy T r, projEffRow [] r)) N Ñ)
    (hR : ViewRel F D hWFF hWFD D_n Θ T [] M Ñ) :
    ViewRel F D hWFF hWFD D_n Θ T [] M N := by
  refine ⟨fun r => ?_, fun r P hP => ?_⟩
  · rcases hStar r with ⟨hn, hn'⟩ | ⟨P, Q, hP, hQ, -⟩
    · simp [hn, (hR.1 r).mp hn']
    · simp only [hP, reduceCtorEq, false_iff, not_not]
      exact Classical.byContradiction fun hc => by simp [(hR.1 r).mpr hc] at hQ
  · rcases hStar r with ⟨hn, -⟩ | ⟨P₀, Q, hP₀, hQ, hc⟩
    · rw [hP] at hn; cases hn
    · rw [hP] at hP₀; cases hP₀
      obtain ⟨V, Q', hv, hQv, hc'⟩ := hR.2 r Q hQ
      exact ⟨V, Q', hv, hQv, hc.append hc'⟩

/-- **Soundness**: a step of a related network is matched by a choreography step
(or, for a silent step, absorbed: the network only caught up with the prophecy).
The two side conditions are `net_soundness`'s: the result of the real step is
typed, and offers in evaluation position have distinct labels. -/
theorem view_soundness_rel (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) (hDnh : Choreo.NoHandleDefs D)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N N' : Network.Network}
    {μ : Network.NLabel}
    (hM : Official F D Θ T [] M) (hNF : normalForm F D [] M)
    (hR : ViewRel F D hWFF hWFD D_n Θ T [] M N)
    (hStep : Network.NetStep (projCEffSigs F) D_n N μ N')
    (hTy : ∀ r P, N'.lookup r = some P →
      TypedN (projCEffSigs F) D_n (Θ \ {r}) [] P (projTy T r) (projEffRow [] r))
    (hNodup : ∀ r P, N.lookup r = some P → Prophecy.OfferNodup P) :
    (μ = .silent ∧ ViewRel F D hWFF hWFD D_n Θ T [] M N') ∨
    ∃ (μc : Choreo.EvalLabel) (M' : Choreo), μc.toNLabel = μ ∧
      Choreo.ChoreoStep F D [] M μc M' ∧ ViewRel F D hWFF hWFD D_n Θ T [] M' N' := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  obtain ⟨N₁, hV, hRel⟩ := hR.toViewNet
  have hCoh := viewnet_selectCoherent hDn hWFFn hM hNF hV
  rcases Prophecy.net_soundness hWFFn hWFDn hRel hStep hTy hNodup hCoh with
    ⟨rfl, hStar⟩ | ⟨Ñ, hNS, hStar⟩
  · exact Or.inl ⟨rfl, hV.toViewRel hStar⟩
  · obtain ⟨μc, M', hlbl, hstep, hrel⟩ := view_soundness hDn hWFFn hDnh hM hNF hV hNS
    exact Or.inr ⟨μc, M', hlbl, hstep, ViewRel.of_star hStar hrel⟩

end Sound

end Choreff

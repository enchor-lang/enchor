import Choreff.Bisim.Simulation
import Choreff.Steps
import Choreff.DF.Determinism
import Choreff.DF.Nodup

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
    (ctx1 = ctx2 ∧ Δ1 = Δ2) ∨ (∃ c : EvalCtx, c ≠ .nil ∧ Δ1 = c.fill Δ2) ∨
      (∃ c : EvalCtx, c ≠ .nil ∧ Δ2 = c.fill Δ1)
  | .nil, ctx2, _, _, _, _, _, hEq, _, _, _, _ => by
      cases ctx2 with
      | nil => exact Or.inl ⟨rfl, by simpa [EvalCtx.fill] using hEq⟩
      | frame f rest =>
          exact Or.inr (Or.inl ⟨.frame f rest, by simp, by simpa [EvalCtx.fill] using hEq⟩)
      | ans a rest =>
          exact Or.inr (Or.inl ⟨.ans a rest, by simp, by simpa [EvalCtx.fill] using hEq⟩)
  | .frame f rest, .nil, _, _, _, _, _, hEq, _, _, _, _ =>
      Or.inr (Or.inr ⟨.frame f rest, by simp, by simpa [EvalCtx.fill] using hEq.symm⟩)
  | .ans a rest, .nil, _, _, _, _, _, hEq, _, _, _, _ =>
      Or.inr (Or.inr ⟨.ans a rest, by simp, by simpa [EvalCtx.fill] using hEq.symm⟩)
  | .frame f1 rest1, .frame f2 rest2, Γ, Δ1, Δ2, p, q, hEq, hs1, hs2, hq1, hp2 => by
      obtain ⟨rfl, hEq'⟩ := Choreo.Frame.fill_inj (by simpa [EvalCtx.fill] using hEq)
      cases hs1 with | frame _ _ _ hs1 =>
      cases hs2 with | frame _ _ _ hs2 =>
      rcases decomp_shared rest1 rest2 hEq' hs1 hs2
          (by simpa [EvalCtx.boundVariables] using hq1)
          (by simpa [EvalCtx.boundVariables] using hp2) with
        ⟨rfl, rfl⟩ | h | h
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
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
      rcases decomp_shared rest1 rest2 hEq' hs1 hs2 hq1 hp2 with ⟨rfl, rfl⟩ | h | h
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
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

-- ─── what a redex's projection can do ───────────────────────────────────────

/-- The label of a network step of a projected redex determines the redex. -/
theorem redex_label {Γ : Choreo.TyCtx} {r : PName} {Δ : Choreo} {Q Q₀ : Proc}
    {l : Network.PLabel}
    (hRedex : redexAt F D Γ r Δ) (hNotNorm : ¬∃ M, ChoreoRed F D Γ Δ .norm M)
    (hnh : NoHandle Δ) (hQ : ProjChoreo F D hWFF hWFD r Γ Δ Q)
    (hRed : Network.ProcRed (projCEffSigs F) D_n Q l Q₀) :
    (∀ q c, l = .sendL q c → Δ = .app (.com r q) (.val (.const c r))) ∧
    (∀ q c, l = .recvL q c → ∃ m2, Δ = .app (.com q r) m2 ∧
      ((∃ c', m2 = .val (.const c' q)) ∨ r ∉ pnChoreo Γ m2)) ∧
    (∀ q l₀, l = .selectL q l₀ → ∃ m, Δ = .select r q l₀ m) ∧
    (l = .silent → ∃ ps Δ', ChoreoRed F D Γ Δ (.parts ps) Δ' ∧ r ∈ ps) := by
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
                            (by rintro _ _ ⟨⟩), (by rintro ⟨⟩)⟩
                      | const_bot _ _ _ hne2 => exact absurd rfl hne2
              | com_recv _ _ hne =>
                  cases h2 with
                  | val _ _ _ hv =>
                      cases hv with
                      | const_in => exact absurd rfl hne
                      | const_bot _ _ _ _ =>
                          cases hRed
                          exact ⟨(by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩; exact ⟨_, rfl, Or.inl ⟨_, rfl⟩⟩),
                            (by rintro _ _ ⟨⟩), (by rintro ⟨⟩)⟩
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
                (by rintro _ _ ⟨⟩; exact ⟨_, rfl⟩), (by rintro ⟨⟩)⟩
          | select_receiver _ _ _ _ _ hne h =>
              cases hRed
              exact ⟨(by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩),
                (by rintro _ _ ⟨⟩), (by rintro ⟨⟩)⟩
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
          exact ⟨(by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩),
            fun _ => ⟨_, _, hOrig, by simpa [pnLbl] using hp⟩⟩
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
          exact ⟨(by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩),
            fun _ => ⟨_, _, hOrig, by simpa [pnLbl] using hp⟩⟩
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
          exact ⟨(by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩),
            fun _ => ⟨_, _, hOrig, by simpa [pnLbl] using hp⟩⟩
      | def_ f ps qs t ē body hmem hlen hnd =>
          have : l = .silent := by
            cases hQ with
            | call_in _ _ _ _ _ => cases hRed; rfl
            | call_bot _ _ _ hfind =>
                exact absurd hRed (by intro h; cases h)
          subst this
          exact ⟨(by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩),
            fun _ => ⟨_, _, hOrig, by simpa [pnLbl] using hp⟩⟩
      | handle => simp [NoHandle] at hnh
      | return_ => simp [NoHandle] at hnh
  | ite p' m m1 m2 hp =>
      simp only [Finset.mem_sdiff, Finset.mem_union] at hp
      have : ∃ q l₀, l = .offerL q l₀ := by
        cases hQ with
        | ite_owner _ _ _ _ _ _ _ h0 h1 h2 =>
            rw [(lem_proj_bot h0).mpr hp.2] at hRed
            cases hRed
        | ite_obs_in _ _ _ _ _ _ _ _ hpM _ _ _ _ _ _ => exact absurd hpM hp.2
        | ite_obs_out _ _ _ _ _ _ _ _ _ _ _ _ hMerge =>
            cases hMerge with
            | merge_bot => exact absurd hRed (by intro h; cases h)
            | merge_offer _ _ _ _ _ _ => cases hRed; exact ⟨_, _, rfl⟩
      obtain ⟨q, l₀, rfl⟩ := this
      exact ⟨(by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩),
        (by rintro ⟨⟩)⟩
  | handle => simp [NoHandle] at hnh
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
        (by rintro _ _ ⟨⟩), (by rintro ⟨⟩)⟩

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
      (l = .silent → ∃ ps ΔM', ChoreoRed F D (ctxM.boundVariables ++ []) ΔM (.parts ps) ΔM' ∧
        r ∈ ps) := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  obtain ⟨ctxV, ΔV, ctxM, ΔM, rfl, hMf, he, hsΔ, hStpV, hStpM, hRedexV, hRedexM, hAg⟩ :=
    view_activity hM hNF hv hQ hStep
  -- the view is in normal form too, so the redex is not a `.norm` redex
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
  -- the projection decomposes as a network context around the redex's projection
  obtain ⟨netCtx, -, hCtx⟩ := lem_proj_evalCtx (projCEffSigs F) D_n hWFDn hΓ hv.typed
    (hStpV.toA (Choreo.TightC.fill r ctxV [] ΔV hv.tight).1) hQ
  obtain ⟨nf, hnf, hIn, -⟩ := hCtx ΔV P Θ T [] hv.typed hQ
  have hfill : P = netCtx.fill nf := by
    have := hIn hrΔ
    rwa [Network.ClosedProc.of_typed_nil
      (by simpa [projCtx] using proj_type_preservation F D hWFF hWFD hΓ D_n hDn hv.typed r P hQ)
      0 ctxV.depth] at this
  rw [ProjChoreo.inj_eq hnf hQδ] at hfill
  -- the redex itself can step
  obtain ⟨l', δ', hδ⟩ := lem_proj_redex_to_redex hWFF hWFD hΓ' D_n hDn hTΔ
    (by simpa [List.append_nil] using hRedexV) hNotNorm Qδ hQδ
  have hStep' : Network.ProcStep (projCEffSigs F) D_n P l' (netCtx.fill δ') := by
    rw [hfill]; exact .step Qδ δ' netCtx l' hδ
  have hSame := (DF.ProcStep.det hWFFn hWFDn hStep hStep' (DF.ProjChoreo.nd hQ).offerNodup).1
  obtain ⟨c1, c2, c3, c4⟩ := redex_label (by simpa [List.append_nil] using hRedexV) hNotNorm
    (Choreo.NoHandle.fill ctxV hv.nh).1 hQδ hδ
  refine ⟨ctxM, ΔM, hMf, hStpM, ?_, ?_, ?_, ?_⟩
  · rintro q c rfl
    cases l' <;> simp [DF.SameAct] at hSame
    obtain ⟨rfl, rfl⟩ := hSame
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
    cases l' <;> simp [DF.SameAct] at hSame
    subst hSame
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
      have htV := (Choreo.TightC.fill r ctxV [] _ hv.tight).2
      have htM := (Choreo.TightC.fill r ctxM [] _ (by rw [← hMf]; exact hM.2.2 r)).2
      simp only [List.append_nil, TightC] at htV htM
      exact by
        simpa [List.append_nil] using
          (Choreo.tight_pn_iff r m2 m' hm1 htV.2 htM.2 (by simpa using hAg)).mpr
            (by simpa [List.append_nil] using hc)
  · rintro q l₀ rfl
    cases l' <;> simp [DF.SameAct] at hSame
    obtain ⟨rfl, rfl⟩ := hSame
    obtain ⟨m, hΔ⟩ := c3 _ _ rfl
    subst hΔ
    rcases ΔM with _ | _ | _ | _ | ⟨p'', q'', l'', m''⟩ | _ | _ | _ <;>
      simp [Same, Choreo.eraseAnn] at hsΔ
    obtain ⟨rfl, rfl, rfl, -⟩ := hsΔ
    exact ⟨m'', rfl⟩
  · rintro rfl
    cases l' <;> simp [DF.SameAct] at hSame
    obtain ⟨ps, ΔV', hRedV, hps⟩ := c4 rfl
    have htV := (Choreo.TightC.fill r ctxV [] ΔV hv.tight).2
    have htM := (Choreo.TightC.fill r ctxM [] ΔM (by rw [← hMf]; exact hM.2.2 r)).2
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

end Sound

end Choreff

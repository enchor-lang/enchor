import Choreff.Bisim.RecvTrack
import Choreff.Bisim.Soundness

/-!
# Discharging the typed-result premise

`Prophecy.net_soundness` and `Prophecy.net_completeness` ask that the network step's result be typed.  Only a
receive can break this in general (`NTRecv` types `recv p : ⊥ → τ` for any `τ`, so a received
constant need not fit).  For a network related to a typed choreography it does fit:

* the receiver's pending receive persists along its `⇝*` chain (`recv_track`), so the
  projection receives from the same sender, and the sender's side pins the
  choreography redex down to `com p q (c@p)`;
* that `com` step's projection at `q` receives `c` into a term `⇝*` the (typed) projection of
  the successor; prophecy completeness replays it on the network process, determinism makes
  the replay *the* network step, and a typed chain's source is typed.

`TypedRel.step_typed`: every network step of a related network (at a normal form) has a
typed result.
-/

namespace Choreff

open Choreo (ChoreoRed pnCExp pnVal TypedC SpineTight EvalCtx)
open Choreo (CExp)
open Network (Exp TypedN ProcDef)
open Prophecy (ProphecyProcRedStar recvRedex)

section StepTyped

variable {𝔽 : List Choreo.CEffSig} {𝔻 : List Choreo.CProcDef} {𝔻n : List ProcDef}

/-- A step that is not a receive keeps a typed process typed. -/
theorem nonrecv_result_typed {𝔽 : List Network.EffSig} {𝔻n : List ProcDef}
    (hWFFn : Network.WFEffSigs 𝔽) (hWFDn : Network.WFProcDefs 𝔽 𝔻n)
    {Θn : Network.PCtx} {τ : Network.Ty} {ē : EffSet} {Q R : Exp} {a : Network.Action}
    (hQ : TypedN 𝔽 𝔻n Θn [] Q τ ē) (hStep : Network.ProcStep 𝔽 𝔻n Q a R)
    (ha : ∀ q c, a ≠ .recv q c) : TypedN 𝔽 𝔻n Θn [] R τ ē := by
  -- a process waiting at a receive has no other action
  have noRecv : ∀ (ℰ : Network.EvalCtx) (q : PName), Q = ℰ.fill (recvRedex q) → False := by
    intro ℰ q hQeq
    have hs : Network.ProcStep 𝔽 𝔻n Q (.recv q true) (ℰ.fill (.val (.const true))) := by
      rw [hQeq]; exact .step _ _ ℰ _ (.recv q true)
    have := (Network.ProcStep.det hWFFn hWFDn hStep hs
      (by rw [hQeq]; exact Prophecy.recv_offerNodup)).1
    cases a <;> simp [Network.SameAct] at this
    exact ha _ _ rfl
  rcases Prophecy.step_result_typed_of hWFFn hWFDn hQ hStep
      (fun ℱ rest q c hQeq _ => (noRecv (ℱ :: rest) q hQeq).elim) with h | ⟨q, c, hQeq, -⟩
  · exact h
  · exact (noRecv [] q (by simpa using hQeq)).elim

/-- **A receive's result is typed** in a network related to a typed choreography in
normal form: the sender pins the choreography's `com` redex, whose projection at the
receiver is replayed on the network process by prophecy completeness. -/
theorem TypedRel.recv_typed (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hWFFn : Network.WFEffSigs (projCEffSigs 𝔽))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : CExp} {𝒩 : Network.Network}
    {p q : PName} {c : Bool} {ℰq : Network.EvalCtx} {Xp Xp' : Exp}
    (hB : TypedRel 𝔽 𝔻 𝔻n Θ T M 𝒩) (hNF : NormalForm 𝔽 𝔻 [] M)
    (hLq : 𝒩 q = ℰq.fill (recvRedex p))
    (hLp : 𝒩 p = Xp)
    (hSend : Network.ProcStep (projCEffSigs 𝔽) 𝔻n Xp (.send q c) Xp') :
    TypedN (projCEffSigs 𝔽) 𝔻n (Θ \ {q}) [] (ℰq.fill (.val (.const c)))
      (projTy T q) (projEffSet ∅ q) := by
  have hWFDn := proj_wfProcDefs hWFF hWFD hDn
  have hΓ : Choreo.WFTyCtx [] := by simp
  obtain ⟨Qq, hQq, cq⟩ := hB.rel q
  obtain ⟨Qp, hQp, cp⟩ := hB.rel p
  rw [hLq] at cq; rw [hLp] at cp
  have hTyQp := proj_type_preservation 𝔽 𝔻 hWFF hWFD hΓ 𝔻n hDn hB.typed p Qp hQp
  have hXp := cp.source_typed hWFFn hWFDn (by simpa [projCtx] using hTyQp)
  -- the sender's step, pushed to the projection
  have hXp' := nonrecv_result_typed hWFFn hWFDn hXp hSend (by simp)
  obtain ⟨P₃, hQpStep, -⟩ : ∃ P₃, Network.ProcStep (projCEffSigs 𝔽) 𝔻n Qp (.send q c) P₃ ∧
      ProphecyProcRedStar (projCEffSigs 𝔽) 𝔻n (Θ \ {p}) [] (projTy T p) (projEffSet ∅ p)
        Xp' P₃ := by
    rcases Prophecy.proc_soundness hWFFn hWFDn cp hSend hXp' (fun _ _ h => by cases h) with
      ⟨h, -⟩ | h | ⟨_, _, _, _, h, -, -⟩
    · cases h
    · exact h
    · cases h
  obtain ⟨ℰP, ΔP, hMeqP, hStpP, -, -, cs1, -, -, -, -⟩ :=
    proj_redex_label hWFF hWFD hDn hWFFn hB.typed hNF hQp hQpStep
  -- the receiver's projection receives from `p` too
  obtain ⟨ℰq', hQqEq⟩ := cq.recv_track hWFFn hWFDn ℰq rfl
  have hQqStep : Network.ProcStep (projCEffSigs 𝔽) 𝔻n Qq (.recv p c)
      (ℰq'.fill (.val (.const c))) := by
    rw [hQqEq]; exact .step _ _ _ _ (.recv p c)
  obtain ⟨ℰQ, ΔQ, hMeqQ, hStpQ, -, -, -, cs2, -, -, -⟩ :=
    proj_redex_label hWFF hWFD hDn hWFFn hB.typed hNF hQq hQqStep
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
  -- the receiver's step of the projection, `⇝*` the successor's (typed) projection
  obtain ⟨Y', Q'', hY', hQ'', hc⟩ := proj_step_active hWFF hWFD (a' := .recv p c) hDn hWFFn hB.typed hRedM
    hStpQ (by simp [pnCExp, pnVal])
    (fun _ _ hQa hQb => ⟨_, .step _ _ [] _ ((proj_com_redex hQa hQb).2.1 rfl), .refl⟩) hQq
  have hStepM : Choreo.ChoreoStep 𝔽 𝔻 [] (ℰP.fill (.app (.com p q) (.val (.const c p))))
      (.com p q) (ℰP.fill (.val (.const c q))) := .com p q ℰP _ _ hRedM hStpP hStpQ
  have hT' := Choreo.ChoreoStep.preservation hWFF hWFD (by simp) _ _ _ hB.typed hStepM
  have hT'' := hT'
  have hQ''ty := proj_type_preservation 𝔽 𝔻 hWFF hWFD hΓ 𝔻n hDn hT'' q Q'' hQ''
  have hY'ty := hc.source_typed hWFFn hWFDn (by simpa [projCtx] using hQ''ty)
  -- replay it on the network process: no silent step first, and the same result
  obtain ⟨S, P₄, hXS, hSP₄, hP₄⟩ := Prophecy.proc_completeness hWFFn hWFDn cq hY' hY'ty
  have hRecvX : Network.ProcStep (projCEffSigs 𝔽) 𝔻n (ℰq.fill (recvRedex p)) (.recv p c)
      (ℰq.fill (.val (.const c))) := .step _ _ _ _ (.recv p c)
  have hNd : Prophecy.OfferNodup (ℰq.fill (recvRedex p)) := Prophecy.recv_offerNodup
  have hS : S = ℰq.fill (recvRedex p) := by
    rcases hXS.cases_head with h | ⟨Z, hZ, -⟩
    · exact h.symm
    · have := (Network.ProcStep.det hWFFn hWFDn hRecvX hZ hNd).1
      simp [Network.SameAct] at this
  subst hS
  have hEq := (Network.ProcStep.det hWFFn hWFDn hRecvX hSP₄ hNd).2 rfl
  subst hEq
  exact hP₄.source_typed hWFFn hWFDn hY'ty

/-- **Every network step of a related network has a typed result** (at a normal form of the
choreography): the `hTy` premise of `Prophecy.net_soundness`/`net_completeness`, discharged in
`Prophecy.soundness`/`completeness`. -/
theorem TypedRel.step_typed (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hWFFn : Network.WFEffSigs (projCEffSigs 𝔽))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : CExp} {𝒩 𝒩' : Network.Network}
    {μ : Observable}
    (hB : TypedRel 𝔽 𝔻 𝔻n Θ T M 𝒩) (hNF : NormalForm 𝔽 𝔻 [] M)
    (hStep : Network.NetStep (projCEffSigs 𝔽) 𝔻n 𝒩 μ 𝒩') :
    ∀ r, TypedN (projCEffSigs 𝔽) 𝔻n (Θ \ {r}) [] (𝒩' r) (projTy T r) (projEffSet ∅ r) := by
  have hWFDn := proj_wfProcDefs hWFF hWFD hDn
  have hΓ : Choreo.WFTyCtx [] := by simp
  -- every process of `𝒩` is typed: it `⇝*`-reaches a typed projection
  have hTyN : ∀ r,
      TypedN (projCEffSigs 𝔽) 𝔻n (Θ \ {r}) [] (𝒩 r) (projTy T r) (projEffSet ∅ r) := by
    intro r
    obtain ⟨Q, hQ, hc⟩ := hB.rel r
    have := proj_type_preservation 𝔽 𝔻 hWFF hWFD hΓ 𝔻n hDn hB.typed r Q hQ
    exact hc.source_typed hWFFn hWFDn (by simpa [projCtx] using this)
  intro s
  cases hStep with
  | tau r ℰ P0 P0' _ hLk hRed =>
      by_cases hsr : s = r
      · subst hsr
        rw [Function.update_self]
        exact Network.ProcStep.preservation _ _ hWFFn hWFDn _ _ _ _ _ _ (hLk ▸ hTyN s)
          (.step _ _ ℰ _ hRed)
      · rw [Function.update_of_ne hsr]
        exact hTyN s
  | com p q ℰ₁ ℰ₂ P1 P1' P2 P2' _ c h1 h2 hR1 hR2 =>
      by_cases hsq : s = q
      · subst hsq
        rw [Function.update_self]
        cases hR2
        exact TypedRel.recv_typed hWFF hWFD hDn hWFFn hB hNF h2 h1 (.step _ _ ℰ₁ _ hR1)
      · rw [Function.update_of_ne hsq]
        by_cases hsp : s = p
        · subst hsp
          rw [Function.update_self]
          exact nonrecv_result_typed hWFFn hWFDn (h1 ▸ hTyN s) (.step _ _ ℰ₁ _ hR1) (by simp)
        · rw [Function.update_of_ne hsp]
          exact hTyN s
  | select p q ℰ₁ ℰ₂ P1 P1' P2 P2' _ l h1 h2 hR1 hR2 =>
      by_cases hsq : s = q
      · subst hsq
        rw [Function.update_self]
        exact nonrecv_result_typed hWFFn hWFDn (h2 ▸ hTyN s) (.step _ _ ℰ₂ _ hR2) (by simp)
      · rw [Function.update_of_ne hsq]
        by_cases hsp : s = p
        · subst hsp
          rw [Function.update_self]
          exact nonrecv_result_typed hWFFn hWFDn (h1 ▸ hTyN s) (.step _ _ ℰ₁ _ hR1) (by simp)
        · rw [Function.update_of_ne hsp]
          exact hTyN s

end StepTyped

end Choreff

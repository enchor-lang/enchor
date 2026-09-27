import Choreff.Bisim.RecvTrack

/-!
# Discharging the typed-result premise (branch `handler-muoffer`)

`net_soundness` (hence `gbisimH_sound`) asks that the network step's result be typed.  Only a
receive can break this in general (`NTRecv` types `recv p : ⊥ → τ` for any `τ`, so a received
constant need not fit).  For a network related to an official choreography it does fit:

* the receiver's pending receive persists along its `⇝*` chain (`recv_track`), so the
  official projection receives from the same sender, and the sender's side pins the
  choreography redex down to `com p q (c@p)`;
* that `com` step's projection at `q` receives `c` into a term `⇝*` the (typed) projection of
  the successor; prophecy completeness replays it on the network process, determinism makes
  the replay *the* network step, and a typed chain's source is typed.

`gbisimH_step_typed`: every network step of a related network (at a normal form) has a
typed result.
-/

namespace Choreff

open Choreo (ChoreoRed pnChoreo pnVal TypedC SpineTight EvalCtx)
open Choreo (Choreo)
open Network (Proc TypedN ProcDef)
open Prophecy (ProphecyProcRedStar recvRedex)

section GTyped

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D} {D_n : List ProcDef}

/-- A step that is not a receive keeps a typed process typed. -/
theorem nonrecv_result_typed {FSig : List Network.EffSig} {Dn : List ProcDef}
    (hWFFn : Network.WFEffSigs FSig) (hWFDn : Network.WFProcDefs FSig Dn)
    {Θn : Network.PCtx} {τ : Network.Ty} {ē : List Effect} {Q R : Proc} {μ : Network.PLabel}
    (hQ : TypedN FSig Dn Θn [] Q τ ē) (hStep : Network.ProcStep FSig Dn Q μ R)
    (hμ : ∀ q c, μ ≠ .recvL q c) : TypedN FSig Dn Θn [] R τ ē := by
  -- a process waiting at a receive has no other action
  have noRecv : ∀ (ctx : Network.EvalCtx) (q : PName), Q = ctx.fill (recvRedex q) → False := by
    intro ctx q hQeq
    have hs : Network.ProcStep FSig Dn Q (.recvL q .unit) (ctx.fill (.val (.const .unit))) := by
      rw [hQeq]; exact .step _ _ ctx _ (.recv q .unit)
    have := (DF.ProcStep.det hWFFn hWFDn hStep hs
      (by rw [hQeq]; exact Prophecy.recv_offerNodup)).1
    cases μ <;> simp [DF.SameAct] at this
    exact hμ _ _ rfl
  rcases Prophecy.step_result_typed_of hWFFn hWFDn hQ hStep
      (fun f rest q c hQeq _ => (noRecv (f :: rest) q hQeq).elim) with h | ⟨q, c, hQeq, -⟩
  · exact h
  · exact (noRecv [] q (by simpa using hQeq)).elim

/-- **A receive's result is typed** in a network related to an official choreography in
normal form: the sender pins the choreography's `com` redex, whose projection at the
receiver is replayed on the network process by prophecy completeness. -/
theorem gbisimH_recv_typed (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N : Network.Network}
    {p q : PName} {c : Const} {ctxq : Network.EvalCtx} {Xp Xp' : Proc}
    (hB : GBisimH F D hWFF hWFD D_n Θ T M N) (hNF : normalForm F D [] M)
    (hLq : N.lookup q = some (ctxq.fill (recvRedex p)))
    (hLp : N.lookup p = some Xp)
    (hSend : Network.ProcStep (projCEffSigs F) D_n Xp (.sendL q c) Xp') :
    TypedN (projCEffSigs F) D_n (Θ \ {q}) [] (ctxq.fill (.val (.const c)))
      (projTy T q) (projEffRow [] q) := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  have hΓ : ∀ t ∈ ([] : Choreo.TyCtx), Choreo.TyEffNodup t := by simp
  obtain ⟨Qq, hQq, cq⟩ := hB.rel.2 q _ hLq
  obtain ⟨Qp, hQp, cp⟩ := hB.rel.2 p _ hLp
  have hTyQp := proj_type_preservation F D hWFF hWFD hΓ D_n hDn hB.official.1 p Qp hQp
  have hXp := cp.source_typed hWFFn hWFDn (by simpa [projCtx] using hTyQp)
  -- the sender's step, pushed to the official projection
  have hXp' := nonrecv_result_typed hWFFn hWFDn hXp hSend (by simp)
  obtain ⟨P₃, hQpStep, -⟩ : ∃ P₃, Network.ProcStep (projCEffSigs F) D_n Qp (.sendL q c) P₃ ∧
      ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {p}) [] (projTy T p) (projEffRow [] p)
        Xp' P₃ := by
    rcases Prophecy.proc_soundness hWFFn hWFDn cp hSend hXp' (fun _ _ h => by cases h) with
      ⟨h, -⟩ | h | ⟨_, _, _, _, h, -, -⟩
    · cases h
    · exact h
    · cases h
  obtain ⟨ctxP, ΔP, hMeqP, hStpP, -, -, cs1, -, -, -, -⟩ :=
    g_redex_label_h hDn hWFFn hB.official.1 (hB.official.2 p) hNF hQp hQpStep
  -- the receiver's official projection receives from `p` too
  obtain ⟨ctxq', hQqEq⟩ := cq.recv_track hWFFn hWFDn ctxq rfl
  have hQqStep : Network.ProcStep (projCEffSigs F) D_n Qq (.recvL p c)
      (ctxq'.fill (.val (.const c))) := by
    rw [hQqEq]; exact .step _ _ _ _ (.recv p c)
  obtain ⟨ctxQ, ΔQ, hMeqQ, hStpQ, -, -, -, cs2, -, -, -⟩ :=
    g_redex_label_h hDn hWFFn hB.official.1 (hB.official.2 q) hNF hQq hQqStep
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
  -- the receiver's step of the official projection, `⇝*` the successor's (typed) projection
  obtain ⟨Y', Q'', hY', hQ'', hc⟩ := g_active (μ := .recvL p c) hDn hWFFn hB.official.1 hRedM
    (hStpQ.toA (SpineTight.fill q ctxP [] _ (hB.official.2 q)).1) (by simp [pnChoreo, pnVal])
    (fun _ _ hQa hQb => ⟨_, .step _ _ [] _ ((proj_com_redex hQa hQb).2.1 rfl), .refl _⟩) hQq
  have hStepM : Choreo.ChoreoStep F D [] (ctxP.fill (.app (.com p q) (.val (.const c p))))
      (.com p q) (ctxP.fill (.val (.const c q))) := .com p q ctxP _ _ hRedM hStpP hStpQ
  have hT' := Choreo.thm_preservation hWFF hWFD (by simp) _ _ _ hB.official.1 hStepM
  have hT'' := Choreo.spineRetightAll_typed hWFF hWFD Θ.toList hT'
  have hQ''ty := proj_type_preservation F D hWFF hWFD hΓ D_n hDn hT'' q Q'' hQ''
  have hY'ty := hc.source_typed hWFFn hWFDn (by simpa [projCtx] using hQ''ty)
  -- replay it on the network process: no silent step first, and the same result
  obtain ⟨S, P₄, hXS, hSP₄, hP₄⟩ := Prophecy.proc_completeness hWFFn hWFDn cq hY' hY'ty
  have hRecvX : Network.ProcStep (projCEffSigs F) D_n (ctxq.fill (recvRedex p)) (.recvL p c)
      (ctxq.fill (.val (.const c))) := .step _ _ _ _ (.recv p c)
  have hNd : Prophecy.OfferNodup (ctxq.fill (recvRedex p)) := Prophecy.recv_offerNodup
  have hS : S = ctxq.fill (recvRedex p) := by
    rcases hXS.cases_head with h | ⟨Z, hZ, -⟩
    · exact h.symm
    · have := (DF.ProcStep.det hWFFn hWFDn hRecvX hZ hNd).1
      simp [DF.SameAct] at this
  subst hS
  have hEq := (DF.ProcStep.det hWFFn hWFDn hRecvX hSP₄ hNd).2 rfl
  subst hEq
  exact hP₄.source_typed hWFFn hWFDn hY'ty

/-- **Every network step of a related network has a typed result** (at a normal form of the
official term): `gbisimH_sound`'s `hTy` premise. -/
theorem gbisimH_step_typed (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N N' : Network.Network}
    {μ : Network.NLabel}
    (hB : GBisimH F D hWFF hWFD D_n Θ T M N) (hNF : normalForm F D [] M)
    (hStep : Network.NetStep (projCEffSigs F) D_n N μ N') :
    ∀ r P, N'.lookup r = some P →
      TypedN (projCEffSigs F) D_n (Θ \ {r}) [] P (projTy T r) (projEffRow [] r) := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  have hΓ : ∀ t ∈ ([] : Choreo.TyCtx), Choreo.TyEffNodup t := by simp
  -- every process of `N` is typed: it `⇝*`-reaches a typed projection
  have hTyN : ∀ r P, N.lookup r = some P →
      TypedN (projCEffSigs F) D_n (Θ \ {r}) [] P (projTy T r) (projEffRow [] r) := by
    intro r P hP
    obtain ⟨Q, hQ, hc⟩ := hB.rel.2 r P hP
    have := proj_type_preservation F D hWFF hWFD hΓ D_n hDn hB.official.1 r Q hQ
    exact hc.source_typed hWFFn hWFDn (by simpa [projCtx] using this)
  intro s P hs
  cases hStep with
  | tau r ctx P0 P0' _ hLk hRed =>
      by_cases hsr : s = r
      · subst hsr
        rw [Finmap.lookup_insert] at hs
        cases hs
        exact Network.procStep_preservation _ _ hWFFn hWFDn _ _ _ _ _ _ (hTyN s _ hLk)
          (.step _ _ ctx _ hRed)
      · rw [Finmap.lookup_insert_of_ne _ hsr] at hs
        exact hTyN s P hs
  | com p q ctx1 ctx2 P1 P1' P2 P2' _ c h1 h2 hR1 hR2 =>
      by_cases hsq : s = q
      · subst hsq
        rw [Finmap.lookup_insert] at hs
        cases hs
        cases hR2
        exact gbisimH_recv_typed hDn hWFFn hB hNF h2 h1 (.step _ _ ctx1 _ hR1)
      · rw [Finmap.lookup_insert_of_ne _ hsq] at hs
        by_cases hsp : s = p
        · subst hsp
          rw [Finmap.lookup_insert] at hs
          cases hs
          exact nonrecv_result_typed hWFFn hWFDn (hTyN s _ h1) (.step _ _ ctx1 _ hR1) (by simp)
        · rw [Finmap.lookup_insert_of_ne _ hsp] at hs
          exact hTyN s P hs
  | select p q ctx1 ctx2 P1 P1' P2 P2' _ l h1 h2 hR1 hR2 =>
      by_cases hsq : s = q
      · subst hsq
        rw [Finmap.lookup_insert] at hs
        cases hs
        exact nonrecv_result_typed hWFFn hWFDn (hTyN s _ h2) (.step _ _ ctx2 _ hR2) (by simp)
      · rw [Finmap.lookup_insert_of_ne _ hsq] at hs
        by_cases hsp : s = p
        · subst hsp
          rw [Finmap.lookup_insert] at hs
          cases hs
          exact nonrecv_result_typed hWFFn hWFDn (hTyN s _ h1) (.step _ _ ctx1 _ hR1) (by simp)
        · rw [Finmap.lookup_insert_of_ne _ hsp] at hs
          exact hTyN s P hs

end GTyped

end Choreff

import Choreff.Projection
import Choreff.Choreo.Properties
import Choreff.Network.Semantics

-- Properties of Projection (§5.2 of choreo-par.lyx).
--
-- All proofs are sorry-stubs; statements follow the Lyx lemmas in order.
--
-- Convention for "p ∉ pn(M)":
--   The Lyx's pn(M) accounts for variable types via the context Γ.
--   The current pnChoreo function returns [] for variable nodes and therefore
--   under-approximates the true pn. Lemmas that rely on the precise pn are
--   marked with a TODO to switch to pnChoreoCtx once that is defined.
--
-- Projectability convention:
--   Theorems are stated only for projectable terms. Whenever a projection
--   projChoreo/projVal Γ p X appears that the lemma must treat as a value,
--   a hypothesis  hPX : proj... = some PX  is added and  PX  is used
--   directly in the conclusion, so proofs never need to peel off "some".

namespace Choreff

open Choreo (pnTy pnChoreo pnCHandler pnVal AnsCtx Frame EvalCtx TypedEC TypedC)
open Network  (ProcStep PLabel)

-- ─── Silent multi-step reduction on processes ─────────────────────────────────
-- Used in frame/context projection lemmas (Parts (2) of each).
-- (No Mathlib available; defined directly.)

private inductive ProcSilentSteps (D : List Network.ProcDef) :
    Network.Proc → Network.Proc → Prop where
  | refl (P : Network.Proc) : ProcSilentSteps D P P
  | step {P Q R : Network.Proc} :
      Network.ProcStep D P .silent Q →
      ProcSilentSteps D Q R →
      ProcSilentSteps D P R

-- ─── Bound handlers on a single Choreo.Frame ─────────────────────────────────
-- bh(ℱ) = the effect bound by this frame, if any.

private def Choreo.Frame.boundHandler : Choreo.Frame → Option Effect
  | .handle h => some h.eff
  | _         => none

-- ─── Bound handlers on a single Network.Frame ────────────────────────────────

private def Network.Frame.boundHandler : Network.Frame → Option Effect
  | .handle _ h => some h.eff
  | _           => none

-- ─── §5.2 Lemma 1: Projection of values is a value ───────────────────────────
--
-- If V is a choreographic value, then ⟦V⟧_p is a network value.
-- (Lemma lem-chor-val)

-- This lemma is encoded in the definition itself; projVal returns an Option Network.Val.

-- ─── §5.2 Lemma 2: Bottom iff not-participant ────────────────────────────────
--
-- ⟦M⟧_p = ⊥  iff  p ∉ pn(M).
-- (Lemma lem-chor-bot)
--
-- TODO: Replace pnChoreo with pnChoreoCtx Γ M (context-aware process names)
-- so that the variable case is handled correctly.
--
-- This lemma characterises projectability to ⊥; no extra hypothesis needed.

theorem lem_proj_bot
    (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (Θ : Choreo.PCtx) (Γ : List Choreo.Ty) (M : Choreo.Choreo)
    (τ : Choreo.Ty) (ē : List Effect)
    (p : PName)
    (hM : TypedC F D Θ Γ M τ ē) :
    projChoreo Γ p M = some (.val .bot) ↔ p ∉ pnChoreo Γ M := by
  sorry

-- ─── §5.2 Lemma 3: Projection commutes with substitution ─────────────────────
--
-- Let Θ ; Γ ⊢ let x:T = V in M : T' | ē.
-- Assume ⟦V⟧ₚ = v' (a network value) and ⟦M⟧_{T::Γ,p} = PM.
-- Then ⟦M[x := V]⟧_p = PM[x := v'].
-- (Lemma lem-proj-sub)

theorem lem_proj_subst
    (F  : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (Θ  : Choreo.PCtx) (Γ : List Choreo.Ty)
    (T  : Choreo.Ty) (V : Choreo.Val) (M : Choreo.Choreo)
    (T' : Choreo.Ty) (ē : List Effect) (p : PName)
    (hT  : TypedC F D Θ Γ (.letIn T (.val V) M) T' ē)
    (v'  : Network.Val)  (hPV : projVal Γ p V = some v')
    (PM  : Network.Proc) (hPM : projChoreo (T :: Γ) p M = some PM) :
    projChoreo Γ p (Choreo.substChoreo 0 V M) = some (Network.substProc 0 v' PM) := by
  sorry

-- ─── §5.2 Lemma 4: Modularity ────────────────────────────────────────────────
--
-- Let C be a choreographic context and M₁, M₂ with p ∉ pn(M₁), p ∉ pn(M₂).
-- If ⟦C[M₁]⟧_p = P then ⟦C[M₂]⟧_p = P.
-- (Lemma lem-modularity)
--
-- TODO: Define ChoreoCtx (single-hole choreographic context) for the full statement.
-- Until then, the lemma is stated for EvalCtx, which suffices for the Lyx proofs.

theorem lem_proj_modularity_evalCtx
    (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (Θ : Choreo.PCtx) (Γ : List Choreo.Ty)
    (ctx : Choreo.EvalCtx) (M1 M2 : Choreo.Choreo)
    (τ : Choreo.Ty) (ē : List Effect)
    (p : PName)
    (hM1 : TypedC F D Θ Γ M1 τ ē)
    (hM2 : TypedC F D Θ Γ M2 τ ē)
    (h1  : p ∉ pnChoreo Γ M1)
    (h2  : p ∉ pnChoreo Γ M2)
    (P   : Network.Proc) (hP : projChoreo Γ p (ctx.fill M1) = some P) :
    projChoreo Γ p (ctx.fill M2) = some P := by
  induction ctx with
  | nil =>
    unfold EvalCtx.fill
    unfold EvalCtx.fill at hP
    rw [←(lem_proj_bot F D Θ Γ M1 τ ē p hM1)] at h1
    rw [←(lem_proj_bot F D Θ Γ M2 τ ē p hM2)] at h2
    rw [←hP, h1, h2]
  | frame f rest => sorry
  | ans f rest => sorry

-- ─── §5.2 Lemma 5: Projection of answering contexts ─────────────────────────
--
-- Let 𝒜 be an answering context.
-- (1) If r ∉ pn(𝒜) and ⟦M⟧_r = PM, then ⟦𝒜[M]⟧_r = PM.
-- (2) If r ∈ pn(𝒜), then there exists a network EvalCtx B such that
--     for any M with ⟦M⟧_r = PM, we have ⟦𝒜[M]⟧_r = B[PM].
-- (Lemma lem-answering-ctx)

theorem lem_proj_ansCtx_out
    (Γ : List Choreo.Ty) (r : PName)
    (a : Choreo.AnsCtx) (M : Choreo.Choreo)
    (h  : r ∉ a.pn Γ)
    (PaM : Network.Proc) (PM : Network.Proc)
    (hPaM : projChoreo Γ r (a.fill M) = some PaM) (hPM : projChoreo (a.binders ++ Γ) r M = some PM) :
    PaM = PM := by
  cases a with
  | letA t m₁ =>
    simp [AnsCtx.pn] at h
    simp [AnsCtx.binders] at hPM
    simp [AnsCtx.fill, projChoreo, h, hPM, Option.bind] at hPaM
    simp [hPaM]
  | selA p q m₁ =>
    simp [AnsCtx.pn] at h
    simp [AnsCtx.binders] at hPM
    simp [AnsCtx.fill, projChoreo, h, hPM, Option.bind] at hPaM
    simp [hPaM]

-- TODO: Replace with degenerate context B
theorem lem_proj_ansCtx_in
    (Γ : List Choreo.Ty) (r : PName)
    (a : Choreo.AnsCtx) (M : Choreo.Choreo)
    (h : r ∈ a.pn Γ) :
    ∃ (B : Network.EvalCtx),
      ∀ (M' : Choreo.Choreo) (PM' : Network.Proc),
        projChoreo Γ r M' = some PM' →
        projChoreo Γ r (a.fill M') = some (B.fill PM') := by
  sorry

-- ─── §5.2 Lemma 6: Projection of frames ──────────────────────────────────────
--
-- Let ℱ_p̄ be a choreographic frame and r any role.
-- Then there exists a network frame 𝒻 with
--   𝒻.boundHandler = (ℱ_p̄.boundHandler >>= fun e => projEffect e r)
-- such that for any N' with ⟦N'⟧_r = PN':
--   (1) r ∈ pn(N') →  ⟦ℱ_p̄[N']⟧_r = 𝒻[PN']
--   (2) r ∉ pn(N') →  ∃ Q, ⟦ℱ_p̄[N']⟧_r = Q  and  𝒻[PN'] →^τ* Q
-- (Lemma lem-chor-frame)

theorem lem_proj_frame_out
    (D_n : List Network.ProcDef)
    (F : List Choreo.CEffSig)
    (D : List Choreo.CProcDef)
    (Θ : Choreo.PCtx)
    (Γ   : List Choreo.Ty)
    (M N : Choreo.Choreo) (f : Choreo.Frame)
    (τ   : Choreo.Ty) (ē : List Effect)
    (r   : PName)
    (hM  : M = f.fill N)
    (nM  : Network.Proc)
    (hMProj : projChoreo Γ r M = some nM)
    (hN  : TypedC F D Θ Γ N τ ē) :
    ∃ (nf : Network.Frame),
      nf.boundHandler = (f.boundHandler >>= fun e => projEffect e r) ∧
      ∀ (N' : Choreo.Choreo) (nN': Network.Proc),
        (hN': TypedC F D Θ Γ N' τ ē) →
        (hN'Proj : projChoreo Γ r N' = some nN') →
        (hr  : r ∉ pnChoreo Γ N') →
        ∃ Q, projChoreo Γ r (f.fill N') = some Q ∧
              ProcSilentSteps D_n (nf.fill nN') Q := by
  cases f with
  | appL m =>
    simp [hM, Frame.fill, projChoreo, Option.bind_eq_some_iff] at hMProj
    rcases hMProj with ⟨nN, hnN, nm, hnm⟩
    let nf := Network.Frame.appL nm
    exists nf
    simp [Network.Frame.boundHandler, Choreo.Frame.boundHandler]
    intros N' nN' hN' hN'Proj hr
    simp [Choreo.Frame.fill, Network.Frame.fill, nf, projChoreo, hN'Proj, hnm, hr]
    by_cases hrm: r ∈ pnChoreo Γ m
    · sorry
    · sorry
  | appR m => sorry
  | ite p mt me => sorry
  | letL t m => sorry
  | handle h => sorry

  theorem lem_proj_frame_in
    (D_n : List Network.ProcDef)
    (F : List Choreo.CEffSig)
    (D : List Choreo.CProcDef)
    (Θ : Choreo.PCtx)
    (Γ   : List Choreo.Ty)
    (M N : Choreo.Choreo) (f : Choreo.Frame)
    (τ   : Choreo.Ty) (ē : List Effect)
    (r   : PName)
    (hM  : M = f.fill N)
    (nM  : Network.Proc)
    (hMProj : projChoreo Γ r M = some nM)
    (hN  : TypedC F D Θ Γ N τ ē) :
    ∃ (nf : Network.Frame),
      nf.boundHandler = (f.boundHandler >>= fun e => projEffect e r) ∧
      ∀ (N' : Choreo.Choreo) (nN': Network.Proc),
        (hN': TypedC F D Θ Γ N' τ ē) →
        (hN'Proj : projChoreo Γ r N' = some nN') →
        (hr  : r ∈ pnChoreo Γ N') →
        projChoreo Γ r (f.fill N') = some (nf.fill nN') := by
  cases f with
  | appL m =>
    simp [hM, Frame.fill, projChoreo, Option.bind_eq_some_iff] at hMProj
    rcases hMProj with ⟨nN, hnN, nm, hnm⟩
    let nf := Network.Frame.appL nm
    exists nf
    simp [Network.Frame.boundHandler, Choreo.Frame.boundHandler]
    intros N' nN' hN' hN'Proj hr
    simp [Choreo.Frame.fill, Network.Frame.fill, nf, projChoreo, hN'Proj, hnm, hr]
  | appR v =>
    simp [hM, Frame.fill, projChoreo, Option.bind_eq_some_iff] at hMProj
    rcases hMProj with ⟨nV, ⟨nv, hnv⟩, nN, hnN⟩
    let nf := Network.Frame.appR nv
    exists nf
    simp [Network.Frame.boundHandler, Choreo.Frame.boundHandler]
    intros N' nN' hN' hN'Proj hr
    simp [Choreo.Frame.fill, Network.Frame.fill, nf, projChoreo, hN'Proj, hnv, hr]
  | ite p mt me =>
    simp [hM, Frame.fill, projChoreo, Option.bind_eq_some_iff] at hMProj
    rcases hMProj with ⟨nN, hnN, nmt, hnmt, nme, hnme, hProj⟩
    by_cases hrp: r = p
    · let nf := Network.Frame.ite nmt nme
      exists nf
      simp [Network.Frame.boundHandler, Choreo.Frame.boundHandler]
      intros N' nN' hN' hN'Proj hr
      simp [Choreo.Frame.fill, Network.Frame.fill, nf, projChoreo, hrp]
      rw [←hrp]
      simp [hN'Proj, hnmt, hnme]
    · by_cases hrN : r ∈ pnChoreo Γ N
      · simp [hrp, hrN, Option.bind_eq_some_iff] at hProj
        rcases hProj with ⟨nMerged, hnMerged, hnM⟩
        let nf := Network.Frame.appR (Network.Val.lam Network.Ty.bot nMerged)
        exists nf
        simp [Network.Frame.boundHandler, Choreo.Frame.boundHandler]
        intros N' nN' hN' hN'Proj hr
        simp [Choreo.Frame.fill, Network.Frame.fill, nf, projChoreo, hrp, hr, hN'Proj, hnmt, hnme, hnMerged]
      · simp [hrp, hrN] at hProj
        let nf := Network.Frame.appR (Network.Val.lam Network.Ty.bot nM)
        exists nf
        simp [Network.Frame.boundHandler, Choreo.Frame.boundHandler]
        intros N' nN' hN' hN'Proj hr
        simp [Choreo.Frame.fill, Network.Frame.fill, nf, projChoreo, hrp, hr, hN'Proj, hnmt, hnme, hProj]
  | letL t m =>
    simp [hM, Frame.fill, projChoreo, Option.bind_eq_some_iff] at hMProj
    rcases hMProj with ⟨nm ,hnm, hnM⟩
    let nf := Network.Frame.appR (Network.Val.lam (projTy t r) nm)
    exists nf
    simp [Network.Frame.boundHandler, Choreo.Frame.boundHandler]
    intros N' nN' hN' hN'Proj hr
    simp [Choreo.Frame.fill, Network.Frame.fill, nf, projChoreo, hN'Proj, hnm, ]
  | handle h => sorry

-- ─── §5.2 Lemma 7: Projection of evaluation contexts ────────────────────────
--
-- Let r be a role and ℰ_r a typed evaluation context.
-- Then there exists a network eval context ℰ with
--   ℰ.boundHandlers = projEffRow (ℰ_r.boundHandlers) r
-- such that for any N' with ⟦N'⟧_r = PN':
--   (1) r ∈ pn(N') →  ⟦ℰ_r[N']⟧_r = ℰ[PN']
--   (2) r ∉ pn(N') →  ∃ Q, ⟦ℰ_r[N']⟧_r = Q  and  ℰ[PN'] →^τ* Q
-- (Lemma lem-context-preserve)

theorem lem_proj_evalCtx
    (F   : List Choreo.CEffSig) (D_c : List Choreo.CProcDef) (D_n : List Network.ProcDef)
    (Θ Θ' : Choreo.PCtx)
    (Γ   : List Choreo.Ty) (T T' : Choreo.Ty) (ē : List Effect)
    (ctx : Choreo.EvalCtx) (r : PName)
    (hCtx : TypedEC F D_c Θ Γ ctx Θ' T T' ē) :
    ∃ (netCtx : Network.EvalCtx),
      netCtx.boundHandlers = projEffRow ctx.boundHandlers r ∧
      ∀ (N' : Choreo.Choreo),
        -- Part (1): r participates in N'
        (r ∈ pnChoreo Γ N' →
          ∀ (PN' : Network.Proc), projChoreo Γ r N' = some PN' →
            projChoreo Γ r (ctx.fill N') = some (netCtx.fill PN')) ∧
        -- Part (2): r does not participate in N'
        (r ∉ pnChoreo Γ N' →
          ∀ (PN' : Network.Proc), projChoreo Γ r N' = some PN' →
            ∃ Q, projChoreo Γ r (ctx.fill N') = some Q ∧
                 ProcSilentSteps D_n (netCtx.fill PN') Q) := by
  sorry

-- ─── §5.2 Lemma 8: Distinct-process context projection ───────────────────────
--
-- Let p, r be distinct roles and ℰ_r a typed evaluation context for r.
-- Then there exists a network eval context 𝒪 such that for any N' with ⟦N'⟧_p = PN':
--   (1) p ∈ pn(N') →  ⟦ℰ_r[N']⟧_p = 𝒪[PN']
--   (2) p ∉ pn(N') →  ∃ Q, ⟦ℰ_r[N']⟧_p = Q  and  𝒪[PN'] →^τ* Q
-- (Lemma lem-distinct-proc)

theorem lem_proj_distinct
    (F   : List Choreo.CEffSig) (D_c : List Choreo.CProcDef) (D_n : List Network.ProcDef)
    (Θ Θ' : Choreo.PCtx)
    (Γ   : List Choreo.Ty) (T T' : Choreo.Ty) (ē : List Effect)
    (ctx : Choreo.EvalCtx) (p r : PName)
    (hne  : p ≠ r)
    (hCtx : TypedEC F D_c Θ Γ ctx Θ' T T' ē) :
    ∃ (netCtx : Network.EvalCtx),
      ∀ (N' : Choreo.Choreo),
        -- Part (1): p participates in N'
        (p ∈ pnChoreo Γ N' →
          ∀ (PN' : Network.Proc), projChoreo Γ p N' = some PN' →
            projChoreo Γ p (ctx.fill N') = some (netCtx.fill PN')) ∧
        -- Part (2): p does not participate in N'
        (p ∉ pnChoreo Γ N' →
          ∀ (PN' : Network.Proc), projChoreo Γ p N' = some PN' →
            ∃ Q, projChoreo Γ p (ctx.fill N') = some Q ∧
                 ProcSilentSteps D_n (netCtx.fill PN') Q) := by
  sorry

-- ─── §5.2 Lemma 9: Redex maps to redex ──────────────────────────────────────
--
-- Let Δ be a redex at r that is not an (app) or (commute) redex,
-- and assume ⟦Δ⟧_r = Pδ.
-- Then Pδ steps: there exist lbl and δ' such that Pδ →^lbl δ'.
-- (Lemma lem-redex-to-redex)

theorem lem_proj_redex_to_redex
    (F   : List Choreo.CEffSig) (D_c : List Choreo.CProcDef) (D_n : List Network.ProcDef)
    (Θ   : Choreo.PCtx) (Γ : List Choreo.Ty)
    (Δ   : Choreo.Choreo) (r : PName)
    -- Δ is a non-app, non-commute redex at r
    (hRed    : ∃ lbl Δ', Choreo.ChoreoRed D_c Γ Δ lbl Δ' ∧ lbl ≠ .norm)
    (hNotApp : ∀ v M, Δ ≠ .app (.val v) M)
    (hT      : ∃ T ē, TypedC F D_c Θ Γ Δ T ē)
    (Pδ : Network.Proc) (hPδ : projChoreo Γ r Δ = some Pδ) :
    ∃ (lbl : Network.PLabel) (δ' : Network.Proc),
      Network.ProcStep D_n Pδ lbl δ' := by
  sorry

end Choreff

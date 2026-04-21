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

theorem lem_proj_val_is_val
    (Γ : List Choreo.Ty) (p : PName) (V : Choreo.Val) :
    ∃ v' : Network.Val, projVal Γ p V = some (.val v') := by
  sorry

-- ─── §5.2 Lemma 2: Bottom iff not-participant ────────────────────────────────
--
-- ⟦M⟧_p = ⊥  iff  p ∉ pn(M).
-- (Lemma lem-chor-bot)
--
-- TODO: Replace pnChoreo with pnChoreoCtx Γ M (context-aware process names)
-- so that the variable case is handled correctly.

theorem lem_proj_bot
    (Γ : List Choreo.Ty) (p : PName) (M : Choreo.Choreo) :
    projChoreo Γ p M = some (.val .bot) ↔ p ∉ pnChoreo Γ M := by
  sorry

-- ─── §5.2 Lemma 3: Projection commutes with substitution ─────────────────────
--
-- Let Θ ; Γ ⊢ let x:T = V in M : T' | ē.
-- Then for any p:
--   ⟦M[x := V]⟧_p  =  ⟦M⟧_p[x := ⟦V⟧_p]
-- (Lemma lem-proj-sub)

theorem lem_proj_subst
    (F  : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (Θ  : Choreo.PCtx) (Γ : List Choreo.Ty)
    (T  : Choreo.Ty) (V : Choreo.Val) (M : Choreo.Choreo)
    (T' : Choreo.Ty) (ē : List Effect) (p : PName)
    (hT : TypedC F D Θ Γ (.letIn T (.val V) M) T' ē) :
    projChoreo Γ p (Choreo.substChoreo 0 V M) =
      projChoreo (T :: Γ) p M >>= fun PM =>
      projVal Γ p V           >>= fun PV =>
      match PV with
      | .val v' => some (Network.substProc 0 v' PM)
      | _       => none := by
  sorry

-- ─── §5.2 Lemma 4: Modularity ────────────────────────────────────────────────
--
-- Let C be a choreographic context (a choreography with a hole) and
-- M₁, M₂ choreographies with p ∉ pn(M₁) and p ∉ pn(M₂).
-- Then ⟦C[M₁]⟧_p = ⟦C[M₂]⟧_p.
-- (Lemma lem-modularity)
--
-- TODO: Define ChoreoCtx (single-hole choreographic context) for the full statement.
-- Until then, the lemma is stated for EvalCtx, which suffices for the Lyx proofs.

theorem lem_proj_modularity_evalCtx
    (Γ : List Choreo.Ty) (p : PName)
    (ctx : Choreo.EvalCtx) (M1 M2 : Choreo.Choreo)
    (h1 : p ∉ pnChoreo Γ M1)
    (h2 : p ∉ pnChoreo Γ M2) :
    projChoreo Γ p (ctx.fill M1) = projChoreo Γ p (ctx.fill M2) := by
  sorry

-- ─── §5.2 Lemma 5: Projection of answering contexts ─────────────────────────
--
-- Let 𝒜 be an answering context.
-- (1) If r ∉ pn(𝒜), then ⟦𝒜[M]⟧_r = ⟦M⟧_r for any M.
-- (2) If r ∈ pn(𝒜), then there exists a network EvalCtx B such that
--     ⟦𝒜[M]⟧_r = ⟦M⟧_r >>= fun PM => some (B.fill PM)  for any M.
-- (Lemma lem-answering-ctx)

theorem lem_proj_ansCtx_out
    (Γ : List Choreo.Ty) (r : PName)
    (a : Choreo.AnsCtx) (M : Choreo.Choreo)
    (h : r ∉ a.pn Γ) :
    projChoreo Γ r (a.fill M) = projChoreo Γ r M := by
  sorry

theorem lem_proj_ansCtx_in
    (Γ : List Choreo.Ty) (r : PName)
    (a : Choreo.AnsCtx) (M : Choreo.Choreo)
    (h : r ∈ a.pn Γ) :
    ∃ (B : Network.EvalCtx),
      ∀ M',
        projChoreo Γ r (a.fill M') =
          projChoreo Γ r M' >>= fun PM' => some (B.fill PM') := by
  sorry

-- ─── §5.2 Lemma 6: Projection of frames ──────────────────────────────────────
--
-- Let ℱ_p̄ be a choreographic frame and r any role.
-- Then there exists a network frame 𝒻 with
--   𝒻.boundHandler = (ℱ_p̄.boundHandler >>= fun e => projEffect e r)
-- such that for any N':
--   (1) r ∈ pn(N') →  𝒻[⟦N'⟧_r] = ⟦ℱ_p̄[N']⟧_r
--   (2) r ∉ pn(N') →  𝒻[⊥] →^τ* ⟦ℱ_p̄[N']⟧_r
-- (Lemma lem-chor-frame)

theorem lem_proj_frame
    (D_n : List Network.ProcDef)
    (Γ   : List Choreo.Ty)
    (f   : Choreo.Frame)
    (r   : PName) :
    ∃ (nf : Network.Frame),
      nf.boundHandler = (f.boundHandler >>= fun e => projEffect e r) ∧
      ∀ (N' : Choreo.Choreo),
        -- Part (1): r participates in N'
        (r ∈ pnChoreo Γ N' →
          projChoreo Γ r (f.fill N') =
            projChoreo Γ r N' >>= fun PN' => some (nf.fill PN')) ∧
        -- Part (2): r does not participate in N'
        (r ∉ pnChoreo Γ N' →
          ∀ PN', projChoreo Γ r N' = some PN' →
            ∃ Q, projChoreo Γ r (f.fill N') = some Q ∧
                 ProcSilentSteps D_n (nf.fill PN') Q) := by
  sorry

-- ─── §5.2 Lemma 7: Projection of evaluation contexts ────────────────────────
--
-- Let r be a role and ℰ_r a typed evaluation context.
-- Then there exists a network eval context ℰ with
--   ℰ.boundHandlers = projEffRow (ℰ_r.boundHandlers) r
-- such that for any N':
--   (1) r ∈ pn(N') →  ℰ[⟦N'⟧_r] = ⟦ℰ_r[N']⟧_r
--   (2) r ∉ pn(N') →  ℰ[⊥] →^τ* ⟦ℰ_r[N']⟧_r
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
          projChoreo Γ r (ctx.fill N') =
            projChoreo Γ r N' >>= fun PN' => some (netCtx.fill PN')) ∧
        -- Part (2): r does not participate in N'
        (r ∉ pnChoreo Γ N' →
          ∀ PN', projChoreo Γ r N' = some PN' →
            ∃ Q, projChoreo Γ r (ctx.fill N') = some Q ∧
                 ProcSilentSteps D_n (netCtx.fill PN') Q) := by
  sorry

-- ─── §5.2 Lemma 8: Distinct-process context projection ───────────────────────
--
-- Let p, r be distinct roles and ℰ_r a typed evaluation context for r.
-- Then there exists a network eval context 𝒪 such that for any N':
--   (1) p ∈ pn(N') →  𝒪[⟦N'⟧_p] = ⟦ℰ_r[N']⟧_p
--   (2) p ∉ pn(N') →  𝒪[⊥] →^τ* ⟦ℰ_r[N']⟧_p
-- (Lemma lem-distinct-proc)

theorem lem_proj_distinct
    (F   : List Choreo.CEffSig) (D_c : List Choreo.CProcDef) (D_n : List Network.ProcDef)
    (Θ Θ' : Choreo.PCtx)
    (Γ   : List Choreo.Ty) (T T' : Choreo.Ty) (ē : List Effect)
    (ctx : Choreo.EvalCtx) (p r : PName)
    (hne : p ≠ r)
    (hCtx : TypedEC F D_c Θ Γ ctx Θ' T T' ē) :
    ∃ (netCtx : Network.EvalCtx),
      ∀ (N' : Choreo.Choreo),
        -- Part (1): p participates in N'
        (p ∈ pnChoreo Γ N' →
          projChoreo Γ p (ctx.fill N') =
            projChoreo Γ p N' >>= fun PN' => some (netCtx.fill PN')) ∧
        -- Part (2): p does not participate in N'
        (p ∉ pnChoreo Γ N' →
          ∀ PN', projChoreo Γ p N' = some PN' →
            ∃ Q, projChoreo Γ p (ctx.fill N') = some Q ∧
                 ProcSilentSteps D_n (netCtx.fill PN') Q) := by
  sorry

-- ─── §5.2 Lemma 9: Redex maps to redex ──────────────────────────────────────
--
-- Let Δ be a redex at r that is not an (app) or (commute) redex.
-- Then ⟦Δ⟧_r = δ for some network-level redex δ, i.e.,
-- there exists lbl and δ' such that δ →^lbl δ'.
-- (Lemma lem-redex-to-redex)

theorem lem_proj_redex_to_redex
    (F   : List Choreo.CEffSig) (D_c : List Choreo.CProcDef) (D_n : List Network.ProcDef)
    (Θ   : Choreo.PCtx) (Γ : List Choreo.Ty)
    (Δ   : Choreo.Choreo) (r : PName)
    -- Δ is a non-app, non-commute redex at r
    (hRed    : ∃ lbl Δ', Choreo.ChoreoRed D_c Γ Δ lbl Δ' ∧ lbl ≠ .norm)
    (hNotApp : ∀ v M, Δ ≠ .app (.val v) M)
    (hT      : ∃ T ē, TypedC F D_c Θ Γ Δ T ē) :
    ∃ (δ : Network.Proc) (lbl : Network.PLabel) (δ' : Network.Proc),
      projChoreo Γ r Δ = some δ ∧
      Network.ProcStep D_n δ lbl δ' := by
  sorry

end Choreff

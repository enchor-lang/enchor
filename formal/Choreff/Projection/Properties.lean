import Choreff.Projection
import Choreff.Choreo.Properties
import Choreff.Network.Semantics

-- Properties of Projection (§5.2 of choreo-par.lyx).
--
-- Convention: F D are the global effect/process signatures shared throughout.
-- Every ProjChoreo/ProjVal constructor carries a TypedC hypothesis internally,
-- so theorem statements no longer need a separate TypedC hypothesis — it is
-- extracted by case-analysis on the projection derivation.

namespace Choreff

open Choreo (pnTy pnChoreo pnCHandler pnVal AnsCtx Frame EvalCtx TypedEC TypedC PCtx)
open Network  (ProcStep PLabel)

-- ─── Silent multi-step reduction on processes ─────────────────────────────────

private inductive ProcSilentSteps (D : List Network.ProcDef) :
    Network.Proc → Network.Proc → Prop where
  | refl (P : Network.Proc) : ProcSilentSteps D P P
  | step {P Q R : Network.Proc} :
      Network.ProcStep D P .silent Q →
      ProcSilentSteps D Q R →
      ProcSilentSteps D P R

-- ─── Bound handlers ───────────────────────────────────────────────────────────

private def Choreo.Frame.boundHandler : Choreo.Frame → Option Effect
  | .handle h => some h.eff
  | _         => none

private def Network.Frame.boundHandler : Network.Frame → Option Effect
  | .handle _ h => some h.eff
  | _           => none

-- ─── §5.2 Lemma 1 ────────────────────────────────────────────────────────────
-- Encoded in the definition: ProjVal F D returns a Network.Val.

-- ─── §5.2 Lemma 2: Bottom iff not-participant ────────────────────────────────
-- TODO: Replace pnChoreo with pnChoreoCtx (context-aware).

theorem lem_proj_bot
    (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (Γ : List Choreo.Ty) (M : Choreo.Choreo) (p : PName) :
    ProjChoreo F D Γ p M (.val .bot) ↔ p ∉ pnChoreo Γ M := by
  sorry

-- ─── §5.2 Lemma 3: Projection commutes with substitution ─────────────────────

theorem lem_proj_subst
    (F  : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (Γ : List Choreo.Ty) (T : Choreo.Ty) (V : Choreo.Val) (M : Choreo.Choreo)
    (p : PName)
    (v'  : Network.Val)  (hPV : ProjVal F D Γ p V v')
    (PM  : Network.Proc) (hPM : ProjChoreo F D (T :: Γ) p M PM) :
    ProjChoreo F D Γ p (Choreo.substChoreo 0 V M) (Network.substProc 0 v' PM) := by
  sorry

-- ─── §5.2 Lemma 4: Modularity ────────────────────────────────────────────────

theorem lem_proj_modularity_evalCtx
    (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (Γ : List Choreo.Ty) (ctx : Choreo.EvalCtx)
    (M1 M2 : Choreo.Choreo) (p : PName)
    (h1 : p ∉ pnChoreo Γ M1) (h2 : p ∉ pnChoreo Γ M2)
    (P : Network.Proc) (hP : ProjChoreo F D Γ p (ctx.fill M1) P) :
    ProjChoreo F D Γ p (ctx.fill M2) P := by
  sorry

-- ─── §5.2 Lemma 5: Projection of answering contexts ─────────────────────────

theorem lem_proj_ansCtx_out
    (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (Γ : List Choreo.Ty) (r : PName)
    (a : Choreo.AnsCtx) (M : Choreo.Choreo)
    (h    : r ∉ a.pn Γ)
    (PaM PM : Network.Proc)
    (hPaM : ProjChoreo F D Γ r (a.fill M) PaM)
    (hPM  : ProjChoreo F D (a.binders ++ Γ) r M PM) :
    PaM = PM := by
  sorry

theorem lem_proj_ansCtx_in
    (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (Γ : List Choreo.Ty) (r : PName)
    (a : Choreo.AnsCtx) (h : r ∈ a.pn Γ) :
    ∃ (B : Network.EvalCtx),
      ∀ (M' : Choreo.Choreo) (PM' : Network.Proc),
        ProjChoreo F D Γ r M' PM' →
        ProjChoreo F D Γ r (a.fill M') (B.fill PM') := by
  sorry

-- ─── §5.2 Lemma 6: Projection of frames ──────────────────────────────────────

theorem lem_proj_frame_out
    (F : List Choreo.CEffSig) (D_c : List Choreo.CProcDef)
    (D_n : List Network.ProcDef)
    (Γ : List Choreo.Ty) (M N : Choreo.Choreo) (f : Choreo.Frame) (r : PName)
    (hM  : M = f.fill N)
    (nM  : Network.Proc) (hMProj : ProjChoreo F D_c Γ r M nM) :
    ∃ (nf : Network.Frame),
      nf.boundHandler = (f.boundHandler >>= fun e => projEffect e r) ∧
      ∀ (N' : Choreo.Choreo) (nN' : Network.Proc),
        (hN'Proj : ProjChoreo F D_c Γ r N' nN') →
        (hr      : r ∉ pnChoreo Γ N') →
        ∃ Q, ProjChoreo F D_c Γ r (f.fill N') Q ∧
              ProcSilentSteps D_n (nf.fill nN') Q := by
  sorry

theorem lem_proj_frame_in
    (F : List Choreo.CEffSig) (D_c : List Choreo.CProcDef)
    (D_n : List Network.ProcDef)
    (Γ : List Choreo.Ty) (M N : Choreo.Choreo) (f : Choreo.Frame) (r : PName)
    (hM  : M = f.fill N)
    (nM  : Network.Proc) (hMProj : ProjChoreo F D_c Γ r M nM) :
    ∃ (nf : Network.Frame),
      nf.boundHandler = (f.boundHandler >>= fun e => projEffect e r) ∧
      ∀ (N' : Choreo.Choreo) (nN' : Network.Proc),
        (hN'Proj : ProjChoreo F D_c Γ r N' nN') →
        (hr      : r ∈ pnChoreo Γ N') →
        ProjChoreo F D_c Γ r (f.fill N') (nf.fill nN') := by
  sorry

-- ─── §5.2 Lemma 7: Projection of evaluation contexts ────────────────────────

theorem lem_proj_evalCtx
    (F   : List Choreo.CEffSig) (D_c : List Choreo.CProcDef) (D_n : List Network.ProcDef)
    (Θ Θ' : PCtx) (Γ : List Choreo.Ty) (T T' : Choreo.Ty) (ē ē' : List Effect)
    (ctx : Choreo.EvalCtx) (r : PName)
    (hCtx : TypedEC F D_c Θ Γ ctx Θ' T T' ē ē') :
    ∃ (netCtx : Network.EvalCtx),
      netCtx.boundHandlers = projEffRow ctx.boundHandlers r ∧
      ∀ (N' : Choreo.Choreo),
        (r ∈ pnChoreo Γ N' →
          ∀ (PN' : Network.Proc), ProjChoreo F D_c Γ r N' PN' →
            ProjChoreo F D_c Γ r (ctx.fill N') (netCtx.fill PN')) ∧
        (r ∉ pnChoreo Γ N' →
          ∀ (PN' : Network.Proc), ProjChoreo F D_c Γ r N' PN' →
            ∃ Q, ProjChoreo F D_c Γ r (ctx.fill N') Q ∧
                 ProcSilentSteps D_n (netCtx.fill PN') Q) := by
  sorry

-- ─── §5.2 Lemma 8: Distinct-process context projection ───────────────────────

theorem lem_proj_distinct
    (F   : List Choreo.CEffSig) (D_c : List Choreo.CProcDef) (D_n : List Network.ProcDef)
    (Θ Θ' : PCtx) (Γ : List Choreo.Ty) (T T' : Choreo.Ty) (ē ē' : List Effect)
    (ctx : Choreo.EvalCtx) (p r : PName)
    (hne  : p ≠ r)
    (hCtx : TypedEC F D_c Θ Γ ctx Θ' T T' ē ē') :
    ∃ (netCtx : Network.EvalCtx),
      ∀ (N' : Choreo.Choreo),
        (p ∈ pnChoreo Γ N' →
          ∀ (PN' : Network.Proc), ProjChoreo F D_c Γ p N' PN' →
            ProjChoreo F D_c Γ p (ctx.fill N') (netCtx.fill PN')) ∧
        (p ∉ pnChoreo Γ N' →
          ∀ (PN' : Network.Proc), ProjChoreo F D_c Γ p N' PN' →
            ∃ Q, ProjChoreo F D_c Γ p (ctx.fill N') Q ∧
                 ProcSilentSteps D_n (netCtx.fill PN') Q) := by
  sorry

-- ─── §5.2 Lemma 9: Redex maps to redex ──────────────────────────────────────

theorem lem_proj_redex_to_redex
    (F   : List Choreo.CEffSig) (D_c : List Choreo.CProcDef) (D_n : List Network.ProcDef)
    (Γ : List Choreo.Ty) (Δ : Choreo.Choreo) (r : PName)
    (hRed    : ∃ lbl Δ', Choreo.ChoreoRed F D_c Γ Δ lbl Δ' ∧ lbl ≠ .norm)
    (hNotApp : ∀ v M, Δ ≠ .app (.val v) M)
    (Pδ : Network.Proc) (hPδ : ProjChoreo F D_c Γ r Δ Pδ) :
    ∃ (lbl : Network.PLabel) (δ' : Network.Proc),
      Network.ProcStep D_n Pδ lbl δ' := by
  sorry

end Choreff

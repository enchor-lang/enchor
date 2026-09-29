import Choreff.Projection.Substitution
import Choreff.Projection.Rename
import Choreff.Choreo.EvalCtxShift

-- Projectability is preserved by reduction.
--
-- `ProjChoreo` is partial by design: an `ite` observer (or an out-of-scope
-- handler) needs its two branches to merge, which is Knowledge of Choice.  The
-- point of this file is that reduction never *creates* such an obligation:
-- `pn` only shrinks along a step, so the constructor choice at every
-- surrounding node can only move from `_in` towards `_bot`/`_obs`, and every
-- merge witness the reduct needs is one the redex already had (possibly
-- shifted).
--
-- Layout: per-layer decomposition/recomposition for `Frame`s and `AnsCtx`s,
-- congruence under an evaluation context, then the `.norm` steps.

namespace Choreff

open Choreo (pnTy pnChoreo pnCHandler pnVal TypedC PCtx Frame AnsCtx EvalCtx
  pnChoreo_substPNames)

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D} {p : PName}

-- ─── Shifting a filled frame ─────────────────────────────────────────────────

theorem Choreo.shiftChoreo_frame_fill (c d : Nat) (f : Frame) (N : Choreo.Choreo) :
    Choreo.shiftChoreo c d (f.fill N) = (Choreo.shiftFrame c d f).fill (Choreo.shiftChoreo c d N) := by
  cases f <;> rfl

-- ─── `pn` is monotone through one layer ─────────────────────────────────────

theorem pn_frame_fill_mono {Γ : Choreo.TyCtx} (f : Frame) {N N' : Choreo.Choreo}
    (h : pnChoreo Γ N' ⊆ pnChoreo Γ N) : pnChoreo Γ (f.fill N') ⊆ pnChoreo Γ (f.fill N) := by
  cases f <;> simp only [pnChoreo] <;> intro x hx <;>
    simp only [Finset.mem_union] at hx ⊢ <;> have := @h x <;> tauto

theorem pn_ans_fill_mono {Γ : Choreo.TyCtx} (a : AnsCtx) {N N' : Choreo.Choreo}
    (h : pnChoreo (a.binders ++ Γ) N' ⊆ pnChoreo (a.binders ++ Γ) N) :
    pnChoreo Γ (a.fill N') ⊆ pnChoreo Γ (a.fill N) := by
  cases a <;> simp only [AnsCtx.binders, pnChoreo, List.nil_append,
    List.singleton_append] at h ⊢ <;> intro x hx <;>
    simp only [Finset.mem_union] at hx ⊢ <;> have := @h x <;> tauto

-- ─── Frames ──────────────────────────────────────────────────────────────────

/-- A frame's hole always has a projection.  Most constructors carry it; the
ones that do not (`ite_obs_out`, `letIn_obs`, `handle_bot`) say `p ∉ pn(hole)`,
and then typing builds the `⊥` projection. -/
theorem proj_frame_hole {Θ : PCtx} {Γ : Choreo.TyCtx} {T : Choreo.Ty} {ē : List Effect}
    (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t) (f : Frame) {N : Choreo.Choreo} {P : Network.Proc}
    (hT : TypedC F D Θ Γ N T ē)
    (hM : ProjChoreo F D hWFF hWFD p Γ (f.fill N) P) :
    ∃ Q, ProjChoreo F D hWFF hWFD p Γ N Q := by
  cases f with
  | appR V =>
      cases hM with
      | app_in _ _ _ _ _ _ _ h2 => exact ⟨_, h2⟩
      | app_bot _ _ _ _ _ _ _ h2 => exact ⟨_, h2⟩
  | ite q mt me =>
      cases hM with
      | ite_owner _ _ _ _ _ _ _ h0 _ _ => exact ⟨_, h0⟩
      | ite_obs_in _ _ _ _ _ _ _ _ _ _ _ h0 _ _ _ => exact ⟨_, h0⟩
      | ite_obs_out =>
          exact ⟨_, lem_proj_bot_typed hT hWFF hWFD hΓ (by assumption)⟩
  | letL t m2 =>
      cases hM with
      | letIn_in _ _ _ _ _ _ _ h1 _ => exact ⟨_, h1⟩
      | letIn_obs =>
          rename_i hp _
          exact ⟨_, lem_proj_bot_typed hT hWFF hWFD hΓ (fun h => hp (Or.inr h))⟩
  | handle H =>
      cases hM with
      | handle_in _ _ _ _ _ _ h0 _ => exact ⟨_, h0⟩
      | handle_handler _ _ _ _ _ hpm _ _ =>
          exact ⟨_, lem_proj_bot_typed hT hWFF hWFD hΓ hpm⟩
      | handle_bot _ _ _ _ hpn =>
          exact ⟨_, lem_proj_bot_typed hT hWFF hWFD hΓ
            (fun h => hpn (Finset.mem_union_left _ h))⟩

/-- Replacing a frame's hole by a term with fewer participants keeps the whole
projectable.  Every merge witness is reused as is; the only constructor that
needs the new hole's projection when the old one did not carry it is
`handle_handler`, and `pn`-monotonicity keeps us out of that direction. -/
theorem proj_frame_recompose {Γ : Choreo.TyCtx} (f : Frame) {N N' : Choreo.Choreo}
    {P Q : Network.Proc}
    (hM : ProjChoreo F D hWFF hWFD p Γ (f.fill N) P)
    (hQ : ProjChoreo F D hWFF hWFD p Γ N' Q)
    (hpn : pnChoreo Γ N' ⊆ pnChoreo Γ N) :
    ∃ P', ProjChoreo F D hWFF hWFD p Γ (f.fill N') P' := by
  cases f with
  | appR V =>
      simp only [Frame.fill] at hM ⊢
      have hV : ∃ v, ProjVal F D hWFF hWFD p Γ V v := by
        cases hM with
        | app_in _ _ _ _ _ _ h1 _ => exact ⟨_, h1⟩
        | app_bot _ _ _ _ _ _ h1 _ => exact ⟨_, h1⟩
      obtain ⟨v, hv⟩ := hV
      by_cases hc : p ∈ pnVal Γ V ∨ p ∈ pnChoreo Γ N'
      · exact ⟨_, .app_in _ _ _ _ _ hc hv hQ⟩
      · exact ⟨_, .app_bot _ _ _ _ _ hc hv hQ⟩
  | ite q mt me =>
      simp only [Frame.fill] at hM ⊢
      cases hM with
      | ite_owner _ _ _ _ _ _ _ _ h1 h2 => exact ⟨_, .ite_owner _ _ _ _ _ _ _ hQ h1 h2⟩
      | ite_obs_in _ _ _ _ _ _ _ _ _ _ hpq _ h1 h2 hMerge =>
          by_cases hc : p ∈ pnChoreo Γ N'
          · exact ⟨_, .ite_obs_in _ _ _ _ _ _ _ _ hc q hpq hQ h1 h2 hMerge⟩
          · exact ⟨_, .ite_obs_out _ _ _ _ _ _ _ hc q hpq h1 h2 hMerge⟩
      | ite_obs_out =>
          have hpM : p ∉ pnChoreo Γ N := by assumption
          have hpq : p ≠ q := by assumption
          exact ⟨_, .ite_obs_out _ _ _ _ _ _ _ (fun h => hpM (hpn h)) q hpq
            (by assumption) (by assumption) (by assumption)⟩
  | letL t m2 =>
      simp only [Frame.fill] at hM ⊢
      cases hM with
      | letIn_in _ _ _ _ _ _ _ _ h2 =>
          by_cases hc : p ∈ pnTy t ∨ p ∈ pnChoreo Γ N'
          · exact ⟨_, .letIn_in _ _ _ _ _ _ hc hQ h2⟩
          · obtain ⟨P2', rfl⟩ := lem_proj_shift_recover h2 (fun h => hc (Or.inl h))
            exact ⟨_, .letIn_obs _ _ _ _ _ hc h2⟩
      | letIn_obs =>
          rename_i hp h2
          refine ⟨_, .letIn_obs _ _ _ _ _ ?_ h2⟩
          rintro (h | h)
          · exact hp (Or.inl h)
          · exact hp (Or.inr (hpn h))
  | handle H =>
      simp only [Frame.fill] at hM ⊢
      cases hM with
      | handle_in _ _ _ _ _ hps _ hh => exact ⟨_, .handle_in _ _ _ _ _ hps hQ hh⟩
      | handle_handler _ _ _ _ hps hpm _ hh =>
          by_cases hc : p ∈ pnChoreo Γ N' ∪ pnCHandler Γ H
          · exact ⟨_, .handle_handler _ _ _ _ hps (fun h => hpm (hpn h)) hc hh⟩
          · exact ⟨_, .handle_bot _ _ _ hps hc⟩
      | handle_bot _ _ _ hps hpn' =>
          refine ⟨_, .handle_bot _ _ _ hps ?_⟩
          simp only [Finset.mem_union, not_or] at hpn' ⊢
          exact ⟨fun h => hpn'.1 (hpn h), hpn'.2⟩

-- ─── Answering contexts ──────────────────────────────────────────────────────

theorem proj_ans_body {Γ : Choreo.TyCtx} (a : AnsCtx) {m : Choreo.Choreo} {P : Network.Proc}
    (hM : ProjChoreo F D hWFF hWFD p Γ (a.fill m) P) :
    ∃ Q, ProjChoreo F D hWFF hWFD p (a.binders ++ Γ) m Q := by
  cases a with
  | letA t m1 =>
      simp only [AnsCtx.fill, AnsCtx.binders, List.singleton_append] at hM ⊢
      cases hM with
      | letIn_in _ _ _ _ _ _ _ _ h2 => exact ⟨_, h2⟩
      | letIn_obs => rename_i _ h2; exact ⟨_, h2⟩
  | selA q r l =>
      simp only [AnsCtx.fill, AnsCtx.binders, List.nil_append] at hM ⊢
      cases hM with
      | select_sender _ _ _ _ _ _ h => exact ⟨_, h⟩
      | select_receiver _ _ _ _ _ _ h => exact ⟨_, h⟩
      | select_obs => rename_i _ _ h; exact ⟨_, h⟩

/-- An answering context's own projectability does not depend on its body, so
any projection of `𝒜[m]` lets us rebuild `𝒜[X]` from a projection of `X`. -/
theorem proj_ans_recompose {Γ : Choreo.TyCtx} (a : AnsCtx) {m X : Choreo.Choreo}
    {P Q : Network.Proc}
    (hM : ProjChoreo F D hWFF hWFD p Γ (a.fill m) P)
    (hX : ProjChoreo F D hWFF hWFD p (a.binders ++ Γ) X Q) :
    ∃ P', ProjChoreo F D hWFF hWFD p Γ (a.fill X) P' := by
  cases a with
  | letA t m1 =>
      simp only [AnsCtx.fill, AnsCtx.binders, List.singleton_append] at hM hX ⊢
      cases hM with
      | letIn_in _ _ _ _ _ _ hp h1 _ => exact ⟨_, .letIn_in _ _ _ _ _ _ hp h1 hX⟩
      | letIn_obs =>
          rename_i hp _
          obtain ⟨Q', rfl⟩ := lem_proj_shift_recover hX (fun h => hp (Or.inl h))
          exact ⟨_, .letIn_obs _ _ _ _ _ hp hX⟩
  | selA q r l =>
      simp only [AnsCtx.fill, AnsCtx.binders, List.nil_append] at hM hX ⊢
      cases hM with
      | select_sender _ _ _ _ _ hpq _ => exact ⟨_, .select_sender _ _ _ _ _ hpq hX⟩
      | select_receiver _ _ _ _ _ hpq _ => exact ⟨_, .select_receiver _ _ _ _ _ hpq hX⟩
      | select_obs => rename_i hpq hpr _; exact ⟨_, .select_obs _ _ _ _ _ _ hpq hpr hX⟩

-- `ChoreoRed.commute` does not change a term's participants.
theorem pnChoreo_commute (Γ : Choreo.TyCtx) (f : Choreo.Frame) (a : Choreo.AnsCtx)
    (m : Choreo.Choreo) :
    pnChoreo Γ (f.fill (a.fill m))
      = pnChoreo Γ (a.fill ((Choreo.shiftFrame 0 a.binderCount f).fill m)) := by
  cases a with
  | selA q r l =>
      have hfz : Choreo.shiftFrame 0 (Choreo.AnsCtx.binderCount (.selA q r l)) f = f := by
        cases f <;>
          simp [Choreo.shiftFrame, Choreo.AnsCtx.binderCount, Choreo.shiftChoreo_zero,
            Choreo.shiftVal_zero, Choreo.shiftCHandler_zero]
      rw [hfz]
      cases f <;>
        simp only [pnChoreo] <;>
        ext x <;> simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] <;> tauto
  | letA t m1 =>
      cases f with
      | appR V =>
          simp only [Choreo.Frame.fill, Choreo.shiftFrame,
            Choreo.AnsCtx.binderCount, pnChoreo]
          rw [show pnVal (t :: Γ) (Choreo.shiftVal 0 1 V) = pnVal Γ V from
            by simpa using Choreo.pnVal_shift [t] Γ V []]
          ext x; simp only [Finset.mem_union]; tauto
      | ite q mt me =>
          simp only [Choreo.Frame.fill, Choreo.shiftFrame,
            Choreo.AnsCtx.binderCount, pnChoreo]
          rw [show pnChoreo (t :: Γ) (Choreo.shiftChoreo 0 1 mt) = pnChoreo Γ mt from
            by simpa using Choreo.pnChoreo_shift [t] Γ mt [],
            show pnChoreo (t :: Γ) (Choreo.shiftChoreo 0 1 me) = pnChoreo Γ me from
            by simpa using Choreo.pnChoreo_shift [t] Γ me []]
          ext x; simp only [Finset.mem_union, Finset.mem_singleton]; tauto
      | letL ty2 m2 =>
          simp only [Choreo.Frame.fill, Choreo.shiftFrame,
            Choreo.AnsCtx.binderCount, pnChoreo]
          rw [show pnChoreo (ty2 :: t :: Γ) (Choreo.shiftChoreo 1 1 m2)
                = pnChoreo (ty2 :: Γ) m2 from
            by simpa using Choreo.pnChoreo_shift [t] Γ m2 [ty2]]
          ext x; simp only [Finset.mem_union]; tauto
      | handle H =>
          simp only [Choreo.Frame.fill, Choreo.shiftFrame,
            Choreo.AnsCtx.binderCount, pnChoreo]
          rw [show Choreo.pnCHandler (t :: Γ) (Choreo.shiftCHandler 0 1 H)
                = Choreo.pnCHandler Γ H from
            by simpa using Choreo.pnCHandler_shift [t] Γ H []]
          ext x; simp only [Finset.mem_union]; tauto



-- ─── Through a whole evaluation context ─────────────────────────────────────

theorem proj_evalCtx_hole (ctx : EvalCtx) :
    ∀ {Θ : PCtx} {Γ : Choreo.TyCtx} {T : Choreo.Ty} {ē : List Effect}
      {N : Choreo.Choreo} {P : Network.Proc},
      (∀ t ∈ Γ, Choreo.TyEffNodup t) →
      TypedC F D Θ Γ (ctx.fill N) T ē →
      ProjChoreo F D hWFF hWFD p Γ (ctx.fill N) P →
      ∃ Q, ProjChoreo F D hWFF hWFD p (ctx.boundVariables ++ Γ) N Q := by
  induction ctx with
  | nil => intro _ _ _ _ _ _ _ _ hM; exact ⟨_, by simpa [EvalCtx.fill, EvalCtx.boundVariables] using hM⟩
  | frame f rest ih =>
      intro Θ Γ T ē N P hΓ hT hM
      obtain ⟨Θ', T', ē', -, hTin, -⟩ :=
        Choreo.lem_effectsToContexts (ctx := .frame f .nil) hWFF hWFD hΓ
          (by simpa [EvalCtx.fill] using hT)
      simp only [EvalCtx.boundVariables, List.nil_append, EvalCtx.fill] at hTin hT hM ⊢
      obtain ⟨Qr, hQr⟩ := proj_frame_hole hΓ f hTin hM
      exact ih hΓ hTin hQr
  | ans a rest ih =>
      intro Θ Γ T ē N P hΓ hT hM
      simp only [EvalCtx.fill] at hT hM
      obtain ⟨Qr, hQr⟩ := proj_ans_body a hM
      cases a with
      | letA t m1 =>
          obtain ⟨-, hTt, -, hT2⟩ := Choreo.lem_inv_letIn hWFF hWFD hΓ hT
          have hΓ' : ∀ x ∈ t :: Γ, Choreo.TyEffNodup x := by
            intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exacts [hTt, hΓ x hx]
          obtain ⟨Q, hQ⟩ := ih hΓ' hT2 (by simpa [AnsCtx.binders] using hQr)
          exact ⟨Q, by simpa [EvalCtx.boundVariables] using hQ⟩
      | selA q r l =>
          obtain ⟨-, -, hT2⟩ := Choreo.lem_inv_sel hT
          obtain ⟨Q, hQ⟩ := ih hΓ hT2 (by simpa [AnsCtx.binders] using hQr)
          exact ⟨Q, by simpa [EvalCtx.boundVariables] using hQ⟩

/-- Congruence: replacing the hole of an evaluation context by a projectable
term with no more participants keeps the whole projectable. -/
theorem proj_evalCtx_congr (ctx : EvalCtx) :
    ∀ {Θ : PCtx} {Γ : Choreo.TyCtx} {T : Choreo.Ty} {ē : List Effect}
      {N N' : Choreo.Choreo} {P Q : Network.Proc},
      (∀ t ∈ Γ, Choreo.TyEffNodup t) →
      TypedC F D Θ Γ (ctx.fill N) T ē →
      ProjChoreo F D hWFF hWFD p Γ (ctx.fill N) P →
      ProjChoreo F D hWFF hWFD p (ctx.boundVariables ++ Γ) N' Q →
      pnChoreo (ctx.boundVariables ++ Γ) N' ⊆ pnChoreo (ctx.boundVariables ++ Γ) N →
      (∃ P', ProjChoreo F D hWFF hWFD p Γ (ctx.fill N') P') ∧
        pnChoreo Γ (ctx.fill N') ⊆ pnChoreo Γ (ctx.fill N) := by
  induction ctx with
  | nil =>
      intro _ _ _ _ _ _ _ _ _ _ _ hQ hpn
      simp only [EvalCtx.fill, EvalCtx.boundVariables, List.nil_append] at hQ hpn ⊢
      exact ⟨⟨_, hQ⟩, hpn⟩
  | frame f rest ih =>
      intro Θ Γ T ē N N' P Q hΓ hT hM hQ hpn
      obtain ⟨Θ', T', ē', -, hTin, -⟩ :=
        Choreo.lem_effectsToContexts (ctx := .frame f .nil) hWFF hWFD hΓ
          (by simpa [EvalCtx.fill] using hT)
      simp only [EvalCtx.boundVariables, List.nil_append, EvalCtx.fill] at hTin hT hM hQ hpn ⊢
      obtain ⟨Qr, hQr⟩ := proj_frame_hole hΓ f hTin hM
      obtain ⟨⟨P1, hP1⟩, hpn1⟩ := ih hΓ hTin hQr hQ hpn
      exact ⟨proj_frame_recompose f hM hP1 hpn1, pn_frame_fill_mono f hpn1⟩
  | ans a rest ih =>
      intro Θ Γ T ē N N' P Q hΓ hT hM hQ hpn
      simp only [EvalCtx.fill] at hT hM ⊢
      obtain ⟨Qr, hQr⟩ := proj_ans_body a hM
      cases a with
      | letA t m1 =>
          obtain ⟨-, hTt, -, hT2⟩ := Choreo.lem_inv_letIn hWFF hWFD hΓ hT
          have hΓ' : ∀ x ∈ t :: Γ, Choreo.TyEffNodup x := by
            intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exacts [hTt, hΓ x hx]
          simp only [EvalCtx.boundVariables, List.append_assoc, List.singleton_append] at hQ hpn
          obtain ⟨⟨P1, hP1⟩, hpn1⟩ :=
            ih hΓ' hT2 (by simpa [AnsCtx.binders] using hQr) hQ hpn
          exact ⟨proj_ans_recompose (.letA t m1) hM (by simpa [AnsCtx.binders] using hP1),
            pn_ans_fill_mono (.letA t m1) (by simpa [AnsCtx.binders] using hpn1)⟩
      | selA q r l =>
          obtain ⟨-, -, hT2⟩ := Choreo.lem_inv_sel hT
          simp only [EvalCtx.boundVariables] at hQ hpn
          obtain ⟨⟨P1, hP1⟩, hpn1⟩ :=
            ih hΓ hT2 (by simpa [AnsCtx.binders] using hQr) hQ hpn
          exact ⟨proj_ans_recompose (.selA q r l) hM (by simpa [AnsCtx.binders] using hP1),
            pn_ans_fill_mono (.selA q r l) (by simpa [AnsCtx.binders] using hpn1)⟩

-- ─── The `.norm` steps ───────────────────────────────────────────────────────

/-- A `.norm` notion of reduction at the top: `app` and `commute`.  Neither
changes the participants, and both only rearrange projections that already
exist. -/
theorem proj_norm_red_preserves {Θ : PCtx} {Γ : Choreo.TyCtx} {T : Choreo.Ty}
    {ē : List Effect} {M M' : Choreo.Choreo} {P : Network.Proc}
    (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    (hT : TypedC F D Θ Γ M T ē)
    (hRed : Choreo.ChoreoRed F D Γ M .norm M')
    (hM : ProjChoreo F D hWFF hWFD p Γ M P) :
    (∃ P', ProjChoreo F D hWFF hWFD p Γ M' P') ∧ pnChoreo Γ M' ⊆ pnChoreo Γ M := by
  cases hRed with
  | app ty body m' =>
      have hparts : (∃ bodyP, ProjChoreo F D hWFF hWFD p (ty :: Γ) body bodyP) ∧
          ∃ P0, ProjChoreo F D hWFF hWFD p Γ m' P0 := by
        cases hM with
        | app_in _ _ _ _ _ _ h1 h2 =>
            cases h1 with
            | lam_in _ _ _ _ _ hb => exact ⟨⟨_, hb⟩, ⟨_, h2⟩⟩
            | lam_bot _ _ _ _ _ hb => exact ⟨⟨_, hb⟩, ⟨_, h2⟩⟩
        | app_bot _ _ _ _ _ _ h1 h2 =>
            cases h1 with
            | lam_in _ _ _ _ _ hb => exact ⟨⟨_, hb⟩, ⟨_, h2⟩⟩
            | lam_bot _ _ _ _ _ hb => exact ⟨⟨_, hb⟩, ⟨_, h2⟩⟩
      obtain ⟨⟨bodyP, hb⟩, ⟨P0, h2⟩⟩ := hparts
      refine ⟨?_, ?_⟩
      · by_cases hc : p ∈ pnTy ty ∨ p ∈ pnChoreo Γ m'
        · exact ⟨_, .letIn_in _ _ _ _ _ _ hc h2 hb⟩
        · obtain ⟨Q', rfl⟩ := lem_proj_shift_recover hb (fun h => hc (Or.inl h))
          exact ⟨_, .letIn_obs _ _ _ _ _ hc hb⟩
      · intro x hx
        simp only [pnChoreo, pnVal, Finset.mem_union] at hx ⊢
        tauto
  | commute f a m hNotHandle =>
      obtain ⟨Θ', T', ē', -, hTa, -⟩ :=
        Choreo.lem_effectsToContexts (ctx := .frame f .nil) hWFF hWFD hΓ
          (by simpa [EvalCtx.fill] using hT)
      simp only [EvalCtx.boundVariables, List.nil_append] at hTa
      obtain ⟨Qa, hQa⟩ := proj_frame_hole hΓ f hTa hM
      obtain ⟨Qm, hQm⟩ := proj_ans_body a hQa
      have hbLen : a.binders.length = a.binderCount := by cases a <;> rfl
      have hMs := ProjChoreo.shift (Γ := Γ) a.binders [] (by simpa using hM)
      simp only [List.nil_append, List.length_nil, Choreo.shiftChoreo_frame_fill, hbLen] at hMs
      have hpn : pnChoreo (a.binders ++ Γ) m ⊆
          pnChoreo (a.binders ++ Γ) (Choreo.shiftChoreo 0 a.binderCount (a.fill m)) := by
        have hsh := Choreo.pnChoreo_shift a.binders Γ (a.fill m) []
        simp only [List.nil_append, List.length_nil, hbLen] at hsh
        rw [hsh]
        cases a <;> intro x hx <;>
          simp only [AnsCtx.binders, pnChoreo, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, List.nil_append, List.singleton_append] at hx ⊢ <;> tauto
      obtain ⟨X, hX⟩ := proj_frame_recompose _ hMs hQm hpn
      exact ⟨proj_ans_recompose a hQa hX, (pnChoreo_commute Γ f a m).symm ▸ subset_refl _⟩

/-- Projectability is preserved along any sequence of `.norm` steps, under any
evaluation context. -/
theorem proj_normRed_preserves {Θ : PCtx} {Γ : Choreo.TyCtx} {T : Choreo.Ty}
    {ē : List Effect} {M M' : Choreo.Choreo} {P : Network.Proc}
    (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    (hT : TypedC F D Θ Γ M T ē)
    (hRed : Choreo.ChoreoNormRed F D Γ M M')
    (hM : ProjChoreo F D hWFF hWFD p Γ M P) :
    ∃ P', ProjChoreo F D hWFF hWFD p Γ M' P' := by
  induction hRed generalizing P with
  | base _ => exact ⟨_, hM⟩
  | step ctx m m' m'' hStep _ ih =>
      obtain ⟨Θ', T', ē', -, hTm, hbv⟩ := Choreo.lem_effectsToContexts hWFF hWFD hΓ hT
      have hΓ' : ∀ t ∈ ctx.boundVariables ++ Γ, Choreo.TyEffNodup t := by
        intro t ht
        rcases List.mem_append.mp ht with h | h
        exacts [hbv t h, hΓ t h]
      obtain ⟨Qm, hQm⟩ := proj_evalCtx_hole ctx hΓ hT hM
      obtain ⟨⟨Qm', hQm'⟩, hpn⟩ := proj_norm_red_preserves hΓ' hTm hStep hQm
      obtain ⟨⟨P1, hP1⟩, -⟩ := proj_evalCtx_congr ctx hΓ hT hM hQm' hpn
      have hT' := Choreo.thm_preservation hWFF hWFD hΓ _ _ _ hT
        (Choreo.ChoreoStep.tau_norm p ctx m m' hStep)
      exact ih hT' hP1


-- ─── Effect handling ─────────────────────────────────────────────────────────

/-- The `handle` step.  The reduct `effBody[1 := v][0 := cont]` is built from
three projections: the handler's effect clause, the raised value (found at the
hole of the scrutinee), and the continuation, whose body re-projects the
scrutinee's context with the `raise` replaced by `#0` — fewer participants,
since `pn(retTy) ⊆ eff.params`.  `lem_steppable_ctx_empty_binders` makes the
context bind nothing, so `v` is well scoped at the handler. -/
theorem proj_handle_red_preserves {Θ : PCtx} {Γ : Choreo.TyCtx} {T : Choreo.Ty}
    {ē : List Effect} {sig : Choreo.CEffSig} {ctx : EvalCtx} {h : Choreo.CHandler}
    {v : Choreo.Val} {P : Network.Proc}
    (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    (hT : TypedC F D Θ Γ (.handle (ctx.fill (.raise h.eff v)) h) T ē)
    (hStep : Choreo.SteppableAll h.eff.params Γ ctx)
    (hSig : sig ∈ F) (hName : sig.name = h.eff.name)
    (hT' : TypedC F D Θ Γ
      (Choreo.substChoreo 0
        (.lam (Choreo.substPNamesTy sig.params h.eff.params sig.retType)
          (.handle ((Choreo.shiftEvalCtx 0 1 ctx).fill (.val (.var ctx.boundVariables.length)))
            (Choreo.shiftCHandler 0 1 h)))
        (Choreo.substChoreo 1 v h.effBody)) T ē)
    (hM : ProjChoreo F D hWFF hWFD p Γ (.handle (ctx.fill (.raise h.eff v)) h) P) :
    (∃ P', ProjChoreo F D hWFF hWFD p Γ
      (Choreo.substChoreo 0
        (.lam (Choreo.substPNamesTy sig.params h.eff.params sig.retType)
          (.handle ((Choreo.shiftEvalCtx 0 1 ctx).fill (.val (.var ctx.boundVariables.length)))
            (Choreo.shiftCHandler 0 1 h)))
        (Choreo.substChoreo 1 v h.effBody)) P') ∧
    pnChoreo Γ
      (Choreo.substChoreo 0
        (.lam (Choreo.substPNamesTy sig.params h.eff.params sig.retType)
          (.handle ((Choreo.shiftEvalCtx 0 1 ctx).fill (.val (.var ctx.boundVariables.length)))
            (Choreo.shiftCHandler 0 1 h)))
        (Choreo.substChoreo 1 v h.effBody))
      ⊆ pnChoreo Γ (.handle (ctx.fill (.raise h.eff v)) h) := by
  obtain ⟨t0, ē₀, qs, rs, sig0, -, -, -, -, hNdk, hSig0, hName0, hSigPs, hLen, hNodup, hT1,
    hTk, hIn, hTkPn, hEff, hRet, hm, -, hTT⟩ := Choreo.lem_inv_handle hWFF hWFD hΓ hT
  obtain ⟨rfl, hk, hv⟩ := Choreo.lem_handle_continuation_typed (Θ := Θ) hWFF hWFD hΓ hSig0
    hName0 hSigPs hLen hNodup hT1 hTk hIn hTkPn hEff hRet hm hTT hSig hName hStep
  subst hSigPs
  obtain ⟨Θ', τ', ē', hCtx, -, -⟩ := Choreo.lem_effectsToContexts hWFF hWFD hΓ hm
  have hbv : ctx.boundVariables = [] :=
    Choreo.lem_steppable_ctx_empty_binders F D hWFF hWFD h.eff.params Θ' Γ ctx _ _ _ _ hCtx hStep
  simp only [hbv, List.length_nil] at hk hT' ⊢
  set retTy := Choreo.substPNamesTy sig.params h.eff.params sig.retType with hretTy
  set cont : Choreo.Val := .lam retTy
    (.handle ((Choreo.shiftEvalCtx 0 1 ctx).fill (.val (.var 0))) (Choreo.shiftCHandler 0 1 h))
    with hcont
  -- `pn` only shrinks: two substitutions, each bounded by what it replaces
  have hpnE : pnChoreo (h.contVarTy :: h.effVarTy :: Γ) h.effBody ⊆ pnCHandler Γ h := by
    cases h; intro x hx
    simp only [pnCHandler, Choreo.CHandler.effBody, Choreo.CHandler.contVarTy,
      Choreo.CHandler.effVarTy, Finset.mem_union] at hx ⊢
    tauto
  have hpn1 := Choreo.lem_varSub_pn_choreo F D hWFF hWFD Θ [] Γ
    (Choreo.substChoreo 1 v h.effBody) cont h.contVarTy hk
  have hpn2 := Choreo.lem_varSub_pn_choreo F D hWFF hWFD Θ [h.contVarTy] Γ h.effBody v
    h.effVarTy hv
  simp only [List.nil_append, List.length_nil, List.singleton_append, List.length_cons]
    at hpn1 hpn2
  have hpn : pnChoreo Γ (Choreo.substChoreo 0 cont (Choreo.substChoreo 1 v h.effBody))
      ⊆ pnChoreo Γ (.handle (ctx.fill (.raise h.eff v)) h) := fun x hx => by
    simp only [pnChoreo]; exact Finset.mem_union_right _ (hpnE (hpn2 (hpn1 hx)))
  refine ⟨?_, hpn⟩
  -- facts about the continuation's parameter type
  have hNdRet : Choreo.TyEffNodup retTy := by rw [hTk] at hNdk; exact hNdk.2.1
  have hPnRet : pnTy retTy ⊆ h.eff.params.toFinset := by
    rw [hretTy, Choreo.lem_pnTy_substPNames]
    intro x hx
    simp only [Finset.mem_image] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    exact List.mem_toFinset.mpr (Choreo.lem_procsub_in_p _ _ q
      (List.mem_toFinset.mp ((hWFF.2 sig hSig).2.2.1 hq)) hLen)
  -- the part shared by `handle_in` and `handle_handler`
  have build : ∀ {PR E : Network.Proc},
      ProjChoreo F D hWFF hWFD p Γ (ctx.fill (.raise h.eff v)) PR →
      ProjChoreo F D hWFF hWFD p (h.contVarTy :: h.effVarTy :: Γ) h.effBody E →
      (∀ {Pc : Network.Proc},
        pnChoreo (retTy :: Γ) ((Choreo.shiftEvalCtx 0 1 ctx).fill (.val (.var 0)))
          ⊆ pnChoreo (retTy :: Γ) (Choreo.shiftChoreo 0 1 (ctx.fill (.raise h.eff v))) →
        ProjChoreo F D hWFF hWFD p (retTy :: Γ)
          ((Choreo.shiftEvalCtx 0 1 ctx).fill (.val (.var 0))) Pc →
        ∃ B, ProjChoreo F D hWFF hWFD p (retTy :: Γ)
          (.handle ((Choreo.shiftEvalCtx 0 1 ctx).fill (.val (.var 0)))
            (Choreo.shiftCHandler 0 1 h)) B) →
      ∃ P', ProjChoreo F D hWFF hWFD p Γ
        (Choreo.substChoreo 0 cont (Choreo.substChoreo 1 v h.effBody)) P' := by
    intro PR E hPR hE hBody
    -- the raised value
    obtain ⟨Qr, hQr⟩ := proj_evalCtx_hole ctx hΓ hm hPR
    rw [hbv, List.nil_append] at hQr
    have hw : ∃ w, ProjVal F D hWFF hWFD p Γ v w := by
      cases hQr with
      | raise_in _ _ _ _ _ _ hw => exact ⟨_, hw⟩
      | raise_bot _ _ _ _ hp =>
          exact ⟨_, lem_proj_bot_val_typed hv hWFF hWFD hΓ hp⟩
    obtain ⟨w, hw⟩ := hw
    -- the effect clause with the value substituted
    obtain ⟨Q1, hQ1, -⟩ := proj_choreo_subst_total F D hWFF hWFD Θ Γ h.effVarTy v p hv w hw
      [h.contVarTy] h.effBody E (by simpa using hE)
    simp only [List.singleton_append, List.length_singleton] at hQ1
    -- the continuation's body
    have hΓ' : ∀ x ∈ retTy :: Γ, Choreo.TyEffNodup x := by
      intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exacts [hNdRet, hΓ x hx]
    have hTs := Choreo.lem_weakening_choreo F D _ Γ [retTy] _ _ _ hm
    have hPRs := ProjChoreo.shift (Γ := Γ) [retTy] [] (by simpa using hPR)
    simp only [List.nil_append, List.length_nil, List.length_singleton,
      List.singleton_append] at hTs hPRs
    have hfill := Choreo.shiftChoreo_evalCtx_fill ctx 0 1 (.raise h.eff v)
    rw [hbv, List.length_nil, Nat.add_zero] at hfill
    rw [hfill] at hTs hPRs
    have hbvs : (Choreo.shiftEvalCtx 0 1 ctx).boundVariables = [] := by
      rw [Choreo.shiftEvalCtx_boundVariables, hbv]
    have hVar : ∃ Q, ProjChoreo F D hWFF hWFD p (retTy :: Γ) (.val (.var 0)) Q := by
      by_cases hp : p ∈ pnTy retTy
      · exact ⟨_, .val _ _ _ (.var_in _ 0 rfl hp)⟩
      · exact ⟨_, .val _ _ _ (.var_bot _ 0 rfl hp)⟩
    obtain ⟨Qv, hQv⟩ := hVar
    have hpnVar : pnChoreo (retTy :: Γ) (.val (.var 0))
        ⊆ pnChoreo (retTy :: Γ) (Choreo.shiftChoreo 0 1 (.raise h.eff v)) := by
      simp only [pnChoreo, pnVal, List.getElem?_cons_zero, Choreo.shiftChoreo, Choreo.pnEff]
      exact hPnRet.trans Finset.subset_union_left
    obtain ⟨⟨Pc, hPc⟩, hpnc⟩ := proj_evalCtx_congr (Choreo.shiftEvalCtx 0 1 ctx) hΓ' hTs hPRs
      (by rw [hbvs, List.nil_append]; exact hQv) (by rw [hbvs, List.nil_append]; exact hpnVar)
    obtain ⟨B, hB⟩ := hBody (by rw [hfill]; exact hpnc) hPc
    have hc : ∃ c, ProjVal F D hWFF hWFD p Γ cont c := by
      by_cases hcp : p ∈ pnTy retTy ∨ p ∈ pnChoreo (retTy :: Γ)
          (.handle ((Choreo.shiftEvalCtx 0 1 ctx).fill (.val (.var 0)))
            (Choreo.shiftCHandler 0 1 h))
      · exact ⟨_, .lam_in _ _ _ _ hcp hB⟩
      · exact ⟨_, .lam_bot _ _ _ _ hcp hB⟩
    obtain ⟨c, hc⟩ := hc
    obtain ⟨Q, hQ, -⟩ := proj_choreo_subst_total F D hWFF hWFD Θ Γ h.contVarTy cont p hk c hc
      [] _ Q1 (by simpa using hQ1)
    exact ⟨Q, by simpa using hQ⟩
  cases hM with
  | handle_in _ _ _ _ _ hps hR hh =>
      have hh0 := hh
      cases hh0 with
      | mk _ _ _ _ _ _ _ _ _ _ _ hE _ =>
          refine build hR hE (fun _ hPc => ?_)
          have hhs := ProjHandlerInScope.shift (Γ := Γ) [retTy] [] (by simpa using hh)
          simp only [List.nil_append, List.length_nil, List.length_singleton] at hhs
          exact ⟨_, .handle_in _ _ _ _ _ (by rw [Choreo.shiftCHandler_eff]; exact hps) hPc hhs⟩
  | handle_handler _ _ _ _ hps hpm _ hh =>
      have hR := lem_proj_bot_typed hm hWFF hWFD hΓ hpm
      have hE : ∃ E, ProjChoreo F D hWFF hWFD p (h.contVarTy :: h.effVarTy :: Γ) h.effBody E := by
        cases hh with
        | mk _ _ _ _ _ _ _ _ _ _ hE _ _ => exact ⟨_, hE⟩
      obtain ⟨E, hE⟩ := hE
      refine build hR hE (fun hsub _ => ?_)
      have hhs := ProjHandlerOutOfScope.shift (Γ := Γ) [retTy] [] (by simpa using hh)
      simp only [List.nil_append, List.length_nil, List.length_singleton] at hhs
      have hps' : p ∉ (Choreo.shiftCHandler 0 1 h).eff.params := by
        rw [Choreo.shiftCHandler_eff]; exact hps
      by_cases hc : p ∈ pnChoreo (retTy :: Γ) ((Choreo.shiftEvalCtx 0 1 ctx).fill
          (.val (.var 0))) ∪ pnCHandler (retTy :: Γ) (Choreo.shiftCHandler 0 1 h)
      · refine ⟨_, .handle_handler _ _ _ _ hps' (fun hx => hpm ?_) hc hhs⟩
        have := hsub hx
        rwa [show retTy :: Γ = [] ++ [retTy] ++ Γ from rfl,
          show (0 : Nat) = ([] : List Choreo.Ty).length from rfl,
          show (1 : Nat) = [retTy].length from rfl, Choreo.pnChoreo_shift] at this
      · exact ⟨_, .handle_bot _ _ _ hps' hc⟩
  | handle_bot _ _ _ _ hpn' =>
      exact ⟨_, lem_proj_bot_typed hT' hWFF hWFD hΓ (fun hx => hpn' (by
        have := hpn hx; simpa [pnChoreo] using this))⟩

-- ─── Every step ─────────────────────────────────────────────────────────────

/-- Any notion of reduction at the top preserves projectability, and `pn` only
shrinks.  The substituting steps (`letVal`, `return_`, `handle`) go through
`proj_choreo_subst_total`; the others only discard or rearrange projections
that already exist. -/
theorem proj_red_preserves {Θ : PCtx} {Γ : Choreo.TyCtx} {T : Choreo.Ty}
    {ē : List Effect} {M M' : Choreo.Choreo} {lbl : Choreo.CLabel} {P : Network.Proc}
    (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    -- every procedure body projects at each of its parameters (part of `IsProjProcDefs`)
    (hDproj : ∀ cd ∈ D, ∀ (j : Nat) (x : PName), cd.params[j]? = some x →
      ∃ Pb, ProjChoreo F D hWFF hWFD x [] cd.body Pb)
    (hT : TypedC F D Θ Γ M T ē)
    (hRed : Choreo.ChoreoRed F D Γ M lbl M')
    (hM : ProjChoreo F D hWFF hWFD p Γ M P) :
    (∃ P', ProjChoreo F D hWFF hWFD p Γ M' P') ∧ pnChoreo Γ M' ⊆ pnChoreo Γ M := by
  have hT' := Choreo.lem_preservationSmall F D hWFF hWFD hΓ M M' lbl hT hRed
  cases hRed with
  | com q r c =>
      refine ⟨?_, ?_⟩
      · by_cases hpr : p = r
        · subst hpr; exact ⟨_, .val _ _ _ (.const_in _ c)⟩
        · exact ⟨_, .val _ _ _ (.const_bot _ r c hpr)⟩
      · intro x hx; simp [pnChoreo, pnVal] at hx ⊢; tauto
  | select q r l m =>
      obtain ⟨Q, hQ⟩ := proj_ans_body (.selA q r l) hM
      refine ⟨⟨Q, by simpa [AnsCtx.binders] using hQ⟩, ?_⟩
      intro x hx; simp [pnChoreo] at ⊢; tauto
  | app ty body m' => exact proj_norm_red_preserves hΓ hT (.app ty body m') hM
  | commute f a m h => exact proj_norm_red_preserves hΓ hT (.commute f a m h) hM
  | letVal ty v m =>
      obtain ⟨-, -, hTv, -⟩ := Choreo.lem_inv_letIn hWFF hWFD hΓ hT
      have hTV := Choreo.lem_val_EffectFree F D _ _ _ _ _ hTv
      have hparts : (∃ w, ProjVal F D hWFF hWFD p Γ v w) ∧
          ∃ P2, ProjChoreo F D hWFF hWFD p (ty :: Γ) m P2 := by
        cases hM with
        | letIn_in _ _ _ _ _ _ _ h1 h2 =>
            cases h1 with
            | val _ _ _ hv => exact ⟨⟨_, hv⟩, ⟨_, h2⟩⟩
        | letIn_obs =>
            rename_i hp h2
            exact ⟨⟨_, lem_proj_bot_val_typed hTV hWFF hWFD hΓ
              (fun h => hp (Or.inr (by simpa [pnChoreo] using h)))⟩, ⟨_, h2⟩⟩
      obtain ⟨⟨w, hw⟩, ⟨P2, h2⟩⟩ := hparts
      obtain ⟨Q, hQ, -⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ ty v p hTV w hw [] m P2 (by simpa using h2)
      refine ⟨⟨Q, by simpa using hQ⟩, ?_⟩
      have hsub := Choreo.lem_varSub_pn_choreo F D hWFF hWFD Θ [] Γ m v ty hTV
      simp only [List.nil_append, List.length_nil] at hsub
      intro x hx
      have := hsub hx
      simp only [pnChoreo, Finset.mem_union]; tauto
  | ifTrue q mt me =>
      refine ⟨?_, ?_⟩
      · cases hM with
        | ite_owner _ _ _ _ _ _ _ _ h1 _ => exact ⟨_, h1⟩
        | ite_obs_in _ _ _ _ _ _ _ _ _ _ _ _ h1 _ _ => exact ⟨_, h1⟩
        | ite_obs_out => exact ⟨_, by assumption⟩
      · intro x hx; simp only [pnChoreo, Finset.mem_union]; tauto
  | ifFalse q mt me =>
      refine ⟨?_, ?_⟩
      · cases hM with
        | ite_owner _ _ _ _ _ _ _ _ _ h2 => exact ⟨_, h2⟩
        | ite_obs_in _ _ _ _ _ _ _ _ _ _ _ _ _ h2 _ => exact ⟨_, h2⟩
        | ite_obs_out =>
            rename_i _ _ _ h2 _
            exact ⟨_, h2⟩
      · intro x hx; simp only [pnChoreo, Finset.mem_union]; tauto
  | def_ f ps qs t ē' body hD hLen hNodup =>
      -- `body[q̄ := p̄]` is closed and mentions only `p̄`; at a parameter it is
      -- the renamed projection of `body` (`proj_substPNames`), elsewhere `⊥`.
      obtain ⟨-, hNDqs, hTb, -⟩ := hWFD.2 _ hD
      have hTb' := Choreo.lem_procsub_in_choreo F D hWFF hWFD _ [] body t ē' qs ps hLen hNodup
        hNDqs (subset_refl _) hTb
      simp only [List.map_nil] at hTb'
      have hclosed : Choreo.shiftChoreo 0 Γ.length (Choreo.substPNamesChoreo qs ps body)
          = Choreo.substPNamesChoreo qs ps body := by
        simpa using Choreo.lem_typed_shiftfree Γ.length hTb'
      have hpnΓ : pnChoreo Γ (Choreo.substPNamesChoreo qs ps body)
          = pnChoreo [] (Choreo.substPNamesChoreo qs ps body) := by
        have := Choreo.pnChoreo_shift Γ [] (Choreo.substPNamesChoreo qs ps body) []
        simp only [List.nil_append, List.append_nil, List.length_nil] at this
        rwa [hclosed] at this
      have hpn : pnChoreo Γ (Choreo.substPNamesChoreo qs ps body) ⊆ ps.toFinset := by
        rw [hpnΓ]
        have := pnChoreo_substPNames qs ps [] body
        simp only [List.map_nil] at this
        rw [this]
        intro x hx
        simp only [Finset.mem_image] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact List.mem_toFinset.mpr (Choreo.lem_procsub_in_p qs ps y
          (List.mem_toFinset.mp ((Choreo.lem_pn_in_pctx hWFF hWFD hTb).1 hy)) hLen)
      refine ⟨?_, by simpa [pnChoreo] using hpn⟩
      by_cases hp : p ∈ ps
      · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hp
        have hjlt : j < qs.length := hLen ▸ (List.getElem?_eq_some_iff.mp hj).1
        obtain ⟨x, hx⟩ : ∃ x, qs[j]? = some x := ⟨qs[j], List.getElem?_eq_getElem hjlt⟩
        obtain ⟨Pb, hPb⟩ := hDproj _ hD j x hx
        have hR := proj_substPNames hNDqs hNodup hLen hx hj hTb (subset_refl _)
          (by simp) (by simp) Pb hPb
        simp only [List.map_nil] at hR
        have hW := ProjChoreo.shift (Γ := []) Γ [] (by simpa using hR)
        simp only [List.nil_append, List.append_nil, List.length_nil, hclosed] at hW
        exact ⟨_, hW⟩
      · exact ⟨_, lem_proj_bot_typed hT' hWFF hWFD hΓ
          (fun h => hp (List.mem_toFinset.mp (hpn h)))⟩
  | handle sig ctx h v hStep hSig hName hNB =>
      exact proj_handle_red_preserves hΓ hT hStep hSig hName hT' hM
  | return_ h v =>
      obtain ⟨t0, ē₀, qs, rs, sig, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hTm, -⟩ :=
        Choreo.lem_inv_handle hWFF hWFD hΓ hT
      have hTV := Choreo.lem_val_EffectFree F D _ _ _ _ _ hTm
      have hpnsub := Choreo.lem_varSub_pn_choreo F D hWFF hWFD _ [] Γ h.retBody v h.retVarTy hTV
      simp only [List.nil_append, List.length_nil] at hpnsub
      have hpnRet : pnChoreo (h.retVarTy :: Γ) h.retBody ⊆ pnCHandler Γ h := by
        cases h; intro x hx; simp only [pnCHandler, Choreo.CHandler.retBody,
          Choreo.CHandler.retVarTy, Finset.mem_union] at hx ⊢; tauto
      refine ⟨?_, fun x hx => by
        have := hpnRet (hpnsub hx); simp only [pnChoreo, Finset.mem_union]; tauto⟩
      have hret : ∀ {PV : Network.Proc}, ProjChoreo F D hWFF hWFD p Γ (.val v) PV →
          (∃ R, ProjChoreo F D hWFF hWFD p (h.retVarTy :: Γ) h.retBody R) →
          ∃ P', ProjChoreo F D hWFF hWFD p Γ (Choreo.substChoreo 0 v h.retBody) P' := by
        intro PV hPV ⟨R, hR⟩
        cases hPV with
        | val _ _ w hw =>
            obtain ⟨Q, hQ, -⟩ := proj_choreo_subst_total F D hWFF hWFD _ Γ h.retVarTy v p hTV
              w hw [] h.retBody R (by simpa using hR)
            exact ⟨Q, by simpa using hQ⟩
      cases hM with
      | handle_in _ _ _ _ _ _ h0 hh =>
          cases hh with
          | mk _ _ _ _ _ _ _ _ _ _ _ _ hRet => exact hret h0 ⟨_, hRet⟩
      | handle_handler _ _ _ _ _ hpm _ hh =>
          cases hh with
          | mk _ _ _ _ _ _ _ _ _ _ _ hRet _ =>
              exact hret (lem_proj_bot_typed hTm hWFF hWFD hΓ hpm) ⟨_, hRet⟩
      | handle_bot _ _ _ _ hpn =>
          refine ⟨_, lem_proj_bot_typed hT' hWFF hWFD hΓ ?_⟩
          intro hx
          have := hpnRet (hpnsub hx)
          exact hpn (Finset.mem_union_right _ this)

  | retEarly h m hCond =>
      obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hTm0, -⟩ :=
        Choreo.lem_inv_handle hWFF hWFD hΓ hT
      have hpnRet : pnChoreo (h.retVarTy :: Γ) h.retBody ⊆ pnCHandler Γ h := by
        cases h; intro x hx; simp only [pnCHandler, Choreo.CHandler.retBody,
          Choreo.CHandler.retVarTy, Finset.mem_union] at hx ⊢; tauto
      have hpnTr : pnTy h.retVarTy ⊆ pnCHandler Γ h := by
        cases h; intro x hx; simp only [pnCHandler, Choreo.CHandler.retVarTy,
          Finset.mem_union] at hx ⊢; tauto
      refine ⟨?_, fun x hx => by
        simp only [pnChoreo, Finset.mem_union] at hx ⊢
        rcases hx with (hx | hx) | hx
        exacts [Or.inr (hpnTr hx), Or.inl hx, Or.inr (hpnRet hx)]⟩
      -- the `let`'s projection, from the body's and the return clause's
      have hlet : ∀ {PM R : Network.Proc}, ProjChoreo F D hWFF hWFD p Γ m PM →
          ProjChoreo F D hWFF hWFD p (h.retVarTy :: Γ) h.retBody R →
          ∃ P', ProjChoreo F D hWFF hWFD p Γ (.letIn h.retVarTy m h.retBody) P' := by
        intro PM R hPM hR
        by_cases hp : p ∈ pnTy h.retVarTy ∨ p ∈ pnChoreo Γ m
        · exact ⟨_, .letIn_in Γ h.retVarTy m h.retBody PM R hp hPM hR⟩
        · obtain ⟨R', rfl⟩ := lem_proj_shift_recover hR (fun hc => hp (Or.inl hc))
          exact ⟨_, .letIn_obs Γ h.retVarTy m h.retBody R' hp hR⟩
      cases hM with
      | handle_in _ _ _ _ _ _ h0 hh =>
          cases hh with
          | mk _ _ _ _ _ _ _ _ _ _ _ _ hRet => exact hlet h0 hRet
      | handle_handler _ _ _ _ _ hpm _ hh =>
          cases hh with
          | mk _ _ _ _ _ _ _ _ _ _ _ hRet _ =>
              exact hlet (lem_proj_bot_typed hTm0 hWFF hWFD hΓ hpm) hRet
      | handle_bot _ _ _ _ hpn =>
          refine ⟨_, lem_proj_bot_typed hT' hWFF hWFD hΓ ?_⟩
          intro hx
          simp only [pnChoreo, Finset.mem_union] at hx
          rcases hx with (hx | hx) | hx
          exacts [hpn (Finset.mem_union_right _ (hpnTr hx)),
            hpn (Finset.mem_union_left _ hx),
            hpn (Finset.mem_union_right _ (hpnRet hx))]

/-- **Projectability is preserved by reduction**: if `M` steps to `M'` and `M`
projects at `p`, so does `M'`. -/
theorem proj_step_preserves {Θ : PCtx} {Γ : Choreo.TyCtx} {T : Choreo.Ty}
    {ē : List Effect} {M M' : Choreo.Choreo} {lbl : Choreo.EvalLabel} {P : Network.Proc}
    (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    (hDproj : ∀ cd ∈ D, ∀ (j : Nat) (x : PName), cd.params[j]? = some x →
      ∃ Pb, ProjChoreo F D hWFF hWFD x [] cd.body Pb)
    (hT : TypedC F D Θ Γ M T ē)
    (hStep : Choreo.ChoreoStep F D Γ M lbl M')
    (hM : ProjChoreo F D hWFF hWFD p Γ M P) :
    ∃ P', ProjChoreo F D hWFF hWFD p Γ M' P' := by
  have hctx : ∀ (ctx : EvalCtx) (m m' : Choreo.Choreo) (l : Choreo.CLabel),
      Choreo.ChoreoRed F D (ctx.boundVariables ++ Γ) m l m' →
      TypedC F D Θ Γ (ctx.fill m) T ē → ProjChoreo F D hWFF hWFD p Γ (ctx.fill m) P →
      ∃ P', ProjChoreo F D hWFF hWFD p Γ (ctx.fill m') P' := by
    intro ctx m m' l hRed hT hM
    obtain ⟨Θ', T', ē', -, hTm, hbv⟩ := Choreo.lem_effectsToContexts hWFF hWFD hΓ hT
    have hΓ' : ∀ t ∈ ctx.boundVariables ++ Γ, Choreo.TyEffNodup t := by
      intro t ht
      rcases List.mem_append.mp ht with h | h
      exacts [hbv t h, hΓ t h]
    obtain ⟨Qm, hQm⟩ := proj_evalCtx_hole ctx hΓ hT hM
    obtain ⟨⟨Qm', hQm'⟩, hpn⟩ := proj_red_preserves hΓ' hDproj hTm hRed hQm
    exact (proj_evalCtx_congr ctx hΓ hT hM hQm' hpn).1
  cases hStep with
  | tau _ _ ctx m m' hRed _ _ => exact hctx ctx m m' _ hRed hT hM
  | tau_norm _ ctx m m' hRed => exact hctx ctx m m' _ hRed hT hM
  | com _ _ ctx m m' hRed _ _ => exact hctx ctx m m' _ hRed hT hM
  | sel _ _ _ ctx m m' hRed _ _ => exact hctx ctx m m' _ hRed hT hM

end Choreff

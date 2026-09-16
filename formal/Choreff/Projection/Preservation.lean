import Choreff.Projection.Substitution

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

open Choreo (pnTy pnChoreo pnCHandler pnVal TypedC PCtx Frame AnsCtx EvalCtx)

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D} {p : PName}

-- ─── Shifting a filled frame ─────────────────────────────────────────────────

theorem Choreo.shiftChoreo_frame_fill (c d : Nat) (f : Frame) (N : Choreo.Choreo) :
    Choreo.shiftChoreo c d (f.fill N) = (Choreo.shiftFrame c d f).fill (Choreo.shiftChoreo c d N) := by
  cases f <;> rfl

-- ─── `pn` is monotone through one layer ─────────────────────────────────────

theorem pn_frame_fill_mono {Γ : Choreo.TyCtx} (f : Frame) {N N' : Choreo.Choreo}
    (h : pnChoreo Γ N' ⊆ pnChoreo Γ N) : pnChoreo Γ (f.fill N') ⊆ pnChoreo Γ (f.fill N) := by
  cases f <;> simp only [Frame.fill, pnChoreo] <;> intro x hx <;>
    simp only [Finset.mem_union] at hx ⊢ <;> have := @h x <;> tauto

theorem pn_ans_fill_mono {Γ : Choreo.TyCtx} (a : AnsCtx) {N N' : Choreo.Choreo}
    (h : pnChoreo (a.binders ++ Γ) N' ⊆ pnChoreo (a.binders ++ Γ) N) :
    pnChoreo Γ (a.fill N') ⊆ pnChoreo Γ (a.fill N) := by
  cases a <;> simp only [AnsCtx.fill, AnsCtx.binders, pnChoreo, List.nil_append,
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
      | handle_handler _ _ _ _ _ _ _ h0 _ => exact ⟨_, h0⟩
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
      | handle_handler _ _ _ _ _ hps _ _ hh =>
          by_cases hc : p ∈ pnChoreo Γ N' ∪ pnCHandler Γ H
          · exact ⟨_, .handle_handler _ _ _ _ _ hps hc hQ hh⟩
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
        simp only [Choreo.AnsCtx.fill, Choreo.Frame.fill, pnChoreo] <;>
        ext x <;> simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] <;> tauto
  | letA t m1 =>
      cases f with
      | appR V =>
          simp only [Choreo.AnsCtx.fill, Choreo.Frame.fill, Choreo.shiftFrame,
            Choreo.AnsCtx.binderCount, pnChoreo]
          rw [show pnVal (t :: Γ) (Choreo.shiftVal 0 1 V) = pnVal Γ V from
            by simpa using Choreo.pnVal_shift [t] Γ V []]
          ext x; simp only [Finset.mem_union]; tauto
      | ite q mt me =>
          simp only [Choreo.AnsCtx.fill, Choreo.Frame.fill, Choreo.shiftFrame,
            Choreo.AnsCtx.binderCount, pnChoreo]
          rw [show pnChoreo (t :: Γ) (Choreo.shiftChoreo 0 1 mt) = pnChoreo Γ mt from
            by simpa using Choreo.pnChoreo_shift [t] Γ mt [],
            show pnChoreo (t :: Γ) (Choreo.shiftChoreo 0 1 me) = pnChoreo Γ me from
            by simpa using Choreo.pnChoreo_shift [t] Γ me []]
          ext x; simp only [Finset.mem_union, Finset.mem_singleton]; tauto
      | letL ty2 m2 =>
          simp only [Choreo.AnsCtx.fill, Choreo.Frame.fill, Choreo.shiftFrame,
            Choreo.AnsCtx.binderCount, pnChoreo]
          rw [show pnChoreo (ty2 :: t :: Γ) (Choreo.shiftChoreo 1 1 m2)
                = pnChoreo (ty2 :: Γ) m2 from
            by simpa using Choreo.pnChoreo_shift [t] Γ m2 [ty2]]
          ext x; simp only [Finset.mem_union]; tauto
      | handle H =>
          simp only [Choreo.AnsCtx.fill, Choreo.Frame.fill, Choreo.shiftFrame,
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
      simp only [EvalCtx.boundVariables, List.nil_append, EvalCtx.fill] at hTa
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
          simp only [AnsCtx.fill, AnsCtx.binders, pnChoreo, Finset.mem_union, Finset.mem_insert,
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


-- ─── Every step ─────────────────────────────────────────────────────────────

/-- Any notion of reduction at the top preserves projectability, and `pn` only
shrinks.  The substituting steps (`letVal`, `return_`, `handle`) go through
`proj_choreo_subst_total`; the others only discard or rearrange projections
that already exist. -/
theorem proj_red_preserves {Θ : PCtx} {Γ : Choreo.TyCtx} {T : Choreo.Ty}
    {ē : List Effect} {M M' : Choreo.Choreo} {lbl : Choreo.CLabel} {P : Network.Proc}
    (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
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
      have hTV := Choreo.lem_val_EffectFree F D hWFF _ _ _ _ _ hTv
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
      -- TODO (needs a renaming lemma).  `M' = body[q̄ := p̄]`.  For `p ∉ p̄`,
      -- `p ∉ pn(M')` and `lem_proj_bot_typed hT'` finishes.  For `p = p̄[i]`,
      -- `IsProjProcDefs` gives a projection of `body` at `q̄[i]`, and what is
      -- missing is `ProjChoreo` under process-name renaming:
      --   ProjChoreo q Γ M P → (σ injective on pn(M) ∪ {q} ∪ pn(Γ)) →
      --   ProjChoreo (σ q) (σ Γ) (σ M) (σ P)
      -- (injective because the body is typed at `q̄` and `p̄` is `Nodup`), with
      -- `lem_projEffect_substPNames` covering the effect-index bookkeeping.  The
      -- `pn` half needs `pn(body[q̄ := p̄]) ⊆ p̄`, from the body's typing.
      sorry
  | handle sig ctx h v hStep hSig hName hNB =>
      -- TODO.  No design risk: `lem_steppable_ctx_empty_binders` makes
      -- `ctx.boundVariables = []`, so `v` is well scoped outside `ctx`.  The
      -- reduct `effBody[1 := v][0 := cont]` projects by two applications of
      -- `proj_choreo_subst_total`, where the continuation's body
      -- `handle (shift ctx)[#0] with shift h` projects by `proj_evalCtx_congr` on
      -- the shifted context (hole `raise eff v` replaced by `#0`, whose `pn` is
      -- `pn(retTy) ⊆ eff.params`) plus `ProjHandler*.shift`.  Missing pieces:
      --   * `shiftChoreo 0 1 (ctx.fill N) = (shiftEvalCtx 0 1 ctx).fill (shift N)`
      --     for binder-free contexts, and `(shiftEvalCtx c d ctx).boundVariables
      --     = ctx.boundVariables` (currently a local `have` in `lem_preservationSmall`);
      --   * the continuation's typing at exactly `h.contVarTy` (built inline in
      --     `lem_preservationSmall`, lines ~3040-3075), or else a typing-free
      --     variant of `proj_choreo_subst_total` taking `pnVal Γ V ⊆ pnTy T`.
      sorry
  | return_ h v =>
      obtain ⟨t0, ē₀, qs, rs, sig, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hTm⟩ :=
        Choreo.lem_inv_handle hWFF hWFD hΓ hT
      have hTV := Choreo.lem_val_EffectFree F D hWFF _ _ _ _ _ hTm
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
      | handle_handler _ _ _ _ _ _ _ h0 hh =>
          cases hh with
          | mk _ _ _ _ _ _ _ _ _ _ _ hRet _ => exact hret h0 ⟨_, hRet⟩
      | handle_bot _ _ _ _ hpn =>
          refine ⟨_, lem_proj_bot_typed hT' hWFF hWFD hΓ ?_⟩
          intro hx
          have := hpnRet (hpnsub hx)
          exact hpn (Finset.mem_union_right _ this)

end Choreff

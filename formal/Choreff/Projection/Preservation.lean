import Choreff.Choreo.Preservation
import Choreff.Projection.Rename
import Choreff.Projection.Substitution

-- Projectability is preserved by reduction.
--
-- `ProjCExp` is partial by design: an `ite` observer (or an out-of-scope
-- handler) needs its two branches to merge, which is Knowledge of Choice.  The
-- point of this file is that reduction never *creates* such an obligation:
-- `pn` only shrinks along a step, so the constructor choice at every
-- surrounding node can only move from `_in` towards `_bot`/`_obs`, and every
-- merge witness the reduct needs is one the redex already had (possibly
-- shifted).
--
-- Layout: per-layer decomposition/recomposition for `Frame`s and `AnsCtx`s,
-- congruence under an evaluation context, then the `.ε` steps.

namespace Choreff

open Choreo (pnTy pnCExp pnCHandler pnVal TypedC PCtx Frame AnsCtx EvalCtx
  pnCExp_substPNames)

variable {𝔽 : List Choreo.CEffSig} {𝔻 : List Choreo.CProcDef} {p : PName}

-- ─── `pn` is monotone through one layer ─────────────────────────────────────

theorem pn_frame_fill_mono {Γ : Choreo.TyCtx} (ℱ : Frame) {N N' : Choreo.CExp}
    (h : pnCExp Γ N' ⊆ pnCExp Γ N) : pnCExp Γ (ℱ.fill N') ⊆ pnCExp Γ (ℱ.fill N) := by
  cases ℱ <;> simp only [pnCExp] <;> intro x hx <;>
    simp only [Finset.mem_union] at hx ⊢ <;> have := @h x <;> tauto

theorem pn_ans_fill_mono {Γ : Choreo.TyCtx} (𝒜 : AnsCtx) {N N' : Choreo.CExp}
    (h : pnCExp (𝒜.binders ++ Γ) N' ⊆ pnCExp (𝒜.binders ++ Γ) N) :
    pnCExp Γ (𝒜.fill N') ⊆ pnCExp Γ (𝒜.fill N) := by
  cases 𝒜 <;> simp only [AnsCtx.binders, pnCExp, List.nil_append,
    List.singleton_append] at h ⊢ <;> intro x hx <;>
    simp only [Finset.mem_union] at hx ⊢ <;> have := @h x <;> tauto

-- ─── Frames ──────────────────────────────────────────────────────────────────

/-- A frame's hole always has a projection.  Most constructors carry it; the
ones that do not (`ite_obs_out`, `letIn_obs`, `handle_bot`) say `p ∉ pn(hole)`,
and then typing builds the `⊥` projection. -/
theorem proj_frame_hole (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) {Θ : PCtx} {Γ : Choreo.TyCtx} {T : Choreo.Ty} {ē : EffSet}
    (hΓ : Choreo.WFTyCtx Γ) (ℱ : Frame) {N : Choreo.CExp} {P : Network.Exp}
    (hT : TypedC 𝔽 𝔻 Θ Γ N T ē)
    (hM : ProjCExp 𝔽 𝔻 p Γ (ℱ.fill N) P) :
    ∃ Q, ProjCExp 𝔽 𝔻 p Γ N Q := by
  cases ℱ with
  | appR V =>
      cases hM with
      | app_in _ _ _ _ _ _ _ h2 => exact ⟨_, h2⟩
      | app_bot _ _ _ _ _ _ _ h2 => exact ⟨_, h2⟩
  | ite q mt me =>
      cases hM with
      | ite_owner _ _ _ _ _ _ _ h0 _ _ => exact ⟨_, h0⟩
      | ite_obs_in _ _ _ _ _ _ _ _ _ _ _ h0 _ _ _ => exact ⟨_, h0⟩
      | ite_obs_out =>
          exact ⟨_, ProjCExp.bot_of_not_mem hT hWFF hWFD hΓ (by assumption)⟩
  | letL t M₂ =>
      cases hM with
      | letIn_in _ _ _ _ _ _ _ h1 _ => exact ⟨_, h1⟩
      | letIn_obs =>
          rename_i hp _
          exact ⟨_, ProjCExp.bot_of_not_mem hT hWFF hWFD hΓ (fun h => hp (Or.inr h))⟩
  | handle H =>
      cases hM with
      | handle_in _ _ _ _ _ _ h0 _ => exact ⟨_, h0⟩
      | handle_handler _ _ _ _ _ hpm _ _ =>
          exact ⟨_, ProjCExp.bot_of_not_mem hT hWFF hWFD hΓ hpm⟩
      | handle_bot _ _ _ _ hpn =>
          exact ⟨_, ProjCExp.bot_of_not_mem hT hWFF hWFD hΓ
            (fun h => hpn (Finset.mem_union_left _ h))⟩

/-- Replacing a frame's hole by a term with fewer participants keeps the whole
projectable.  Every merge witness is reused as is; the only constructor that
needs the new hole's projection when the old one did not carry it is
`handle_handler`, and `pn`-monotonicity keeps us out of that direction. -/
theorem proj_frame_recompose {Γ : Choreo.TyCtx} (ℱ : Frame) {N N' : Choreo.CExp}
    {P Q : Network.Exp}
    (hM : ProjCExp 𝔽 𝔻 p Γ (ℱ.fill N) P)
    (hQ : ProjCExp 𝔽 𝔻 p Γ N' Q)
    (hpn : pnCExp Γ N' ⊆ pnCExp Γ N) :
    ∃ P', ProjCExp 𝔽 𝔻 p Γ (ℱ.fill N') P' := by
  cases ℱ with
  | appR V =>
      simp only [Frame.fill] at hM ⊢
      have hV : ∃ v, ProjVal 𝔽 𝔻 p Γ V v := by
        cases hM with
        | app_in _ _ _ _ _ _ h1 _ => exact ⟨_, h1⟩
        | app_bot _ _ _ _ _ _ h1 _ => exact ⟨_, h1⟩
      obtain ⟨v, hv⟩ := hV
      by_cases hc : p ∈ pnVal Γ V ∨ p ∈ pnCExp Γ N'
      · exact ⟨_, .app_in _ _ _ _ _ hc hv hQ⟩
      · exact ⟨_, .app_bot _ _ _ _ _ hc hv hQ⟩
  | ite q mt me =>
      simp only [Frame.fill] at hM ⊢
      cases hM with
      | ite_owner _ _ _ _ _ _ _ _ h1 h2 => exact ⟨_, .ite_owner _ _ _ _ _ _ _ hQ h1 h2⟩
      | ite_obs_in _ _ _ _ _ _ _ _ _ _ hpq _ h1 h2 hMerge =>
          by_cases hc : p ∈ pnCExp Γ N'
          · exact ⟨_, .ite_obs_in _ _ _ _ _ _ _ _ hc q hpq hQ h1 h2 hMerge⟩
          · exact ⟨_, .ite_obs_out _ _ _ _ _ _ _ hc q hpq h1 h2 hMerge⟩
      | ite_obs_out =>
          have hpM : p ∉ pnCExp Γ N := by assumption
          have hpq : p ≠ q := by assumption
          exact ⟨_, .ite_obs_out _ _ _ _ _ _ _ (fun h => hpM (hpn h)) q hpq
            (by assumption) (by assumption) (by assumption)⟩
  | letL t M₂ =>
      simp only [Frame.fill] at hM ⊢
      cases hM with
      | letIn_in _ _ _ _ _ _ _ _ h2 =>
          by_cases hc : p ∈ pnTy t ∨ p ∈ pnCExp Γ N'
          · exact ⟨_, .letIn_in _ _ _ _ _ _ hc hQ h2⟩
          · obtain ⟨P2', rfl⟩ := proj_shift_recover h2 (fun h => hc (Or.inl h))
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
      | handle_handler _ _ _ _ hps hpm hpH hh =>
          exact ⟨_, .handle_handler _ _ _ _ hps (fun h => hpm (hpn h)) hpH hh⟩
      | handle_bot _ _ _ hps hpn' =>
          refine ⟨_, .handle_bot _ _ _ hps ?_⟩
          simp only [Finset.mem_union, not_or] at hpn' ⊢
          exact ⟨fun h => hpn'.1 (hpn h), hpn'.2⟩

-- ─── Answering contexts ──────────────────────────────────────────────────────

theorem proj_ans_body {Γ : Choreo.TyCtx} (𝒜 : AnsCtx) {M : Choreo.CExp} {P : Network.Exp}
    (hM : ProjCExp 𝔽 𝔻 p Γ (𝒜.fill M) P) :
    ∃ Q, ProjCExp 𝔽 𝔻 p (𝒜.binders ++ Γ) M Q := by
  cases 𝒜 with
  | letA t M₁ =>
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
any projection of `𝒜[M]` lets us rebuild `𝒜[X]` from a projection of `X`. -/
theorem proj_ans_recompose {Γ : Choreo.TyCtx} (𝒜 : AnsCtx) {M X : Choreo.CExp}
    {P Q : Network.Exp}
    (hM : ProjCExp 𝔽 𝔻 p Γ (𝒜.fill M) P)
    (hX : ProjCExp 𝔽 𝔻 p (𝒜.binders ++ Γ) X Q) :
    ∃ P', ProjCExp 𝔽 𝔻 p Γ (𝒜.fill X) P' := by
  cases 𝒜 with
  | letA t M₁ =>
      simp only [AnsCtx.fill, AnsCtx.binders, List.singleton_append] at hM hX ⊢
      cases hM with
      | letIn_in _ _ _ _ _ _ hp h1 _ => exact ⟨_, .letIn_in _ _ _ _ _ _ hp h1 hX⟩
      | letIn_obs =>
          rename_i hp _
          obtain ⟨Q', rfl⟩ := proj_shift_recover hX (fun h => hp (Or.inl h))
          exact ⟨_, .letIn_obs _ _ _ _ _ hp hX⟩
  | selA q r l =>
      simp only [AnsCtx.fill, AnsCtx.binders, List.nil_append] at hM hX ⊢
      cases hM with
      | select_sender _ _ _ _ _ hpq _ => exact ⟨_, .select_sender _ _ _ _ _ hpq hX⟩
      | select_receiver _ _ _ _ _ hpq _ => exact ⟨_, .select_receiver _ _ _ _ _ hpq hX⟩
      | select_obs => rename_i hpq hpr _; exact ⟨_, .select_obs _ _ _ _ _ _ hpq hpr hX⟩

-- `ChoreoRed.commute` does not change a term's participants.
theorem pnCExp_commute (Γ : Choreo.TyCtx) (ℱ : Choreo.Frame) (𝒜 : Choreo.AnsCtx)
    (M : Choreo.CExp) :
    pnCExp Γ (ℱ.fill (𝒜.fill M))
      = pnCExp Γ (𝒜.fill ((Choreo.shiftFrame 0 𝒜.binderCount ℱ).fill M)) := by
  cases 𝒜 with
  | selA q r l =>
      have hfz : Choreo.shiftFrame 0 (Choreo.AnsCtx.binderCount (.selA q r l)) ℱ = ℱ := by
        cases ℱ <;>
          simp [Choreo.shiftFrame, Choreo.AnsCtx.binderCount, Choreo.shiftCExp_zero,
            Choreo.shiftVal_zero, Choreo.shiftCHandler_zero]
      rw [hfz]
      cases ℱ <;>
        simp only [pnCExp] <;>
        ext x <;> simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] <;> tauto
  | letA t M₁ =>
      cases ℱ with
      | appR V =>
          simp only [Choreo.Frame.fill, Choreo.shiftFrame,
            Choreo.AnsCtx.binderCount, pnCExp]
          rw [show pnVal (t :: Γ) (Choreo.shiftVal 0 1 V) = pnVal Γ V from
            by simpa using Choreo.pnVal_shift [t] Γ V []]
          ext x; simp only [Finset.mem_union]; tauto
      | ite q mt me =>
          simp only [Choreo.Frame.fill, Choreo.shiftFrame,
            Choreo.AnsCtx.binderCount, pnCExp]
          rw [show pnCExp (t :: Γ) (Choreo.shiftCExp 0 1 mt) = pnCExp Γ mt from
            by simpa using Choreo.pnCExp_shift [t] Γ mt [],
            show pnCExp (t :: Γ) (Choreo.shiftCExp 0 1 me) = pnCExp Γ me from
            by simpa using Choreo.pnCExp_shift [t] Γ me []]
          ext x; simp only [Finset.mem_union, Finset.mem_singleton]; tauto
      | letL ty2 M₂ =>
          simp only [Choreo.Frame.fill, Choreo.shiftFrame,
            Choreo.AnsCtx.binderCount, pnCExp]
          rw [show pnCExp (ty2 :: t :: Γ) (Choreo.shiftCExp 1 1 M₂)
                = pnCExp (ty2 :: Γ) M₂ from
            by simpa using Choreo.pnCExp_shift [t] Γ M₂ [ty2]]
          ext x; simp only [Finset.mem_union]; tauto
      | handle H =>
          simp only [Choreo.Frame.fill, Choreo.shiftFrame,
            Choreo.AnsCtx.binderCount, pnCExp]
          rw [show Choreo.pnCHandler (t :: Γ) (Choreo.shiftCHandler 0 1 H)
                = Choreo.pnCHandler Γ H from
            by simpa using Choreo.pnCHandler_shift [t] Γ H []]
          ext x; simp only [Finset.mem_union]; tauto

-- ─── Through a whole evaluation context ─────────────────────────────────────

theorem proj_evalCtx_hole (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) (ℰ : EvalCtx) :
    ∀ {Θ : PCtx} {Γ : Choreo.TyCtx} {T : Choreo.Ty} {ē : EffSet}
      {N : Choreo.CExp} {P : Network.Exp},
      (Choreo.WFTyCtx Γ) →
      TypedC 𝔽 𝔻 Θ Γ (ℰ.fill N) T ē →
      ProjCExp 𝔽 𝔻 p Γ (ℰ.fill N) P →
      ∃ Q, ProjCExp 𝔽 𝔻 p (ℰ.boundVariables ++ Γ) N Q := by
  induction ℰ with
  | nil => intro _ _ _ _ _ _ _ _ hM; exact ⟨_, by simpa [EvalCtx.fill, EvalCtx.boundVariables] using hM⟩
  | frame ℱ rest ih =>
      intro Θ Γ T ē N P hΓ hT hM
      obtain ⟨Θ', T', ē', -, hTin, -⟩ :=
        Choreo.TypedC.decompose_fill (ℰ := .frame ℱ .nil) hWFF hWFD hΓ
          (by simpa [EvalCtx.fill] using hT)
      simp only [EvalCtx.boundVariables, List.nil_append, EvalCtx.fill] at hTin hT hM ⊢
      obtain ⟨Qr, hQr⟩ := proj_frame_hole hWFF hWFD hΓ ℱ hTin hM
      exact ih hΓ hTin hQr
  | ans 𝒜 rest ih =>
      intro Θ Γ T ē N P hΓ hT hM
      simp only [EvalCtx.fill] at hT hM
      obtain ⟨Qr, hQr⟩ := proj_ans_body 𝒜 hM
      cases 𝒜 with
      | letA t M₁ =>
          obtain ⟨-, hTt, -, hT2⟩ := Choreo.TypedC.inv_letIn hWFF hWFD hΓ hT
          have hΓ' : Choreo.WFTyCtx (t :: Γ) := hΓ.cons hTt
          obtain ⟨Q, hQ⟩ := ih hΓ' hT2 (by simpa [AnsCtx.binders] using hQr)
          exact ⟨Q, by simpa [EvalCtx.boundVariables] using hQ⟩
      | selA q r l =>
          obtain ⟨-, -, hT2⟩ := Choreo.TypedC.inv_sel hT
          obtain ⟨Q, hQ⟩ := ih hΓ hT2 (by simpa [AnsCtx.binders] using hQr)
          exact ⟨Q, by simpa [EvalCtx.boundVariables] using hQ⟩

/-- Congruence: replacing the hole of an evaluation context by a projectable
term with no more participants keeps the whole projectable. -/
theorem proj_evalCtx_congr (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) (ℰ : EvalCtx) :
    ∀ {Θ : PCtx} {Γ : Choreo.TyCtx} {T : Choreo.Ty} {ē : EffSet}
      {N N' : Choreo.CExp} {P Q : Network.Exp},
      (Choreo.WFTyCtx Γ) →
      TypedC 𝔽 𝔻 Θ Γ (ℰ.fill N) T ē →
      ProjCExp 𝔽 𝔻 p Γ (ℰ.fill N) P →
      ProjCExp 𝔽 𝔻 p (ℰ.boundVariables ++ Γ) N' Q →
      pnCExp (ℰ.boundVariables ++ Γ) N' ⊆ pnCExp (ℰ.boundVariables ++ Γ) N →
      (∃ P', ProjCExp 𝔽 𝔻 p Γ (ℰ.fill N') P') ∧
        pnCExp Γ (ℰ.fill N') ⊆ pnCExp Γ (ℰ.fill N) := by
  induction ℰ with
  | nil =>
      intro _ _ _ _ _ _ _ _ _ _ _ hQ hpn
      simp only [EvalCtx.fill, EvalCtx.boundVariables, List.nil_append] at hQ hpn ⊢
      exact ⟨⟨_, hQ⟩, hpn⟩
  | frame ℱ rest ih =>
      intro Θ Γ T ē N N' P Q hΓ hT hM hQ hpn
      obtain ⟨Θ', T', ē', -, hTin, -⟩ :=
        Choreo.TypedC.decompose_fill (ℰ := .frame ℱ .nil) hWFF hWFD hΓ
          (by simpa [EvalCtx.fill] using hT)
      simp only [EvalCtx.boundVariables, List.nil_append, EvalCtx.fill] at hTin hT hM hQ hpn ⊢
      obtain ⟨Qr, hQr⟩ := proj_frame_hole hWFF hWFD hΓ ℱ hTin hM
      obtain ⟨⟨P1, hP1⟩, hpn1⟩ := ih hΓ hTin hQr hQ hpn
      exact ⟨proj_frame_recompose ℱ hM hP1 hpn1, pn_frame_fill_mono ℱ hpn1⟩
  | ans 𝒜 rest ih =>
      intro Θ Γ T ē N N' P Q hΓ hT hM hQ hpn
      simp only [EvalCtx.fill] at hT hM ⊢
      obtain ⟨Qr, hQr⟩ := proj_ans_body 𝒜 hM
      cases 𝒜 with
      | letA t M₁ =>
          obtain ⟨-, hTt, -, hT2⟩ := Choreo.TypedC.inv_letIn hWFF hWFD hΓ hT
          have hΓ' : Choreo.WFTyCtx (t :: Γ) := hΓ.cons hTt
          simp only [EvalCtx.boundVariables, List.append_assoc, List.singleton_append] at hQ hpn
          obtain ⟨⟨P1, hP1⟩, hpn1⟩ :=
            ih hΓ' hT2 (by simpa [AnsCtx.binders] using hQr) hQ hpn
          exact ⟨proj_ans_recompose (.letA t M₁) hM (by simpa [AnsCtx.binders] using hP1),
            pn_ans_fill_mono (.letA t M₁) (by simpa [AnsCtx.binders] using hpn1)⟩
      | selA q r l =>
          obtain ⟨-, -, hT2⟩ := Choreo.TypedC.inv_sel hT
          simp only [EvalCtx.boundVariables] at hQ hpn
          obtain ⟨⟨P1, hP1⟩, hpn1⟩ :=
            ih hΓ hT2 (by simpa [AnsCtx.binders] using hQr) hQ hpn
          exact ⟨proj_ans_recompose (.selA q r l) hM (by simpa [AnsCtx.binders] using hP1),
            pn_ans_fill_mono (.selA q r l) (by simpa [AnsCtx.binders] using hpn1)⟩

-- ─── The `.ε` steps ───────────────────────────────────────────────────────

/-- A `.ε` notion of reduction at the top: `app` and `commute`.  Neither
changes the participants, and both only rearrange projections that already
exist. -/
theorem proj_norm_red_preserves (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) {Θ : PCtx} {Γ : Choreo.TyCtx} {T : Choreo.Ty}
    {ē : EffSet} {M M' : Choreo.CExp} {P : Network.Exp}
    (hΓ : Choreo.WFTyCtx Γ)
    (hT : TypedC 𝔽 𝔻 Θ Γ M T ē)
    (hRed : Choreo.ChoreoRed 𝔽 𝔻 Γ M .ε M')
    (hM : ProjCExp 𝔽 𝔻 p Γ M P) :
    (∃ P', ProjCExp 𝔽 𝔻 p Γ M' P') ∧ pnCExp Γ M' ⊆ pnCExp Γ M := by
  cases hRed with
  | app ty body m' =>
      have hparts : (∃ bodyP, ProjCExp 𝔽 𝔻 p (ty :: Γ) body bodyP) ∧
          ∃ P0, ProjCExp 𝔽 𝔻 p Γ m' P0 := by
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
      · by_cases hc : p ∈ pnTy ty ∨ p ∈ pnCExp Γ m'
        · exact ⟨_, .letIn_in _ _ _ _ _ _ hc h2 hb⟩
        · obtain ⟨Q', rfl⟩ := proj_shift_recover hb (fun h => hc (Or.inl h))
          exact ⟨_, .letIn_obs _ _ _ _ _ hc hb⟩
      · intro x hx
        simp only [pnCExp, pnVal, Finset.mem_union] at hx ⊢
        tauto
  | commute ℱ 𝒜 m hNotHandle =>
      obtain ⟨Θ', T', ē', -, hTa, -⟩ :=
        Choreo.TypedC.decompose_fill (ℰ := .frame ℱ .nil) hWFF hWFD hΓ
          (by simpa [EvalCtx.fill] using hT)
      simp only [EvalCtx.boundVariables, List.nil_append] at hTa
      obtain ⟨Qa, hQa⟩ := proj_frame_hole hWFF hWFD hΓ ℱ hTa hM
      obtain ⟨Qm, hQm⟩ := proj_ans_body 𝒜 hQa
      have hbLen : 𝒜.binders.length = 𝒜.binderCount := by cases 𝒜 <;> rfl
      have hMs := ProjCExp.shift (Γ := Γ) 𝒜.binders [] (by simpa using hM)
      simp only [List.nil_append, List.length_nil, Choreo.shiftCExp_frame_fill, hbLen] at hMs
      have hpn : pnCExp (𝒜.binders ++ Γ) m ⊆
          pnCExp (𝒜.binders ++ Γ) (Choreo.shiftCExp 0 𝒜.binderCount (𝒜.fill m)) := by
        have hsh := Choreo.pnCExp_shift 𝒜.binders Γ (𝒜.fill m) []
        simp only [List.nil_append, List.length_nil, hbLen] at hsh
        rw [hsh]
        cases 𝒜 <;> intro x hx <;>
          simp only [AnsCtx.binders, pnCExp, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton, List.nil_append, List.singleton_append] at hx ⊢ <;> tauto
      obtain ⟨X, hX⟩ := proj_frame_recompose _ hMs hQm hpn
      exact ⟨proj_ans_recompose 𝒜 hQa hX, (pnCExp_commute Γ ℱ 𝒜 m).symm ▸ subset_refl _⟩

-- ─── Effect handling ─────────────────────────────────────────────────────────

/-- The `handle` step.  The reduct `effBody[1 := V][0 := cont]` is built from
three projections: the handler's effect clause, the raised value (found at the
hole of the scrutinee), and the continuation, whose body re-projects the
scrutinee's context with the `raise` replaced by `#0` — fewer participants,
since `pn(retTy) ⊆ eff.params`.  `steppable_ctx_empty_binders` makes the
context bind nothing, so `V` is well scoped at the handler. -/
theorem proj_handle_red_preserves (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) {Θ : PCtx} {Γ : Choreo.TyCtx} {T : Choreo.Ty}
    {ē : EffSet} {sig : Choreo.CEffSig} {ℰ : EvalCtx} {H : Choreo.CHandler}
    {V : Choreo.Val} {P : Network.Exp}
    (hΓ : Choreo.WFTyCtx Γ)
    (hT : TypedC 𝔽 𝔻 Θ Γ (.handle (ℰ.fill (.raise H.eff V)) H) T ē)
    (hStep : Choreo.SteppableAll H.eff.params Γ ℰ)
    (hSig : sig ∈ 𝔽) (hName : sig.name = H.eff.name)
    (hT' : TypedC 𝔽 𝔻 Θ Γ
      (Choreo.substCExp 0
        (.lam (Choreo.substPNamesTy sig.params H.eff.params sig.retType)
          (.handle ((Choreo.shiftEvalCtx 0 1 ℰ).fill (.val (.var ℰ.boundVariables.length)))
            (Choreo.shiftCHandler 0 1 H)))
        (Choreo.substCExp 1 V H.effBody)) T ē)
    (hM : ProjCExp 𝔽 𝔻 p Γ (.handle (ℰ.fill (.raise H.eff V)) H) P) :
    (∃ P', ProjCExp 𝔽 𝔻 p Γ
      (Choreo.substCExp 0
        (.lam (Choreo.substPNamesTy sig.params H.eff.params sig.retType)
          (.handle ((Choreo.shiftEvalCtx 0 1 ℰ).fill (.val (.var ℰ.boundVariables.length)))
            (Choreo.shiftCHandler 0 1 H)))
        (Choreo.substCExp 1 V H.effBody)) P') ∧
    pnCExp Γ
      (Choreo.substCExp 0
        (.lam (Choreo.substPNamesTy sig.params H.eff.params sig.retType)
          (.handle ((Choreo.shiftEvalCtx 0 1 ℰ).fill (.val (.var ℰ.boundVariables.length)))
            (Choreo.shiftCHandler 0 1 H)))
        (Choreo.substCExp 1 V H.effBody))
      ⊆ pnCExp Γ (.handle (ℰ.fill (.raise H.eff V)) H) := by
  obtain ⟨t0, ē₀, qs, rs, sig0, -, -, -, -, hNdk, hSig0, hName0, hSigPs, hLen, hNodup, hT1,
    hTk, hIn, hTkPn, hEff, hRet, hm, -, hTT⟩ := Choreo.TypedC.inv_handle hWFF hWFD hΓ hT
  obtain ⟨rfl, hk, hv⟩ := Choreo.TypedC.handle_continuation (Θ := Θ) hWFF hWFD hΓ hSig0
    hName0 hSigPs hLen hNodup hT1 hTk hIn hTkPn hEff hRet hm hTT hSig hName hStep
  subst hSigPs
  obtain ⟨Θ', τ', ē', hCtx, -, -⟩ := Choreo.TypedC.decompose_fill hWFF hWFD hΓ hm
  have hbv : ℰ.boundVariables = [] :=
    Choreo.steppable_ctx_empty_binders 𝔽 𝔻 hWFF hWFD H.eff.params Θ' Γ ℰ _ _ _ _ hCtx hStep
  simp only [hbv, List.length_nil] at hk hT' ⊢
  set retTy := Choreo.substPNamesTy sig.params H.eff.params sig.retType with hretTy
  set cont : Choreo.Val := .lam retTy
    (.handle ((Choreo.shiftEvalCtx 0 1 ℰ).fill (.val (.var 0))) (Choreo.shiftCHandler 0 1 H))
    with hcont
  -- `pn` only shrinks: two substitutions, each bounded by what it replaces
  have hpnE : pnCExp (H.contVarTy :: H.effVarTy :: Γ) H.effBody ⊆ pnCHandler Γ H := by
    cases H; intro x hx
    simp only [pnCHandler, Choreo.CHandler.effBody, Choreo.CHandler.contVarTy,
      Choreo.CHandler.effVarTy, Finset.mem_union] at hx ⊢
    tauto
  have hpn1 := Choreo.varSub_pn_cexp 𝔽 𝔻 hWFF hWFD Θ [] Γ
    (Choreo.substCExp 1 V H.effBody) cont H.contVarTy hk
  have hpn2 := Choreo.varSub_pn_cexp 𝔽 𝔻 hWFF hWFD Θ [H.contVarTy] Γ H.effBody V
    H.effVarTy hv
  simp only [List.nil_append, List.length_nil, List.singleton_append, List.length_cons]
    at hpn1 hpn2
  have hpn : pnCExp Γ (Choreo.substCExp 0 cont (Choreo.substCExp 1 V H.effBody))
      ⊆ pnCExp Γ (.handle (ℰ.fill (.raise H.eff V)) H) := fun x hx => by
    simp only [pnCExp]; exact Finset.mem_union_right _ (hpnE (hpn2 (hpn1 hx)))
  refine ⟨?_, hpn⟩
  -- facts about the continuation's parameter type
  have hNdRet : Choreo.TyEffNodup retTy := by rw [hTk] at hNdk; exact hNdk.2.1
  have hPnRet : pnTy retTy ⊆ H.eff.params.toFinset := by
    rw [hretTy, Choreo.pnTy_substPNames]
    intro x hx
    simp only [Finset.mem_image] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    exact List.mem_toFinset.mpr (Choreo.procsub_in_p _ _ q
      (List.mem_toFinset.mp ((hWFF.2 sig hSig).2.2.1 hq)) hLen)
  -- the part shared by `handle_in` and `handle_handler`
  have build : ∀ {PR E : Network.Exp},
      ProjCExp 𝔽 𝔻 p Γ (ℰ.fill (.raise H.eff V)) PR →
      ProjCExp 𝔽 𝔻 p (H.contVarTy :: H.effVarTy :: Γ) H.effBody E →
      (∀ {Pc : Network.Exp},
        pnCExp (retTy :: Γ) ((Choreo.shiftEvalCtx 0 1 ℰ).fill (.val (.var 0)))
          ⊆ pnCExp (retTy :: Γ) (Choreo.shiftCExp 0 1 (ℰ.fill (.raise H.eff V))) →
        ProjCExp 𝔽 𝔻 p (retTy :: Γ)
          ((Choreo.shiftEvalCtx 0 1 ℰ).fill (.val (.var 0))) Pc →
        ∃ B, ProjCExp 𝔽 𝔻 p (retTy :: Γ)
          (.handle ((Choreo.shiftEvalCtx 0 1 ℰ).fill (.val (.var 0)))
            (Choreo.shiftCHandler 0 1 H)) B) →
      ∃ P', ProjCExp 𝔽 𝔻 p Γ
        (Choreo.substCExp 0 cont (Choreo.substCExp 1 V H.effBody)) P' := by
    intro PR E hPR hE hBody
    -- the raised value
    obtain ⟨Qr, hQr⟩ := proj_evalCtx_hole hWFF hWFD ℰ hΓ hm hPR
    rw [hbv, List.nil_append] at hQr
    have hw : ∃ w, ProjVal 𝔽 𝔻 p Γ V w := by
      cases hQr with
      | raise_in _ _ _ _ _ _ hw => exact ⟨_, hw⟩
      | raise_bot _ _ _ _ hp =>
          exact ⟨_, ProjVal.bot_of_not_mem hv hWFF hWFD hΓ hp⟩
    obtain ⟨w, hw⟩ := hw
    -- the effect clause with the value substituted
    obtain ⟨Q1, hQ1, -⟩ := proj_cexp_subst_total 𝔽 𝔻 hWFF hWFD Θ Γ H.effVarTy V p hv w hw
      [H.contVarTy] H.effBody E (by simpa using hE)
    simp only [List.singleton_append, List.length_singleton] at hQ1
    -- the continuation's body
    have hΓ' : Choreo.WFTyCtx (retTy :: Γ) := hΓ.cons hNdRet
    have hTs := Choreo.TypedC.weaken 𝔽 𝔻 _ Γ [retTy] _ _ _ hm
    have hPRs := ProjCExp.shift (Γ := Γ) [retTy] [] (by simpa using hPR)
    simp only [List.nil_append, List.length_nil, List.length_singleton,
      List.singleton_append] at hTs hPRs
    have hfill := Choreo.shiftCExp_evalCtx_fill ℰ 0 1 (.raise H.eff V)
    rw [hbv, List.length_nil, Nat.add_zero] at hfill
    rw [hfill] at hTs hPRs
    have hbvs : (Choreo.shiftEvalCtx 0 1 ℰ).boundVariables = [] := by
      rw [Choreo.shiftEvalCtx_boundVariables, hbv]
    have hVar : ∃ Q, ProjCExp 𝔽 𝔻 p (retTy :: Γ) (.val (.var 0)) Q := by
      by_cases hp : p ∈ pnTy retTy
      · exact ⟨_, .val _ _ _ (.var_in _ 0 rfl hp)⟩
      · exact ⟨_, .val _ _ _ (.var_bot _ 0 rfl hp)⟩
    obtain ⟨Qv, hQv⟩ := hVar
    have hpnVar : pnCExp (retTy :: Γ) (.val (.var 0))
        ⊆ pnCExp (retTy :: Γ) (Choreo.shiftCExp 0 1 (.raise H.eff V)) := by
      simp only [pnCExp, pnVal, List.getElem?_cons_zero, Choreo.shiftCExp, Choreo.pnEff]
      exact hPnRet.trans Finset.subset_union_left
    obtain ⟨⟨Pc, hPc⟩, hpnc⟩ := proj_evalCtx_congr hWFF hWFD (Choreo.shiftEvalCtx 0 1 ℰ) hΓ' hTs hPRs
      (by rw [hbvs, List.nil_append]; exact hQv) (by rw [hbvs, List.nil_append]; exact hpnVar)
    obtain ⟨B, hB⟩ := hBody (by rw [hfill]; exact hpnc) hPc
    have hc : ∃ c, ProjVal 𝔽 𝔻 p Γ cont c := by
      by_cases hcp : p ∈ pnTy retTy ∨ p ∈ pnCExp (retTy :: Γ)
          (.handle ((Choreo.shiftEvalCtx 0 1 ℰ).fill (.val (.var 0)))
            (Choreo.shiftCHandler 0 1 H))
      · exact ⟨_, .lam_in _ _ _ _ hcp hB⟩
      · exact ⟨_, .lam_bot _ _ _ _ hcp hB⟩
    obtain ⟨c, hc⟩ := hc
    obtain ⟨Q, hQ, -⟩ := proj_cexp_subst_total 𝔽 𝔻 hWFF hWFD Θ Γ H.contVarTy cont p hk c hc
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
      have hR := ProjCExp.bot_of_not_mem hm hWFF hWFD hΓ hpm
      have hE : ∃ E, ProjCExp 𝔽 𝔻 p (H.contVarTy :: H.effVarTy :: Γ) H.effBody E := by
        cases hh with
        | mk _ _ _ _ _ _ _ _ _ _ _ hE _ => exact ⟨_, hE⟩
      obtain ⟨E, hE⟩ := hE
      refine build hR hE (fun hsub _ => ?_)
      have hhs := ProjHandlerOutOfScope.shift (Γ := Γ) [retTy] [] (by simpa using hh)
      simp only [List.nil_append, List.length_nil, List.length_singleton] at hhs
      have hps' : p ∉ (Choreo.shiftCHandler 0 1 H).eff.params := by
        rw [Choreo.shiftCHandler_eff]; exact hps
      have hpm' : p ∉ pnCExp (retTy :: Γ) ((Choreo.shiftEvalCtx 0 1 ℰ).fill
          (.val (.var 0))) := fun hx => hpm (by
        have := hsub hx
        rwa [show retTy :: Γ = [] ++ [retTy] ++ Γ from rfl,
          show (0 : Nat) = ([] : List Choreo.Ty).length from rfl,
          show (1 : Nat) = [retTy].length from rfl, Choreo.pnCExp_shift] at this)
      by_cases hc : p ∈ pnCHandler (retTy :: Γ) (Choreo.shiftCHandler 0 1 H)
      · exact ⟨_, .handle_handler _ _ _ _ hps' hpm' hc hhs⟩
      · exact ⟨_, .handle_bot _ _ _ hps' (by
          simp only [Finset.mem_union, not_or]; exact ⟨hpm', hc⟩)⟩
  | handle_bot _ _ _ _ hpn' =>
      exact ⟨_, ProjCExp.bot_of_not_mem hT' hWFF hWFD hΓ (fun hx => hpn' (by
        have := hpn hx; simpa [pnCExp] using this))⟩

-- ─── Every step ─────────────────────────────────────────────────────────────

/-- Any notion of reduction at the top preserves projectability, and `pn` only
shrinks.  The substituting steps (`letVal`, `return_`, `handle`) go through
`proj_cexp_subst_total`; the others only discard or rearrange projections
that already exist. -/
theorem proj_red_preserves (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) {Θ : PCtx} {Γ : Choreo.TyCtx} {T : Choreo.Ty}
    {ē : EffSet} {M M' : Choreo.CExp} {a : Choreo.CAction} {P : Network.Exp}
    (hΓ : Choreo.WFTyCtx Γ)
    -- every procedure body projects at each of its parameters (part of `IsProjProcDefs`)
    (hDproj : ∀ cd ∈ 𝔻, ∀ (j : Nat) (x : PName), cd.params[j]? = some x →
      ∃ Pb, ProjCExp 𝔽 𝔻 x [] cd.body Pb)
    (hT : TypedC 𝔽 𝔻 Θ Γ M T ē)
    (hRed : Choreo.ChoreoRed 𝔽 𝔻 Γ M a M')
    (hM : ProjCExp 𝔽 𝔻 p Γ M P) :
    (∃ P', ProjCExp 𝔽 𝔻 p Γ M' P') ∧ pnCExp Γ M' ⊆ pnCExp Γ M := by
  have hT' := Choreo.ChoreoRed.preservation 𝔽 𝔻 hWFF hWFD hΓ M M' a hT hRed
  cases hRed with
  | com q r c =>
      refine ⟨?_, ?_⟩
      · by_cases hpr : p = r
        · subst hpr; exact ⟨_, .val _ _ _ (.const_in _ c)⟩
        · exact ⟨_, .val _ _ _ (.const_bot _ r c hpr)⟩
      · intro x hx; simp [pnCExp, pnVal] at hx ⊢; tauto
  | select q r l m =>
      obtain ⟨Q, hQ⟩ := proj_ans_body (.selA q r l) hM
      refine ⟨⟨Q, by simpa [AnsCtx.binders] using hQ⟩, ?_⟩
      intro x hx; simp [pnCExp] at ⊢; tauto
  | app ty body m' => exact proj_norm_red_preserves hWFF hWFD hΓ hT (.app ty body m') hM
  | commute ℱ 𝒜 m h => exact proj_norm_red_preserves hWFF hWFD hΓ hT (.commute ℱ 𝒜 m h) hM
  | letVal ty V m =>
      obtain ⟨-, -, hTv, -⟩ := Choreo.TypedC.inv_letIn hWFF hWFD hΓ hT
      have hTV := Choreo.TypedC.val_effectFree 𝔽 𝔻 _ _ _ _ _ hTv
      have hparts : (∃ w, ProjVal 𝔽 𝔻 p Γ V w) ∧
          ∃ P2, ProjCExp 𝔽 𝔻 p (ty :: Γ) m P2 := by
        cases hM with
        | letIn_in _ _ _ _ _ _ _ h1 h2 =>
            cases h1 with
            | val _ _ _ hv => exact ⟨⟨_, hv⟩, ⟨_, h2⟩⟩
        | letIn_obs =>
            rename_i hp h2
            exact ⟨⟨_, ProjVal.bot_of_not_mem hTV hWFF hWFD hΓ
              (fun h => hp (Or.inr (by simpa [pnCExp] using h)))⟩, ⟨_, h2⟩⟩
      obtain ⟨⟨w, hw⟩, ⟨P2, h2⟩⟩ := hparts
      obtain ⟨Q, hQ, -⟩ :=
        proj_cexp_subst_total 𝔽 𝔻 hWFF hWFD Θ Γ ty V p hTV w hw [] m P2 (by simpa using h2)
      refine ⟨⟨Q, by simpa using hQ⟩, ?_⟩
      have hsub := Choreo.varSub_pn_cexp 𝔽 𝔻 hWFF hWFD Θ [] Γ m V ty hTV
      simp only [List.nil_append, List.length_nil] at hsub
      intro x hx
      have := hsub hx
      simp only [pnCExp, Finset.mem_union]; tauto
  | ifTrue q mt me =>
      refine ⟨?_, ?_⟩
      · cases hM with
        | ite_owner _ _ _ _ _ _ _ _ h1 _ => exact ⟨_, h1⟩
        | ite_obs_in _ _ _ _ _ _ _ _ _ _ _ _ h1 _ _ => exact ⟨_, h1⟩
        | ite_obs_out => exact ⟨_, by assumption⟩
      · intro x hx; simp only [pnCExp, Finset.mem_union]; tauto
  | ifFalse q mt me =>
      refine ⟨?_, ?_⟩
      · cases hM with
        | ite_owner _ _ _ _ _ _ _ _ _ h2 => exact ⟨_, h2⟩
        | ite_obs_in _ _ _ _ _ _ _ _ _ _ _ _ _ h2 _ => exact ⟨_, h2⟩
        | ite_obs_out =>
            rename_i _ _ _ h2 _
            exact ⟨_, h2⟩
      · intro x hx; simp only [pnCExp, Finset.mem_union]; tauto
  | def_ f ps qs t ē' body hD hLen hNodup =>
      -- `body[q̄ := p̄]` is closed and mentions only `p̄`; at a parameter it is
      -- the renamed projection of `body` (`proj_substPNames`), elsewhere `⊥`.
      obtain ⟨-, hNDqs, hTb, -⟩ := hWFD.2 _ hD
      have hTb' := Choreo.TypedC.substPNames 𝔽 𝔻 hWFF hWFD _ [] body t ē' qs ps hLen hNodup
        hNDqs (subset_refl _) hTb
      simp only [List.map_nil] at hTb'
      have hclosed : Choreo.shiftCExp 0 Γ.length (Choreo.substPNamesCExp qs ps body)
          = Choreo.substPNamesCExp qs ps body := by
        simpa using Choreo.TypedC.shift_eq Γ.length hTb'
      have hpnΓ : pnCExp Γ (Choreo.substPNamesCExp qs ps body)
          = pnCExp [] (Choreo.substPNamesCExp qs ps body) := by
        have := Choreo.pnCExp_shift Γ [] (Choreo.substPNamesCExp qs ps body) []
        simp only [List.nil_append, List.append_nil, List.length_nil] at this
        rwa [hclosed] at this
      have hpn : pnCExp Γ (Choreo.substPNamesCExp qs ps body) ⊆ ps.toFinset := by
        rw [hpnΓ]
        have := pnCExp_substPNames qs ps [] body
        simp only [List.map_nil] at this
        rw [this]
        intro x hx
        simp only [Finset.mem_image] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact List.mem_toFinset.mpr (Choreo.procsub_in_p qs ps y
          (List.mem_toFinset.mp ((Choreo.TypedC.pn_subset_pctx hWFF hWFD hTb).1 hy)) hLen)
      refine ⟨?_, by simpa [pnCExp] using hpn⟩
      by_cases hp : p ∈ ps
      · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hp
        have hjlt : j < qs.length := hLen ▸ (List.getElem?_eq_some_iff.mp hj).1
        obtain ⟨x, hx⟩ : ∃ x, qs[j]? = some x := ⟨qs[j], List.getElem?_eq_getElem hjlt⟩
        obtain ⟨Pb, hPb⟩ := hDproj _ hD j x hx
        have hR := proj_substPNames hWFF hWFD hNDqs hNodup hLen hx hj hTb (subset_refl _)
          (by simp) (by simp) Pb hPb
        simp only [List.map_nil] at hR
        have hW := ProjCExp.shift (Γ := []) Γ [] (by simpa using hR)
        simp only [List.nil_append, List.append_nil, List.length_nil, hclosed] at hW
        exact ⟨_, hW⟩
      · exact ⟨_, ProjCExp.bot_of_not_mem hT' hWFF hWFD hΓ
          (fun h => hp (List.mem_toFinset.mp (hpn h)))⟩
  | handle sig ℰ H V hStep hSig hName hNB =>
      exact proj_handle_red_preserves hWFF hWFD hΓ hT hStep hSig hName hT' hM
  | return_ H V =>
      obtain ⟨t0, ē₀, qs, rs, sig, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hTm, -⟩ :=
        Choreo.TypedC.inv_handle hWFF hWFD hΓ hT
      have hTV := Choreo.TypedC.val_effectFree 𝔽 𝔻 _ _ _ _ _ hTm
      have hpnsub := Choreo.varSub_pn_cexp 𝔽 𝔻 hWFF hWFD _ [] Γ H.retBody V H.retVarTy hTV
      simp only [List.nil_append, List.length_nil] at hpnsub
      have hpnRet : pnCExp (H.retVarTy :: Γ) H.retBody ⊆ pnCHandler Γ H := by
        cases H; intro x hx; simp only [pnCHandler, Choreo.CHandler.retBody,
          Choreo.CHandler.retVarTy, Finset.mem_union] at hx ⊢; tauto
      refine ⟨?_, fun x hx => by
        have := hpnRet (hpnsub hx); simp only [pnCExp, Finset.mem_union]; tauto⟩
      have hret : ∀ {PV : Network.Exp}, ProjCExp 𝔽 𝔻 p Γ (.val V) PV →
          (∃ R, ProjCExp 𝔽 𝔻 p (H.retVarTy :: Γ) H.retBody R) →
          ∃ P', ProjCExp 𝔽 𝔻 p Γ (Choreo.substCExp 0 V H.retBody) P' := by
        intro PV hPV ⟨R, hR⟩
        cases hPV with
        | val _ _ w hw =>
            obtain ⟨Q, hQ, -⟩ := proj_cexp_subst_total 𝔽 𝔻 hWFF hWFD _ Γ H.retVarTy V p hTV
              w hw [] H.retBody R (by simpa using hR)
            exact ⟨Q, by simpa using hQ⟩
      cases hM with
      | handle_in _ _ _ _ _ _ h0 hh =>
          cases hh with
          | mk _ _ _ _ _ _ _ _ _ _ _ _ hRet => exact hret h0 ⟨_, hRet⟩
      | handle_handler _ _ _ _ _ hpm _ hh =>
          cases hh with
          | mk _ _ _ _ _ _ _ _ _ _ _ _ hRet =>
              exact hret (ProjCExp.bot_of_not_mem hTm hWFF hWFD hΓ hpm) ⟨_, hRet⟩
      | handle_bot _ _ _ _ hpn =>
          refine ⟨_, ProjCExp.bot_of_not_mem hT' hWFF hWFD hΓ ?_⟩
          intro hx
          have := hpnRet (hpnsub hx)
          exact hpn (Finset.mem_union_right _ this)

  | retEarly H m hCond =>
      obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hTm0, -⟩ :=
        Choreo.TypedC.inv_handle hWFF hWFD hΓ hT
      have hpnRet : pnCExp (H.retVarTy :: Γ) H.retBody ⊆ pnCHandler Γ H := by
        cases H; intro x hx; simp only [pnCHandler, Choreo.CHandler.retBody,
          Choreo.CHandler.retVarTy, Finset.mem_union] at hx ⊢; tauto
      have hpnTr : pnTy H.retVarTy ⊆ pnCHandler Γ H := by
        cases H; intro x hx; simp only [pnCHandler, Choreo.CHandler.retVarTy,
          Finset.mem_union] at hx ⊢; tauto
      refine ⟨?_, fun x hx => by
        simp only [pnCExp, Finset.mem_union] at hx ⊢
        rcases hx with (hx | hx) | hx
        exacts [Or.inr (hpnTr hx), Or.inl hx, Or.inr (hpnRet hx)]⟩
      -- the `let`'s projection, from the body's and the return clause's
      have hlet : ∀ {PM R : Network.Exp}, ProjCExp 𝔽 𝔻 p Γ m PM →
          ProjCExp 𝔽 𝔻 p (H.retVarTy :: Γ) H.retBody R →
          ∃ P', ProjCExp 𝔽 𝔻 p Γ (.letIn H.retVarTy m H.retBody) P' := by
        intro PM R hPM hR
        by_cases hp : p ∈ pnTy H.retVarTy ∨ p ∈ pnCExp Γ m
        · exact ⟨_, .letIn_in Γ H.retVarTy m H.retBody PM R hp hPM hR⟩
        · obtain ⟨R', rfl⟩ := proj_shift_recover hR (fun hc => hp (Or.inl hc))
          exact ⟨_, .letIn_obs Γ H.retVarTy m H.retBody R' hp hR⟩
      cases hM with
      | handle_in _ _ _ _ _ _ h0 hh =>
          cases hh with
          | mk _ _ _ _ _ _ _ _ _ _ _ _ hRet => exact hlet h0 hRet
      | handle_handler _ _ _ _ _ hpm _ hh =>
          cases hh with
          | mk _ _ _ _ _ _ _ _ _ _ _ _ hRet =>
              exact hlet (ProjCExp.bot_of_not_mem hTm0 hWFF hWFD hΓ hpm) hRet
      | handle_bot _ _ _ _ hpn =>
          refine ⟨_, ProjCExp.bot_of_not_mem hT' hWFF hWFD hΓ ?_⟩
          intro hx
          simp only [pnCExp, Finset.mem_union] at hx
          rcases hx with (hx | hx) | hx
          exacts [hpn (Finset.mem_union_right _ (hpnTr hx)),
            hpn (Finset.mem_union_left _ hx),
            hpn (Finset.mem_union_right _ (hpnRet hx))]

/-- **Projectability is preserved by reduction**: if `M` steps to `M'` and `M`
projects at `p`, so does `M'`. -/
theorem proj_step_preserves (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) {Θ : PCtx} {Γ : Choreo.TyCtx} {T : Choreo.Ty}
    {ē : EffSet} {M M' : Choreo.CExp} {μ : Observable} {P : Network.Exp}
    (hΓ : Choreo.WFTyCtx Γ)
    (hDproj : ∀ cd ∈ 𝔻, ∀ (j : Nat) (x : PName), cd.params[j]? = some x →
      ∃ Pb, ProjCExp 𝔽 𝔻 x [] cd.body Pb)
    (hT : TypedC 𝔽 𝔻 Θ Γ M T ē)
    (hStep : Choreo.ChoreoStep 𝔽 𝔻 Γ M μ M')
    (hM : ProjCExp 𝔽 𝔻 p Γ M P) :
    ∃ P', ProjCExp 𝔽 𝔻 p Γ M' P' := by
  have hctx : ∀ (ℰ : EvalCtx) (m m' : Choreo.CExp) (a : Choreo.CAction),
      Choreo.ChoreoRed 𝔽 𝔻 (ℰ.boundVariables ++ Γ) m a m' →
      TypedC 𝔽 𝔻 Θ Γ (ℰ.fill m) T ē → ProjCExp 𝔽 𝔻 p Γ (ℰ.fill m) P →
      ∃ P', ProjCExp 𝔽 𝔻 p Γ (ℰ.fill m') P' := by
    intro ℰ m m' a hRed hT hM
    obtain ⟨Θ', T', ē', -, hTm, hbv⟩ := Choreo.TypedC.decompose_fill hWFF hWFD hΓ hT
    have hΓ' : Choreo.WFTyCtx (ℰ.boundVariables ++ Γ) := Choreo.WFTyCtx.append hbv hΓ
    obtain ⟨Qm, hQm⟩ := proj_evalCtx_hole hWFF hWFD ℰ hΓ hT hM
    obtain ⟨⟨Qm', hQm'⟩, hpn⟩ := proj_red_preserves hWFF hWFD hΓ' hDproj hTm hRed hQm
    exact (proj_evalCtx_congr hWFF hWFD ℰ hΓ hT hM hQm' hpn).1
  cases hStep with
  | tau _ _ ℰ m m' hRed _ _ => exact hctx ℰ m m' _ hRed hT hM
  | tau_norm ℰ m m' hRed => exact hctx ℰ m m' _ hRed hT hM
  | com _ _ ℰ m m' hRed _ _ => exact hctx ℰ m m' _ hRed hT hM
  | sel _ _ _ ℰ m m' hRed _ _ => exact hctx ℰ m m' _ hRed hT hM

end Choreff

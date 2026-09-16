import Choreff.Projection.Properties

-- Projection under term substitution.
--
-- The obvious equation `⟦M⟧_p[x := ⟦V⟧_p] = ⟦M[x := V]⟧_p` is FALSE; see
-- `Choreff/BotSlack.lean` for a closed, well-typed counterexample.  Projection
-- collapses a non-participating subterm all the way to `⊥`, while substituting
-- into an already-projected term only replaces the leaves, so the two sides can
-- differ by a `⊥`-skeleton (`λ⊥. ⊥` against `⊥`).  The slack is `pn(T) ⊄ pn(V)`,
-- which effect-row subsumption on an arrow type makes unavoidable.
--
-- What is true splits in two:
--   (a) `M[x := V]` still *has* a projection, and that projection keeps the
--       `offer` shape of `⟦M⟧_p` — this file, with no network typing at all;
--   (b) `⟦M⟧_p[x := ⟦V⟧_p]` reduces to it by prophecy steps — `Prophecy/`.
-- (a) is what the `ite`-observer merges need, and it is also the `letVal` case
-- of projectability preservation.

namespace Choreff

open Choreo (pnTy pnChoreo pnCHandler pnVal TypedC PCtx)

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D} {p : PName}
  {Γ : List Choreo.Ty}

/-- `⟦M⟧_p` being an `offer` at `q` is preserved, labels and all.  This is the
only structural fact about the two projections that `MergeProc` needs, and it is
what lets the merge at an `ite` observer be rebuilt after a substitution. -/
def SameOffer (P Q : Network.Proc) : Prop :=
  ∀ (q : PName) (bs : List (BrLabel × Network.Proc)), P = .offer q bs →
    ∃ bs', Q = .offer q bs' ∧ bs.map Prod.fst = bs'.map Prod.fst

theorem Network.shiftProc_eq_offer_iff {c d : Nat} {P : Network.Proc} {q : PName}
    {bs : List (BrLabel × Network.Proc)} :
    Network.shiftProc c d P = .offer q bs ↔
      ∃ bs0, P = .offer q bs0 ∧ bs = Network.shiftBrs c d bs0 := by
  constructor
  · intro h
    cases P with
    | offer q0 bs0 =>
        simp only [Network.shiftProc, Network.Proc.offer.injEq] at h
        exact ⟨bs0, by rw [h.1], h.2.symm⟩
    | _ => simp [Network.shiftProc] at h
  · rintro ⟨bs0, rfl, rfl⟩
    simp [Network.shiftProc]

theorem Network.shiftBrs_map_fst (c d : Nat) :
    ∀ (bs : List (BrLabel × Network.Proc)),
      (Network.shiftBrs c d bs).map Prod.fst = bs.map Prod.fst
  | [] => rfl
  | (_, _) :: rest => by
      simp only [Network.shiftBrs, List.map_cons, Network.shiftBrs_map_fst c d rest]

theorem SameOffer.shift (c d : Nat) {P Q : Network.Proc} (h : SameOffer P Q) :
    SameOffer (Network.shiftProc c d P) (Network.shiftProc c d Q) := by
  intro q bs hEq
  obtain ⟨bs0, rfl, rfl⟩ := Network.shiftProc_eq_offer_iff.mp hEq
  obtain ⟨bs', rfl, hL⟩ := h q bs0 rfl
  exact ⟨Network.shiftBrs c d bs', by simp [Network.shiftProc],
    by rw [Network.shiftBrs_map_fst, Network.shiftBrs_map_fst, hL]⟩

theorem SameOffer.unshift (c d : Nat) {P Q : Network.Proc}
    (h : SameOffer (Network.shiftProc c d P) (Network.shiftProc c d Q)) : SameOffer P Q := by
  intro q bs hEq
  subst hEq
  obtain ⟨bs', hQ, hL⟩ := h q (Network.shiftBrs c d bs) (by simp [Network.shiftProc])
  obtain ⟨bs0, rfl, rfl⟩ := Network.shiftProc_eq_offer_iff.mp hQ
  exact ⟨bs0, rfl, by rw [← Network.shiftBrs_map_fst c d bs, hL,
    Network.shiftBrs_map_fst]⟩

/-- Rebuilding an `ite`-observer merge after a substitution.  `MergeProc` only
ever looks at "both `⊥`" or "both `offer`s at the same peer with disjoint
labels", and both of those are preserved. -/
theorem MergeProc.subst_lift {A B C A' B' : Network.Proc}
    (hM : MergeProc A B C)
    (hbotA : A = .val .bot → A' = .val .bot) (hbotB : B = .val .bot → B' = .val .bot)
    (hA : SameOffer A A') (hB : SameOffer B B') :
    ∃ C', MergeProc A' B' C' ∧ (C = .val .bot → C' = .val .bot) ∧ SameOffer C C' := by
  cases hM with
  | merge_bot =>
      rw [hbotA rfl, hbotB rfl]
      exact ⟨_, .merge_bot, fun _ => rfl, by intro q bs h; simp at h⟩
  | merge_offer bs1 bs2 q h1 h2 hDisj =>
      obtain ⟨bs1', rfl, hL1⟩ := hA q bs1 rfl
      obtain ⟨bs2', rfl, hL2⟩ := hB q bs2 rfl
      have hNe1 : bs1' ≠ [] := by
        intro h; rw [h] at hL1; simp at hL1; exact h1 hL1
      have hNe2 : bs2' ≠ [] := by
        intro h; rw [h] at hL2; simp at hL2; exact h2 hL2
      refine ⟨_, .merge_offer bs1' bs2' q hNe1 hNe2 ?_, by intro h; simp at h, ?_⟩
      · simpa [labelsDisjoint, ← hL1, ← hL2] using hDisj
      · intro q' bs hEq
        simp only [Network.Proc.offer.injEq] at hEq
        obtain ⟨rfl, rfl⟩ := hEq
        exact ⟨bs1' ++ bs2', rfl, by simp [hL1, hL2]⟩

/-- `letIn_obs` needs the body's projection to be a shift, i.e. that the bound
variable is not free in it.  When `p ∉ pn(T)` that is automatic: a free index in
a projection forces `p` into the corresponding context type
(`lem_fv_proj_choreo_fwd`). -/
theorem lem_proj_shift_recover {Γ' : List Choreo.Ty} {T : Choreo.Ty} {M : Choreo.Choreo}
    {Q : Network.Proc} (hQ : ProjChoreo F D hWFF hWFD p (T :: Γ') M Q) (hp : p ∉ pnTy T) :
    ∃ Q', Q = Network.shiftProc 0 1 Q' := by
  refine ⟨Network.substProc 0 .bot Q, (lem_shift_subst_recover_proc 0 .bot Q ?_).symm⟩
  intro hFree
  obtain ⟨T', hLookup, hp'⟩ := lem_fv_proj_choreo_fwd hQ 0 hFree
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hLookup
  exact hp (hLookup ▸ hp')

/-- Index bookkeeping for a substitution: away from the substituted slot, the
lookup in `Δ ++ Γ` agrees with the one in `Δ ++ T :: Γ`. -/
theorem Choreo.getElem?_ctx_erase (Δ Γ : List Choreo.Ty) (T : Choreo.Ty) (i : Nat)
    (h : i ≠ Δ.length) :
    (Δ ++ Γ)[if i < Δ.length then i else i - 1]? = (Δ ++ T :: Γ)[i]? := by
  by_cases hlt : i < Δ.length
  · rw [if_pos hlt, List.getElem?_append_left hlt, List.getElem?_append_left hlt]
  · rw [if_neg hlt]
    have hgt : Δ.length < i := by omega
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    have : i - Δ.length = (i - 1 - Δ.length) + 1 := by omega
    rw [this, List.getElem?_cons_succ]

/-- The `⊥` half of what `MergeProc.subst_lift` needs, uniformly: `⟦M⟧_p = ⊥`
says `p ∉ pn(M)`, and `pn` only shrinks under substitution. -/
theorem proj_subst_bot_clause {Θ : Choreo.PCtx} {Γ Δ : List Choreo.Ty} {T : Choreo.Ty}
    {V : Choreo.Val} {M : Choreo.Choreo} {PM Q : Network.Proc}
    (hTV : Choreo.TypedC F D Θ Γ (.val V) T [])
    (hPM : ProjChoreo F D hWFF hWFD p (Δ ++ T :: Γ) M PM)
    (hQ  : ProjChoreo F D hWFF hWFD p (Δ ++ Γ) (Choreo.substChoreo Δ.length V M) Q) :
    PM = .val .bot → Q = .val .bot := fun h =>
  (lem_proj_bot hQ).mpr (fun hmem =>
    (lem_proj_bot hPM).mp h
      (Choreo.lem_varSub_pn_choreo F D hWFF hWFD _ Δ Γ M V T hTV hmem))

theorem Choreo.substCHandler_eff (i : Nat) (V : Choreo.Val) (h : Choreo.CHandler) :
    (Choreo.substCHandler i V h).eff = h.eff := by
  cases h; rfl

theorem Network.shiftVal_eq_bot_iff {c d : Nat} {w : Network.Val} :
    Network.shiftVal c d w = .bot ↔ w = .bot := by
  cases w <;> simp [Network.shiftVal]

theorem Network.shiftProc_eq_bot_iff {c d : Nat} {P : Network.Proc} :
    Network.shiftProc c d P = .val .bot ↔ P = .val .bot := by
  cases P <;> simp [Network.shiftProc, Network.shiftVal_eq_bot_iff]

/-- The variable case of the substitution lemma, which is the only place the
substituted value actually appears.  Existence is all that is needed, so the
`_in`/`_bot` split is decided afresh rather than transported. -/
theorem proj_var_subst_total
    (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (Γ : List Choreo.Ty) (T : Choreo.Ty) (V : Choreo.Val) (p : PName)
    (v : Network.Val) (hPV : ProjVal F D hWFF hWFD p Γ V v)
    (Δ : List Choreo.Ty) (i : Nat) (ty : Choreo.Ty)
    (hLookup : (Δ ++ T :: Γ)[i]? = some ty) :
    ∃ u', ProjVal F D hWFF hWFD p (Δ ++ Γ) (Choreo.substVal Δ.length V (.var i)) u' := by
  by_cases hEq : i = Δ.length
  · subst hEq
    refine ⟨Network.shiftVal 0 Δ.length v, ?_⟩
    have h := ProjVal.shift (F := F) (D := D) (hWFF := hWFF) (hWFD := hWFD) (p := p)
      (Γ := Γ) Δ [] hPV
    simpa [Choreo.substVal] using h
  · have hL := Choreo.getElem?_ctx_erase Δ Γ T i hEq
    rw [hLookup] at hL
    by_cases hlt : i < Δ.length
    · rw [if_pos hlt] at hL
      have hterm : Choreo.substVal Δ.length V (.var i) = .var i := by
        simp [Choreo.substVal, hEq, hlt]
      rw [hterm]
      by_cases hp : p ∈ pnTy ty
      · exact ⟨_, .var_in _ i hL hp⟩
      · exact ⟨_, .var_bot _ i hL hp⟩
    · rw [if_neg hlt] at hL
      have hterm : Choreo.substVal Δ.length V (.var i) = .var (i - 1) := by
        simp [Choreo.substVal, hEq, hlt]
      rw [hterm]
      by_cases hp : p ∈ pnTy ty
      · exact ⟨_, .var_in _ (i - 1) hL hp⟩
      · exact ⟨_, .var_bot _ (i - 1) hL hp⟩

mutual

/-- Values: `V[x := W]` still projects. -/
theorem proj_val_subst_total
    (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (Θ : Choreo.PCtx) (Γ : List Choreo.Ty) (T : Choreo.Ty) (V : Choreo.Val) (p : PName)
    (hTV : Choreo.TypedC F D Θ Γ (.val V) T [])
    (v : Network.Val) (hPV : ProjVal F D hWFF hWFD p Γ V v)
    (Δ : List Choreo.Ty) (U : Choreo.Val) (u : Network.Val)
    (hU : ProjVal F D hWFF hWFD p (Δ ++ T :: Γ) U u) :
    ∃ u', ProjVal F D hWFF hWFD p (Δ ++ Γ) (Choreo.substVal Δ.length V U) u' :=
  match hU with
  | .var_in _ i hLookup _ =>
      proj_var_subst_total F D hWFF hWFD Γ T V p v hPV Δ i _ hLookup
  | .var_bot _ i hLookup _ =>
      proj_var_subst_total F D hWFF hWFD Γ T V p v hPV Δ i _ hLookup
  | .lam_in _ T' body bodyP hp hb => by
      obtain ⟨bodyQ, hbodyQ, -⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV (T' :: Δ) body bodyP hb
      simp only [List.cons_append, List.length_cons] at hbodyQ
      simp only [Choreo.substVal]
      by_cases hc : p ∈ pnTy T' ∨
          p ∈ pnChoreo (T' :: (Δ ++ Γ)) (Choreo.substChoreo (Δ.length + 1) V body)
      · exact ⟨_, .lam_in _ T' _ _ hc hbodyQ⟩
      · exact ⟨_, .lam_bot _ T' _ _ hc hbodyQ⟩
  | .lam_bot _ T' body bodyP hp hb => by
      obtain ⟨bodyQ, hbodyQ, -⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV (T' :: Δ) body bodyP hb
      simp only [List.cons_append, List.length_cons] at hbodyQ
      simp only [Choreo.substVal]
      by_cases hc : p ∈ pnTy T' ∨
          p ∈ pnChoreo (T' :: (Δ ++ Γ)) (Choreo.substChoreo (Δ.length + 1) V body)
      · exact ⟨_, .lam_in _ T' _ _ hc hbodyQ⟩
      · exact ⟨_, .lam_bot _ T' _ _ hc hbodyQ⟩
  | .com_send _ q hpq => ⟨_, .com_send _ q hpq⟩
  | .com_recv _ q hpq => ⟨_, .com_recv _ q hpq⟩
  | .com_bot _ q r hq hr => ⟨_, .com_bot _ q r hq hr⟩
  | .const_in _ c => ⟨_, .const_in _ c⟩
  | .const_bot _ q c h => ⟨_, .const_bot _ q c h⟩

/-- Choreographies: `M[x := W]` still projects, and the projection keeps any
`offer` head (`SameOffer`), which is what the `ite`-observer merges need. -/
theorem proj_choreo_subst_total
    (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (Θ : Choreo.PCtx) (Γ : List Choreo.Ty) (T : Choreo.Ty) (V : Choreo.Val) (p : PName)
    (hTV : Choreo.TypedC F D Θ Γ (.val V) T [])
    (v : Network.Val) (hPV : ProjVal F D hWFF hWFD p Γ V v)
    (Δ : List Choreo.Ty) (M : Choreo.Choreo) (PM : Network.Proc)
    (hPM : ProjChoreo F D hWFF hWFD p (Δ ++ T :: Γ) M PM) :
    ∃ Q, ProjChoreo F D hWFF hWFD p (Δ ++ Γ) (Choreo.substChoreo Δ.length V M) Q ∧
      SameOffer PM Q :=
  match hPM with
  | .val _ w wP hw => by
      obtain ⟨wQ, hwQ⟩ :=
        proj_val_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ w wP hw
      exact ⟨_, .val _ _ _ hwQ, by intro q bs h; simp at h⟩
  | .app_in _ W M0 w P0 hp h1 h2 => by
      obtain ⟨wQ, hwQ⟩ :=
        proj_val_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ W w h1
      obtain ⟨Q0, hQ0, -⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ M0 P0 h2
      simp only [Choreo.substChoreo]
      by_cases hc : p ∈ pnVal (Δ ++ Γ) (Choreo.substVal Δ.length V W) ∨
          p ∈ pnChoreo (Δ ++ Γ) (Choreo.substChoreo Δ.length V M0)
      · exact ⟨_, .app_in _ _ _ _ _ hc hwQ hQ0, by intro q bs h; simp at h⟩
      · exact ⟨_, .app_bot _ _ _ _ _ hc hwQ hQ0, by intro q bs h; simp at h⟩
  | .app_bot _ W M0 w P0 hp h1 h2 => by
      obtain ⟨wQ, hwQ⟩ :=
        proj_val_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ W w h1
      obtain ⟨Q0, hQ0, -⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ M0 P0 h2
      simp only [Choreo.substChoreo]
      by_cases hc : p ∈ pnVal (Δ ++ Γ) (Choreo.substVal Δ.length V W) ∨
          p ∈ pnChoreo (Δ ++ Γ) (Choreo.substChoreo Δ.length V M0)
      · exact ⟨_, .app_in _ _ _ _ _ hc hwQ hQ0, by intro q bs h; simp at h⟩
      · exact ⟨_, .app_bot _ _ _ _ _ hc hwQ hQ0, by intro q bs h; simp at h⟩
  | .letIn_in _ T' M1 M2 P1 P2 hp h1 h2 => by
      obtain ⟨Q1, hQ1, -⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ M1 P1 h1
      obtain ⟨Q2, hQ2, -⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV (T' :: Δ) M2 P2 h2
      simp only [List.cons_append, List.length_cons] at hQ2
      simp only [Choreo.substChoreo]
      by_cases hc : p ∈ pnTy T' ∨ p ∈ pnChoreo (Δ ++ Γ) (Choreo.substChoreo Δ.length V M1)
      · exact ⟨_, .letIn_in _ T' _ _ _ _ hc hQ1 hQ2, by intro q bs h; simp at h⟩
      · obtain ⟨Q2', rfl⟩ :=
          lem_proj_shift_recover hQ2 (fun h => hc (Or.inl h))
        exact ⟨_, .letIn_obs _ T' _ _ _ hc hQ2, by intro q bs h; simp at h⟩
  | .letIn_obs _ T' M1 M2 P2 hp h2 => by
      obtain ⟨Q2, hQ2, hS2⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV (T' :: Δ) M2 _ h2
      simp only [List.cons_append, List.length_cons] at hQ2 hS2
      simp only [Choreo.substChoreo]
      have hc : ¬(p ∈ pnTy T' ∨
          p ∈ pnChoreo (Δ ++ Γ) (Choreo.substChoreo Δ.length V M1)) := by
        rw [not_or]
        refine ⟨fun h => hp (Or.inl h), fun h => hp (Or.inr ?_)⟩
        exact Choreo.lem_varSub_pn_choreo F D hWFF hWFD Θ Δ Γ M1 V T hTV h
      obtain ⟨Q2', rfl⟩ := lem_proj_shift_recover hQ2 (fun h => hc (Or.inl h))
      exact ⟨_, .letIn_obs _ T' _ _ _ hc hQ2, SameOffer.unshift 0 1 hS2⟩
  | .ite_owner _ M0 M1 M2 PM0 PM1 PM2 h0 h1 h2 => by
      obtain ⟨Q0, hQ0, -⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ M0 PM0 h0
      obtain ⟨Q1, hQ1, -⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ M1 PM1 h1
      obtain ⟨Q2, hQ2, -⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ M2 PM2 h2
      exact ⟨_, .ite_owner _ _ _ _ _ _ _ hQ0 hQ1 hQ2, by intro q bs h; simp at h⟩
  | .ite_obs_in _ M0 M1 M2 PM0 PM1 PM2 merged hpM q hpq h0 h1 h2 hMerge => by
      obtain ⟨Q0, hQ0, -⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ M0 PM0 h0
      obtain ⟨Q1, hQ1, hS1⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ M1 PM1 h1
      obtain ⟨Q2, hQ2, hS2⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ M2 PM2 h2
      obtain ⟨merged', hMerge', -, -⟩ := MergeProc.subst_lift hMerge
        (proj_subst_bot_clause hTV h1 hQ1) (proj_subst_bot_clause hTV h2 hQ2) hS1 hS2
      simp only [Choreo.substChoreo]
      by_cases hc : p ∈ pnChoreo (Δ ++ Γ) (Choreo.substChoreo Δ.length V M0)
      · exact ⟨_, .ite_obs_in _ _ _ _ _ _ _ _ hc q hpq hQ0 hQ1 hQ2 hMerge',
          by intro q' bs h; simp at h⟩
      · exact ⟨_, .ite_obs_out _ _ _ _ _ _ _ hc q hpq hQ1 hQ2 hMerge',
          by intro q' bs h; simp at h⟩
  | .ite_obs_out _ M0 M1 M2 PM1 PM2 merged hpM q hpq h1 h2 hMerge => by
      obtain ⟨Q1, hQ1, hS1⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ M1 PM1 h1
      obtain ⟨Q2, hQ2, hS2⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ M2 PM2 h2
      obtain ⟨merged', hMerge', -, hSm⟩ := MergeProc.subst_lift hMerge
        (proj_subst_bot_clause hTV h1 hQ1) (proj_subst_bot_clause hTV h2 hQ2) hS1 hS2
      have hc : p ∉ pnChoreo (Δ ++ Γ) (Choreo.substChoreo Δ.length V M0) := fun h =>
        hpM (Choreo.lem_varSub_pn_choreo F D hWFF hWFD Θ Δ Γ M0 V T hTV h)
      exact ⟨_, .ite_obs_out _ _ _ _ _ _ _ hc q hpq hQ1 hQ2 hMerge', hSm⟩
  | .select_sender _ q l M0 PM0 hpq h0 => by
      obtain ⟨Q0, hQ0, -⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ M0 PM0 h0
      exact ⟨_, .select_sender _ q l _ _ hpq hQ0, by intro q' bs h; simp at h⟩
  | .select_receiver _ q l M0 PM0 hpq h0 => by
      obtain ⟨Q0, hQ0, -⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ M0 PM0 h0
      refine ⟨_, .select_receiver _ q l _ _ hpq hQ0, ?_⟩
      intro q' bs h
      simp only [Network.Proc.offer.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[(l, Q0)], rfl, rfl⟩
  | .select_obs _ q r l M0 PM0 hpq hpr h0 => by
      obtain ⟨Q0, hQ0, hS0⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ M0 PM0 h0
      exact ⟨_, .select_obs _ q r l _ _ hpq hpr hQ0, hS0⟩
  | .handle_in _ M0 h PM0 nh hps h0 hh => by
      obtain ⟨Q0, hQ0, -⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ M0 PM0 h0
      obtain ⟨nh', hnh'⟩ :=
        proj_handler_in_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ h nh hh
      exact ⟨_, .handle_in _ _ _ _ _ (by rw [Choreo.substCHandler_eff]; exact hps) hQ0 hnh',
        by intro q bs hx; simp at hx⟩
  | .handle_handler _ M0 h PM0 fixProc hps hpn h0 hh => by
      obtain ⟨Q0, hQ0, -⟩ :=
        proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ M0 PM0 h0
      obtain ⟨fp', hfp'⟩ :=
        proj_handler_out_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ h fixProc hh
      simp only [Choreo.substChoreo]
      by_cases hc : p ∈ pnChoreo (Δ ++ Γ) (Choreo.substChoreo Δ.length V M0) ∪
          pnCHandler (Δ ++ Γ) (Choreo.substCHandler Δ.length V h)
      · exact ⟨_, .handle_handler _ _ _ _ _
          (by rw [Choreo.substCHandler_eff]; exact hps) hc hQ0 hfp',
          by intro q bs hx; simp at hx⟩
      · exact ⟨_, .handle_bot _ _ _ (by rw [Choreo.substCHandler_eff]; exact hps) hc,
          by intro q bs hx; simp at hx⟩
  | .handle_bot _ M0 h hps hpn => by
      simp only [Choreo.substChoreo]
      have hc : p ∉ pnChoreo (Δ ++ Γ) (Choreo.substChoreo Δ.length V M0) ∪
          pnCHandler (Δ ++ Γ) (Choreo.substCHandler Δ.length V h) := by
        intro hx
        refine hpn ?_
        have := Choreo.lem_varSub_pn_choreo F D hWFF hWFD Θ Δ Γ (.handle M0 h) V T hTV
        simp only [Choreo.substChoreo, pnChoreo] at this
        exact this hx
      exact ⟨_, .handle_bot _ _ _ (by rw [Choreo.substCHandler_eff]; exact hps) hc,
        by intro q bs hx; simp at hx⟩
  | .raise_in _ eff e W w hE hw => by
      obtain ⟨wQ, hwQ⟩ :=
        proj_val_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV Δ W w hw
      exact ⟨_, .raise_in _ eff e _ _ hE hwQ, by intro q bs hx; simp at hx⟩
  | .raise_bot _ eff W hE hp => by
      simp only [Choreo.substChoreo]
      refine ⟨_, .raise_bot _ eff _ hE (fun hx => hp ?_), by intro q bs hx; simp at hx⟩
      exact Choreo.lem_varSub_pn_choreo_val F D hWFF hWFD Θ Δ Γ W V T hTV hx
  | .call_in _ f ps i hidx => ⟨_, .call_in _ f ps i hidx, by intro q bs hx; simp at hx⟩
  | .call_bot _ f ps hidx => ⟨_, .call_bot _ f ps hidx, by intro q bs hx; simp at hx⟩

/-- In-scope handlers. -/
theorem proj_handler_in_subst_total
    (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (Θ : Choreo.PCtx) (Γ : List Choreo.Ty) (T : Choreo.Ty) (V : Choreo.Val) (p : PName)
    (hTV : Choreo.TypedC F D Θ Γ (.val V) T [])
    (v : Network.Val) (hPV : ProjVal F D hWFF hWFD p Γ V v)
    (Δ : List Choreo.Ty) (h : Choreo.CHandler) (nh : Network.Handler)
    (hh : ProjHandlerInScope F D hWFF hWFD p (Δ ++ T :: Γ) h nh) :
    ∃ nh', ProjHandlerInScope F D hWFF hWFD p (Δ ++ Γ)
      (Choreo.substCHandler Δ.length V h) nh' :=
  match hh with
  | .mk _ eff tx tk tr effBody retBody eff' bodyEff bodyRet hEff' hEffBody hRetBody => by
      obtain ⟨QE, hQE, -⟩ := proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV
        (tk :: tx :: Δ) effBody bodyEff hEffBody
      obtain ⟨QR, hQR, -⟩ := proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV
        (tr :: Δ) retBody bodyRet hRetBody
      simp only [List.cons_append, List.length_cons] at hQE hQR
      exact ⟨_, .mk _ eff tx tk tr _ _ eff' _ _ hEff' hQE hQR⟩


/-- Out-of-scope handlers: the merge is rebuilt with `MergeProc.subst_lift`. -/
theorem proj_handler_out_subst_total
    (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (Θ : Choreo.PCtx) (Γ : List Choreo.Ty) (T : Choreo.Ty) (V : Choreo.Val) (p : PName)
    (hTV : Choreo.TypedC F D Θ Γ (.val V) T [])
    (v : Network.Val) (hPV : ProjVal F D hWFF hWFD p Γ V v)
    (Δ : List Choreo.Ty) (h : Choreo.CHandler) (fp : Network.Val)
    (hh : ProjHandlerOutOfScope F D hWFF hWFD p (Δ ++ T :: Γ) h fp) :
    ∃ fp', ProjHandlerOutOfScope F D hWFF hWFD p (Δ ++ Γ)
      (Choreo.substCHandler Δ.length V h) fp' :=
  match hh with
  | .mk _ eff tx tk tr effBody retBody bodyEff bodyRet merged hEffBody hRetBody hMerge => by
      obtain ⟨QE, hQE, hSE⟩ := proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV
        (tk :: tx :: Δ) effBody bodyEff hEffBody
      obtain ⟨QR, hQR, hSR⟩ := proj_choreo_subst_total F D hWFF hWFD Θ Γ T V p hTV v hPV
        (tr :: Δ) retBody bodyRet hRetBody
      have hbE := proj_subst_bot_clause hTV hEffBody hQE
      have hbR := proj_subst_bot_clause hTV hRetBody hQR
      simp only [List.cons_append, List.length_cons] at hQE hQR
      obtain ⟨merged', hMerge', -, -⟩ := MergeProc.subst_lift hMerge
        (fun hx => Network.shiftProc_eq_bot_iff.mpr
          (hbE (Network.shiftProc_eq_bot_iff.mp hx)))
        (fun hx => Network.shiftProc_eq_bot_iff.mpr (Network.shiftProc_eq_bot_iff.mpr
          (hbR (Network.shiftProc_eq_bot_iff.mp (Network.shiftProc_eq_bot_iff.mp hx)))))
        (SameOffer.shift 2 1 hSE) (SameOffer.shift 0 1 (SameOffer.shift 1 1 hSR))
      exact ⟨_, .mk _ eff tx tk tr _ _ _ _ _ hQE hQR hMerge'⟩

end

end Choreff

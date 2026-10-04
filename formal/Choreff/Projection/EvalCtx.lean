import Choreff.Projection.Determinism
import Choreff.Projection.Shift

/-!
# Projecting evaluation contexts

A Choreo frame projects to a network frame (`proj_frame`).
-/

namespace Choreff
open Choreo (pnTy pnChoreo pnCHandler pnVal AnsCtx Frame EvalCtx TypedC PCtx Steppable)
open Network  (ProcRed PLabel Proc)

-- Project every type in a term context by p.
def projCtx (Γ : List Choreo.Ty) (p : PName) : Network.TyCtx :=
  Γ.map (fun t => projTy t p)

-- ─── Helper: pnEffRow membership ──────────────────────────────────────────────

-- Generalized foldl-union membership.
private lemma mem_foldl_union_effect {p : PName} {ē : List Effect} {acc : Finset PName} :
    p ∈ ē.foldl (fun a e => a ∪ e.params.toFinset) acc ↔ p ∈ acc ∨ ∃ e ∈ ē, p ∈ e.params := by
  induction ē generalizing acc with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_toFinset, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨e', he', hp⟩)
      · exact Or.inl h
      · exact Or.inr ⟨e, Or.inl rfl, h⟩
      · exact Or.inr ⟨e', Or.inr he', hp⟩
    · rintro (h | ⟨e', rfl | he', hp⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr hp)
      · exact Or.inr ⟨e', he', hp⟩

lemma mem_pnEffRow_iff {p : PName} {ē : List Effect} :
    p ∈ Choreo.pnEffRow ē ↔ ∃ e ∈ ē, p ∈ e.params := by
  simp only [Choreo.pnEffRow, Choreo.pnEff]
  rw [mem_foldl_union_effect]
  simp

private lemma mem_pnEffRow_iff_network {p : PName} {ē : List Effect} :
    p ∈ Network.pnEffRow ē ↔ ∃ e ∈ ē, p ∈ e.params := by
  simp only [Network.pnEffRow, Network.pnEff]
  rw [mem_foldl_union_effect]
  simp

-- ─── §5.2: Projection never invents participants ─────────────────────────────
--
-- Every process name occurring in a projected network term already occurs in
-- the source choreography. Projecting only ever *erases* participants (a
-- non-participant's projection is `⊥`; `projEffect` drops `p`'s own slot from
-- an effect's parameter list; `call_in` erases `p`'s index from the argument
-- list), so `pn` shrinks along projection.
--
-- Used to bound the process names of the degenerate
-- frame an answering context projects to by those of the context itself.

-- `projEffect` erases the slot at `p`'s first index, keeping every other param.

-- Merging two projections of the same choreography introduces no new names.

lemma proj_ansCtx_out
    (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (Γ : List Choreo.Ty) (r : PName)
    (a : Choreo.AnsCtx)
    (hpn    : r ∉ a.pn Γ)
    (hProj: ProjChoreo F D hWFF hWFD r Γ (a.fill M) PM) :
    ProjChoreo F D hWFF hWFD r (a.binders ++ Γ) M (Network.shiftProc 0 a.binderCount PM) := by
  cases a with
  | letA t M' =>
    simp [AnsCtx.fill] at hProj
    simp [AnsCtx.pn] at hpn
    simp [AnsCtx.binders, AnsCtx.binderCount]
    cases hProj with
    | letIn_in => rw [←not_or] at hpn; contradiction
    | letIn_obs _ _ _ _ _ _ h2 => exact h2
  | selA p q l =>
    simp [AnsCtx.fill] at hProj
    simp [AnsCtx.pn] at hpn
    simp [AnsCtx.binders, AnsCtx.binderCount, Network.shiftProc_zero]
    cases hProj with
    | select_sender => absurd hpn.1; rfl
    | select_receiver => absurd hpn.2; rfl
    | select_obs _ _ _ _ _ _ _ _ hPM => exact hPM

-- ─── §5.2 Lemma 6: Projection of frames ──────────────────────────────────────

-- ─── Helper: participant-Nodup of effect rows ────────────────────────────────
--
-- `projEffect` erases only the *first* occurrence of `p` from `eff.params`
-- (via `findIdx?`): if `p` occurred twice, the projected effect would still
-- mention `p`, breaking the "p is excluded from its own projection" property
-- relied on throughout `proj_type_preservation`. Every effect actually
-- introduced by `raise`/`handle` has `Nodup` params by construction (both
-- rules require it directly), but nothing in `Choreo.Ty`'s structure prevents
-- an effect row *merely embedded* inside an arbitrary type (e.g. one pulled
-- opaquely from a term context Γ) from violating it, so this is threaded as
-- an explicit hypothesis rather than derived from `WFEffSigs`/`WFProcDefs`.
-- private def EffRowNodup (ē : List Effect) : Prop := ∀ e ∈ ē, e.params.Nodup

-- If `l.Nodup` and `p` first occurs in `l` at index `i`, `p` cannot occur
-- again elsewhere in `l`, so erasing index `i` removes `p` entirely.
lemma nodup_eraseIdx_findIdx_not_mem {p : PName} {l : List PName} {i : Nat}
    (hND : l.Nodup) (hi : l.findIdx? (· == p) = some i) :
    p ∉ l.eraseIdx i := by
  obtain ⟨hlt, hpi, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
  simp only [beq_iff_eq] at hpi
  rw [List.mem_iff_getElem?]
  rintro ⟨j, hj⟩
  rw [List.getElem?_eraseIdx] at hj
  split_ifs at hj with hji
  · have hjlt : j < l.length := (List.getElem?_eq_some_iff.mp hj).1
    have hjval : l[j] = p := by
      have h2 := (List.getElem?_eq_some_iff.mp hj).2
      rw [List.getElem?_eq_getElem hjlt] at hj
      exact Option.some.inj hj
    exact absurd (hND.getElem_inj_iff.mp (hjval.trans hpi.symm)) (by omega)
  · have hj1lt : j + 1 < l.length := (List.getElem?_eq_some_iff.mp hj).1
    have hj1val : l[j + 1] = p := by
      rw [List.getElem?_eq_getElem hj1lt] at hj
      exact Option.some.inj hj
    exact absurd (hND.getElem_inj_iff.mp (hj1val.trans hpi.symm)) (by omega)

-- The core content of the exclusion: projecting an effect whose params are
-- Nodup removes `p` from the result's pn, not just from the surviving Finset
-- union.
private lemma pnEff_projEffect_sub {e e' : Effect} {p : PName}
    (hND : e.params.Nodup) (h : projEffect e p = some e') :
    e'.params.toFinset ⊆ e.params.toFinset \ {p} := by
  obtain ⟨i, hi, rfl⟩ := projEffect_eq_some_iff.mp h
  intro x hx
  simp only [List.mem_toFinset] at hx
  simp only [Finset.mem_sdiff, Finset.mem_singleton, List.mem_toFinset]
  refine ⟨List.eraseIdx_subset hx, ?_⟩
  rintro rfl
  exact nodup_eraseIdx_findIdx_not_mem hND hi hx

-- ─── Helper: projEffRow excludes p (Nodup-conditioned) ───────────────────────

lemma pnEffRow_projEffRow_sub {ē : List Effect} {p : PName} (hND : Choreo.EffRowNodup ē) :
    Network.pnEffRow (projEffRow ē p) ⊆ Choreo.pnEffRow ē \ {p} := by
  intro x hx
  rw [mem_pnEffRow_iff_network] at hx
  obtain ⟨e', he', hxe'⟩ := hx
  rw [mem_projEffRow_iff] at he'
  obtain ⟨e0, he0, hproj⟩ := he'
  have hsub := pnEff_projEffect_sub (hND e0 he0) hproj
  have hx' := hsub (List.mem_toFinset.mpr hxe')
  simp only [Finset.mem_sdiff, Finset.mem_singleton, List.mem_toFinset] at hx'
  simp only [Finset.mem_sdiff, Finset.mem_singleton]
  exact ⟨mem_pnEffRow_iff.mpr ⟨e0, he0, hx'.1⟩, hx'.2⟩

-- ─── Helper: projTy returns .bot when p is not in pnTy ───────────────────────

-- (public: also used by `Projection/Completeness/Normal.lean`)
lemma projTy_bot_of_not_mem : ∀ {t : Choreo.Ty} {p : PName},
    p ∉ Choreo.pnTy t → projTy t p = .bot := by
  intro t
  induction t with
  | baseat α q =>
    intro p h
    simp only [Choreo.pnTy, Finset.mem_singleton] at h
    simp [projTy, beq_iff_eq, h]
  | arrow t1 ps ē t2 ih1 ih2 =>
    intro p h
    simp only [Choreo.pnTy] at h
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_union, List.mem_toFinset] at h
    simp only [not_or] at h
    obtain ⟨⟨⟨hps, ht1⟩, ht2⟩, hē⟩ := h
    have hany : ē.any (fun e => p ∈ e.params) = false := by
      rw [List.any_eq_false]
      intro e he
      simp only [decide_eq_true_eq]
      exact fun hp => hē (mem_pnEffRow_iff.mpr ⟨e, he, hp⟩)
    have hcond : ¬(p ∈ ps ∨ p ∈ Choreo.pnTy t1 ∨ p ∈ Choreo.pnTy t2 ∨
                   ē.any (fun e => p ∈ e.params) = true) := by
      simp only [not_or]
      exact ⟨hps, ht1, ht2, by rw [hany]; exact Bool.false_ne_true⟩
    unfold projTy
    rw [if_neg hcond]

-- projEffRow (foldl-based) equals filterMap, making membership/append proofs easier.
-- private lemma projEffRow_eq_filterMap {ē : List Effect} {r : PName} :
--     projEffRow ē r = ē.filterMap (projEffect · r) := by
--   simp only [projEffRow]
--   suffices ∀ acc,
--       ē.foldl (fun a e => match projEffect e r with | some e' => a ++ [e'] | none => a) acc
--       = acc ++ ē.filterMap (projEffect · r) by simpa using this []
--   induction ē with
--   | nil => simp
--   | cons e es ih =>
--     intro acc; simp only [List.foldl_cons, List.filterMap_cons]
--     cases projEffect e r with
--     | none   => simp [ih]
--     | some e' => simp [ih, List.append_assoc]

-- Network.EvalCtx.boundHandlers distributes over ++ (it's really a filterMap).
lemma Network.EvalCtx.boundHandlers_append (l1 : Network.EvalCtx) (f : Network.Frame) :
    (l1 ++ [f]).boundHandlers = l1.boundHandlers ++ f.boundHandler := by
  induction l1 with
  | nil => cases f <;> simp [Network.EvalCtx.boundHandlers, Network.Frame.boundHandler]
  | cons hd tl ih => cases hd <;> simp [Network.EvalCtx.boundHandlers, ih]

-- shiftFrame doesn't touch the Effect payload of a `.handle` frame, so it
-- preserves our private boundHandler projection.
lemma Network.Frame.boundHandler_shiftFrame (c d : Nat) (f : Network.Frame) :
    (Network.shiftFrame c d f).boundHandler = f.boundHandler := by
  cases f with
  | handle h =>
    cases h with
    | mk eff tx tk be tr br =>
      simp [Network.shiftFrame, Network.shiftHandler, Network.Frame.boundHandler, Network.Handler.eff]
  | _ => simp [Network.shiftFrame, Network.Frame.boundHandler]

lemma proj_frame {f : Choreo.Frame}
    -- (F : List Choreo.CEffSig) (D_c : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D_c) (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    (F_n : List Network.EffSig) (D_n : List Network.ProcDef)
    -- (Γ : List Choreo.Ty) (f : Choreo.Frame) (r : PName)
    (hProj: ProjChoreo F D_c hWFF hWFD r Γ (f.fill M) nfM) :
    ∃ (nf : Network.Frame),
      nf.boundHandler = projEffRow (f.boundHandler) r ∧
      ∀ (N : Choreo.Choreo) (nfN : Network.Proc) Θ' t ē,
        (hTypedN : Choreo.TypedC F D_c Θ' Γ N t ē) →
        (hfNProj : ProjChoreo F D_c hWFF hWFD r Γ (f.fill N) nfN) →
        (∃ nN, ProjChoreo F D_c hWFF hWFD r Γ N nN ∧
          ((r ∈ pnChoreo Γ N) → nfN = (nf.fill nN)) ∧
          ((r ∉ pnChoreo Γ N) → ProcSilentSteps F_n D_n (nf.fill nN) nfN))
        := by
  cases f with
  | appR V =>
    simp [Frame.fill] at hProj
    cases hProj with
    | app_in _ _ _ vP PM hr hVProj hMProj =>
      -- cases hVProj with
      -- | val _ _ vP hVProj =>
        exists .appR vP
        simp [Network.Frame.boundHandler, Choreo.Frame.boundHandler, projEffRow]
        intros N nfN Θ' t ē hTypedN hfNProj
        simp [Choreo.Frame.fill] at hfNProj
        cases hfNProj with
        | app_in _ _ _ PV' PM' hr' hVProj' hMProj' =>
          -- cases hVProj' with
          -- | val _ _ vP' hVProj' =>
            rw [ProjVal.inj_eq hVProj hVProj']
            refine ⟨PM', hMProj', ?_, ?_⟩
            · intro hIn
              simp [Network.Frame.fill]
            · intro hNotIn
              simp [Network.Frame.fill]
              exact ProcSilentSteps.refl _
        | app_bot _ _ _ PV' PM' hr' hVProj' hMProj' =>
          -- cases hVProj' with
          -- | val _ _ vP' hVProj' =>
            rw [ProjVal.inj_eq hVProj hVProj']
            rw [not_or] at hr'
            obtain ⟨rfl⟩ := (ProjVal.eq_bot_iff hVProj').mpr hr'.1
            refine ⟨_, hMProj', ?_, ?_⟩
            · intro hIn
              absurd hIn; exact hr'.2
            · intro hNotIn
              simp [Network.Frame.fill]
              rw [(ProjChoreo.eq_bot_iff hMProj').mpr hr'.2]
              exact ProcSilentSteps.step (Network.ProcStep.ofRed Network.ProcRed.pBot) (ProcSilentSteps.refl _)
    | app_bot _ _ _ vP PM hr hVProj hMProj =>
      -- cases hVProj with
      -- | val _ _ vP hVProj =>
        exists .appR vP
        simp [Network.Frame.boundHandler, Choreo.Frame.boundHandler, projEffRow]
        intros N nfN Θ' t ē hTypedN hfNProj
        simp [not_or] at hr
        obtain ⟨rfl⟩ := (ProjVal.eq_bot_iff hVProj).mpr hr.1
        obtain ⟨rfl⟩ := (ProjChoreo.eq_bot_iff hMProj).mpr hr.2
        cases hfNProj with
        | app_in _ _ _ PV' PM' hr' hVProj' hMProj' =>
          -- cases hVProj' with
          -- | val _ _ vP' hVProj' =>
            rw [ProjVal.inj_eq hVProj hVProj']
            refine ⟨PM', hMProj', ?_, ?_⟩
            · intro hIn; simp [Network.Frame.fill]
            · intro hNotIn; simp [Network.Frame.fill]; exact ProcSilentSteps.refl _
        | app_bot _ _ _ PV' PM' hr' hVProj' hMProj' =>
          -- cases hVProj' with
          -- | val _ _ vP' hVProj' =>
            rw [ProjVal.inj_eq hVProj hVProj']
            rw [not_or] at hr'
            obtain ⟨rfl⟩ := (ProjVal.eq_bot_iff hVProj').mpr hr'.1
            obtain ⟨rfl⟩ := (ProjChoreo.eq_bot_iff hMProj').mpr hr'.2
            refine ⟨_, hMProj', ?_, ?_⟩
            · intro hIn; absurd hIn; exact hr'.2
            · intro hNotIn; simp [Network.Frame.fill]
              exact ProcSilentSteps.step (Network.ProcStep.ofRed Network.ProcRed.pBot) (ProcSilentSteps.refl _)
  | ite p M1 M2 =>
    simp [Frame.fill] at hProj
    cases hProj with
    | ite_owner _ _ _ _ PM PM1 PM2 hM hM1 hM2 =>
      exists .ite PM1 PM2
      simp [Network.Frame.boundHandler, Choreo.Frame.boundHandler, projEffRow]
      intros N nfN Θ' t ē hTypedN hfNProj
      cases hfNProj with
      | ite_owner _ _ _ _ PM' PM1' PM2' hM' hM1' hM2' =>
        obtain ⟨rfl⟩ := ProjChoreo.inj_eq hM1 hM1'
        obtain ⟨rfl⟩ := ProjChoreo.inj_eq hM2 hM2'
        refine ⟨PM', hM', ?_, ?_⟩
        · intro hIn
          simp [Network.Frame.fill]
        · intro hNotIn
          simp [Network.Frame.fill]
          exact ProcSilentSteps.refl _
      | _ => contradiction
    | ite_obs_in _ _ _ _ PM PM1 PM2 merged hp q hpq hM hM1 hM2 hMerge =>
      exists .appR (Network.Val.lam Network.Ty.bot (Network.shiftProc 0 1 merged))
      simp [Network.Frame.boundHandler, Choreo.Frame.boundHandler, projEffRow]
      intros N nfN Θ' t ē hTypedN hfNProj
      cases hfNProj with
      | ite_obs_in _ _ _ _ PM' PM1' PM2' merged' hp' q' hpq' hM' hM1' hM2' hMerge' =>
        obtain ⟨rfl⟩ := ProjChoreo.inj_eq hM1 hM1'
        obtain ⟨rfl⟩ := ProjChoreo.inj_eq hM2 hM2'
        obtain ⟨rfl⟩ := MergeProc.inj_eq hMerge hMerge'
        refine ⟨PM', hM', ?_, ?_⟩
        · intro hIn
          simp [Network.Frame.fill]
        · intro hNotIn
          simp [Network.Frame.fill]
          exact ProcSilentSteps.refl _
      | ite_owner _ _ _ _ PM' PM1' PM2' hM' hM1' hM2' => contradiction
      | ite_obs_out _ _ _ _ PM1' PM2' merged' hpM' _ hrp hM1' hM2' hMerge' =>
        obtain ⟨rfl⟩ := ProjChoreo.inj_eq hM1 hM1'
        obtain ⟨rfl⟩ := ProjChoreo.inj_eq hM2 hM2'
        obtain ⟨rfl⟩ := MergeProc.inj_eq hMerge hMerge'
        refine ⟨Network.Proc.val Network.Val.bot, ProjChoreo.bot_of_not_mem hTypedN hWFF hWFD hΓ hpM', ?_, ?_⟩
        · intro hIn; contradiction
        · intro hNotIn
          simp [Network.Frame.fill]
          have hRed := @Network.ProcRed.pApp F_n D_n Network.Ty.bot (Network.shiftProc 0 1 merged) Network.Val.bot
          rw [Network.subst_shift_cancel] at hRed
          exact ProcSilentSteps.step (Network.ProcStep.ofRed hRed) (ProcSilentSteps.refl _)
    | ite_obs_out _ _ _ _ PM1 PM2 _ hpM _ hrp hM1 hM2 hMerge =>
      exists .appR (Network.Val.lam Network.Ty.bot (Network.shiftProc 0 1 nfM))
      simp [Network.Frame.boundHandler, Choreo.Frame.boundHandler, projEffRow]
      intros N nfN Θ' t ē hTypedN hfNProj
      cases hfNProj with
      | ite_owner _ _ _ _ PM' PM1' PM2' hM' hM1' hM2' => contradiction
      | ite_obs_in _ _ _ _ PM' PM1' PM2' merged' hp' q' hpq' hM' hM1' hM2' hMerge' =>
        obtain ⟨rfl⟩ := ProjChoreo.inj_eq hM1 hM1'
        obtain ⟨rfl⟩ := ProjChoreo.inj_eq hM2 hM2'
        obtain ⟨rfl⟩ := MergeProc.inj_eq hMerge hMerge'
        refine ⟨PM', hM', ?_, ?_⟩
        · intro hIn
          simp [Network.Frame.fill]
        · intro hNotIn; contradiction
      | ite_obs_out _ _ _ _ PM1' PM2' merged' hpM' _ hrp hM1' hM2' hMerge' =>
        obtain ⟨rfl⟩ := ProjChoreo.inj_eq hM1 hM1'
        obtain ⟨rfl⟩ := ProjChoreo.inj_eq hM2 hM2'
        obtain ⟨rfl⟩ := MergeProc.inj_eq hMerge hMerge'
        refine ⟨Network.Proc.val Network.Val.bot, ProjChoreo.bot_of_not_mem hTypedN hWFF hWFD hΓ hpM', ?_, ?_⟩
        · intro hIn; contradiction
        · intro hNotIn
          simp [Network.Frame.fill]
          have hRed := @Network.ProcRed.pApp F_n D_n Network.Ty.bot (Network.shiftProc 0 1 nfM) Network.Val.bot
          rw [Network.subst_shift_cancel] at hRed
          exact ProcSilentSteps.step (Network.ProcStep.ofRed hRed) (ProcSilentSteps.refl _)
  | letL T M' =>
    simp [Frame.fill] at hProj
    cases hProj with
    | letIn_in _ _ _ _ PM1 PM2 hp hM hM2 =>
      exists .appR (Network.Val.lam (projTy T r) PM2)
      simp [Network.Frame.boundHandler, Choreo.Frame.boundHandler, projEffRow]
      intros N nfN Θ' t ē hTypedN hfNProj
      cases hfNProj with
      | letIn_in _ _ _ _ PM1' PM2' hp' hM' hM2' =>
        obtain ⟨rfl⟩ := ProjChoreo.inj_eq hM2 hM2'
        refine ⟨PM1', hM', ?_, ?_⟩
        · intro hIn
          simp [Network.Frame.fill]
        · intro hNotIn
          simp [Network.Frame.fill]
          exact ProcSilentSteps.refl _
      | letIn_obs _ _ _ _ P2' hp' hM2' =>
        rw [not_or] at hp'
        obtain ⟨rfl⟩ := ProjChoreo.inj_eq hM2 hM2'
        refine ⟨_, ProjChoreo.bot_of_not_mem hTypedN hWFF hWFD hΓ hp'.2, ?_, ?_⟩
        · intro hIn; absurd hIn; exact hp'.2
        · intro hNotIn
          simp [Network.Frame.fill]
          have hRed := @Network.ProcRed.pApp F_n D_n (projTy T r) (Network.shiftProc 0 1 nfN) Network.Val.bot
          rw [Network.subst_shift_cancel] at hRed
          exact ProcSilentSteps.step (Network.ProcStep.ofRed hRed) (ProcSilentSteps.refl _)
    | letIn_obs _ _ _ _ P2 hp hM2 =>
      exists .appR (Network.Val.lam (projTy T r) (Network.shiftProc 0 1 nfM))
      simp [Network.Frame.boundHandler, Choreo.Frame.boundHandler, projEffRow]
      intros N nfN Θ' t ē hTypedN hfNProj
      cases hfNProj with
      | letIn_in _ _ _ _ PM1' PM2' hp' hM' hM2' =>
        rw [not_or] at hp
        simp [hp] at hp'
        obtain ⟨rfl⟩ := ProjChoreo.inj_eq hM2 hM2'
        refine ⟨PM1', hM', ?_, ?_⟩
        · intro hIn
          simp [Network.Frame.fill]
        · intro hNotIn; contradiction
      | letIn_obs _ _ _ _ P2' hp' hM2' =>
        rw [not_or] at hp hp'
        rw [ProjChoreo.inj_eq hM2 hM2']
        refine ⟨_, ProjChoreo.bot_of_not_mem hTypedN hWFF hWFD hΓ hp'.2, ?_, ?_⟩
        · intro hIn; absurd hIn; exact hp'.2
        · intro hNotIn
          simp [Network.Frame.fill]
          have hRed := @Network.ProcRed.pApp F_n D_n (projTy T r) (Network.shiftProc 0 1 nfN) Network.Val.bot
          rw [Network.subst_shift_cancel] at hRed
          exact ProcSilentSteps.step (Network.ProcStep.ofRed hRed) (ProcSilentSteps.refl _)
  | handle h =>
    simp [Frame.fill] at hProj
    cases hProj with
    | handle_in _ _ _ PM nh hps hM hh =>
      exists .handle nh
      simp [Network.Frame.boundHandler, Choreo.Frame.boundHandler]
      have hEff' : [nh.eff] = projEffRow [h.eff] r := by
        cases hh with
        | mk Γ eff tx tk tr effBody retBody neff PeffBody PretBody merged hEffBody hRetBody =>
          simp [Choreo.CHandler.eff, Network.Handler.eff] at *
          simp [projEffRow, merged]
      simp [hEff']
      intros N nfN Θ' t ē hTypedN hfNProj
      cases hfNProj with
      | handle_in _ _ _ PM' nh' hps' hM' hh' =>
        obtain ⟨rfl⟩ := ProjHandlerInScope.inj_eq hh hh'
        refine ⟨PM', hM', ?_, ?_⟩
        · intro hIn
          simp [Network.Frame.fill]
        · intro hNotIn
          simp [Network.Frame.fill]
          exact ProcSilentSteps.refl _
      | handle_handler _ _ _ fixProc hps' _ hpn' hh' => contradiction
      | handle_bot _ _ _ hps' hpn' => contradiction
    | handle_handler _ _ _ fp hps hpm hpn hh =>
      -- the observer does not project the body: `(λ_:⊥. μk. …) ⊥` β-reduces to it
      exists .appR (.lam .bot (Network.shiftProc 0 1 nfM))
      simp [Network.Frame.boundHandler, Choreo.Frame.boundHandler]
      have hEff : projEffRow [h.eff] r = [] := by
        have hfind : h.eff.params.findIdx? (· == r) = none :=
          List.findIdx?_eq_none_iff.mpr (fun x hx => by
            simp only [beq_eq_false_iff_ne]
            rintro rfl
            exact hps hx)
        simp [projEffRow, projEffect, hfind]
      simp [hEff]
      intros N nfN Θ' t ē hTypedN hfNProj
      cases hfNProj with
      | handle_in _ _ _ PM' nh' hps' hM' hh' => contradiction
      | handle_handler _ _ _ fp' hps' hpm' hpn' hh' =>
        obtain rfl := ProjHandlerOutOfScope.inj_eq hh hh'
        refine ⟨_, ProjChoreo.bot_of_not_mem hTypedN hWFF hWFD hΓ hpm', fun hIn => absurd hIn hpm', ?_⟩
        intro _
        simp only [Network.Frame.fill]
        have hRed := Network.ProcRed.pApp (F := F_n) (D := D_n) .bot (Network.shiftProc 0 1 nfM) .bot
        rw [Network.subst_shift_cancel] at hRed
        exact ProcSilentSteps.step (Network.ProcStep.ofRed hRed) (ProcSilentSteps.refl _)
      | handle_bot _ _ _ hps' hpn' =>
        exfalso
        simp only [Finset.mem_union, not_or] at hpn hpn'
        rcases hpn with h1 | h1
        · exact hpm h1
        · exact hpn'.2 h1
    | handle_bot _ _ _ hps hpn =>
      exists .appR .bot
      simp [Network.Frame.boundHandler, Choreo.Frame.boundHandler]
      have hEff : projEffRow [h.eff] r = [] := by
        have hfind : h.eff.params.findIdx? (· == r) = none :=
          List.findIdx?_eq_none_iff.mpr (fun x hx => by
            simp only [beq_eq_false_iff_ne]
            rintro rfl
            exact hps hx)
        simp [projEffRow, projEffect, hfind]
      simp [hEff]
      intros N nfN Θ' t ē hTypedN hfNProj
      cases hfNProj with
      | handle_in _ _ _ PM' nh' hps' hM' hh' => contradiction
      | handle_handler _ _ _ fp' hps' hpm' hpn' hh' =>
        exfalso
        simp only [Finset.mem_union, not_or] at hpn hpn'
        rcases hpn' with h1 | h1
        · exact hpm' h1
        · exact hpn.2 h1
      | handle_bot _ _ _ hps' hpn' =>
        simp only [Finset.mem_union, not_or] at hpn'
        refine ⟨_, ProjChoreo.bot_of_not_mem hTypedN hWFF hWFD hΓ hpn'.1, fun hIn => absurd hIn hpn'.1, ?_⟩
        intro _
        simp only [Network.Frame.fill]
        exact ProcSilentSteps.step (Network.ProcStep.ofRed .pBot) (ProcSilentSteps.refl _)

-- When `p` is outside the handler entirely, the out-of-scope projection is the
-- canonical all-⊥ recursive offer `μk:⊥. ⊥`: every body projects to ⊥, so the merge is ⊥.

end Choreff

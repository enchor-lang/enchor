import Choreff.Network.Typing.EvalCtx
import Choreff.Network.Typing.Substitution
import Choreff.Projection.Types

/-!
# Projection preserves typing

`proj_type_preservation` (§5.3), `proj_wfProcDefs` and `proj_wfEffSigs` (`⟦𝔽⟧` is
well-formed when `𝔽` is).
-/

namespace Choreff
open Choreo (pnTy pnChoreo pnCHandler pnVal AnsCtx Frame EvalCtx TypedC PCtx Steppable)
open Network  (ProcRed PLabel Proc)

/-- **EPP preserves typing.** If a choreography `M` is well-typed with
`T | ē`, then for every participant `p` its projection `PM` (via
`ProjChoreo`) is a well-typed Network process at the projected type and
effect set (`projTy T p | projEffSet ē p`), against the projected global
environment `D_n`. This is the central correctness result for endpoint
projection at the type level. -/
theorem proj_type_preservation
    (F : List Choreo.CEffSig) (D_c : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D_c) (hΓ : Choreo.WFTyCtx Γ)
    (D_n : List Network.ProcDef)
    (hDn : IsProjProcDefs F D_c D_n)
    -- (Θ : PCtx) (Γ : List Choreo.Ty) (M : Choreo.Choreo)
    -- (T : Choreo.Ty) (ē : EffSet)
    (hTyped : TypedC F D_c Θ Γ M T ē) :
    ∀ p, ∀ PM : Network.Proc, ProjChoreo F D_c p Γ M PM →
      Network.TypedN (projCEffSigs F) D_n (Θ \ {p})
        (projCtx Γ p) PM (projTy T p) (projEffSet ē p) := by
  induction hTyped with
  | com Θ Γ p q α hp hq =>
    intro r PM hProj
    have hEff : projEffSet ∅ r = ∅ := by simp [projEffSet]
    cases hProj with
    | val _ _ _ hv =>
      cases hv with
      | com_send _ _ hpq =>
        -- r unified with p (sender); PM = .val (.send q); hpq : p ≠ q
        have hTy : projTy (.arrow (.baseat α p) ∅ ∅ (.baseat α q)) p =
            .arrow (.base α) ∅ .bot := by
          simp [projTy, Choreo.pnTy, projEffSet, hpq]
        rw [hTy, hEff]
        exact Network.TypedN.send _ _ q (.base α)
          (by simp only [Finset.mem_sdiff, Finset.mem_singleton]; exact ⟨hq, hpq.symm⟩)
          (by simp [Network.pnTy])
      | com_recv _ _ hpq =>
        -- r unified with q (receiver); PM = .val (.recv p); hpq : q ≠ p
        have hTy : projTy (.arrow (.baseat α p) ∅ ∅ (.baseat α q)) q =
            .arrow .bot ∅ (.base α) := by
          simp [projTy, Choreo.pnTy, projEffSet, hpq]
        rw [hTy, hEff]
        exact Network.TypedN.recv _ _ p (.base α)
          (by simp only [Finset.mem_sdiff, Finset.mem_singleton]; exact ⟨hp, hpq.symm⟩)
          (by simp [Network.pnTy])
      | com_bot _ _ _ hq' hr' =>
        -- r stays (observer); PM = .val .bot; hq' : r ≠ p, hr' : r ≠ q
        have hTy : projTy (.arrow (.baseat α p) ∅ ∅ (.baseat α q)) r = .bot := by
          simp [projTy, Choreo.pnTy, hq', hr']
        rw [hTy, hEff]
        exact Network.TypedN.bot _ _
  | sel Θ Γ p q l m t ē hp hq hm ihm =>
    -- select_sender: r unified to p (sender), PM = .select q l PM'; TypedN.choose (q ∈ Θ \ {p})
    -- select_receiver: r unified to q (receiver), PM = .offer p [(l, PM')]; TypedN.offer (p ∈ Θ \ {q})
    -- select_obs: r stays (observer), PM = PM'; IH directly
    intro r PM hProj
    cases hProj with
    | select_sender _ _ _ _ PM' hpq hM' =>
      -- r unified with p; hpq : p ≠ q
      exact Network.TypedN.choose _ _ q l PM' _ _
        (by simp only [Finset.mem_sdiff, Finset.mem_singleton]; exact ⟨hq, hpq.symm⟩)
        (ihm hΓ p PM' hM')
    | select_receiver _ _ _ _ PM' hpq hM' =>
      -- r unified with q; hpq : q ≠ p
      apply Network.TypedN.offer
      · simp only [Finset.mem_sdiff, Finset.mem_singleton]; exact ⟨hp, hpq.symm⟩
      · simp
      · intro l' P' h
        simp only [List.mem_singleton] at h
        cases h
        exact ihm hΓ q PM' hM'
    | select_obs _ _ _ _ _ _ _ _ hM' =>
      -- PM is the outer variable unified with the constructor's PM
      exact ihm hΓ r PM hM'
  | var Θ Γ x t hLookup hpn =>
    -- var_in: r ∈ pnTy t, PM = .val (.var x); TypedN.var
    -- var_bot: r ∉ pnTy t, PM = .val .bot; TypedN.bot
    intro r PM hProj
    have hEff : projEffSet ∅ r = ∅ := by simp [projEffSet]
    cases hProj with
    | val _ _ _ hv =>
      cases hv with
      | var_in _ _ _ _ =>
        have hCtxLookup : (projCtx Γ r)[x]? = some (projTy t r) := by
          unfold projCtx; rw [List.getElem?_map, hLookup]; rfl
        have hTinΓ : t ∈ Γ := List.mem_of_getElem? hLookup
        rw [hEff]
        exact Network.TypedN.var _ _ _ _ hCtxLookup
          -- GAP: needs `TyEffNodup t` (see the note on `EffSetNodup`) — `t` here comes
          -- opaquely from Γ, so this isn't derivable from `hpn : Choreo.pnTy t ⊆ Θ` alone.
          ((pnTy_projTy_sub (hΓ _ hTinΓ)).trans (Finset.sdiff_subset_sdiff hpn (Finset.Subset.refl _)))
      | var_bot _ _ hL hp' =>
        have hTy : projTy t r = .bot :=
          projTy_bot_of_not_mem ((Option.some.inj (hL.symm.trans hLookup)) ▸ hp')
        rw [hTy, hEff]; exact Network.TypedN.bot _ _
  | const Θ Γ c q hqΘ =>
    -- const_in: r = q (unified), PM = .val (.const c); TypedN.const
    -- const_bot: r ≠ q, PM = .val .bot; TypedN.bot
    intro r PM hProj
    have hEff : projEffSet ∅ r = ∅ := by simp [projEffSet]
    cases hProj with
    | val _ _ _ hv =>
      cases hv with
      | const_in _ _ =>
        -- r = q unified; projTy (.baseat (constTy c) q) q = .base (constTy c)
        have hTy : projTy (.baseat (constTy c) q) q = .base (constTy c) := by
          simp [projTy]
        rw [hTy, hEff]; exact Network.TypedN.const _ _ _
      | const_bot _ _ _ heq =>
        -- heq : r ≠ q; projTy (.baseat (constTy c) q) r = .bot
        have hpn : r ∉ Choreo.pnTy (.baseat (constTy c) q) := by simp [Choreo.pnTy, heq]
        have hTy : projTy (.baseat (constTy c) q) r = .bot := projTy_bot_of_not_mem hpn
        rw [hTy, hEff]; exact Network.TypedN.bot _ _
  | abs Θ Γ t t' ps ē body hBody hNodup hpn hTight ihm =>
    intro r PM hProj
    have hEff : projEffSet ∅ r = ∅ := by simp [projEffSet]
    -- TypedC.pn_subset_pctx: pnChoreo (t :: Γ) body ⊆ pnTy (.arrow t ps ē t')
    have hpnChoreo := (Choreo.TypedC.pn_subset_pctx hWFF hWFD hBody).1
    cases hProj with
    | val _ _ _ hv =>
      cases hv with
      | lam_in _ _ _ _ hp hb =>
        -- hp : r ∈ pnTy t ∨ r ∈ pnChoreo (t :: Γ) body
        -- hb : ProjChoreo ... r (t :: Γ) body bodyP
        -- PM = .val (.lam (projTy t r) bodyP)
        -- In both sub-cases r ∈ pnTy (.arrow t ps ē t'):
        --   r ∈ pnTy t : directly (pnTy t ⊆ pnTy (.arrow ...) via union)
        --   r ∈ pnChoreo body : from hpnChoreo
        have hrpn : r ∈ Choreo.pnTy (.arrow t ps ē t') := by
          rcases hp with h | h
          · simp only [Choreo.pnTy, Finset.mem_union]
            exact Or.inl (Or.inl (Or.inr h))
          · exact hpnChoreo h
        have hIH := ihm (by simp; exact ⟨hNodup, hΓ⟩) r _ hb
        -- hIH : TypedN ... (pnTy (.arrow t ps ē t') \ {r}) (projCtx (t :: Γ) r) bodyP (projTy t' r) (projEffSet ē r)
        have hCtx : projCtx (t :: Γ) r = projTy t r :: projCtx Γ r := by
          simp [projCtx]
        rw [hCtx] at hIH
        rw [projTy_arrow_of_mem hrpn, hEff]
        obtain ⟨hWFt', hWFē⟩ := Choreo.well_typed_tyEffNodup_effSetNodup hWFF hWFD hBody (by simp; exact ⟨hNodup, hΓ⟩)
        -- apply Network.TypedN.abs
        -- Need TypedN (Θ \ {r}) (projTy t r :: projCtx Γ r) bodyP (projTy t' r) (projEffSet ē r)
        -- hIH gives (pnTy (.arrow t ps ē t') \ {r}); need monotonicity since
        -- pnTy (.arrow t ps ē t') \ {r} ⊆ Θ \ {r} (from hpn)
        -- TODO: requires TypedN_mono : Θ₁ ⊆ Θ₂ → TypedN F D Θ₁ Γ P τ ē → TypedN F D Θ₂ Γ P τ ē
        have hPn : Choreo.pnTy (.arrow t ps ē t') \ {r} ⊆ Θ \ {r} := by
          exact Finset.sdiff_subset_sdiff hpn (Finset.Subset.refl _)
        have h := Network.TypedN.mono_pctx _ _ _ _ _ _ _ _ hIH hPn
        exact Network.TypedN.abs _ _ _ _ _ _ h
          (by
            rw [← projTy_arrow_of_mem hrpn]
            -- GAP: needs `TyEffNodup (.arrow t ps ē t')` (see `EffSetNodup` note).
            exact (pnTy_projTy_sub (by simp [Choreo.TyEffNodup]; exact ⟨hWFē, hNodup, hWFt'⟩)).trans
              (Finset.sdiff_subset_sdiff hpn (Finset.Subset.refl _)))
      | lam_bot _ _ _ _ hp hb =>
        -- hp : ¬(r ∈ pnTy t ∨ r ∈ pnChoreo (t :: Γ) body)
        -- PM = .val .bot
        rw [hEff]
        rw [not_or] at hp
        -- pn-tight: the λ mentions exactly its type's participants, so r is not in its type
        have hrpn : r ∉ Choreo.pnTy (.arrow t ps ē t') := by
          rw [← Choreo.TypedC.pnVal_eq_pnTy hWFF hWFD
            (TypedC.abs Θ Γ t t' ps ē body hBody hNodup hpn hTight)]
          simp only [Choreo.pnVal, Finset.mem_union, not_or]
          exact hp
        rw [projTy_bot_of_not_mem hrpn]
        exact Network.TypedN.bot _ _
  | app Θ Γ v m t t' ps ē₁ ē hm1 hē₁ hm2 ihm1 ihm2 =>
    intro r PM hProj
    cases hProj with
    | app_in _ _ _ vP mP hp h1 h2 =>
      -- PM = .app P1 P2
      have hP1 := ihm1 hΓ r _ (ProjChoreo.val _ _ _ h1)
      have hP2 := ihm2 hΓ r _ h2
      by_cases hrpn : r ∈ Choreo.pnTy (.arrow t ps ē₁ t')
      · rw [projTy_arrow_of_mem hrpn] at hP1
        -- pn-tight: the latent row ē₁ ⊆ ē is widened on the *network* side.
        obtain ⟨hSub, hRowPn⟩ := proj_latent_widen hWFF hWFD hΓ hm1 hē₁ hm2 r
        exact Network.TypedN.app _ _ _ _ _ _ _
          (Network.TypedN.sub _ _ _ _ _ _ _ hP1 hSub ⟨EffSet.subset_refl _, hRowPn⟩) hP2
      · -- r has no part in the function's type: argument and result project to ⊥ too
        rw [projTy_bot_of_not_mem hrpn] at hP1
        simp [pnTy] at hrpn
        rw [projTy_bot_of_not_mem hrpn.2.1] at hP2
        rw [projTy_bot_of_not_mem hrpn.2.2.1]
        have hWFm2 := Choreo.well_typed_tyEffNodup_effSetNodup hWFF hWFD hm2 hΓ
        have hEffPn : Network.pnEffSet (projEffSet ē r) ⊆ Θ \ {r} := by
          have hEffSub := (Choreo.TypedC.pn_subset_pctx hWFF hWFD hm1).2.2
          -- GAP: needs `EffSetNodup ē` (see the note on `EffSetNodup`).
          exact (pnEffSet_projEffSet_sub hWFm2.2).trans
            (Finset.sdiff_subset_sdiff hEffSub (Finset.Subset.refl _))
        exact Network.TypedN.appBot _ _ _ _ _
          (Network.TypedN.sub _ _ _ _ _ _ _ hP1 .bot ⟨EffSet.subset_refl _, hEffPn⟩) hP2
    | app_bot _ _ _ vP mP hp h1 h2 =>
      -- PM = .val .bot; r ∉ pnChoreo Γ m1, r ∉ pnChoreo Γ m2
      have hP1 := ihm1 hΓ r _ (ProjChoreo.val _ _ _ h1)
      have hP2 := ihm2 hΓ r _ h2
      rw [not_or] at hp
      rw [(ProjVal.eq_bot_iff h1).mpr hp.1] at hP1
      rw [(ProjChoreo.eq_bot_iff h2).mpr hp.2] at hP2
      have hWFm2 := Choreo.well_typed_tyEffNodup_effSetNodup hWFF hWFD hm2 hΓ
      have hEffPn : Network.pnEffSet (projEffSet ē r) ⊆ Θ \ {r} := by
        have hEffSub := (Choreo.TypedC.pn_subset_pctx hWFF hWFD hm1).2.2
        -- GAP: needs `EffSetNodup ē` (see the note on `EffSetNodup`).
        exact (pnEffSet_projEffSet_sub hWFm2.2).trans
          (Finset.sdiff_subset_sdiff hEffSub (Finset.Subset.refl _))
      -- pn-tight: the function mentions exactly its type's participants
      have hrpn : r ∉ Choreo.pnTy (.arrow t ps ē₁ t') := by
        rw [← Choreo.TypedC.pnVal_eq_pnTy hWFF hWFD hm1]; exact hp.1
      simp [pnTy] at hrpn
      rw [projTy_bot_of_not_mem hrpn.2.2.1]
      exact Network.TypedN.sub _ _ _ _ _ _ _ (Network.TypedN.bot _ _) (Network.TySub.bot)
        ⟨EffSet.empty_subset _, hEffPn⟩
  | ite Θ Γ m m1 m2 q t ē hqΘ hCond hBranch1 hBranch2 ihCond ih1 ih2 =>
    intro r PM hProj
    cases hProj with
    | ite_owner _ _ _ _ PM_c PM1 PM2 hM hM1 hM2 =>
      -- q is the condition owner (r unified with q)
      have hcondTy : projTy (.baseat "Bool" q) q = .base "Bool" := by simp [projTy]
      have hTN_c := ihCond hΓ q PM_c hM; rw [hcondTy] at hTN_c
      exact Network.TypedN.ite _ _ PM_c PM1 PM2 _ _ hTN_c (ih1 hΓ q PM1 hM1) (ih2 hΓ q PM2 hM2)
    | ite_obs_in _ _ _ _ PM_c PM1 PM2 merged hpM q' hpq hM hM1 hM2 hMerge =>
      -- r ≠ condition owner; r ∈ pnChoreo Γ m; PM = .app (.val (.lam .bot (shift merged))) PM_c
      have hcondBot : projTy (.baseat "Bool" q) r = .bot :=
        projTy_bot_of_not_mem (by simp [Choreo.pnTy]; exact hpq)
      have hTNc := ihCond hΓ r PM_c hM
      rw [hcondBot] at hTNc
      have hMergedTyped := MergeProc.typed hMerge (ih1 hΓ r PM1 hM1) (ih2 hΓ r PM2 hM2)
      have hWeaken := Network.TypedN.weaken_general (projCEffSigs F) D_n (Θ \ {r})
        (projCtx Γ r) [Network.Ty.bot] [] merged (projTy t r) (projEffSet ē r) hMergedTyped
      simp only [List.nil_append, List.length_nil, List.singleton_append, List.length_cons,
        Nat.zero_add] at hWeaken
      have hWFbr1 := Choreo.well_typed_tyEffNodup_effSetNodup hWFF hWFD hBranch1 hΓ
      have hpnTyT : Choreo.pnTy t ⊆ Θ :=
        (Choreo.TypedC.pn_subset_pctx hWFF hWFD hBranch1).2.1
      have hpnEffT : Choreo.pnEffSet ē ⊆ Θ :=
        (Choreo.TypedC.pn_subset_pctx hWFF hWFD hBranch1).2.2
      have hEffPn : Network.pnEffSet (projEffSet ē r) ⊆ Θ \ {r} :=
        -- GAP: needs `EffSetNodup ē` (see the note on `EffSetNodup`).
        (pnEffSet_projEffSet_sub hWFbr1.2).trans
          (Finset.sdiff_subset_sdiff hpnEffT (Finset.Subset.refl _))
      have hAbsPn : Network.pnTy (.arrow .bot (projEffSet ē r) (projTy t r)) ⊆ Θ \ {r} := by
        simp only [Network.pnTy, Finset.union_subset_iff]
        refine ⟨⟨by simp, ?_⟩, hEffPn⟩
        -- GAP: needs `TyEffNodup t` (see the note on `EffSetNodup`).
        exact (pnTy_projTy_sub hWFbr1.1).trans
          (Finset.sdiff_subset_sdiff hpnTyT (Finset.Subset.refl _))
      exact Network.TypedN.app _ _ _ _ _ _ _
        (Network.TypedN.sub _ _ _ _ _ ∅ (projEffSet ē r)
          (Network.TypedN.abs _ _ _ _ _ _ hWeaken hAbsPn)
          (Network.TySub.refl _ _ hAbsPn) ⟨EffSet.empty_subset _, hEffPn⟩)
        hTNc
    | ite_obs_out _ _ _ _ PM1 PM2 merged hpM q' hpq hM1 hM2 hMerge =>
      -- r ∉ pnChoreo Γ m; PM = merged; need TypedN merged (projTy t r) (projEffSet ē r)
      exact MergeProc.typed hMerge (ih1 hΓ r PM1 hM1) (ih2 hΓ r PM2 hM2)
  | letIn Θ Γ t1 t2 m1 m2 ē hm1 hm2 ihm1 ihm2 =>
    intro r PM hProj
    have hWFm1 := Choreo.well_typed_tyEffNodup_effSetNodup hWFF hWFD hm1 hΓ
    have hCtx : projCtx (t1 :: Γ) r = projTy t1 r :: projCtx Γ r := by simp [projCtx]
    cases hProj with
    | letIn_in _ _ _ _ P1 P2 hp h1 h2 =>
      -- PM = .app (.val (.lam (projTy t1 r) P2)) P1
      -- ihm2 gives P2 typed under projTy t1 r :: projCtx Γ r
      have hP2 := ihm2 (by simp; exact ⟨hWFm1.1, hΓ⟩) r P2 h2; rw [hCtx] at hP2
      have hpn : Choreo.pnTy t1 ⊆ Θ := (Choreo.TypedC.pn_subset_pctx hWFF hWFD hm1).2.1
      have hpnT2 : Choreo.pnTy t2 ⊆ Θ := (Choreo.TypedC.pn_subset_pctx hWFF hWFD hm2).2.1
      have hpnEff : Choreo.pnEffSet ē ⊆ Θ := (Choreo.TypedC.pn_subset_pctx hWFF hWFD hm2).2.2
      have hWFm1 := Choreo.well_typed_tyEffNodup_effSetNodup hWFF hWFD hm1 hΓ
      have hWFm2 := Choreo.well_typed_tyEffNodup_effSetNodup hWFF hWFD hm2 (by simp; exact ⟨hWFm1.1, hΓ⟩)
      have hEffPn : Network.pnEffSet (projEffSet ē r) ⊆ Θ \ {r} :=
        -- GAP: needs `EffSetNodup ē` (see the note on `EffSetNodup`).
        (pnEffSet_projEffSet_sub hWFm1.2).trans (Finset.sdiff_subset_sdiff hpnEff (Finset.Subset.refl _))
      have hAbsPn : Network.pnTy (.arrow (projTy t1 r) (projEffSet ē r) (projTy t2 r)) ⊆ Θ \ {r} := by
        simp only [Network.pnTy, Finset.union_subset_iff]
        -- GAP: needs `TyEffNodup t1`/`TyEffNodup t2` (see the note on `EffSetNodup`).
        exact ⟨⟨(pnTy_projTy_sub hWFm1.1).trans (Finset.sdiff_subset_sdiff hpn (Finset.Subset.refl _)),
                (pnTy_projTy_sub hWFm2.1).trans (Finset.sdiff_subset_sdiff hpnT2 (Finset.Subset.refl _))⟩,
              hEffPn⟩
      -- abs: typed under projCtx Γ r at [] effects (a lambda value itself raises none)
      have hAbs : Network.TypedN (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r)
          (.val (.lam (projTy t1 r) P2)) (.arrow (projTy t1 r) (projEffSet ē r) (projTy t2 r)) ∅ :=
        Network.TypedN.abs _ _ _ _ _ _ hP2 hAbsPn
      -- sub: lift [] to projEffSet ē r so it matches hP1's effect set
      have hAbsSub := Network.TypedN.sub _ _ _ _ _ ∅ (projEffSet ē r) hAbs
        (Network.TySub.refl _ _ hAbsPn) ⟨EffSet.empty_subset _, hEffPn⟩
      have hP1 := ihm1 hΓ r P1 h1
      exact Network.TypedN.app _ _ _ _ _ _ _ hAbsSub hP1
    | letIn_obs _ _ _ _ _ hp h2 =>
      -- r ∉ pnTy t1 (so projTy t1 r = .bot) and r ∉ pnChoreo Γ m1.
      -- ihm2 gives (shiftProc 0 1 PM) typed under .bot :: projCtx Γ r; the extra binder
      -- is never used (it's exactly what `letIn_obs`'s shiftProc-shape hypothesis
      -- witnesses), so substituting `.bot` for it and cancelling the shift recovers PM
      -- typed under the smaller context — no new "binder-removal" lemma needed, the
      -- combination of `TypedN.subst` + `subst_shift_cancel` already suffices.
      rw [not_or] at hp
      have hIH := ihm2 (by simp; exact ⟨hWFm1.1, hΓ⟩) r _ h2
      rw [hCtx, projTy_bot_of_not_mem hp.1] at hIH
      have hSub := Network.TypedN.subst _ _ _ _ _ _ _ _ _ hIH (Network.TypedN.bot _ _)
      rwa [Network.subst_shift_cancel 0 .bot PM] at hSub
  | call Θ Γ f ps qs t ē body hInD hLen hNodup hps =>
    -- Choreography: .call f ps, type = substPNamesTy qs ps t, effs = substPNamesEffSet qs ps ē
    -- r ∈ ps at position i: ProjChoreo.call_in → .call (mangle f i) (ps.eraseIdx i)
    --   Need network ProcDef with name (mangle f i) in D_n, obtained from hDn.
    --   Key auxiliary lemma needed:
    --     projTy (substPNamesTy qs ps t) r = substPNamesTy (qs.eraseIdx i) (ps.eraseIdx i) (projTy t r)
    --     (projection commutes with process-name substitution)
    -- r ∉ ps: ProjChoreo.call_bot → .val .bot; MISMATCH
    intro r PM hProj
    cases hProj with
    | call_in _ _ _ i hIdx =>
      have hilt : i < ps.length := (List.findIdx?_eq_some_iff_getElem.mp hIdx).1
      have hr : ps[i]? = some r := by
        have h2 := (List.findIdx?_eq_some_iff_getElem.mp hIdx).2.1
        simp only [beq_iff_eq] at h2
        rw [List.getElem?_eq_getElem hilt, h2]
      have hiltq : i < qs.length := hLen ▸ hilt
      obtain ⟨q0, hq0⟩ : ∃ q0, qs[i]? = some q0 := ⟨qs[i], List.getElem?_eq_getElem hiltq⟩
      obtain ⟨-, hqsNodup, -, hPnT, hPnE⟩ := hWFD.2 _ hInD
      -- GAP: needs `TyEffNodup t`/`EffSetNodup ē` (see the note on `EffSetNodup`) —
      -- not tracked by `WFProcDef`, which only bounds `pnTy`/`pnEffSet` as Finsets.
      have hNDt : Choreo.TyEffNodup t := (hWFD.2 _ hInD).2.2.2.2.2.1
      have hNDē : Choreo.EffSetNodup ē := (hWFD.2 _ hInD).2.2.2.2.2.2
      obtain ⟨Pbody, hBodyProj⟩ := hDn.2.1 ⟨f, qs, t, ē, body⟩ hInD i q0 hq0
      have hNdMem : (⟨mangle f i, qs.eraseIdx i, projTy t q0, projEffSet ē q0, Pbody⟩ : Network.ProcDef) ∈ D_n :=
        (hDn.1 _).mpr ⟨⟨f, qs, t, ē, body⟩, hInD, ProjCProcDef.mk _ i q0 Pbody hq0 hBodyProj⟩
      have hLenErase : (ps.eraseIdx i).length = (qs.eraseIdx i).length := by
        rw [List.length_eraseIdx, List.length_eraseIdx, if_pos hilt, if_pos hiltq, hLen]
      have hNodupErase : (ps.eraseIdx i).Nodup := hNodup.eraseIdx i
      have hInΘ : ∀ p, p ∈ ps.eraseIdx i → p ∈ Θ \ {r} := by
        intro p hp
        simp only [Finset.mem_sdiff, Finset.mem_singleton]
        refine ⟨hps (List.mem_toFinset.mpr (List.eraseIdx_subset hp)), ?_⟩
        exact fun heq => nodup_eraseIdx_findIdx_not_mem hNodup hIdx (heq ▸ hp)
      have heffNet : projEffSet (Choreo.substPNamesEffSet qs ps ē) r =
          Network.substPNamesEffSet (qs.eraseIdx i) (ps.eraseIdx i) (projEffSet ē q0) :=
        projEffSet_substPNames hqsNodup hNodup hLen hq0 hr (hWFD.2 _ hInD).2.2.2.2.1 hNDē
      rw [projTy_substPNames hqsNodup hNodup hLen hq0 hr hPnT hNDt, heffNet]
      exact Network.TypedN.call _ _ _ _ _ _ _ _ hNdMem hLenErase hNodupErase hInΘ
    | call_bot _ _ _ hIdx =>
      have hrps : r ∉ ps.toFinset := by
        rw [List.findIdx?_eq_none_iff] at hIdx
        intro hmem
        have := hIdx r (List.mem_toFinset.mp hmem)
        simp at this
      obtain ⟨-, -, -, hPnT, hPnE, _⟩ := hWFD.2 _ hInD
      have hty : projTy (Choreo.substPNamesTy qs ps t) r = .bot :=
        projTy_bot_of_not_mem (fun h => hrps (Choreo.procsub_in_ty qs ps t hLen hPnT h))
      have heff : projEffSet (Choreo.substPNamesEffSet qs ps ē) r = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
        obtain ⟨e, he, hpe⟩ := mem_projEffSet_iff.mp hx
        simp only [Choreo.substPNamesEffSet, Finset.mem_image] at he
        obtain ⟨e0, he0, rfl⟩ := he
        suffices hnone : projEffect (Choreo.substPNamesEffect qs ps e0) r = none by
          rw [hnone] at hpe; cases hpe
        rw [projEffect_eq_none_iff, List.findIdx?_eq_none_iff]
        intro q hq
        simp only [Choreo.substPNamesEffect] at hq
        obtain ⟨q0, hq0mem, rfl⟩ := List.mem_map.mp hq
        simp only [Bool.eq_false_iff, ne_eq, beq_iff_eq]
        exact fun heq => hrps (List.mem_toFinset.mpr (heq ▸
          Choreo.procsub_in_p qs ps q0
            (List.mem_toFinset.mp (hPnE (mem_pnEffSet_iff.mpr ⟨e0, he0, hq0mem⟩))) hLen))
      rw [hty, heff]
      exact Network.TypedN.bot _ _
  | handle Θ Γ m h t ē rs sig hSig hName hLen hNodup hEffVarTy hContVarTy hScope hEffBody hRetBody hM hTT ihEffBody ihRetBody ihM =>
    obtain ⟨hSubset, hpn⟩ := hScope
    generalize hParams : sig.params = qs at hLen hEffVarTy hContVarTy
    -- ihEffBody : ∀ r ∈ pnTy h.contVarTy, ∃ PE, ProjChoreo ... r (h.contVarTy :: h.effVarTy :: Γ) h.effBody PE
    --              ∧ TypedN ... (projCtx (h.contVarTy :: h.effVarTy :: Γ) r) PE (projTy t r) (projEffSet ē r)
    -- ihRetBody : ∀ r ∈ pnTy h.contVarTy, ∃ PR, ProjChoreo ... r (h.retVarTy :: Γ) h.retBody PR
    --              ∧ TypedN ... (projCtx (h.retVarTy :: Γ) r) PR (projTy t r) (projEffSet ē r)
    -- ihM       : ∀ r ∈ h.eff.params.toFinset, ∃ PM_m, ProjChoreo ... r Γ m PM_m
    --              ∧ TypedN ... (projCtx Γ r) PM_m (projTy h.retVarTy r) (projEffSet (insert h.eff ē) r)
    -- r ∈ h.eff.params: ProjChoreo.handle_in; construct ProjHandlerInScope; TypedN.handle
    --   projEffect h.eff r = some eff' (since r ∈ h.eff.params)
    --   ihM applies (r ∈ h.eff.params.toFinset)
    -- r ∉ h.eff.params ∧ r ∈ pnCHandler Γ h: ProjChoreo.handle_handler
    --   ProjHandlerOutOfScope; TypedN.app + fixpoint construction
    -- r ∉ h.eff.params ∧ r ∉ pnCHandler Γ h: ProjChoreo.handle_bot; PM = PM_m from ihM
    --   NOTE: ihM requires r ∈ h.eff.params.toFinset. Since r ∉ h.eff.params here, ihM
    --   does not directly apply. The handled term m is typed under h.eff.params.toFinset,
    --   not Θ. We need r to also participate in m's participant set, which is a subtlety.
    --   PENDING: this sub-case needs careful analysis.
    intro r PM hProj
    obtain ⟨_, _, _, _, _, _, _, hWFtx, hWFtr, hWFtk, _⟩ := Choreo.TypedC.inv_handle hWFF hWFD hΓ (Choreo.TypedC.handle_qs _ _ _ _ _ _ _ _ _ hSig hName hParams hLen hNodup hEffVarTy hContVarTy hSubset hpn
          hEffBody hRetBody hM hTT)
    clear hTT
    have hWFret := Choreo.well_typed_tyEffNodup_effSetNodup hWFF hWFD hRetBody (by simp; exact ⟨hWFtr, hΓ⟩)
    cases hProj with
    | handle_in _ _ _ PM_m h hps hM hHandler =>
      have ihM := ihM hΓ r PM_m hM
      cases hHandler with
      | mk _ eff tx tk tr effBody retBody neff PeffBody PretBody heff hProjEff hProjRet =>
        have ihEffBody := ihEffBody (by simp; exact ⟨hWFtk, hWFtx, hΓ⟩) r _ hProjEff
        have ihRetBody := ihRetBody (by simp; exact ⟨hWFtr, hΓ⟩) r _ hProjRet
        simp only [Choreo.CHandler.eff, Choreo.CHandler.effVarTy, Choreo.CHandler.retVarTy,
          Choreo.CHandler.contVarTy] at *
        obtain ⟨i, hIdx, rfl⟩ := projEffect_eq_some_iff.mp heff
        have hilt : i < eff.params.length := (List.findIdx?_eq_some_iff_getElem.mp hIdx).1
        have hiltq : i < qs.length := hLen ▸ hilt
        obtain ⟨q0, hq0⟩ : ∃ q0, qs[i]? = some q0 := ⟨qs[i], List.getElem?_eq_getElem hiltq⟩
        have hr : eff.params[i]? = some r := by
          have h3 := (List.findIdx?_eq_some_iff_getElem.mp hIdx).2.1
          simp only [beq_iff_eq] at h3
          rw [List.getElem?_eq_getElem hilt, h3]
        have hqsNodup : qs.Nodup := hParams ▸ (hWFF.2 sig hSig).1
        obtain ⟨_, hArgSubQs, hRetSubQs, _⟩ := hWFF.2 sig hSig
        -- GAP: needs `TyEffNodup sig.argType`/`sig.retType` (see the note on `EffSetNodup`).
        have hArgNodup : Choreo.TyEffNodup sig.argType := (hWFF.2 sig hSig).2.2.2.1
        have hRetNodup : Choreo.TyEffNodup sig.retType := (hWFF.2 sig hSig).2.2.2.2
        have hSigLen : i < sig.params.length := by rw [hParams]; exact hiltq
        have hLenErase : (eff.params.eraseIdx i).length = (qs.eraseIdx i).length := by
          rw [List.length_eraseIdx, List.length_eraseIdx, if_pos hilt, if_pos hiltq, hLen]
        have hEffParamsInTheta : eff.params.toFinset ⊆ Θ := hSubset.trans hpn
        have hInΘ : (eff.params.eraseIdx i).toFinset ⊆ Θ \ {r} := by
          intro p hp
          rw [List.mem_toFinset] at hp
          simp only [Finset.mem_sdiff, Finset.mem_singleton]
          refine ⟨hEffParamsInTheta (List.mem_toFinset.mpr (List.eraseIdx_subset hp)), ?_⟩
          exact fun heq => nodup_eraseIdx_findIdx_not_mem hNodup hIdx (heq ▸ hp)
        have hq0' : sig.params.getD i "" = q0 := by rw [hParams, List.getD_eq_getElem?_getD, hq0]; rfl
        have hEffVarTyEq : projTy tx r =
            Network.substPNamesTy (qs.eraseIdx i) (eff.params.eraseIdx i) (projCEffSigAt sig i).argType := by
          simp only [projCEffSigAt, hq0']
          rw [hEffVarTy]
          exact projTy_substPNames hqsNodup hNodup hLen hq0 hr (hParams ▸ hArgSubQs) hArgNodup
        have hContVarTyEq : projTy tk r =
            .arrow (Network.substPNamesTy (qs.eraseIdx i) (eff.params.eraseIdx i) (projCEffSigAt sig i).retType)
              (projEffSet ē r) (projTy t r) := by
          have hrpn : r ∈ Choreo.pnTy tk := hSubset (List.mem_toFinset.mpr hps)
          rw [hContVarTy] at hrpn ⊢
          rw [projTy_arrow_of_mem hrpn]
          simp only [projCEffSigAt, hq0']
          congr 1
          exact projTy_substPNames hqsNodup hNodup hLen hq0 hr (hParams ▸ hRetSubQs) hRetNodup
        have hCtx1 : projCtx (tk :: tx :: Γ) r = projTy tk r :: projTy tx r :: projCtx Γ r := by simp [projCtx]
        have hCtx2 : projCtx (tr :: Γ) r = projTy tr r :: projCtx Γ r := by simp [projCtx]
        rw [hCtx1] at ihEffBody
        rw [hCtx2] at ihRetBody
        have hPnMono : pnTy tk \ {r} ⊆ Θ \ {r} := Finset.sdiff_subset_sdiff hpn (Finset.Subset.refl _)
        have hEffBodyMono := Network.TypedN.mono_pctx _ _ _ _ _ _ _ _ ihEffBody hPnMono
        have hRetBodyMono := Network.TypedN.mono_pctx _ _ _ _ _ _ _ _ ihRetBody hPnMono
        have hProjEffSetCons : projEffSet (insert eff ē) r =
            insert { name := mangle eff.name i, params := eff.params.eraseIdx i } (projEffSet ē r) :=
          projEffSet_insert_of_some (projEffect_eq_some_iff.mpr ⟨i, hIdx, rfl⟩)
        have hMMono := Network.TypedN.mono_pctx _ _ _ _ _ _ _ _ ihM
          (Finset.sdiff_subset_sdiff hEffParamsInTheta (Finset.Subset.refl _))
        rw [hProjEffSetCons] at hMMono
        rw [hContVarTyEq, hEffVarTyEq] at hEffBodyMono
        rw [hEffVarTyEq, hContVarTyEq]
        refine Network.TypedN.handle_qs _ _ (qs.eraseIdx i) _ _ _ _ (projCEffSigAt sig i)
          (projCEffSigAt_mem_projCEffSigs hSig i hSigLen) ?_ ?_ ?_ ?_ ?_ ?_ hEffBodyMono hRetBodyMono hMMono
        · simp only [Network.Handler.eff, projCEffSigAt, hName]
        · simp only [projCEffSigAt, hParams]
        · simp only [Network.Handler.eff]; exact hLenErase
        · simp only [Network.Handler.eff]; exact hNodup.eraseIdx i
        · simp only [Network.Handler.eff, Network.Handler.effVarTy]
        · simp only [Network.Handler.eff, Network.Handler.contVarTy]
    | handle_handler _ _ _ fixPoint hps _ hpnHandler hHandler =>
      cases hHandler with
      | mk _ eff tx tk tr effBody retBody bodyEff bodyRet merged hProjEff hProjRet hMerge hNe =>
        simp only [Choreo.CHandler.eff, Choreo.CHandler.effVarTy, Choreo.CHandler.contVarTy,
          Choreo.CHandler.retVarTy, Choreo.CHandler.retBody, Choreo.CHandler.effBody] at *
        -- WF facts about the effect signature (mirrors handle_in).
        have hqsNodup : qs.Nodup := hParams ▸ (hWFF.2 sig hSig).1
        obtain ⟨_, hArgSubQs, hRetSubQs, _⟩ := hWFF.2 sig hSig
        -- r ∉ eff.params excludes r from tx's and tr's own pn (same argument as handle_in).
        have hPnTxSub : pnTy tx ⊆ eff.params.toFinset := by
          rw [hEffVarTy]
          exact Choreo.procsub_in_ty qs eff.params sig.argType hLen (hParams ▸ hArgSubQs)
        have hPnTrSub : pnTy tr ⊆ eff.params.toFinset :=
          (Choreo.TypedC.pn_subset_pctx hWFF hWFD hM).2.1
        have hTxBot : projTy tx r = .bot :=
          projTy_bot_of_not_mem (fun hmem => hps (List.mem_toFinset.mp (hPnTxSub hmem)))
        have hTrBot : projTy tr r = .bot :=
          projTy_bot_of_not_mem (fun hmem => hps (List.mem_toFinset.mp (hPnTrSub hmem)))
        -- Key insight: every route by which r can participate at all (m, the effect's own
        -- params, effBody, retBody) factors through pnTy tk, so hpnHandler forces r ∈ pnTy tk
        -- unconditionally — there is no "r involved elsewhere but not via tk" sub-case.
        have hPnEffBodySub : pnChoreo (tk :: tx :: Γ) effBody ⊆ pnTy tk :=
          (Choreo.TypedC.pn_subset_pctx hWFF hWFD hEffBody).1
        have hPnRetBodySub : pnChoreo (tr :: Γ) retBody ⊆ pnTy tk :=
          (Choreo.TypedC.pn_subset_pctx hWFF hWFD hRetBody).1
        have hPnMSub : pnChoreo Γ m ⊆ pnTy tk :=
          (Choreo.TypedC.pn_subset_pctx hWFF hWFD hM).1.trans hSubset
        have hPnCHandlerSub : pnCHandler Γ (Choreo.CHandler.mk eff tx tk effBody tr retBody) ⊆ pnTy tk := by
          simp only [Choreo.pnCHandler, Choreo.pnEff, Finset.union_subset_iff]
          exact ⟨⟨⟨⟨⟨hSubset, hPnTxSub.trans hSubset⟩, Finset.Subset.refl _⟩, hPnEffBodySub⟩,
                 hPnTrSub.trans hSubset⟩, hPnRetBodySub⟩
        have hRPnTk : r ∈ pnTy tk :=
          hPnCHandlerSub hpnHandler
        -- So projTy tk r unfolds to an arrow whose domain (tk's own domain, always ⊆
        -- eff.params) is .bot, exactly matching the self-arrow's domain.
        have hTkDomSub : pnTy (Choreo.substPNamesTy qs eff.params sig.retType) ⊆ eff.params.toFinset :=
          Choreo.procsub_in_ty qs eff.params sig.retType hLen (hParams ▸ hRetSubQs)
        have hTkDomBot : projTy (Choreo.substPNamesTy qs eff.params sig.retType) r = .bot :=
          projTy_bot_of_not_mem (fun hmem => hps (List.mem_toFinset.mp (hTkDomSub hmem)))
        have hTkEq : projTy tk r = .arrow .bot (projEffSet ē r) (projTy t r) := by
          rw [hContVarTy] at hRPnTk ⊢
          rw [projTy_arrow_of_mem hRPnTk, hTkDomBot]
        -- Type bodyEff/bodyRet (via ihEffBody/ihRetBody), widen Θ, then weaken/shift to align
        -- both under one common context, inserting the self-arrow type at the free slot.
        have hEffBodyTyped := ihEffBody (by simp; exact ⟨hWFtk, hWFtx, hΓ⟩) r bodyEff hProjEff
        have hRetBodyTyped := ihRetBody (by simp; exact ⟨hWFtr, hΓ⟩) r bodyRet hProjRet
        have hCtx1 : projCtx (tk :: tx :: Γ) r = projTy tk r :: projTy tx r :: projCtx Γ r := by simp [projCtx]
        have hCtx2 : projCtx (tr :: Γ) r = projTy tr r :: projCtx Γ r := by simp [projCtx]
        rw [hCtx1] at hEffBodyTyped
        rw [hCtx2] at hRetBodyTyped
        have hPnMono : pnTy tk \ {r} ⊆ Θ \ {r} := Finset.sdiff_subset_sdiff hpn (Finset.Subset.refl _)
        have hEffBodyMono := Network.TypedN.mono_pctx _ _ _ _ _ _ _ _ hEffBodyTyped hPnMono
        have hRetBodyMono := Network.TypedN.mono_pctx _ _ _ _ _ _ _ _ hRetBodyTyped hPnMono
        rw [hTxBot] at hEffBodyMono
        rw [hTrBot] at hRetBodyMono
        -- the return clause takes the effect argument's slot, under `k`
        have hRetBodyShift := Network.TypedN.weaken_general (projCEffSigs F) D_n (Θ \ {r})
          (Network.Ty.bot :: projCtx Γ r) [projTy tk r] [] bodyRet (projTy t r) (projEffSet ē r)
          hRetBodyMono
        simp only [List.nil_append, List.singleton_append, List.length_nil,
          List.length_singleton] at hRetBodyShift
        have hMergedTyped := MergeProc.typed hMerge hEffBodyMono hRetBodyShift
        have hPnTContain : Choreo.pnTy t ⊆ Θ := by
          have hcv := hpn; rw [hContVarTy] at hcv
          intro x hx; apply hcv; simp only [Choreo.pnTy, Finset.mem_union]; tauto
        have hPnEContain : Choreo.pnEffSet ē ⊆ Θ := by
          have hcv := hpn; rw [hContVarTy] at hcv
          intro x hx; apply hcv; simp only [Choreo.pnTy, Finset.mem_union, hx]; simp
        have hEffSetPn : Network.pnEffSet (projEffSet ē r) ⊆ Θ \ {r} :=
          (pnEffSet_projEffSet_sub hWFret.2).trans
            (Finset.sdiff_subset_sdiff hPnEContain (Finset.Subset.refl _))
        have hTPn : Network.pnTy (projTy t r) ⊆ Θ \ {r} :=
          (pnTy_projTy_sub hWFret.1).trans (Finset.sdiff_subset_sdiff hPnTContain (Finset.Subset.refl _))
        have hSelfPn : Network.pnTy (projTy tk r) ⊆ Θ \ {r} := by
          rw [hTkEq]
          exact Finset.union_subset (Finset.union_subset (by simp [Network.pnTy]) hTPn) hEffSetPn
        -- the effect argument `x : ⊥` is substituted away
        have hMergedSubst := Network.TypedN.subst_general (projCEffSigs F) D_n (Θ \ {r})
          [projTy tk r] (projCtx Γ r) merged .bot (projTy t r) .bot (projEffSet ē r) ∅
          (by simpa using hMergedTyped) (.bot _ _)
        exact Network.TypedN.mu _ _ _ _ _ _ hTkEq hSelfPn ((MergeProc.muBody hMerge hNe).subst 1 .bot)
          (by simpa using hMergedSubst)
    | handle_bot _ _ _ hps hpnBot =>
      cases h with
      | mk eff tx tk effBody tr retBody =>
        simp only [Choreo.CHandler.eff, Choreo.CHandler.effVarTy, Choreo.CHandler.contVarTy,
          Choreo.CHandler.retVarTy, Choreo.CHandler.retBody] at *
        have hrNotRetBody : r ∉ pnChoreo (tr :: Γ) retBody := by
          intro hmem
          apply hpnBot
          apply Finset.mem_union.mpr
          right
          simp [Choreo.pnCHandler, Finset.mem_union, hmem]
        have hBotProj := ProjChoreo.bot_of_not_mem hRetBody hWFF hWFD (by simp; exact ⟨hWFtr, hΓ⟩) hrNotRetBody
        have hTN := ihRetBody (by simp; exact ⟨hWFtr, hΓ⟩) r _ hBotProj
        have hBotSub := tySub_bot_of_typed_bot hTN
        have hPnMono : pnTy tk \ {r} ⊆ Θ \ {r} := Finset.sdiff_subset_sdiff hpn (Finset.Subset.refl _)
        have hBotSubΘ := Network.TySub.mono hPnMono hBotSub
        have hEffSetChoreoSub : Choreo.pnEffSet ē ⊆ Θ := by
          have hcv := hpn
          rw [hContVarTy] at hcv
          intro x hx
          apply hcv
          simp [Choreo.pnTy, Finset.mem_union, hx]
        have hEffSetPn : Network.pnEffSet (projEffSet ē r) ⊆ Θ \ {r} :=
          -- GAP: needs `EffSetNodup ē` (see the note on `EffSetNodup`).
          (pnEffSet_projEffSet_sub hWFret.2).trans
            (Finset.sdiff_subset_sdiff hEffSetChoreoSub (Finset.Subset.refl _))
        exact Network.TypedN.sub _ _ _ _ _ _ _ (Network.TypedN.bot _ _) hBotSubΘ
          ⟨EffSet.empty_subset _, hEffSetPn⟩
  | raise Θ Γ sig eff V hSig hName hLen hNodup hps hV ihV =>
    intro r PM hProj
    obtain ⟨hqsNodup, hArgSub, hRetSub, hArgNodup, hRetNodup⟩ := hWFF.2 sig hSig
    have hpnT2 : Choreo.pnTy (Choreo.substPNamesTy sig.params eff.params sig.retType)
        ⊆ eff.params.toFinset :=
      Choreo.procsub_in_ty sig.params eff.params sig.retType hLen.symm hRetSub
    cases hProj with
    | raise_in _ _ _ _ v hProjEff hv =>
      obtain ⟨i, hIdx, rfl⟩ := projEffect_eq_some_iff.mp hProjEff
      have hilt : i < eff.params.length := (List.findIdx?_eq_some_iff_getElem.mp hIdx).1
      have hiltq : i < sig.params.length := hLen ▸ hilt
      obtain ⟨q0, hq0⟩ : ∃ q0, sig.params[i]? = some q0 :=
        ⟨sig.params[i], List.getElem?_eq_getElem hiltq⟩
      have hr : eff.params[i]? = some r := by
        have h3 := (List.findIdx?_eq_some_iff_getElem.mp hIdx).2.1
        simp only [beq_iff_eq] at h3
        rw [List.getElem?_eq_getElem hilt, h3]
      have hq0' : sig.params.getD i "" = q0 := by rw [List.getD_eq_getElem?_getD, hq0]; rfl
      have hProjEffSet : projEffSet {eff} r =
          {{ name := mangle eff.name i, params := eff.params.eraseIdx i }} :=
        projEffSet_singleton_of_some (projEffect_eq_some_iff.mpr ⟨i, hIdx, rfl⟩)
      have hArg := ihV hΓ r (.val v) (ProjChoreo.val _ _ _ hv)
      rw [projTy_substPNames hqsNodup hNodup hLen.symm hq0 hr hArgSub hArgNodup] at hArg
      have hmain := Network.TypedN.raise (F := projCEffSigs F) (D := D_n) (Θ \ {r}) (projCtx Γ r)
        (projCEffSigAt sig i)
        { name := mangle eff.name i, params := eff.params.eraseIdx i } (.val v) ∅
        (projCEffSigAt_mem_projCEffSigs hSig i hiltq)
        (by simp only [projCEffSigAt, hName])
        (by simp only [projCEffSigAt]
            rw [List.length_eraseIdx, List.length_eraseIdx, if_pos hiltq, if_pos hilt, hLen])
        (hNodup.eraseIdx i)
        (by intro q hq
            rw [List.mem_toFinset] at hq
            simp only [Finset.mem_sdiff, Finset.mem_singleton]
            refine ⟨hps (List.mem_toFinset.mpr (List.eraseIdx_subset hq)), ?_⟩
            exact fun heq => nodup_eraseIdx_findIdx_not_mem hNodup hIdx (heq ▸ hq))
        (by simpa only [projCEffSigAt, hq0'] using hArg)
      rw [hProjEffSet, projTy_substPNames hqsNodup hNodup hLen.symm hq0 hr hRetSub hRetNodup]
      simpa only [projCEffSigAt, hq0'] using hmain
    | raise_bot _ _ _ hProjEff hp =>
      have hNotInPs : r ∉ eff.params := by
        rw [projEffect_eq_none_iff, List.findIdx?_eq_none_iff] at hProjEff
        intro hmem
        have := hProjEff r hmem
        simp at this
      have hprojTy : projTy (Choreo.substPNamesTy sig.params eff.params sig.retType) r = .bot :=
        projTy_bot_of_not_mem (fun h => hNotInPs (List.mem_toFinset.mp (hpnT2 h)))
      have hEffSetNil : projEffSet {eff} r = ∅ :=
        projEffSet_singleton_of_none hProjEff
      rw [hprojTy, hEffSetNil]
      exact Network.TypedN.bot _ _
  | sub Θ Γ m t t' ē1 ē2 hm hTySub hEffSub ihm =>
    -- ihm : ∀ r ∈ Θ, ∃ PM, ProjChoreo ... r Γ m PM ∧ TypedN ... PM (projTy t r) (projEffSet ē1 r)
    intro r PM hProj
    have hTN := ihm hΓ r PM hProj
    have hWFm := Choreo.well_typed_tyEffNodup_effSetNodup hWFF hWFD hm hΓ
    -- GAP (see `EffSetNodup`/`TyEffNodup`): `projTy_tySub`/`projEffSet_sub` need
    -- every effect embedded in `t, t'` (resp. `ē2`) to have Nodup params, so that
    -- projection's "excludes r" property survives subtyping's free widening of effect
    -- rows. `TySub`/`EffSet.sub` place no such constraint on the types/rows they relate,
    -- so this isn't derivable from `hTySub`/`hEffSub` alone; it would need a separate
    -- invariant (e.g. carried by a strengthened well-formedness judgment on `Choreo.Ty`,
    -- or threaded as an extra hypothesis on `proj_type_preservation` itself).
    exact Network.TypedN.sub _ _ _ _ _ _ _ hTN
      (projTy_tySub Θ r hTySub hWFm.1 (Choreo.TyEffNodup.trans _ hTySub hWFm.1))
      (projEffSet_sub Θ r hEffSub hEffSub.2.2)

-- If `x ∈ l`, `x ≠ p`, and `l[i]? = some p`, then `x` survives erasing index `i`.
private lemma mem_eraseIdx_of_mem_of_ne {l : List PName} {i : Nat} {p x : PName}
    (hIdx : l[i]? = some p) (hx : x ∈ l) (hxne : x ≠ p) : x ∈ l.eraseIdx i := by
  rw [List.mem_eraseIdx_iff_getElem?]
  refine ⟨l.idxOf x, ?_, List.getElem?_idxOf hx⟩
  intro heq
  have h1 := List.getElem?_idxOf hx
  rw [heq, hIdx] at h1
  exact hxne (Option.some.inj h1).symm

/-- **EPP preserves procedure-definition well-formedness.** Projecting a
well-formed Choreo procedure environment `D` (`Choreo.WFProcDefs`) yields a
well-formed Network procedure environment `D_n` (`Network.WFProcDefs`), for
any valid projection witness `IsProjProcDefs`. -/
theorem proj_wfProcDefs (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (hProj: IsProjProcDefs F D D_n):
    Network.WFProcDefs (projCEffSigs F) D_n := by
  have ⟨hDNamesNodup, hWFEach⟩ := hWFD
  refine ⟨?_, ?_⟩
  · refine hProj.2.2.map_on (fun nd1 h1 nd2 h2 heq => ?_)
    obtain ⟨cd1, hcd1D, hProjCd1⟩ := (hProj.1 nd1).mp h1
    obtain ⟨cd2, hcd2D, hProjCd2⟩ := (hProj.1 nd2).mp h2
    cases hProjCd1 with
    | mk i1 p1 Pbody1 hIdx1 hBody1 =>
      cases hProjCd2 with
      | mk i2 p2 Pbody2 hIdx2 hBody2 =>
        obtain ⟨hnEq, hiEq⟩ := mangle_inj heq
        have hcdEq : cd1 = cd2 := List.inj_on_of_nodup_map hDNamesNodup hcd1D hcd2D hnEq
        subst hcdEq
        subst hiEq
        have hpEq : p1 = p2 := Option.some.inj (hIdx1.symm.trans hIdx2)
        subst hpEq
        have hPbodyEq : Pbody1 = Pbody2 := ProjChoreo.inj_eq hBody1 hBody2
        subst hPbodyEq
        rfl
  · intro nd hnd
    obtain ⟨cd, hcdD, hProjCd⟩ := (hProj.1 nd).mp hnd
    cases hProjCd with
    | mk i p Pbody hIdx hBody =>
      obtain ⟨hNE, hND, hTyped, hpnTy, hpnEff, hTyNodup, hEffNodup⟩ := hWFEach cd hcdD
      have hΓnil : Choreo.WFTyCtx ([] : List Choreo.Ty) := by simp
      have hTN := proj_type_preservation F D hWFF hWFD hΓnil D_n hProj hTyped p Pbody hBody
      have hCtxNil : projCtx ([] : List Choreo.Ty) p = [] := by simp [projCtx]
      rw [hCtxNil] at hTN
      have hSubCtx : cd.params.toFinset \ {p} ⊆ (cd.params.eraseIdx i).toFinset := by
        intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_singleton, List.mem_toFinset] at hx
        exact List.mem_toFinset.mpr (mem_eraseIdx_of_mem_of_ne hIdx hx.1 hx.2)
      have hTN' := Network.TypedN.mono_pctx _ _ _ _ _ _ _ _ hTN hSubCtx
      have hpnTyProj : Network.pnTy (projTy cd.ty p) ⊆ (cd.params.eraseIdx i).toFinset :=
        (pnTy_projTy_sub hTyNodup).trans
          ((Finset.sdiff_subset_sdiff hpnTy (Finset.Subset.refl _)).trans hSubCtx)
      have hpnEffProj : Network.pnEffSet (projEffSet cd.effs p) ⊆ (cd.params.eraseIdx i).toFinset :=
        (pnEffSet_projEffSet_sub hEffNodup).trans
          ((Finset.sdiff_subset_sdiff hpnEff (Finset.Subset.refl _)).trans hSubCtx)
      exact ⟨hND.eraseIdx i, hTN', hpnTyProj, hpnEffProj⟩

-- ─── Well-formedness of projected effect signatures ─────────────────────────

private lemma foldl_append_eq_flatMap {α β : Type*} (g : α → List β) :
    ∀ (l : List α) (acc : List β), l.foldl (fun a y => a ++ g y) acc = acc ++ l.flatMap g
  | [], acc => by simp
  | y :: l, acc => by rw [List.foldl_cons, foldl_append_eq_flatMap g l]; simp

private lemma projCEffSig_eq_map (sig : Choreo.CEffSig) :
    projCEffSig sig = (List.range sig.params.length).map (projCEffSigAt sig) := by
  apply List.ext_getElem
  · simp [projCEffSig]
  · intro i h1 h2
    simp only [projCEffSig, List.getElem_zipWith, List.getElem_map, List.getElem_range,
      projCEffSigAt]
    have hi : i < sig.params.length := by simpa using h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- If 𝔽 is well-formed, then so is its projection ⟦𝔽⟧. -/
theorem proj_wfEffSigs (hWFF : Choreo.WFEffSigs F) :
    Network.WFEffSigs (projCEffSigs F) := by
  obtain ⟨hNames, hEach⟩ := hWFF
  have hEq : projCEffSigs F =
      F.flatMap (fun sig => (List.range sig.params.length).map (projCEffSigAt sig)) := by
    unfold projCEffSigs
    rw [foldl_append_eq_flatMap, List.nil_append]
    exact congrArg (F.flatMap ·) (funext projCEffSig_eq_map)
  rw [hEq]
  refine ⟨?_, ?_⟩
  · rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun sig _ => ?_, ?_⟩
    · rw [List.map_map]
      refine (List.nodup_range).map_on (fun i _ j _ h => ?_)
      exact (mangle_inj (by simpa [projCEffSigAt] using h)).2
    · refine (List.pairwise_map.mp hNames).imp (fun {a b} hab => ?_)
      intro x hxa hxb
      simp only [List.map_map, List.mem_map, List.mem_range, Function.comp_apply,
        projCEffSigAt] at hxa hxb
      obtain ⟨i, _, rfl⟩ := hxa
      obtain ⟨j, _, hj⟩ := hxb
      exact hab (mangle_inj hj).1.symm
  · intro s hs
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hs
    obtain ⟨sig, hsig, i, hi, rfl⟩ := hs
    obtain ⟨hND, hpnArg, hpnRet, hNDArg, hNDRet⟩ := hEach sig hsig
    have hIdx : sig.params[i]? = some (sig.params.getD i "") := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    have hSub : ∀ {t : Choreo.Ty}, Choreo.TyEffNodup t → pnTy t ⊆ sig.params.toFinset →
        Network.pnTy (projTy t (sig.params.getD i "")) ⊆ (sig.params.eraseIdx i).toFinset := by
      intro t hNDt hpn x hx
      have := pnTy_projTy_sub hNDt hx
      simp only [Finset.mem_sdiff, Finset.mem_singleton] at this
      exact List.mem_toFinset.mpr
        (mem_eraseIdx_of_mem_of_ne hIdx (List.mem_toFinset.mp (hpn this.1)) this.2)
    exact ⟨hND.eraseIdx i, hSub hNDArg hpnArg, hSub hNDRet hpnRet⟩

end Choreff

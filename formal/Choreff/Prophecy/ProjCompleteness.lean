import Choreff.Prophecy.Projection
import Choreff.Prophecy.Completeness

/-!
# Projection completeness (`thm:projection-completeness`)

A non-`.norm` choreography step `M₁ →μ M₂` is matched on the projections by one
real network step followed by prophecy steps: `⟦M₁⟧ →μ ⇝* ⟦M₂⟧`.

The proof has three layers:

1. *Redex level*: for each notion of reduction, the projection of the redex at a
   process that acts on the label takes a real root step and then `⇝*`-reaches the
   projection of the contractum; at every other process the projections are
   `⇝*`-related directly.
2. *Context level*: `proj_ctx_lift_star` (Projection.lean) lifts a `⇝*` through the
   evaluation context; `proj_ctx_lift_step` (here) lifts a real step through a
   context the acting process is steppable in.  Both work layer by layer at the
   pinned (projected Choreo) indices — pinning is what types `E[⊥]` after a `send`
   and `E[c]` after a `recv`.
3. *Network level*: assemble the per-process facts into one `NetStep` followed by
   `NetProphecyStar`.
-/

namespace Choreff

open Choreo (Choreo ChoreoRed pnChoreo pnVal pnTy)
open Network (Proc Ty TypedN ProcDef WFEffSigs WFProcDefs)
open Prophecy (DegenerateCtx DegenerateFrame ProphecyProcRed ProphecyProcRedStar)

-- ─── Real steps survive substitution ────────────────────────────────────────

theorem Network.ProcStep_subst {F : List Network.EffSig} {D : List ProcDef}
    (hWFD : WFProcDefs F D) (i : Nat) (v : Network.Val) {P Q : Proc} {l : Network.PLabel}
    (h : Network.ProcStep F D P l Q) :
    Network.ProcStep F D (Network.substProc i v P) l (Network.substProc i v Q) := by
  cases h with
  | step R R' ctx l hRed =>
      rw [Network.substProc_evalCtx_fill, Network.substProc_evalCtx_fill]
      exact .step _ _ _ _ (Network.ProcRed_subst hWFD i v hRed)

-- ─── Lifting a real step through an evaluation context ──────────────────────

/-- The real-step counterpart of `proj_ctx_lift_star`, for the process `p` that
performs the step (so `p` is steppable in `ctx`).  If at the hole `p`'s projection
takes a real step `μ` and then `⇝*`-reaches the contractum's projection, the same
holds of the whole terms.

Since `p` is steppable, every answering context of `ctx` is dropped at `p`: a
`let` layer shifts the hole's projection under a `⊥` binder, which substituting
`⊥` undoes on both the step and the chain; a `select` layer is the identity.
Frames go through Lemma A exactly as in `proj_ctx_lift_star`. -/
theorem proj_ctx_lift_step
    {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
    {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D}
    {p : PName} {D_n : List ProcDef}
    (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) (ctx : Choreo.EvalCtx) :
    ∀ {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} {T : Choreo.Ty} {ē : List Effect}
      {m0 m0' : Choreo} {P P' : Proc} {lbl : Choreo.CLabel} {μ : Network.PLabel},
      (∀ t ∈ Γ, Choreo.TyEffNodup t) →
      Choreo.TypedC F D Θ Γ (ctx.fill m0) T ē →
      ChoreoRed F D (ctx.boundVariables ++ Γ) m0 lbl m0' →
      Choreo.StepOK Γ lbl ctx →
      Choreo.Steppable p Γ ctx →
      p ∈ pnChoreo (ctx.boundVariables ++ Γ) m0 →
      (∀ {Θ' : Choreo.PCtx} {T' : Choreo.Ty} {ē' : List Effect} {Q Q' : Proc},
        (∀ t ∈ ctx.boundVariables ++ Γ, Choreo.TyEffNodup t) →
        Choreo.TypedC F D Θ' (ctx.boundVariables ++ Γ) m0 T' ē' →
        ProjChoreo F D hWFF hWFD p (ctx.boundVariables ++ Γ) m0 Q →
        ProjChoreo F D hWFF hWFD p (ctx.boundVariables ++ Γ) m0' Q' →
        ∃ X, Network.ProcStep (projCEffSigs F) D_n Q μ X ∧
          ProphecyProcRedStar (projCEffSigs F) D_n (Θ' \ {p})
            (projCtx (ctx.boundVariables ++ Γ) p) (projTy T' p) (projEffRow ē' p) X Q') →
      ProjChoreo F D hWFF hWFD p Γ (ctx.fill m0) P →
      ProjChoreo F D hWFF hWFD p Γ (ctx.fill m0') P' →
      ∃ Y, Network.ProcStep (projCEffSigs F) D_n P μ Y ∧
        ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {p}) (projCtx Γ p)
          (projTy T p) (projEffRow ē p) Y P' := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  induction ctx with
  | nil =>
      intro Θ Γ T ē m0 m0' P P' lbl μ hΓ hT _ _ _ _ hBase hP hP'
      simp only [Choreo.EvalCtx.fill, Choreo.EvalCtx.boundVariables, List.nil_append]
        at hT hP hP' hBase
      exact hBase hΓ hT hP hP'
  | frame f rest ih =>
      intro Θ Γ T ē m0 m0' P P' lbl μ hΓ hT hRed hOK hStp hpm hBase hP hP'
      simp only [Choreo.EvalCtx.fill, Choreo.EvalCtx.boundVariables] at hT hRed hpm hP hP' hBase
      have hStp' : Choreo.Steppable p Γ rest := by
        cases hStp with | frame _ _ _ h => exact h
      obtain ⟨Θ₁, T₁, ē₁, -, hTin, -⟩ :=
        Choreo.lem_effectsToContexts (ctx := .frame f .nil) hWFF hWFD hΓ
          (by simpa [Choreo.EvalCtx.fill] using hT)
      simp only [Choreo.EvalCtx.boundVariables, List.nil_append] at hTin
      obtain ⟨_, hSt⟩ := Choreo.ChoreoStep.of_stepOK hRed hOK.frame
      have hTin' := Choreo.thm_preservation hWFF hWFD hΓ _ _ _ hTin hSt
      obtain ⟨nN, hN⟩ := proj_frame_hole hΓ f hTin hP
      obtain ⟨nN', hN'⟩ := proj_frame_hole hΓ f hTin' hP'
      have hpN : p ∈ pnChoreo Γ (rest.fill m0) := (Choreo.evalCtx_fill_pn Γ rest m0).2.2 hpm
      obtain ⟨nf, T', ē', hTN, hEC, rfl, hSil⟩ :=
        proj_frame_pair_typed hΓ hDn hWFFn hT hpN hP hP' hN hN'
      obtain ⟨X, hX, hStar⟩ := ih hΓ hTN hRed hOK.frame hStp' hpm hBase hN hN'
      have hU := ProphecyProcRedStar.under hWFFn hWFDn (.frame nf .hole)
        (.frame _ nf .hole _ _ _ _ _ _ (.hole _ _ _) hEC)
        (by simpa [DegenerateCtx.tyCtx] using hStar)
      simp only [DegenerateCtx.fill] at hU
      -- the after-step hole, filled back into the frame, is typed at the outer indices
      have hTN' := Choreo.thm_preservation hWFF hWFD hΓ _ _ _ hTN hSt
      have hnN' := proj_type_preservation F D hWFF hWFD hΓ D_n hDn hTN' p _ hN'
      have hFill : TypedN (projCEffSigs F) D_n (Θ \ {p}) (projCtx Γ p) (nf.fill nN')
          (projTy T p) (projEffRow ē p) := by
        simpa [Network.EvalCtx.fill] using
          Network.lem_contextSub (projCEffSigs F) D_n hWFFn hWFDn _ _ [nf] _ _ _ _ hEC nN' hnN'
      exact ⟨nf.fill X, Network.ProcStep.under_frame nf hX,
        hU.append (prophecy_of_silentSteps hWFFn hWFDn hFill hSil)⟩
  | ans a rest ih =>
      intro Θ Γ T ē m0 m0' P P' lbl μ hΓ hT hRed hOK hStp hpm hBase hP hP'
      have hbv : (Choreo.EvalCtx.ans a rest).boundVariables
          = rest.boundVariables ++ a.binders := by
        cases a <;> simp [Choreo.EvalCtx.boundVariables, Choreo.AnsCtx.binders]
      simp only [Choreo.EvalCtx.fill] at hT hP hP'
      rw [hbv, List.append_assoc] at hRed hpm hBase
      have hOK' := hOK.ans
      obtain ⟨hpa, hStp'⟩ : p ∉ a.pn Γ ∧ Choreo.Steppable p (a.binders ++ Γ) rest := by
        cases hStp with | ans _ _ _ h1 h2 => exact ⟨h1, h2⟩
      -- `p` is steppable, so 𝒜 projects away
      have hOut := lem_proj_ansCtx_out F D hWFF hWFD Γ p a hpa hP
      have hOut' := lem_proj_ansCtx_out F D hWFF hWFD Γ p a hpa hP'
      cases a with
      | letA t m1 =>
          simp only [Choreo.AnsCtx.fill, Choreo.AnsCtx.binders, Choreo.AnsCtx.binderCount,
            Choreo.AnsCtx.pn, Finset.mem_union, not_or, List.singleton_append]
            at hT hpa hOut hOut' hRed hpm hOK' hBase hStp'
          obtain ⟨-, hNdt, -, hTN⟩ := Choreo.lem_inv_letIn hWFF hWFD hΓ hT
          have hΓ' : ∀ t' ∈ t :: Γ, Choreo.TyEffNodup t' := by
            intro t' ht'
            rcases List.mem_cons.mp ht' with rfl | h
            exacts [hNdt, hΓ t' h]
          obtain ⟨X, hX, hStar⟩ := ih hΓ' hTN hRed hOK' hStp' hpm hBase hOut hOut'
          simp only [projCtx, List.map_cons, projTy_bot_of_not_mem hpa.1] at hStar
          -- substituting `⊥` for the unused `⊥` binder undoes the shift
          have hX' := Network.ProcStep_subst hWFDn 0 .bot hX
          rw [Network.lem_subst_shift_cancel] at hX'
          have hStar' := prophecy_sub_star (Γ₁ := []) hWFDn
            (TypedN.bot (Θ \ {p}) (projCtx Γ p)) (by simpa [projCtx] using hStar)
          simp only [List.nil_append, List.length_nil, Network.lem_subst_shift_cancel]
            at hStar'
          exact ⟨_, hX', hStar'⟩
      | selA q r l =>
          simp only [Choreo.AnsCtx.fill, Choreo.AnsCtx.binders, Choreo.AnsCtx.binderCount,
            List.nil_append, Network.shiftProc_zero] at hT hOut hOut' hRed hpm hOK' hBase hStp'
          obtain ⟨-, -, hTN⟩ := Choreo.lem_inv_sel hT
          exact ih hΓ hTN hRed hOK' hStp' hpm hBase hOut hOut'


-- ─── The projected network ──────────────────────────────────────────────────

section ProjectionNet

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D}

theorem Projection.lookup_some {ps : Finset PName} {M : Choreo} {N : Network.Network}
    (h : Projection F D hWFF hWFD ps M N) {r : PName} {P : Proc}
    (hr : N.lookup r = some P) : r ∈ ps ∧ ProjChoreo F D hWFF hWFD r [] M P := by
  induction h with
  | nil M => simp at hr
  | cons p ps M Pp N hProj _ ih =>
      by_cases hrp : r = p
      · subst hrp
        rw [Finmap.lookup_insert] at hr
        cases hr
        exact ⟨by simp, hProj⟩
      · rw [Finmap.lookup_insert_of_ne _ hrp] at hr
        obtain ⟨hmem, hP⟩ := ih hr
        exact ⟨by simp [hmem], hP⟩

theorem Projection.lookup_none_iff {ps : Finset PName} {M : Choreo} {N : Network.Network}
    (h : Projection F D hWFF hWFD ps M N) (r : PName) : N.lookup r = none ↔ r ∉ ps := by
  induction h with
  | nil M => simp
  | cons p ps M Pp N _ _ ih =>
      by_cases hrp : r = p
      · subst hrp; simp [Finmap.lookup_insert]
      · rw [Finmap.lookup_insert_of_ne _ hrp, ih]; simp [hrp]

theorem Projection.exists_lookup {ps : Finset PName} {M : Choreo} {N : Network.Network}
    (h : Projection F D hWFF hWFD ps M N) {r : PName} (hr : r ∈ ps) :
    ∃ P, N.lookup r = some P := by
  cases hN : N.lookup r with
  | none => exact absurd ((h.lookup_none_iff r).mp hN) (not_not.mpr hr)
  | some P => exact ⟨P, rfl⟩

/-- A choreography projectable at every process of `ps` has a projected network. -/
theorem Projection.exists {M : Choreo} (ps : Finset PName)
    (hAll : ∀ r ∈ ps, ∃ P, ProjChoreo F D hWFF hWFD r [] M P) :
    ∃ N, Projection F D hWFF hWFD ps M N := by
  induction ps using Finset.induction_on with
  | empty => exact ⟨_, .nil M⟩
  | insert a s _ ih =>
      obtain ⟨N, hN⟩ := ih (fun r hr => hAll r (Finset.mem_insert_of_mem hr))
      obtain ⟨Pa, hPa⟩ := hAll a (Finset.mem_insert_self a s)
      rw [Finset.insert_eq]
      exact ⟨_, .cons a s M Pa N hPa hN⟩

end ProjectionNet


-- ═══ Redex level ═════════════════════════════════════════════════════════════
--
-- For each notion of reduction with a `.parts ps` label: at a process of `ps` the
-- redex's projection takes a real silent root step and then `⇝*`-reaches the
-- contractum's projection; at any other process the two projections are
-- `⇝*`-related directly.  Stated with `RedStarAt` (any indices) wherever the
-- chain does not depend on them.

section Redex

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D} {D_n : List ProcDef}

/-- (let)  `let x:T = V in M ↦ M[x := V]`. -/
theorem proj_letVal_redex (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    {ty T : Choreo.Ty} {v : Choreo.Val} {m : Choreo} {ē : List Effect} {r : PName}
    {Q Q' : Proc} {Θn : Network.PCtx}
    (hT : Choreo.TypedC F D Θ Γ (.letIn ty (.val v) m) T ē)
    (hQ : ProjChoreo F D hWFF hWFD r Γ (.letIn ty (.val v) m) Q)
    (hQ' : ProjChoreo F D hWFF hWFD r Γ (Choreo.substChoreo 0 v m) Q') :
    (r ∈ pnTy ty ∪ pnVal Γ v → ∃ X, Network.ProcRed (projCEffSigs F) D_n Q .silent X ∧
        RedStarAt (projCEffSigs F) D_n Θn X Q') ∧
    (r ∉ pnTy ty ∪ pnVal Γ v → RedStarAt (projCEffSigs F) D_n Θn Q Q') := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  obtain ⟨-, -, hTv, -⟩ := Choreo.lem_inv_letIn hWFF hWFD hΓ hT
  have hTV := Choreo.lem_val_EffectFree F D _ _ _ _ _ hTv
  cases hQ with
  | letIn_in _ _ _ _ P1 P2 hp h1 h2 =>
      cases h1 with
      | val _ _ w hw =>
          have hsub := (proj_choreo_subst_red (Θ := Θn) F D hWFF hWFD hWFFn hWFDn Θ Γ ty v r hTV w hw
            [] m P2 (by simpa using h2) Q' (by simpa using hQ')).1
          refine ⟨fun _ => ⟨_, .pApp _ P2 w, by simpa using hsub⟩, fun hn => absurd ?_ hn⟩
          simpa [pnChoreo] using hp
  | letIn_obs _ _ _ _ _ hp h2 =>
      simp only [pnChoreo, not_or] at hp
      have hw := lem_proj_bot_val_typed hTV hWFF hWFD hΓ hp.2
      have hsub := (proj_choreo_subst_red (Θ := Θn) F D hWFF hWFD hWFFn hWFDn Θ Γ ty v r hTV
        .bot hw [] m (Network.shiftProc 0 1 Q) (by simpa using h2) Q' (by simpa using hQ')).1
      simp only [List.length_nil, Network.lem_subst_shift_cancel] at hsub
      refine ⟨fun hin => absurd hin ?_, fun _ => hsub⟩
      simp only [Finset.mem_union, not_or]; exact hp

/-- (if)  `if c@p then M₁ else M₂ ↦ M_c`.  The owner branches for real; an
observer's projection is the merge, which `prune` cuts back to the taken side. -/
theorem proj_ite_redex {Γ : Choreo.TyCtx} {p r : PName} {b : Bool} {mt me : Choreo}
    {Q Q' : Proc} {Θn : Network.PCtx}
    (hQ : ProjChoreo F D hWFF hWFD r Γ (.ite p (.val (.const (.bool b) p)) mt me) Q)
    (hQ' : ProjChoreo F D hWFF hWFD r Γ (if b then mt else me) Q') :
    (r ∈ ({p} : Finset PName) → ∃ X, Network.ProcRed (projCEffSigs F) D_n Q .silent X ∧
        RedStarAt (projCEffSigs F) D_n Θn X Q') ∧
    (r ∉ ({p} : Finset PName) → RedStarAt (projCEffSigs F) D_n Θn Q Q') := by
  cases hQ with
  | ite_owner _ _ _ _ PM PM1 PM2 hM hM1 hM2 =>
      cases hM with
      | val _ _ _ hv =>
          cases hv with
          | const_in =>
              refine ⟨fun _ => ?_, fun h => absurd (Finset.mem_singleton_self _) h⟩
              cases b with
              | true =>
                  rw [ProjChoreo.inj_eq hQ' hM1]
                  exact ⟨_, .pIfTrue _ _, RedStarAt.rfl' _⟩
              | false =>
                  rw [ProjChoreo.inj_eq hQ' hM2]
                  exact ⟨_, .pIfFalse _ _, RedStarAt.rfl' _⟩
          | const_bot _ _ _ h => exact absurd rfl h
  | ite_obs_in _ _ _ _ _ _ _ _ hpM _ hpq =>
      simp [pnChoreo, pnVal] at hpM; exact absurd hpM hpq
  | ite_obs_out _ _ _ _ PM1 PM2 _ _ _ hpq hM1 hM2 hMerge =>
      refine ⟨fun h => absurd (Finset.mem_singleton.mp h) hpq, fun _ => ?_⟩
      have hQ'' : ProjChoreo F D hWFF hWFD r Γ (if b then mt else me)
          (if b then PM1 else PM2) := by cases b <;> simpa
      rw [ProjChoreo.inj_eq hQ' hQ'']
      cases hMerge with
      | merge_bot => cases b <;> exact RedStarAt.rfl' _
      | merge_offer bs1 bs2 q h1 h2 _ =>
          cases b with
          | true =>
              exact RedStarAt.ofRed (fun _ _ _ _ =>
                .prune q _ bs1 (List.sublist_append_left _ _) h1)
          | false =>
              exact RedStarAt.ofRed (fun _ _ _ _ =>
                .prune q _ bs2 (List.sublist_append_right _ _) h2)


/-- (def)  `f(p̄) ↦ M[q̄ := p̄]`.  At a participant `p̄[i]` the projected call
unfolds to the projected definition at `q̄[i]`, renamed (`proj_substPNames`);
the body is closed, so its projection does not depend on `Γ`.  A process outside
`p̄` does not occur in the redex at all. -/
theorem proj_def_redex (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    {Γ : Choreo.TyCtx} {f : ProcName} {ps qs : List PName} {t : Choreo.Ty} {ē' : List Effect}
    {body : Choreo} {r : PName} {Q Q' : Proc} {Θn : Network.PCtx}
    (hD : ⟨f, qs, t, ē', body⟩ ∈ D) (hLen : ps.length = qs.length) (hNodup : ps.Nodup)
    (hr : r ∈ pnChoreo Γ (.call f ps))
    (hQ : ProjChoreo F D hWFF hWFD r Γ (.call f ps) Q)
    (hQ' : ProjChoreo F D hWFF hWFD r Γ (Choreo.substPNamesChoreo qs ps body) Q') :
    (r ∈ ps.toFinset → ∃ X, Network.ProcRed (projCEffSigs F) D_n Q .silent X ∧
        RedStarAt (projCEffSigs F) D_n Θn X Q') ∧
    (r ∉ ps.toFinset → RedStarAt (projCEffSigs F) D_n Θn Q Q') := by
  refine ⟨fun _ => ?_, fun h => absurd (by simpa [pnChoreo] using hr) h⟩
  cases hQ with
  | call_bot _ _ _ hnone =>
      exfalso
      have hrps : r ∈ ps := by simpa [pnChoreo] using hr
      have hsome : (ps.findIdx? (· == r)).isSome = true := by
        rw [List.findIdx?_isSome, List.any_eq_true]; exact ⟨r, hrps, by simp⟩
      rw [hnone] at hsome; simp at hsome
  | call_in _ _ _ i hi =>
      obtain ⟨hilt, hir, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
      have hj : ps[i]? = some r := by
        rw [List.getElem?_eq_getElem hilt]; simpa using hir
      have hjlt : i < qs.length := hLen ▸ hilt
      obtain ⟨x, hx⟩ : ∃ x, qs[i]? = some x := ⟨qs[i], List.getElem?_eq_getElem hjlt⟩
      obtain ⟨-, hNDqs, hTb, -⟩ := hWFD.2 _ hD
      obtain ⟨Pb, hPb⟩ := hDn.2.1 _ hD i x hx
      -- the projected definition is in `D_n`
      have hMem : (⟨f ++ "_" ++ toString i, qs.eraseIdx i, projTy t x, projEffRow ē' x, Pb⟩
          : ProcDef) ∈ D_n :=
        (hDn.1 _).mpr ⟨_, hD, ProjCProcDef.mk ⟨f, qs, t, ē', body⟩ i x Pb hx hPb⟩
      have hStep := Network.ProcRed.pDef (F := projCEffSigs F) (D := D_n) _ (ps.eraseIdx i)
        (qs.eraseIdx i) _ _ Pb hMem (by simp [List.length_eraseIdx, hilt, hjlt, hLen])
      refine ⟨_, hStep, ?_⟩
      -- …and unfolds to the projection of the renamed body
      have hTb' := Choreo.lem_procsub_in_choreo F D hWFF hWFD _ [] body t ē' qs ps hLen hNodup
        hNDqs (subset_refl _) hTb
      simp only [List.map_nil] at hTb'
      have hclosed : Choreo.shiftChoreo 0 Γ.length (Choreo.substPNamesChoreo qs ps body)
          = Choreo.substPNamesChoreo qs ps body := by
        simpa using Choreo.lem_typed_shiftfree Γ.length hTb'
      have hR := proj_substPNames hNDqs hNodup hLen hx hj hTb (subset_refl _)
        (by simp) (by simp) Pb hPb
      simp only [List.map_nil] at hR
      have hW := ProjChoreo.shift (Γ := []) Γ [] (by simpa using hR)
      simp only [List.nil_append, List.append_nil, List.length_nil, hclosed] at hW
      rw [ProjChoreo.inj_eq hQ' hW]
      -- the projected body is closed too, so the shift is invisible
      have hNclosed := Network.ClosedProc.of_typed_nil
        (proj_type_preservation F D hWFF hWFD (by simp) D_n hDn hTb' r _ hR)
      rw [hNclosed 0 Γ.length]
      exact RedStarAt.rfl' _


/-- The dummy continuation an out-of-scope handler projection passes to its own
body after unrolling: `λ z. f ⊥`, with `f` the (shifted) handler projection. -/
def outScopeKont (tx : Ty) (fixProc : Network.Val) : Network.Val :=
  .lam tx (.app (.val (Network.shiftVal 0 1 fixProc)) (.val .bot))

/-- The observer side of a handler.  An out-of-scope handler projects to a
`fix` whose body applies the merged clauses to a dummy continuation; applied to
any value `w` it unrolls (`pFix`), applies (`pApp`), and `prune` then picks either
clause of the merge — the return clause at `w`, or the effect clause at `x := w`,
`k := λ z. fix ⊥`. -/
theorem outScope_handler_chain (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) {Γ : Choreo.TyCtx} {r : PName}
    {h : Choreo.CHandler} {fixProc : Network.Val} {Θn : Network.PCtx}
    (hh : ProjHandlerOutOfScope F D hWFF hWFD r Γ h fixProc) (w : Network.Val) :
    ∃ bodyEff bodyRet : Proc,
      ProjChoreo F D hWFF hWFD r (h.contVarTy :: h.effVarTy :: Γ) h.effBody bodyEff ∧
      ProjChoreo F D hWFF hWFD r (h.retVarTy :: Γ) h.retBody bodyRet ∧
      RedStarAt (projCEffSigs F) D_n Θn (.app (.val fixProc) (.val w))
        (Network.substProc 0 w bodyRet) ∧
      RedStarAt (projCEffSigs F) D_n Θn (.app (.val fixProc) (.val w))
        (Network.substProc 0 (outScopeKont (projTy h.effVarTy r) fixProc)
          (Network.substProc 1 w bodyEff)) := by
  cases hh with
  | mk _ eff tx tk tr eb rb bodyEff bodyRet merged hEff hRet hMerge =>
    refine ⟨bodyEff, bodyRet, hEff, hRet, ?_⟩
    have hWFDn := proj_WFDef_preservation hWFD hDn
    simp only [Choreo.CHandler.effVarTy]
    generalize hfv : Network.Val.fix (projTy tk r) (projTy tr r)
      ((Proc.val (Network.Val.lam (projTy tk r) merged)).app
        (Proc.val (Network.Val.lam (projTy tx r)
          ((Proc.val (Network.Val.var 2)).app (Proc.val Network.Val.bot))))) = fv
    -- the three substitutions the two computing steps perform, as one map
    let S : Proc → Proc := fun X => Network.substProc 0 (outScopeKont (projTy tx r) fv)
      (Network.substProc 1 w (Network.substProc 2 fv X))
    have hUnroll : RedStarAt (projCEffSigs F) D_n Θn (.app (.val fv) (.val w)) (S merged) := by
      have h1 : Network.ProcRed (projCEffSigs F) D_n (.app (.val fv) (.val w)) .silent
          (.app (.val (.lam (projTy tk r) (Network.substProc 1 w (Network.substProc 2 fv merged))))
            (.val (outScopeKont (projTy tx r) fv))) := by
        have hp := Network.ProcRed.pFix (F := projCEffSigs F) (D := D_n) (projTy tk r)
          (projTy tr r) ((Proc.val (Network.Val.lam (projTy tk r) merged)).app
            (Proc.val (Network.Val.lam (projTy tx r)
              ((Proc.val (Network.Val.var 2)).app (Proc.val Network.Val.bot))))) w
        rw [hfv] at hp
        convert hp using 1
        have hd := Network.lem_subst_shift_drop (j := 1) (m := 1) (le_refl _) w fv
        simp only [Network.substProc, Network.substVal, outScopeKont] at hd ⊢
        simp [hd]
      have h2 : Network.ProcRed (projCEffSigs F) D_n
          (.app (.val (.lam (projTy tk r) (Network.substProc 1 w (Network.substProc 2 fv merged))))
            (.val (outScopeKont (projTy tx r) fv))) .silent (S merged) := .pApp _ _ _
      exact RedStarAt.trans hWFFn hWFDn (RedStarAt.ofRed fun _ _ _ _ => .compute _ _ h1)
        (RedStarAt.ofRed fun _ _ _ _ => .compute _ _ h2)
    -- `S` undoes the shifts that the merge put on the two clauses
    have hSeff : ∀ X, S (Network.shiftProc 2 1 X)
        = Network.substProc 0 (outScopeKont (projTy tx r) fv) (Network.substProc 1 w X) := by
      intro X; simp only [S, Network.lem_subst_shift_cancel]
    have hSret : ∀ X, S (Network.shiftProc 0 1 (Network.shiftProc 1 1 X))
        = Network.substProc 0 w X := by
      intro X
      simp only [S]
      rw [show (2 : Nat) = 1 + 1 from rfl, Network.lem_subst_shift_comm_zero 1 fv _ 1,
        Network.lem_subst_shift_cancel, Network.lem_subst_shift_comm_zero 0 w X 1,
        Network.lem_subst_shift_cancel]
    have hSoffer : ∀ q bs, S (.offer q bs) = .offer q (bs.map fun b => (b.1, S b.2)) := by
      intro q bs
      simp only [S, Network.substProc, Network.substBrs_eq_map, List.map_map]
      rfl
    generalize hA : Network.shiftProc 2 1 bodyEff = A at hMerge
    generalize hB : Network.shiftProc 0 1 (Network.shiftProc 1 1 bodyRet) = B at hMerge
    cases hMerge with
    | merge_bot =>
        have hE : bodyEff = .val .bot := Network.shiftProc_eq_bot_iff.mp hA
        have hR : bodyRet = .val .bot :=
          Network.shiftProc_eq_bot_iff.mp (Network.shiftProc_eq_bot_iff.mp hB)
        subst hE hR
        have hS0 : S (.val .bot) = .val .bot := by simp [S, Network.substProc, Network.substVal]
        rw [hS0] at hUnroll
        refine ⟨?_, ?_⟩ <;> simpa [Network.substProc, Network.substVal] using hUnroll
    | merge_offer bs1 bs2 q h1 h2 _ =>
        have hPrune : ∀ bs, bs ≠ [] → bs.Sublist (bs1 ++ bs2) →
            RedStarAt (projCEffSigs F) D_n Θn (.app (.val fv) (.val w)) (S (.offer q bs)) := by
          intro bs hne hsub
          refine RedStarAt.trans hWFFn hWFDn hUnroll (RedStarAt.ofRed fun _ _ _ _ => ?_)
          rw [hSoffer, hSoffer]
          exact .prune q _ _ (hsub.map _) (by simpa using hne)
        refine ⟨?_, ?_⟩
        · have := hPrune bs2 h2 (List.sublist_append_right _ _)
          rwa [← hB, hSret] at this
        · have := hPrune bs1 h1 (List.sublist_append_left _ _)
          rwa [← hA, hSeff] at this

end Redex

end Choreff

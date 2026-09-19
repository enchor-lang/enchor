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

end Choreff

import Choreff.Projection.Completeness.Normal
import Choreff.Projection.Completeness.RedStarAt

/-!
# Lifting steps through contexts

`proj_ctx_lift_step`, network lookups, and substituting into prophecy chains.
-/

/-!
# Projection completeness: lifting a step through a context

A non-`.ε` choreography step `M₁ →μ M₂` is matched on the projections by one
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

open Choreo (CExp ChoreoRed pnCExp pnVal pnTy)
open Network (Exp Ty TypedN ProcDef WFEffSigs WFProcDefs)
open Prophecy (ProphecyProcRed ProphecyProcRedStar)

-- ─── Real steps survive substitution ────────────────────────────────────────

theorem Network.ProcStep.subst {𝔽 : List Network.EffSig} {𝔻 : List ProcDef}
    (hWFD : WFProcDefs 𝔽 𝔻) (i : Nat) (v : Network.Val) {P Q : Exp} {a : Network.Action}
    (h : Network.ProcStep 𝔽 𝔻 P a Q) :
    Network.ProcStep 𝔽 𝔻 (Network.substExp i v P) a (Network.substExp i v Q) := by
  cases h with
  | step R R' ℰ a hRed =>
      rw [Network.substExp_evalCtx_fill, Network.substExp_evalCtx_fill]
      exact .step _ _ _ _ (Network.ProcRed.subst hWFD i v hRed)

-- ─── Lifting a real step through an evaluation context ──────────────────────

/-- The real-step counterpart of `proj_ctx_lift_star`, for the process `p` that
performs the step (so `p` is steppable in `ℰ`).  If at the hole `p`'s projection
takes a real step `a` and then `⇝*`-reaches the contractum's projection, the same
holds of the whole terms.

Since `p` is steppable, every answering context of `ℰ` is dropped at `p`: a
`let` layer shifts the hole's projection under a `⊥` binder, which substituting
`⊥` undoes on both the step and the chain; a `select` layer is the identity.
Frames go through Lemma A exactly as in `proj_ctx_lift_star`. -/
theorem proj_ctx_lift_step_of_holeTyped
    {𝔽 : List Choreo.CEffSig} {𝔻 : List Choreo.CProcDef}
    (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻)
    {p : PName} {𝔻n : List ProcDef}
    (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hWFFn : Network.WFEffSigs (projCEffSigs 𝔽)) (ℰ : Choreo.EvalCtx) :
    ∀ {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} {T : Choreo.Ty} {ē : EffSet}
      {M₀ M₀' : CExp} {P P' : Exp} {a : Network.Action},
      (Choreo.WFTyCtx Γ) →
      Choreo.TypedC 𝔽 𝔻 Θ Γ (ℰ.fill M₀) T ē →
      Choreo.HoleTyped 𝔽 𝔻 (ℰ.boundVariables ++ Γ) M₀ M₀' →
      Choreo.Steppable p Γ ℰ →
      p ∈ pnCExp (ℰ.boundVariables ++ Γ) M₀ →
      (∀ {Θ' : Choreo.PCtx} {T' : Choreo.Ty} {ē' : EffSet} {Q Q' : Exp},
        (Choreo.WFTyCtx (ℰ.boundVariables ++ Γ)) →
        Choreo.TypedC 𝔽 𝔻 Θ' (ℰ.boundVariables ++ Γ) M₀ T' ē' →
        ProjCExp 𝔽 𝔻 p (ℰ.boundVariables ++ Γ) M₀ Q →
        ProjCExp 𝔽 𝔻 p (ℰ.boundVariables ++ Γ) M₀' Q' →
        ∃ X, Network.ProcStep (projCEffSigs 𝔽) 𝔻n Q a X ∧
          ProphecyProcRedStar (projCEffSigs 𝔽) 𝔻n (Θ' \ {p})
            (projCtx (ℰ.boundVariables ++ Γ) p) (projTy T' p) (projEffSet ē' p) X Q') →
      ProjCExp 𝔽 𝔻 p Γ (ℰ.fill M₀) P →
      ProjCExp 𝔽 𝔻 p Γ (ℰ.fill M₀') P' →
      ∃ Y, Network.ProcStep (projCEffSigs 𝔽) 𝔻n P a Y ∧
        ProphecyProcRedStar (projCEffSigs 𝔽) 𝔻n (Θ \ {p}) (projCtx Γ p)
          (projTy T p) (projEffSet ē p) Y P' := by
  have hWFDn := proj_wfProcDefs hWFF hWFD hDn
  induction ℰ with
  | nil =>
      intro Θ Γ T ē M₀ M₀' P P' a hΓ hT _ _ _ hBase hP hP'
      simp only [Choreo.EvalCtx.fill, Choreo.EvalCtx.boundVariables, List.nil_append]
        at hT hP hP' hBase
      exact hBase hΓ hT hP hP'
  | frame ℱ rest ih =>
      intro Θ Γ T ē M₀ M₀' P P' a hΓ hT hRed hStp hpm hBase hP hP'
      simp only [Choreo.EvalCtx.fill, Choreo.EvalCtx.boundVariables] at hT hRed hpm hP hP' hBase
      have hStp' : Choreo.Steppable p Γ rest := by
        cases hStp with | frame _ _ _ h => exact h
      obtain ⟨Θ₁, T₁, ē₁, -, hTin, -⟩ :=
        Choreo.TypedC.decompose_fill (ℰ := .frame ℱ .nil) hWFF hWFD hΓ
          (by simpa [Choreo.EvalCtx.fill] using hT)
      simp only [Choreo.EvalCtx.boundVariables, List.nil_append] at hTin
      have hTin' := Choreo.fill_holeTyped hWFF hWFD hΓ rest hTin hRed
      obtain ⟨nN, hN⟩ := proj_frame_hole hWFF hWFD hΓ ℱ hTin hP
      obtain ⟨nN', hN'⟩ := proj_frame_hole hWFF hWFD hΓ ℱ hTin' hP'
      have hpN : p ∈ pnCExp Γ (rest.fill M₀) := (Choreo.evalCtx_fill_pn Γ rest M₀).2.2 hpm
      obtain ⟨ℱn, T', ē', hTN, hEC, rfl, hSil⟩ :=
        proj_frame_pair_typed hWFF hWFD hΓ hDn hWFFn hT hpN hP hP' hN hN'
      obtain ⟨X, hX, hStar⟩ := ih hΓ hTN hRed hStp' hpm hBase hN hN'
      have hU := ProphecyProcRedStar.under hWFFn hWFDn (.frame ℱn .hole)
        (.frame _ ℱn .hole _ _ _ _ _ _ (.hole _ _ _) hEC)
        (by simpa [Network.Context.tyCtx] using hStar)
      simp only [Network.Context.fill] at hU
      -- the after-step hole, filled back into the frame, is typed at the outer indices
      have hTN' := Choreo.fill_holeTyped hWFF hWFD hΓ rest hTN hRed
      have hnN' := proj_type_preservation 𝔽 𝔻 hWFF hWFD hΓ 𝔻n hDn hTN' p _ hN'
      have hFill : TypedN (projCEffSigs 𝔽) 𝔻n (Θ \ {p}) (projCtx Γ p) (ℱn.fill nN')
          (projTy T p) (projEffSet ē p) := by
        simpa [Network.EvalCtx.fill] using
          Network.TypedEC.fill_typed (projCEffSigs 𝔽) 𝔻n hWFFn hWFDn _ _ [ℱn] _ _ _ _ hEC nN' hnN'
      exact ⟨ℱn.fill X, Network.ProcStep.under_frame ℱn hX,
        hU.trans (prophecy_of_procEpsStar hWFFn hWFDn hFill hSil)⟩
  | ans 𝒜 rest ih =>
      intro Θ Γ T ē M₀ M₀' P P' a hΓ hT hRed hStp hpm hBase hP hP'
      have hbv : (Choreo.EvalCtx.ans 𝒜 rest).boundVariables
          = rest.boundVariables ++ 𝒜.binders := by
        cases 𝒜 <;> simp [Choreo.EvalCtx.boundVariables, Choreo.AnsCtx.binders]
      simp only [Choreo.EvalCtx.fill] at hT hP hP'
      rw [hbv, List.append_assoc] at hRed hpm hBase
      obtain ⟨hpa, hStp'⟩ : p ∉ 𝒜.pn Γ ∧ Choreo.Steppable p (𝒜.binders ++ Γ) rest := by
        cases hStp with | ans _ _ _ h1 h2 => exact ⟨h1, h2⟩
      -- `p` is steppable, so 𝒜 projects away
      have hOut := proj_ansCtx_out 𝔽 𝔻 Γ p 𝒜 hpa hP
      have hOut' := proj_ansCtx_out 𝔽 𝔻 Γ p 𝒜 hpa hP'
      cases 𝒜 with
      | letA t M₁ =>
          simp only [Choreo.AnsCtx.fill, Choreo.AnsCtx.binders, Choreo.AnsCtx.binderCount,
            Choreo.AnsCtx.pn, Finset.mem_union, not_or, List.singleton_append]
            at hT hpa hOut hOut' hRed hpm hBase hStp'
          obtain ⟨-, hNdt, -, hTN⟩ := Choreo.TypedC.inv_letIn hWFF hWFD hΓ hT
          have hΓ' : Choreo.WFTyCtx (t :: Γ) := hΓ.cons hNdt
          obtain ⟨X, hX, hStar⟩ := ih hΓ' hTN hRed hStp' hpm hBase hOut hOut'
          simp only [projCtx, List.map_cons, projTy_bot_of_not_mem hpa.1] at hStar
          -- substituting `⊥` for the unused `⊥` binder undoes the shift
          have hX' := Network.ProcStep.subst hWFDn 0 .bot hX
          rw [Network.subst_shift_cancel] at hX'
          have hStar' := prophecy_sub_star (Γ₁ := []) hWFDn
            (TypedN.bot (Θ \ {p}) (projCtx Γ p)) (by simpa [projCtx] using hStar)
          simp only [List.nil_append, List.length_nil, Network.subst_shift_cancel]
            at hStar'
          exact ⟨_, hX', hStar'⟩
      | selA q r l =>
          simp only [Choreo.AnsCtx.fill, Choreo.AnsCtx.binders, Choreo.AnsCtx.binderCount,
            List.nil_append, Network.shiftExp_zero] at hT hOut hOut' hRed hpm hBase hStp'
          obtain ⟨-, -, hTN⟩ := Choreo.TypedC.inv_sel hT
          exact ih hΓ hTN hRed hStp' hpm hBase hOut hOut'


theorem proj_ctx_lift_step
    {𝔽 : List Choreo.CEffSig} {𝔻 : List Choreo.CProcDef}
    (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻)
    {p : PName} {𝔻n : List ProcDef}
    (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    (hWFFn : Network.WFEffSigs (projCEffSigs 𝔽)) (ℰ : Choreo.EvalCtx) :
    ∀ {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} {T : Choreo.Ty} {ē : EffSet}
      {M₀ M₀' : CExp} {P P' : Exp} {a : Choreo.CAction} {a' : Network.Action},
      (Choreo.WFTyCtx Γ) →
      Choreo.TypedC 𝔽 𝔻 Θ Γ (ℰ.fill M₀) T ē →
      ChoreoRed 𝔽 𝔻 (ℰ.boundVariables ++ Γ) M₀ a M₀' →
      Choreo.Steppable p Γ ℰ →
      p ∈ pnCExp (ℰ.boundVariables ++ Γ) M₀ →
      (∀ {Θ' : Choreo.PCtx} {T' : Choreo.Ty} {ē' : EffSet} {Q Q' : Exp},
        (Choreo.WFTyCtx (ℰ.boundVariables ++ Γ)) →
        Choreo.TypedC 𝔽 𝔻 Θ' (ℰ.boundVariables ++ Γ) M₀ T' ē' →
        ProjCExp 𝔽 𝔻 p (ℰ.boundVariables ++ Γ) M₀ Q →
        ProjCExp 𝔽 𝔻 p (ℰ.boundVariables ++ Γ) M₀' Q' →
        ∃ X, Network.ProcStep (projCEffSigs 𝔽) 𝔻n Q a' X ∧
          ProphecyProcRedStar (projCEffSigs 𝔽) 𝔻n (Θ' \ {p})
            (projCtx (ℰ.boundVariables ++ Γ) p) (projTy T' p) (projEffSet ē' p) X Q') →
      ProjCExp 𝔽 𝔻 p Γ (ℰ.fill M₀) P →
      ProjCExp 𝔽 𝔻 p Γ (ℰ.fill M₀') P' →
      ∃ Y, Network.ProcStep (projCEffSigs 𝔽) 𝔻n P a' Y ∧
        ProphecyProcRedStar (projCEffSigs 𝔽) 𝔻n (Θ \ {p}) (projCtx Γ p)
          (projTy T p) (projEffSet ē p) Y P' :=
  fun hΓ hT hRed hStp hpm hBase hP hP' =>
    proj_ctx_lift_step_of_holeTyped hWFF hWFD hDn hWFFn ℰ hΓ hT (Choreo.HoleTyped.ofRed hWFF hWFD hRed) hStp hpm hBase hP hP'


-- ─── The projected network ──────────────────────────────────────────────────

section ProjectionNet

variable {𝔽 : List Choreo.CEffSig} {𝔻 : List Choreo.CProcDef}

/-- A choreography projectable at every process has a projected network. -/
theorem Projection.exists {M : CExp} (hAll : ∀ r, ∃ P, ProjCExp 𝔽 𝔻 r [] M P) :
    ∃ 𝒩, Projection 𝔽 𝔻 M 𝒩 :=
  ⟨fun r => (hAll r).choose, fun r => (hAll r).choose_spec⟩

end ProjectionNet



-- ─── Helpers for the (handle) redex ─────────────────────────────────────────

/-- An evaluation context is determined by where it puts a `raise` redex, and so
is the redex. -/
theorem Network.EvalCtx.fill_raise_inj {e₁ e₂ : Effect} {v₁ v₂ : Network.Val} :
    ∀ (ℰ₂ ℰ₁ : Network.EvalCtx),
      ℰ₁.fill (.raise e₁ (.val v₁)) = ℰ₂.fill (.raise e₂ (.val v₂)) →
      ℰ₁ = ℰ₂ ∧ e₁ = e₂ ∧ v₁ = v₂ := by
  intro ℰ₂
  induction ℰ₂ using List.reverseRecOn with
  | nil =>
      intro ℰ₁ h
      rw [Network.EvalCtx.fill_nil] at h
      rcases Network.EvalCtx.eq_nil_or_snoc ℰ₁ with rfl | ⟨rest, ℱ', rfl⟩
      · rw [Network.EvalCtx.fill_nil] at h
        simp only [Exp.raise.injEq, Exp.val.injEq] at h
        exact ⟨rfl, h⟩
      · rw [Network.EvalCtx.fill_snoc] at h
        cases ℱ' <;> simp only [Network.Frame.fill, reduceCtorEq, Exp.raise.injEq] at h
        exact absurd h.2 (Network.EvalCtx.fill_raise_ne_val _ _ _ _)
  | append_singleton rest ℱ' ih =>
      intro ℰ₁ h
      rw [Network.EvalCtx.fill_snoc] at h
      obtain ⟨ℰ₀, rfl, hX⟩ := Network.EvalCtx.fill_raise_frame_shape
        (fun w hw => Network.EvalCtx.fill_raise_ne_val _ _ _ w hw) h
      obtain ⟨rfl, he, hv⟩ := ih ℰ₀ hX.symm
      exact ⟨rfl, he, hv⟩

/-- Steppability survives weakening the context. -/
theorem Choreo.Steppable.shift {p : PName} (Δ Γ : Choreo.TyCtx) :
    ∀ (ℰ : Choreo.EvalCtx) (Γ₁ : Choreo.TyCtx), Choreo.Steppable p (Γ₁ ++ Γ) ℰ →
      Choreo.Steppable p (Γ₁ ++ Δ ++ Γ) (Choreo.shiftEvalCtx Γ₁.length Δ.length ℰ)
  | .nil, _, _ => .hole _ _
  | .frame ℱ rest, Γ₁, h => by
      cases h with
      | frame _ _ _ h => exact .frame _ _ _ _ (Choreo.Steppable.shift Δ Γ rest Γ₁ h)
  | .ans 𝒜 rest, Γ₁, h => by
      cases h with
      | ans _ _ _ hpa h =>
          refine .ans _ _ _ _ ?_ ?_
          · cases 𝒜 with
            | letA t M =>
                simp only [Choreo.shiftAnsCtx, Choreo.AnsCtx.pn] at hpa ⊢
                rwa [Choreo.pnCExp_shift Δ Γ M Γ₁]
            | selA q r l => simpa [Choreo.shiftAnsCtx, Choreo.AnsCtx.pn] using hpa
          · have ih := Choreo.Steppable.shift Δ Γ rest (𝒜.binders ++ Γ₁)
              (by simpa using h)
            have hb : (Choreo.shiftAnsCtx Γ₁.length Δ.length 𝒜).binders = 𝒜.binders := by
              cases 𝒜 <;> rfl
            have hc : Γ₁.length + 𝒜.binderCount = (𝒜.binders ++ Γ₁).length := by
              cases 𝒜 <;> simp [Choreo.AnsCtx.binderCount, Choreo.AnsCtx.binders]
            rw [hb, hc]
            simpa using ih

/-- A root prophecy rule under a network evaluation context (`prophecy_of_procRed_under`
for any rule that fires at every row). -/
theorem prophecy_of_rootRed_under {𝔽 : List Network.EffSig} {𝔻 : List ProcDef}
    {Θ : Network.PCtx} (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻) :
    ∀ (ℰ : Network.EvalCtx) {Γ : Network.TyCtx} {τ : Ty} {ē : EffSet} {R R' : Exp},
      TypedN 𝔽 𝔻 Θ Γ (ℰ.fill R) τ ē →
      (∀ ē', Prophecy.ProphecyRed 𝔽 𝔻 Θ Γ ē' R R') →
      ProphecyProcRed 𝔽 𝔻 Θ Γ τ ē (ℰ.fill R) (ℰ.fill R') := by
  intro ℰ
  induction ℰ using List.reverseRecOn with
  | nil =>
      intro Γ τ ē R R' hT hRed
      rw [Network.EvalCtx.fill_nil] at hT ⊢
      exact .step _ _ .hole τ ē (.hole _ τ ē) (by simpa [Network.Context.tyCtx] using hT)
        (by simpa [Network.Context.tyCtx] using hRed ē)
  | append_singleton ℰ₀ ℱ' ih =>
      intro Γ τ ē R R' hT hRed
      simp only [Network.EvalCtx.fill_snoc] at hT ⊢
      obtain ⟨τ', ē', hEC, hInner⟩ :=
        Network.TypedN.decompose_fill 𝔽 𝔻 hWFF hWFD Θ Γ [ℱ'] τ ē _ hT
      exact ProphecyProcRed.under (O := .frame ℱ' .hole) hWFF hWFD
        (.frame Γ ℱ' .hole τ' τ' τ ē' ē' ē (.hole _ τ' ē') hEC)
        (by simpa [Network.Context.tyCtx] using ih hInner hRed)

/-- `RedStarAt.lam`, for a body chain that only holds under the λ's own binder. -/
theorem RedStarAt.lam_of {𝔽 : List Network.EffSig} {𝔻 : List ProcDef} {Θ : Network.PCtx}
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻) (t : Ty) {X Y : Exp}
    (h : ∀ (Γ : Network.TyCtx) (τ : Ty) (ē : EffSet), TypedN 𝔽 𝔻 Θ (t :: Γ) X τ ē →
      ProphecyProcRedStar 𝔽 𝔻 Θ (t :: Γ) τ ē X Y) :
    RedStarAt 𝔽 𝔻 Θ (.val (.lam t X)) (.val (.lam t Y)) := by
  intro Γ τ ē hT
  obtain ⟨ē0, τ0, hSub, hX⟩ := Network.TypedN.inv_lam 𝔽 𝔻 Θ Γ t X τ ē hT
  have hCtx : Network.TypedContext 𝔽 𝔻 Θ Γ (.lam t .hole) τ0 ē0 (.arrow t ē0 τ0) ∅ :=
    .lam Γ t τ0 ē0 .hole τ0 ē0 (.hole _ _ _) (Network.TySub.pn_both Θ hSub).1
  have hU := ProphecyProcRedStar.under hWFF hWFD (.lam t .hole) hCtx
    (by simpa [Network.Context.tyCtx] using h Γ τ0 ē0 hX)
  refine ProphecyProcRedStar.sub hWFF hWFD hSub
    ⟨EffSet.empty_subset _, (Network.TypedN.pn_subset_pctx 𝔽 𝔻 hWFF hWFD Θ Γ _ τ ē hT).2⟩ ?_
  simpa [Network.Context.fill] using hU

/-- `sub_prophecy` along a whole chain of values (a prophecy step out of a value
lands on a value). -/
theorem sub_prophecy_star {𝔽 : List Network.EffSig} {𝔻 : List ProcDef} {Θ : Network.PCtx}
    (hWFF : WFEffSigs 𝔽) (hWFD : WFProcDefs 𝔽 𝔻)
    {Γ₁ Γ : Network.TyCtx} {v v' : Network.Val} {τ₂ : Ty}
    (hv : TypedN 𝔽 𝔻 Θ Γ (.val v) τ₂ ∅)
    (h : ProphecyProcRedStar 𝔽 𝔻 Θ Γ τ₂ ∅ (.val v) (.val v'))
    {P : Exp} {τ : Ty} {ē : EffSet}
    (hP : TypedN 𝔽 𝔻 Θ (Γ₁ ++ τ₂ :: Γ) P τ ē) :
    ProphecyProcRedStar 𝔽 𝔻 Θ (Γ₁ ++ Γ) τ ē
      (Network.substExp Γ₁.length v P) (Network.substExp Γ₁.length v' P) := by
  generalize hA : (Exp.val v) = A at h
  generalize hB : (Exp.val v') = B at h
  induction h using Relation.ReflTransGen.head_induction_on generalizing v with
  | refl => subst hA; cases hB; exact .refl
  | @head A M hStep _ ih =>
      subst hA
      obtain ⟨w, rfl⟩ : ∃ w : Network.Val, M = .val w := by
        have hS := hStep
        generalize hV : (Exp.val v) = S at hS
        cases hS with
        | step R R' O τ₁ ē₁ _ _ hRed => exact Network.Context.fill_val_of_fill_val hRed hV.symm
      exact (sub_prophecy hWFF hWFD hv hStep hP).trans
        (ih (preservation_prophecy _ _ hWFF hWFD hStep) rfl)

end Choreff

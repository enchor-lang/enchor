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
theorem proj_ctx_lift_step_H
    {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
    {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D}
    {p : PName} {D_n : List ProcDef}
    (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) (ctx : Choreo.EvalCtx) :
    ∀ {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} {T : Choreo.Ty} {ē : List Effect}
      {m0 m0' : Choreo} {P P' : Proc} {μ : Network.PLabel},
      (∀ t ∈ Γ, Choreo.TyEffNodup t) →
      Choreo.TypedC F D Θ Γ (ctx.fill m0) T ē →
      Choreo.HoleTyped F D (ctx.boundVariables ++ Γ) m0 m0' →
      True →  -- (was `StepOK`: only ever used for typing; see `thm_preservation_red`)
      Choreo.SteppableA p Γ ctx →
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
      intro Θ Γ T ē m0 m0' P P' μ hΓ hT _ _ _ _ hBase hP hP'
      simp only [Choreo.EvalCtx.fill, Choreo.EvalCtx.boundVariables, List.nil_append]
        at hT hP hP' hBase
      exact hBase hΓ hT hP hP'
  | frame f rest ih =>
      intro Θ Γ T ē m0 m0' P P' μ hΓ hT hRed hOK hStp hpm hBase hP hP'
      simp only [Choreo.EvalCtx.fill, Choreo.EvalCtx.boundVariables] at hT hRed hpm hP hP' hBase
      have hStp' : Choreo.SteppableA p Γ rest := by
        cases hStp with | frame _ _ _ h => exact h
      obtain ⟨Θ₁, T₁, ē₁, -, hTin, -⟩ :=
        Choreo.lem_effectsToContexts (ctx := .frame f .nil) hWFF hWFD hΓ
          (by simpa [Choreo.EvalCtx.fill] using hT)
      simp only [Choreo.EvalCtx.boundVariables, List.nil_append] at hTin
      have hTin' := Choreo.fill_holeTyped hWFF hWFD hΓ rest hTin hRed
      obtain ⟨nN, hN⟩ := proj_frame_hole hΓ f hTin hP
      obtain ⟨nN', hN'⟩ := proj_frame_hole hΓ f hTin' hP'
      have hpN : p ∈ pnChoreo Γ (rest.fill m0) := (Choreo.evalCtx_fill_pn Γ rest m0).2.2 hpm
      obtain ⟨nf, T', ē', hTN, hEC, rfl, hSil⟩ :=
        proj_frame_pair_typed hΓ hDn hWFFn hT hpN hP hP' hN hN'
      obtain ⟨X, hX, hStar⟩ := ih hΓ hTN hRed hOK hStp' hpm hBase hN hN'
      have hU := ProphecyProcRedStar.under hWFFn hWFDn (.frame nf .hole)
        (.frame _ nf .hole _ _ _ _ _ _ (.hole _ _ _) hEC)
        (by simpa [DegenerateCtx.tyCtx] using hStar)
      simp only [DegenerateCtx.fill] at hU
      -- the after-step hole, filled back into the frame, is typed at the outer indices
      have hTN' := Choreo.fill_holeTyped hWFF hWFD hΓ rest hTN hRed
      have hnN' := proj_type_preservation F D hWFF hWFD hΓ D_n hDn hTN' p _ hN'
      have hFill : TypedN (projCEffSigs F) D_n (Θ \ {p}) (projCtx Γ p) (nf.fill nN')
          (projTy T p) (projEffRow ē p) := by
        simpa [Network.EvalCtx.fill] using
          Network.lem_contextSub (projCEffSigs F) D_n hWFFn hWFDn _ _ [nf] _ _ _ _ hEC nN' hnN'
      exact ⟨nf.fill X, Network.ProcStep.under_frame nf hX,
        hU.append (prophecy_of_silentSteps hWFFn hWFDn hFill hSil)⟩
  | ans a rest ih =>
      intro Θ Γ T ē m0 m0' P P' μ hΓ hT hRed hOK hStp hpm hBase hP hP'
      have hbv : (Choreo.EvalCtx.ans a rest).boundVariables
          = rest.boundVariables ++ a.binders := by
        cases a <;> simp [Choreo.EvalCtx.boundVariables, Choreo.AnsCtx.binders]
      simp only [Choreo.EvalCtx.fill] at hT hP hP'
      rw [hbv, List.append_assoc] at hRed hpm hBase
      have hOK' := hOK
      obtain ⟨hpa, hStp'⟩ : p ∉ a.pn Γ ∧ Choreo.SteppableA p (a.binders ++ Γ) rest := by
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
      True →  -- (was `StepOK`: only ever used for typing; see `thm_preservation_red`)
      Choreo.SteppableA p Γ ctx →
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
          (projTy T p) (projEffRow ē p) Y P' :=
  fun hΓ hT hRed hOK hStp hpm hBase hP hP' =>
    proj_ctx_lift_step_H hDn hWFFn ctx hΓ hT (Choreo.HoleTyped.ofRed hWFF hWFD hRed) hOK hStp hpm hBase hP hP'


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



-- ─── Helpers for the (handle) redex ─────────────────────────────────────────

/-- An evaluation context is determined by where it puts a `raise` redex, and so
is the redex. -/
theorem Network.EvalCtx.fill_raise_inj {e₁ e₂ : Effect} {v₁ v₂ : Network.Val} :
    ∀ (ctx₂ ctx₁ : Network.EvalCtx),
      ctx₁.fill (.raise e₁ (.val v₁)) = ctx₂.fill (.raise e₂ (.val v₂)) →
      ctx₁ = ctx₂ ∧ e₁ = e₂ ∧ v₁ = v₂ := by
  intro ctx₂
  induction ctx₂ using List.reverseRecOn with
  | nil =>
      intro ctx₁ h
      rw [Network.EvalCtx.fill_nil] at h
      rcases Network.EvalCtx.eq_nil_or_snoc ctx₁ with rfl | ⟨rest, g, rfl⟩
      · rw [Network.EvalCtx.fill_nil] at h
        simp only [Proc.raise.injEq, Proc.val.injEq] at h
        exact ⟨rfl, h⟩
      · rw [Network.EvalCtx.fill_snoc] at h
        cases g <;> simp only [Network.Frame.fill, reduceCtorEq, Proc.raise.injEq] at h
        exact absurd h.2 (Network.EvalCtx.fill_raise_ne_val _ _ _ _)
  | append_singleton rest g ih =>
      intro ctx₁ h
      rw [Network.EvalCtx.fill_snoc] at h
      obtain ⟨ctx₀, rfl, hX⟩ := Network.EvalCtx.fill_raise_frame_shape
        (fun w hw => Network.EvalCtx.fill_raise_ne_val _ _ _ w hw) h
      obtain ⟨rfl, he, hv⟩ := ih ctx₀ hX.symm
      exact ⟨rfl, he, hv⟩

/-- Steppability survives weakening the context. -/
theorem Choreo.Steppable.shift {p : PName} (Δ Γ : Choreo.TyCtx) :
    ∀ (ctx : Choreo.EvalCtx) (Γ₁ : Choreo.TyCtx), Choreo.Steppable p (Γ₁ ++ Γ) ctx →
      Choreo.Steppable p (Γ₁ ++ Δ ++ Γ) (Choreo.shiftEvalCtx Γ₁.length Δ.length ctx)
  | .nil, _, _ => .hole _ _
  | .frame f rest, Γ₁, h => by
      cases h with
      | frame _ _ _ h => exact .frame _ _ _ _ (Choreo.Steppable.shift Δ Γ rest Γ₁ h)
  | .ans a rest, Γ₁, h => by
      cases h with
      | ans _ _ _ hpa h =>
          refine .ans _ _ _ _ ?_ ?_
          · cases a with
            | letA t m =>
                simp only [Choreo.shiftAnsCtx, Choreo.AnsCtx.blk] at hpa ⊢
                rwa [Choreo.pnChoreo_shift Δ Γ m Γ₁]
            | selA q r l => simpa [Choreo.shiftAnsCtx, Choreo.AnsCtx.blk] using hpa
          · have ih := Choreo.Steppable.shift Δ Γ rest (a.binders ++ Γ₁)
              (by simpa using h)
            have hb : (Choreo.shiftAnsCtx Γ₁.length Δ.length a).binders = a.binders := by
              cases a <;> rfl
            have hc : Γ₁.length + a.binderCount = (a.binders ++ Γ₁).length := by
              cases a <;> simp [Choreo.AnsCtx.binderCount, Choreo.AnsCtx.binders]
            rw [hb, hc]
            simpa using ih

/-- A root prophecy rule under a network evaluation context (`prophecy_of_procRed_under`
for any rule that fires at every row). -/
theorem prophecy_of_rootRed_under {FSig : List Network.EffSig} {D : List ProcDef}
    {Θ : Network.PCtx} (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D) :
    ∀ (ctx : Network.EvalCtx) {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {R R' : Proc},
      TypedN FSig D Θ Γ (ctx.fill R) τ ē →
      (∀ ē', Prophecy.ProphecyRed FSig D Θ Γ ē' R R') →
      ProphecyProcRed FSig D Θ Γ τ ē (ctx.fill R) (ctx.fill R') := by
  intro ctx
  induction ctx using List.reverseRecOn with
  | nil =>
      intro Γ τ ē R R' hT hRed
      rw [Network.EvalCtx.fill_nil] at hT ⊢
      exact .step _ _ .hole τ ē (.hole _ τ ē) (by simpa [DegenerateCtx.tyCtx] using hT)
        (by simpa [DegenerateCtx.tyCtx] using hRed ē)
  | append_singleton ctx₀ g ih =>
      intro Γ τ ē R R' hT hRed
      simp only [Network.EvalCtx.fill_snoc] at hT ⊢
      obtain ⟨τ', ē', hEC, hInner⟩ :=
        Network.lem_effectsToContexts FSig D hWFF hWFD Θ Γ [g] τ ē _ hT
      exact ProphecyProcRed.under (O := .frame g .hole) hWFF hWFD
        (.frame Γ g .hole τ' τ' τ ē' ē' ē (.hole _ τ' ē') hEC)
        (by simpa [DegenerateCtx.tyCtx] using ih hInner hRed)

/-- `RedStarAt.lam`, for a body chain that only holds under the λ's own binder. -/
theorem RedStarAt.lam_of {FSig : List Network.EffSig} {D : List ProcDef} {Θ : Network.PCtx}
    (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D) (t : Ty) {X Y : Proc}
    (h : ∀ (Γ : Network.TyCtx) (τ : Ty) (ē : List Effect), TypedN FSig D Θ (t :: Γ) X τ ē →
      ProphecyProcRedStar FSig D Θ (t :: Γ) τ ē X Y) :
    RedStarAt FSig D Θ (.val (.lam t X)) (.val (.lam t Y)) := by
  intro Γ τ ē hT
  obtain ⟨ē0, τ0, hSub, hX⟩ := Network.lem_inv_lam FSig D Θ Γ t X τ ē hT
  have hCtx : Prophecy.TypedDegenerateCtx FSig D Θ Γ (.lam t .hole) τ0 ē0 (.arrow t ē0 τ0) [] :=
    .lam Γ t τ0 ē0 .hole τ0 ē0 (.hole _ _ _) (Network.lem_TySub_pn_both Θ hSub).1
  have hU := ProphecyProcRedStar.under hWFF hWFD (.lam t .hole) hCtx
    (by simpa [DegenerateCtx.tyCtx] using h Γ τ0 ē0 hX)
  refine ProphecyProcRedStar.sub hWFF hWFD hSub
    ⟨List.nil_subset _, (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ Γ _ τ ē hT).2⟩ ?_
  simpa [DegenerateCtx.fill] using hU

/-- `sub_prophecy` along a whole chain of values (a prophecy step out of a value
lands on a value). -/
theorem sub_prophecy_star {FSig : List Network.EffSig} {D : List ProcDef} {Θ : Network.PCtx}
    (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ₁ Γ : Network.TyCtx} {v v' : Network.Val} {τ₂ : Ty}
    (hv : TypedN FSig D Θ Γ (.val v) τ₂ [])
    (h : ProphecyProcRedStar FSig D Θ Γ τ₂ [] (.val v) (.val v'))
    {P : Proc} {τ : Ty} {ē : List Effect}
    (hP : TypedN FSig D Θ (Γ₁ ++ τ₂ :: Γ) P τ ē) :
    ProphecyProcRedStar FSig D Θ (Γ₁ ++ Γ) τ ē
      (Network.substProc Γ₁.length v P) (Network.substProc Γ₁.length v' P) := by
  generalize hA : (Proc.val v) = A at h
  generalize hB : (Proc.val v') = B at h
  induction h generalizing v with
  | refl A => subst hA; cases hB; exact .refl _
  | trans A M B hStep _ ih =>
      subst hA
      obtain ⟨w, rfl⟩ : ∃ w : Network.Val, M = .val w := by
        have hS := hStep
        generalize hV : (Proc.val v) = S at hS
        cases hS with
        | step R R' O τ₁ ē₁ _ _ hRed => exact DegenerateCtx.fill_val_of_fill_val hRed hV.symm
        | retype _ _ _ _ hE =>
            subst hV
            obtain ⟨w, hw, -⟩ := Network.eraseProc_eq_val hE.symm
            exact ⟨w, hw⟩
      exact (sub_prophecy hWFF hWFD hv hStep hP).append
        (ih (preservation_prophecy _ _ hWFF hWFD hStep) rfl hB)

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
        (qs.eraseIdx i) _ _ Pb hMem (by simp [List.length_eraseIdx, hjlt, hLen])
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


/-- (return)  `handle V with H ↦ H.ret[x := V]`.  In scope the projected handler
returns for real (`pReturn`); out of scope the `fix` projection unrolls and is
pruned to its return clause. -/
theorem proj_return_redex (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    {h : Choreo.CHandler} {v : Choreo.Val} {T : Choreo.Ty} {ē : List Effect} {r : PName}
    {Q Q' : Proc} {Θn : Network.PCtx}
    (hT : Choreo.TypedC F D Θ Γ (.handle (.val v) h) T ē)
    (hr : r ∈ pnChoreo Γ (.handle (.val v) h))
    (hQ : ProjChoreo F D hWFF hWFD r Γ (.handle (.val v) h) Q)
    (hQ' : ProjChoreo F D hWFF hWFD r Γ (Choreo.substChoreo 0 v h.retBody) Q') :
    (r ∈ h.eff.params.toFinset → ∃ X, Network.ProcRed (projCEffSigs F) D_n Q .silent X ∧
        RedStarAt (projCEffSigs F) D_n Θn X Q') ∧
    (r ∉ h.eff.params.toFinset → RedStarAt (projCEffSigs F) D_n Θn Q Q') := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  obtain ⟨t0, ē₀, qs, rs, sig, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hTm⟩ :=
    Choreo.lem_inv_handle hWFF hWFD hΓ hT
  have hTV := Choreo.lem_val_EffectFree F D _ _ _ _ _ hTm
  -- the target, from the return clause's projection at `x := ⟦V⟧`
  have hTarget : ∀ {w : Network.Val} {R : Proc}, ProjVal F D hWFF hWFD r Γ v w →
      ProjChoreo F D hWFF hWFD r (h.retVarTy :: Γ) h.retBody R →
      RedStarAt (projCEffSigs F) D_n Θn (Network.substProc 0 w R) Q' := by
    intro w R hw hR
    simpa using (proj_choreo_subst_red (Θ := Θn) F D hWFF hWFD hWFFn hWFDn _ Γ h.retVarTy v r
      hTV w hw [] h.retBody R (by simpa using hR) Q' (by simpa using hQ')).1
  cases hQ with
  | handle_in _ _ _ PM nh hps hM hh =>
      refine ⟨fun _ => ?_, fun hn => absurd (List.mem_toFinset.mpr hps) hn⟩
      cases hM with
      | val _ _ w hw =>
          cases hh with
          | mk _ eff tx tk tr eb rb eff' bodyEff bodyRet _ _ hRet =>
              exact ⟨_, .pReturn _ w, hTarget hw hRet⟩
  | handle_handler _ _ _ PM fixProc hps _ hM hh =>
      refine ⟨fun hin => absurd (List.mem_toFinset.mp hin) hps, fun _ => ?_⟩
      cases hM with
      | val _ _ w hw =>
          obtain ⟨-, bodyRet, -, hRet, hChain, -⟩ := outScope_handler_chain (Θn := Θn) hDn hWFFn hh w
          exact RedStarAt.trans hWFFn hWFDn hChain (hTarget hw hRet)
  | handle_bot _ _ _ _ hpn => exact absurd hr hpn


/-- A handler mentions the participants of the effect it handles. -/
theorem Choreo.pnEff_sub_pnCHandler (Γ : Choreo.TyCtx) (h : Choreo.CHandler) :
    Choreo.pnEff h.eff ⊆ Choreo.pnCHandler Γ h := by
  cases h; intro x hx
  simp only [Choreo.pnCHandler, Choreo.CHandler.eff, Finset.mem_union] at hx ⊢
  tauto

/-- Inversion of an in-scope handler projection, keeping the handler abstract. -/
theorem ProjHandlerInScope.inv {Γ : Choreo.TyCtx} {r : PName} {h : Choreo.CHandler}
    {nh : Network.Handler} (hh : ProjHandlerInScope F D hWFF hWFD r Γ h nh) :
    ∃ eff' bodyEff bodyRet, projEffect h.eff r = some eff' ∧
      nh = .mk eff' (projTy h.effVarTy r) (projTy h.contVarTy r) bodyEff
        (projTy h.retVarTy r) bodyRet ∧
      ProjChoreo F D hWFF hWFD r (h.contVarTy :: h.effVarTy :: Γ) h.effBody bodyEff ∧
      ProjChoreo F D hWFF hWFD r (h.retVarTy :: Γ) h.retBody bodyRet := by
  cases hh with
  | mk _ eff tx tk tr eb rb eff' bodyEff bodyRet hE hEb hRb =>
      exact ⟨eff', bodyEff, bodyRet, hE, rfl, hEb, hRb⟩

/-- The in-scope continuation.  The network's (p-handle) builds
`K = λ τ. handle (shift ℰ)[#0] with (shift h)` from the projected context `ℰ` of
`ctx`; the choreography's continuation projects to `λ ⟦T'⟧. handle ⟦(shift ctx)[x]⟧ …`.
If `r` occurs in the resumed type `T'`, the variable projects to itself and the two
coincide.  Otherwise it projects to `⊥`: `botVar` rewrites `#0` to `⊥`, and the frames
of `ℰ` around it collapse by silent steps (`lem_proj_evalCtx`). -/
theorem proj_handle_cont_in {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx}
    (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t) (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {ctx : Choreo.EvalCtx} {h : Choreo.CHandler} {v : Choreo.Val} {retTy : Choreo.Ty}
    {ē₀ : List Effect} {r : PName} {nh : Network.Handler} {netCtx : Network.EvalCtx}
    {e' : Effect} {w : Network.Val} {annot : Ty} {Θn : Network.PCtx}
    (hbv : ctx.boundVariables = [])
    (hm : Choreo.TypedC F D h.eff.params.toFinset Γ (ctx.fill (.raise h.eff v)) h.retVarTy
      (h.eff :: ē₀))
    (hk : Choreo.TypedC F D Θ Γ (.val (.lam retTy
      (.handle ((Choreo.shiftEvalCtx 0 1 ctx).fill (.val (.var 0)))
        (Choreo.shiftCHandler 0 1 h)))) h.contVarTy [])
    (hPnRet : pnTy retTy ⊆ h.eff.params.toFinset) (hNdRet : Choreo.TyEffNodup retTy)
    (hStp : Choreo.Steppable r Γ ctx) (hps : r ∈ h.eff.params)
    (hPR : ProjChoreo F D hWFF hWFD r Γ (ctx.fill (.raise h.eff v))
      (netCtx.fill (.raise e' (.val w))))
    (hh : ProjHandlerInScope F D hWFF hWFD r Γ h nh)
    (hAnnot : projTy retTy r = annot) :
    ∃ kval, ProjVal F D hWFF hWFD r Γ (.lam retTy
        (.handle ((Choreo.shiftEvalCtx 0 1 ctx).fill (.val (.var 0)))
          (Choreo.shiftCHandler 0 1 h))) kval ∧
      RedStarAt (projCEffSigs F) D_n Θn
        (.val (.lam annot (.handle ((Network.shiftEvalCtx 0 1 netCtx).fill (.val (.var 0)))
          (Network.shiftHandler 0 1 nh)))) (.val kval) := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  -- the continuation's handled term, weakened, and its projection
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
  have hdep : (Choreo.shiftEvalCtx 0 1 ctx).depth = 0 := by
    rw [Choreo.EvalCtx.depth_eq_boundVariables_length, hbvs]; rfl
  have hStps : Choreo.Steppable r (retTy :: Γ) (Choreo.shiftEvalCtx 0 1 ctx) := by
    simpa using Choreo.Steppable.shift [retTy] Γ ctx [] (by simpa using hStp)
  -- the projected context of the shifted context is the shifted projected context
  obtain ⟨netCtx', -, hAll⟩ :=
    lem_proj_evalCtx (projCEffSigs F) D_n hWFDn hΓ' hTs (Choreo.Steppable.toA_of_bv_nil hbvs hStps) hPRs
  have hrEff : r ∈ Choreo.pnEff h.eff := by simpa [Choreo.pnEff] using hps
  have hNet' : netCtx' = Network.shiftEvalCtx 0 1 netCtx := by
    obtain ⟨nf, hnf, hIn, -⟩ := hAll _ _ _ _ _ hTs hPRs
    rw [hbvs, List.nil_append] at hnf hIn
    rw [hdep, Network.shiftProc_zero, Network.shiftProc_evalCtx_fill] at hIn
    have hEq := hIn (by simp [Choreo.shiftChoreo, pnChoreo, hrEff])
    cases hnf with
    | raise_in _ _ e'' _ w'' _ _ =>
        simp only [Network.shiftProc] at hEq
        exact (Network.EvalCtx.fill_raise_inj _ _ hEq).1.symm
    | raise_bot _ _ _ hnone _ =>
        exfalso
        rw [projEffect_eq_none_iff] at hnone
        have hsome : (h.eff.params.findIdx? (· == r)).isSome = true := by
          rw [List.findIdx?_isSome, List.any_eq_true]; exact ⟨r, hps, by simp⟩
        rw [hnone] at hsome; simp at hsome
  subst hNet'
  -- the continuation's handled term `(shift ctx)[x]`: typed, and projected
  obtain ⟨_, _, _, _, -, -, -, -, hBody⟩ := Choreo.lem_inv_lam hk
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hXcT⟩ :=
    Choreo.lem_inv_handle hWFF hWFD hΓ' hBody
  have hVar : ∃ Qv, ProjChoreo F D hWFF hWFD r (retTy :: Γ) (.val (.var 0)) Qv := by
    by_cases hp : r ∈ pnTy retTy
    · exact ⟨_, .val _ _ _ (.var_in _ 0 rfl hp)⟩
    · exact ⟨_, .val _ _ _ (.var_bot _ 0 rfl hp)⟩
  obtain ⟨Qv, hQv⟩ := hVar
  have hpnVar : pnChoreo (retTy :: Γ) (.val (.var 0))
      ⊆ pnChoreo (retTy :: Γ) (Choreo.shiftChoreo 0 1 (.raise h.eff v)) := by
    simp only [pnChoreo, pnVal, List.getElem?_cons_zero, Choreo.shiftChoreo]
    exact hPnRet.trans (by simp [Choreo.pnEff])
  obtain ⟨⟨Pc, hPc⟩, -⟩ := proj_evalCtx_congr (Choreo.shiftEvalCtx 0 1 ctx) hΓ' hTs hPRs
    (by rw [hbvs, List.nil_append]; exact hQv) (by rw [hbvs, List.nil_append]; exact hpnVar)
  obtain ⟨nfV, hnfV, hInV, hOutV⟩ := hAll _ _ _ _ _ hXcT hPc
  rw [hbvs, List.nil_append] at hnfV hInV hOutV
  rw [hdep, Network.shiftProc_zero] at hInV hOutV
  -- …and the continuation's projection
  have hhs := ProjHandlerInScope.shift (Γ := Γ) [retTy] [] (by simpa using hh)
  simp only [List.nil_append, List.length_nil, List.length_singleton] at hhs
  have hB : ProjChoreo F D hWFF hWFD r (retTy :: Γ)
      (.handle ((Choreo.shiftEvalCtx 0 1 ctx).fill (.val (.var 0))) (Choreo.shiftCHandler 0 1 h))
      (.handle Pc (Network.shiftHandler 0 1 nh)) :=
    .handle_in _ _ _ _ _ (by rw [Choreo.shiftCHandler_eff]; exact hps) hPc hhs
  have hpB : r ∈ pnTy retTy ∨ r ∈ pnChoreo (retTy :: Γ)
      (.handle ((Choreo.shiftEvalCtx 0 1 ctx).fill (.val (.var 0)))
        (Choreo.shiftCHandler 0 1 h)) := by
    right
    have hsh := Choreo.pnCHandler_shift [retTy] Γ h []
    simp only [List.nil_append, List.length_nil, List.length_singleton,
      List.singleton_append] at hsh
    simp only [pnChoreo, Finset.mem_union, hsh]
    exact Or.inr (Choreo.pnEff_sub_pnCHandler Γ h hrEff)
  refine ⟨_, .lam_in _ _ _ _ hpB hB, ?_⟩
  rw [← hAnnot]
  by_cases hrT : r ∈ pnTy retTy
  · -- the variable survives: the two continuations coincide
    have hnf0 : nfV = .val (.var 0) :=
      ProjChoreo.inj_eq hnfV (.val _ _ _ (.var_in _ 0 rfl hrT))
    subst hnf0
    rw [← hInV (by simpa [pnChoreo, pnVal] using hrT)]
    exact RedStarAt.rfl' _
  · -- the variable is `⊥` at `r`: `botVar`, then the frames around it collapse
    have hnf0 : nfV = .val .bot :=
      ProjChoreo.inj_eq hnfV (.val _ _ _ (.var_bot _ 0 rfl hrT))
    subst hnf0
    have hSil := hOutV (by simpa [pnChoreo, pnVal] using hrT)
    rw [projTy_bot_of_not_mem hrT]
    refine RedStarAt.lam_of hWFFn hWFDn .bot (fun Γn τ ē hX => ?_)
    have hE : ∀ X : Proc, Proc.handle ((Network.shiftEvalCtx 0 1 netCtx).fill X)
        (Network.shiftHandler 0 1 nh)
        = Network.EvalCtx.fill (Network.shiftEvalCtx 0 1 netCtx ++
            [.handle (Network.shiftHandler 0 1 nh)]) X := by
      intro X; rw [Network.EvalCtx.fill_snoc]; rfl
    rw [hE] at hX ⊢
    have h1 := prophecy_of_rootRed_under hWFFn hWFDn _ hX
      (fun ē' => .botVar (Γ := Network.Ty.bot :: Γn) (ē := ē') 0 rfl)
    have h1ty := preservation_prophecy _ _ hWFFn hWFDn h1
    rw [← hE] at h1ty
    have h2 := prophecy_of_silentSteps hWFFn hWFDn h1ty
      (ProcSilentSteps.frame_cong (.handle (Network.shiftHandler 0 1 nh)) hSil)
    simp only [Network.Frame.fill] at h2
    rw [hE] at h2
    exact .trans _ _ _ h1 h2


/-- (handle)  `handle ℰ[raise_{F(p̄)} V] with H ↦ H.eff[x := V, k := cont]`.

* In scope (`r ∈ p̄`): the projected handler catches the projected raise for real
  (`pHandle`).  The network's continuation `K` then `⇝*`-reaches the projection of
  `cont` (`proj_handle_cont_in`, where `botVar` is needed), and the two substitutions
  are matched by `proj_choreo_subst_red`.
* Out of scope: the handled body only mentions `p̄`, so its projection is `⊥`; the
  `fix` projection unrolls and is pruned to the effect clause at `x := ⊥` with the
  dummy continuation, which is exactly `⟦cont⟧_r`.

Pinned indices: substituting the continuation into a chain needs its binder's type,
which `RedStarAt` cannot recover. -/
theorem proj_handle_redex (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    {sig : Choreo.CEffSig} {ctx : Choreo.EvalCtx} {h : Choreo.CHandler} {v : Choreo.Val}
    {T : Choreo.Ty} {ē : List Effect} {r : PName} {Q Q' : Proc}
    (hT : Choreo.TypedC F D Θ Γ (.handle (ctx.fill (.raise h.eff v)) h) T ē)
    (hStep : Choreo.SteppableAll h.eff.params Γ ctx) (hSig : sig ∈ F)
    (hName : sig.name = h.eff.name) (hNB : h.eff ∉ ctx.boundHandlers)
    (hr : r ∈ pnChoreo Γ (.handle (ctx.fill (.raise h.eff v)) h))
    (hQ : ProjChoreo F D hWFF hWFD r Γ (.handle (ctx.fill (.raise h.eff v)) h) Q)
    (hQ' : ProjChoreo F D hWFF hWFD r Γ
      (Choreo.substChoreo 0
        (.lam (Choreo.substPNamesTy sig.params h.eff.params sig.retType)
          (.handle ((Choreo.shiftEvalCtx 0 1 ctx).fill (.val (.var ctx.boundVariables.length)))
            (Choreo.shiftCHandler 0 1 h)))
        (Choreo.substChoreo 1 v h.effBody)) Q') :
    (r ∈ h.eff.params.toFinset → ∃ X, Network.ProcRed (projCEffSigs F) D_n Q .silent X ∧
        ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r)
          (projTy T r) (projEffRow ē r) X Q') ∧
    (r ∉ h.eff.params.toFinset →
        ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r)
          (projTy T r) (projEffRow ē r) Q Q') := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  have hQty := proj_type_preservation F D hWFF hWFD hΓ D_n hDn hT r Q hQ
  obtain ⟨t0, ē₀, qs, rs, sig0, hSubT, hSubE, hNdx, hNdr, hNdk, hSig0, hName0, hSigPs, hLen,
    hNodup, hT1, hTk, hIn, hTkPn, hEff, hRet, hm⟩ := Choreo.lem_inv_handle hWFF hWFD hΓ hT
  obtain ⟨rfl, hk, hv⟩ := Choreo.lem_handle_continuation_typed (Θ := Θ) hWFF hWFD hΓ hSig0
    hName0 hSigPs hLen hNodup hT1 hTk hIn hTkPn hEff hRet hm hSig hName hStep
  subst hSigPs
  obtain ⟨Θ', τ', ē', hCtx, -, -⟩ := Choreo.lem_effectsToContexts hWFF hWFD hΓ hm
  have hbv : ctx.boundVariables = [] :=
    Choreo.lem_steppable_ctx_empty_binders F D hWFF hWFD h.eff.params Θ' Γ ctx _ _ _ _ hCtx hStep
  have hdep : ctx.depth = 0 := by rw [Choreo.EvalCtx.depth_eq_boundVariables_length, hbv]; rfl
  simp only [hbv, List.length_nil] at hk hQ'
  set retTy := Choreo.substPNamesTy sig.params h.eff.params sig.retType with hretTy
  set cont : Choreo.Val := .lam retTy
    (.handle ((Choreo.shiftEvalCtx 0 1 ctx).fill (.val (.var 0))) (Choreo.shiftCHandler 0 1 h))
    with hcont
  have hNdRet : Choreo.TyEffNodup retTy := by rw [hTk] at hNdk; exact hNdk.2.1
  have hNdt0 : Choreo.TyEffNodup t0 := by rw [hTk] at hNdk; exact hNdk.2.2
  have hWFsig := hWFF.2 sig hSig
  have hPnRet : pnTy retTy ⊆ h.eff.params.toFinset := by
    rw [hretTy, Choreo.lem_pnTy_substPNames]
    intro x hx
    simp only [Finset.mem_image] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    exact List.mem_toFinset.mpr (Choreo.lem_procsub_in_p _ _ q
      (List.mem_toFinset.mp (hWFsig.2.2.1 hq)) hLen)
  have hPnArg : pnTy h.effVarTy ⊆ h.eff.params.toFinset := by
    rw [hT1, Choreo.lem_pnTy_substPNames]
    intro x hx
    simp only [Finset.mem_image] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    exact List.mem_toFinset.mpr (Choreo.lem_procsub_in_p _ _ q
      (List.mem_toFinset.mp (hWFsig.2.1 hq)) hLen)
  have hPnBody : pnChoreo Γ (ctx.fill (.raise h.eff v)) ⊆ h.eff.params.toFinset :=
    (Choreo.lem_pn_in_pctx hWFF hWFD hm).1
  have hΓ3 : ∀ x ∈ h.contVarTy :: h.effVarTy :: Γ, Choreo.TyEffNodup x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hNdk
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hNdx
    · exact hΓ x hx
  -- the common tail: `⟦M⟧[x := w]` then `[k := ⟦cont⟧]`, each `⇝*` the real projection
  have tail : ∀ {w kval : Network.Val} {E : Proc}, ProjVal F D hWFF hWFD r Γ v w →
      ProjVal F D hWFF hWFD r Γ cont kval →
      ProjChoreo F D hWFF hWFD r (h.contVarTy :: h.effVarTy :: Γ) h.effBody E →
      ∃ Q1, RedStarAt (projCEffSigs F) D_n (Θ \ {r}) (Network.substProc 1 w E) Q1 ∧
        RedStarAt (projCEffSigs F) D_n (Θ \ {r}) (Network.substProc 0 kval Q1) Q' := by
    intro w kval E hw hkv hE
    obtain ⟨Q1, hQ1, -⟩ := proj_choreo_subst_total F D hWFF hWFD Θ Γ h.effVarTy v r hv w hw
      [h.contVarTy] h.effBody E (by simpa using hE)
    simp only [List.singleton_append, List.length_singleton] at hQ1
    refine ⟨Q1, ?_, ?_⟩
    · simpa using (proj_choreo_subst_red (Θ := Θ \ {r}) F D hWFF hWFD hWFFn hWFDn Θ Γ
        h.effVarTy v r hv w hw [h.contVarTy] h.effBody E (by simpa using hE) Q1
        (by simpa using hQ1)).1
    · simpa using (proj_choreo_subst_red (Θ := Θ \ {r}) F D hWFF hWFD hWFFn hWFDn Θ Γ
        h.contVarTy cont r hk kval hkv [] (Choreo.substChoreo 1 v h.effBody) Q1
        (by simpa using hQ1) Q' (by simpa using hQ')).1
  have hkT := fun kval (hkv : ProjVal F D hWFF hWFD r Γ cont kval) =>
    proj_type_preservation F D hWFF hWFD hΓ D_n hDn hk r _ (.val _ _ _ hkv)
  cases hQ with
  | handle_bot _ _ _ _ hpn => exact absurd hr hpn
  | handle_handler _ _ _ PR fixProc hps hpn hPR hh =>
      refine ⟨fun hin => absurd (List.mem_toFinset.mp hin) hps, fun _ => ?_⟩
      -- the handled body projects away
      have hrB : r ∉ pnChoreo Γ (ctx.fill (.raise h.eff v)) :=
        fun hx => hps (List.mem_toFinset.mp (hPnBody hx))
      have hPR0 : PR = .val .bot := (lem_proj_bot hPR).mpr hrB
      subst hPR0
      have hrV : r ∉ pnVal Γ v := fun hx => hrB ((Choreo.evalCtx_fill_pn Γ ctx _).2.2
        (by rw [hbv, List.nil_append]; simp [pnChoreo, hx]))
      have hw := lem_proj_bot_val_typed hv hWFF hWFD hΓ hrV
      obtain ⟨bodyEff, -, hE, -, -, hChain⟩ :=
        outScope_handler_chain (Θn := Θ \ {r}) hDn hWFFn hh .bot
      -- the dummy continuation is `⟦cont⟧_r`
      have hrH : r ∈ Choreo.pnCHandler Γ h := by
        simp only [Finset.mem_union] at hpn; tauto
      have hΓ' : ∀ x ∈ retTy :: Γ, Choreo.TyEffNodup x := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exacts [hNdRet, hΓ x hx]
      obtain ⟨_, _, _, _, -, -, -, -, hBody⟩ := Choreo.lem_inv_lam hk
      obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hXcT⟩ :=
        Choreo.lem_inv_handle hWFF hWFD hΓ' hBody
      have hXc : ProjChoreo F D hWFF hWFD r (retTy :: Γ)
          ((Choreo.shiftEvalCtx 0 1 ctx).fill (.val (.var 0))) (.val .bot) := by
        refine lem_proj_bot_typed hXcT hWFF hWFD hΓ' (fun hx => hps ?_)
        have := (Choreo.lem_pn_in_pctx hWFF hWFD hXcT).1 hx
        rw [Choreo.shiftCHandler_eff] at this
        exact List.mem_toFinset.mp this
      have hhs := ProjHandlerOutOfScope.shift (Γ := Γ) [retTy] [] (by simpa using hh)
      simp only [List.nil_append, List.length_nil, List.length_singleton] at hhs
      have hsh := Choreo.pnCHandler_shift [retTy] Γ h []
      simp only [List.nil_append, List.length_nil, List.length_singleton,
        List.singleton_append] at hsh
      have hB : ProjChoreo F D hWFF hWFD r (retTy :: Γ)
          (.handle ((Choreo.shiftEvalCtx 0 1 ctx).fill (.val (.var 0)))
            (Choreo.shiftCHandler 0 1 h))
          (.app (.val (Network.shiftVal 0 1 fixProc)) (.val .bot)) :=
        .handle_handler _ _ _ _ _ (by rw [Choreo.shiftCHandler_eff]; exact hps)
          (by simp only [Finset.mem_union, hsh]; exact Or.inr hrH) hXc hhs
      have hkv : ProjVal F D hWFF hWFD r Γ cont
          (outScopeKont (projTy h.effVarTy r) fixProc) := by
        have hb1 : projTy h.effVarTy r = .bot :=
          projTy_bot_of_not_mem (fun hx => hps (List.mem_toFinset.mp (hPnArg hx)))
        have hb2 : projTy retTy r = .bot :=
          projTy_bot_of_not_mem (fun hx => hps (List.mem_toFinset.mp (hPnRet hx)))
        have := ProjVal.lam_in _ retTy _ _ (Or.inr (by
          simp only [pnChoreo, Finset.mem_union, hsh]; exact Or.inr hrH)) hB
        rw [hb2] at this
        rw [hb1]; exact this
      obtain ⟨Q1, hZ, hK⟩ := tail hw hkv hE
      -- type the effect clause at `x := ⊥` and the continuation
      have hEty := proj_type_preservation F D hWFF hWFD hΓ3 D_n hDn hEff r bodyEff hE
      have hEty' := Network.lem_pctx_extend _ _ _ (Θ \ {r}) _ _ _ _ hEty
        (Finset.sdiff_subset_sdiff hTkPn (Finset.Subset.refl _))
      simp only [projCtx, List.map_cons,
        projTy_bot_of_not_mem (fun hx => hps (List.mem_toFinset.mp (hPnArg hx)))] at hEty'
      have hZty := Network.lem_varSub_proc_generalized _ _ _ [projTy h.contVarTy r]
        (projCtx Γ r) bodyEff .bot _ .bot _ [] (by simpa [projCtx] using hEty')
        (TypedN.bot _ _)
      simp only [List.singleton_append, List.length_singleton] at hZty
      have hKty := hkT _ hkv
      have c2 := prophecy_sub_star (Γ₁ := []) hWFDn hKty
        (by simpa [projCtx] using hZ _ _ _ (by simpa [projCtx] using hZty))
      simp only [List.nil_append, List.length_nil] at c2
      have hQ1ty := preservation_prophecy_star hWFFn hWFDn
        (hZ _ _ _ (by simpa [projCtx] using hZty)) (by simpa [projCtx] using hZty)
      have c3 := hK _ _ _ (Network.lem_varSub_proc _ _ _ _ _ _ _ _ _ hQ1ty hKty)
      have hNdT := (Choreo.lem_well_typed_TyEffNodup_EffRowNodup hWFF hWFD hT hΓ).1
      have c23 := ProphecyProcRedStar.sub hWFFn hWFDn (lem_projTy_TySub Θ r hSubT hNdt0 hNdT)
        (lem_projEffRow_sub Θ r hSubE hSubE.2.2) (c2.append c3)
      exact (hChain _ _ _ hQty).append c23
  | handle_in _ _ _ PR nh hps hPR hh =>
      refine ⟨fun _ => ?_, fun hn => absurd (List.mem_toFinset.mpr hps) hn⟩
      -- `r` is steppable in `ctx`, so the handled body projects to `ℰ[raise …]`
      have hStp := Choreo.Steppable.toA_of_bv_nil hbv (hStep r hps)
      obtain ⟨netCtx, hbh, hAll⟩ := lem_proj_evalCtx (projCEffSigs F) D_n hWFDn hΓ hm hStp hPR
      obtain ⟨nf, hnf, hInn, -⟩ := hAll _ _ _ _ _ hm hPR
      rw [hbv, List.nil_append] at hnf hInn
      rw [hdep, Network.shiftProc_zero] at hInn
      have hrEff : r ∈ Choreo.pnEff h.eff := by simpa [Choreo.pnEff] using hps
      have hPReq := hInn (by simp [pnChoreo, hrEff])
      subst hPReq
      obtain ⟨eff', bodyEff, bodyRet, hEff', rfl, hE, -⟩ := ProjHandlerInScope.inv hh
      cases hnf with
      | raise_bot _ _ _ hnone _ => rw [hEff'] at hnone; cases hnone
      | raise_in _ _ e' _ w hproj hw =>
      obtain rfl : e' = eff' := Option.some.inj (hproj.symm.trans hEff')
      -- the network signature the projected raise is caught at
      obtain ⟨i, hi, he'⟩ := projEffect_eq_some_iff.mp hEff'
      obtain ⟨hilt, hir, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
      have hlt : i < sig.params.length := hLen ▸ hilt
      have hSigN := projCEffSigAt_mem_projCEffSigs hSig i hlt
      have hNameN : (projCEffSigAt sig i).name = e'.name := by
        rw [he']; simp [projCEffSigAt, hName]
      have hbh' : e' ∉ netCtx.boundHandlers := by
        rw [hbh]; intro hmem
        obtain ⟨e'', he'', hproj''⟩ := mem_projEffRow_iff.mp hmem
        exact hNB (projEffect_injective hproj'' hEff' ▸ he'')
      set nh : Network.Handler := .mk e' (projTy h.effVarTy r) (projTy h.contVarTy r) bodyEff
        (projTy h.retVarTy r) bodyRet with hnh
      have hRed := Network.ProcRed.pHandle (F := projCEffSigs F) (D := D_n) netCtx nh w
        (projCEffSigAt sig i) hbh' hSigN hNameN
      obtain ⟨τ0, ē0, hSub0, hESub0, hZty, hKty⟩ := Network.lem_pHandle_typed (projCEffSigs F)
        D_n hWFFn hWFDn (Θ \ {r}) (projCtx Γ r) netCtx nh w (projCEffSigAt sig i)
        (projTy T r) (projEffRow ē r) hQty hbh' hSigN hNameN
      -- the network continuation's annotation is the projected resumed type
      have hAnnot : projTy retTy r = Network.substPNamesTy (projCEffSigAt sig i).params
          nh.eff.params (projCEffSigAt sig i).retType := by
        simp only [projCEffSigAt, hnh, Network.Handler.eff]
        rw [he']
        have hq0 : sig.params[i]? = some (sig.params.getD i "") := by
          simp [List.getD_eq_getElem?_getD, hlt]
        have hr' : h.eff.params[i]? = some r := by
          rw [List.getElem?_eq_getElem hilt]; simpa using hir
        exact lem_projTy_substPNames hWFsig.1 hNodup hLen hq0 hr' hWFsig.2.2.1 hWFsig.2.2.2.2
      obtain ⟨kval, hkv, hKred⟩ := proj_handle_cont_in (Θn := Θ \ {r}) hΓ hDn hWFFn hbv hm hk
        hPnRet hNdRet hStp.toSteppable hps hPR hh hAnnot
      obtain ⟨Q1, hZ, hK⟩ := tail hw hkv hE
      -- the three stages at the handler's own indices, then widened
      have hZ' := hZ _ _ _ (by simpa [projCtx] using hZty)
      have c1 := prophecy_sub_star (Γ₁ := []) hWFDn hKty (by simpa [projCtx] using hZ')
      simp only [List.nil_append, List.length_nil] at c1
      have hQ1ty := preservation_prophecy_star hWFFn hWFDn hZ' (by simpa [projCtx] using hZty)
      have c2 := sub_prophecy_star (Γ₁ := []) hWFFn hWFDn hKty (hKred _ _ _ hKty)
        (by simpa [projCtx] using hQ1ty)
      simp only [List.nil_append, List.length_nil] at c2
      have c3 := hK _ _ _ (Network.lem_varSub_proc _ _ _ _ _ _ _ _ _
        (by simpa [projCtx] using hQ1ty) (hkT _ hkv))
      exact ⟨_, hRed, ProphecyProcRedStar.sub hWFFn hWFDn hSub0 hESub0
        ((c1.append c2).append c3)⟩


/-- The two ways a `let` projects. -/
theorem proj_letIn_shape {Γ : Choreo.TyCtx} {r : PName} {T : Choreo.Ty} {M1 M2 : Choreo}
    {P : Proc} (h : ProjChoreo F D hWFF hWFD r Γ (.letIn T M1 M2) P) :
    (∃ P1 P2, P = .app (.val (.lam (projTy T r) P2)) P1 ∧
        ProjChoreo F D hWFF hWFD r Γ M1 P1 ∧
        ProjChoreo F D hWFF hWFD r (T :: Γ) M2 P2 ∧
        (r ∈ pnTy T ∨ r ∈ pnChoreo Γ M1)) ∨
      (¬(r ∈ pnTy T ∨ r ∈ pnChoreo Γ M1) ∧
        ProjChoreo F D hWFF hWFD r (T :: Γ) M2 (Network.shiftProc 0 1 P)) := by
  cases h with
  | letIn_in _ _ _ _ P1 P2 hp h1 h2 => exact Or.inl ⟨P1, P2, rfl, h1, h2, hp⟩
  | letIn_obs _ _ _ _ P2 hp h2 => exact Or.inr ⟨hp, h2⟩

/-- A `retEarly` step whose result `let` is tight at the absent participants: its
return annotation mentions none of them.  The rule no longer requires this (branch
`global-tight`: the choreography after a step is re-tightened instead); the
step-by-step `projection_completeness` still needs it, and every handler-free step
satisfies it vacuously. -/
def RetTightHole (Γ : Choreo.TyCtx) (m : Choreo) (lbl : Choreo.CLabel) (m' : Choreo) : Prop :=
  ∀ (h : Choreo.CHandler) (m0 : Choreo), m = .handle m0 h → m' = .letIn h.retVarTy m0 h.retBody →
    ¬ (h.eff.params.toFinset ⊆ pnChoreo Γ m0) →
    lbl = .parts (h.eff.params.toFinset \ pnChoreo Γ m0) →
    ∀ s ∈ h.eff.params, s ∉ pnChoreo Γ m0 → s ∉ pnTy h.retVarTy

/-- `RetTightHole` at every decomposition of a step. -/
def StepRetTight (M M' : Choreo) : Prop :=
  ∀ (ctx : Choreo.EvalCtx) (m m' : Choreo) (lbl : Choreo.CLabel), M = ctx.fill m → M' = ctx.fill m' →
    RetTightHole (ctx.boundVariables ++ []) m lbl m'

/-- (return-early)  `handle_p̄ M with H ↦^{p̄ \ pn(M)} let x = M in H.retBody`.

* a participant with no part in the body has `handle ⊥ with ⟦H⟧`, which `pReturn`s
  to exactly the projection of the `let` (the annotation is tight, so the `let` is
  projected as an observer's);
* a participant *in* the body keeps its `handle`, and reaches the projection of the
  `let` — `(λ x. ⟦H.retBody⟧) ⟦M⟧` — by the `handleRet` prophecy rule, whose side
  condition is the choreography's own "the body cannot raise `H.eff`";
* a participant outside `p̄` sees the out-of-scope handler `fix …`, which unrolls and
  prunes to the return clause (`outScope_handler_chain`). -/
theorem proj_retEarly_redex (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    {T : Choreo.Ty} {ē : List Effect} {r : PName} {h : Choreo.CHandler} {m : Choreo}
    {Q Q' : Proc}
    (hT : Choreo.TypedC F D Θ Γ (.handle m h) T ē)
    (hCond : ¬ (h.eff.params.toFinset ⊆ pnChoreo Γ m))
    (hTight : ∀ s ∈ h.eff.params, s ∉ pnChoreo Γ m → s ∉ pnTy h.retVarTy)
    (hQ : ProjChoreo F D hWFF hWFD r Γ (.handle m h) Q)
    (hQ' : ProjChoreo F D hWFF hWFD r Γ (.letIn h.retVarTy m h.retBody) Q') :
    (r ∈ h.eff.params.toFinset \ pnChoreo Γ m →
        ∃ X, Network.ProcRed (projCEffSigs F) D_n Q .silent X ∧
          ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r)
            (projTy T r) (projEffRow ē r) X Q') ∧
    (r ∉ h.eff.params.toFinset \ pnChoreo Γ m →
        ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r)
          (projTy T r) (projEffRow ē r) Q Q') := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  have hQty := proj_type_preservation F D hWFF hWFD hΓ D_n hDn hT r Q hQ
  obtain ⟨t0, ē0, qs, rs, sig, hSubT, hSubE, hNdTx, hNdTr, hNdTk, hSigMem, hSigName, hSigPs,
    hLen, hNodup, hTx, hTk, hIn, hTkPn, hEffB, hRetB, hBody⟩ :=
    Choreo.lem_inv_handle hWFF hWFD hΓ hT
  have hmPn := Choreo.lem_pn_in_pctx hWFF hWFD hBody
  have hΘsub : h.eff.params.toFinset ⊆ Θ := Finset.Subset.trans hIn hTkPn
  -- the handler is inert, so the body types without `h.eff`
  have hNeq : pnChoreo Γ m ≠ h.eff.params.toFinset := fun heq => hCond (heq ▸ Finset.Subset.refl _)
  have hErased := Choreo.lem_effectErase_row hWFF hWFD hΓ hBody ⟨hmPn.1, hNeq⟩
  cases hQ with
  | handle_in _ _ _ PM nh hps hM hh =>
      obtain ⟨eff', bodyEff, bodyRet, hEff', rfl, hEb, hRb⟩ := ProjHandlerInScope.inv hh
      by_cases hrm : r ∈ pnChoreo Γ m
      · -- `r` has a part in the body: it keeps the handler, and the `handleRet`
        -- prophecy rule takes it to the projection of the `let`
        refine ⟨fun hact => absurd hrm (by simpa using (Finset.mem_sdiff.mp hact).2), fun _ => ?_⟩
        rcases proj_letIn_shape hQ' with ⟨P1, P2, rfl, h1, h2, hp⟩ | ⟨hp, h2⟩
        · rw [ProjChoreo.inj_eq h1 hM, ProjChoreo.inj_eq h2 hRb]
          have hside : ∃ ē'' : List Effect, ē'' ⊆ projEffRow ē r ∧
              (Network.Handler.mk eff' (projTy h.effVarTy r) (projTy h.contVarTy r)
                bodyEff (projTy h.retVarTy r) bodyRet).eff ∉ ē'' ∧
              Network.TypedN (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r) PM
                (Network.Handler.mk eff' (projTy h.effVarTy r) (projTy h.contVarTy r)
                  bodyEff (projTy h.retVarTy r) bodyRet).retVarTy ē'' := by
            refine ⟨projEffRow (Choreo.eraseEffRow h.eff (h.eff :: ē0)) r, ?_, ?_, ?_⟩
            · -- the erased row is below the ambient one
              intro x hx
              obtain ⟨e, he, hpe⟩ := mem_projEffRow_iff.mp hx
              refine mem_projEffRow_iff.mpr ⟨e, ?_, hpe⟩
              have : e ∈ ē0 := by
                have h1 := (List.mem_filter.mp he).1
                refine (List.mem_cons.mp h1).resolve_left ?_
                have := (List.mem_filter.mp he).2; simpa using this
              exact hSubE.2.1 this
            · -- distinct choreography effects project to distinct local ones
              intro hmem
              obtain ⟨e, he, hpe⟩ := mem_projEffRow_iff.mp hmem
              have hne : e ≠ h.eff := by
                have := (List.mem_filter.mp he).2; simpa using this
              exact hne (projEffect_injective hpe hEff')
            · -- the body, typed without the handled effect, projects at `r`
              have := proj_type_preservation F D hWFF hWFD hΓ D_n hDn hErased r PM hM
              exact Network.lem_pctx_extend _ _ _ _ _ _ _ _ this
                (Finset.sdiff_subset_sdiff hΘsub (Finset.Subset.refl _))
          exact .trans _ _ _ (.step _ _ .hole _ _ (.hole _ _ _)
            (by simpa [DegenerateCtx.tyCtx] using hQty)
            (Prophecy.ProphecyRed.handleRet PM _ hside)) (.refl _)
        · exact absurd (Or.inr hrm) hp
      · -- `r` is a handler participant with no part in the body: it returns now
        have hrTy : r ∉ pnTy h.retVarTy := hTight r (by simpa using hps) hrm
        obtain ⟨rfl⟩ := (lem_proj_bot hM).mpr hrm
        rcases proj_letIn_shape hQ' with ⟨P1, P2, rfl, h1, h2, hp⟩ | ⟨hp, h2⟩
        · exact absurd hp (by simp [hrTy, hrm])
        · have hRetEq : bodyRet = Network.shiftProc 0 1 Q' := ProjChoreo.inj_eq hRb h2
          refine ⟨fun _ => ⟨_, Network.ProcRed.pReturn _ _, ?_⟩, fun hno => ?_⟩
          · simp only [Network.Handler.retBody, hRetEq, Network.lem_subst_shift_cancel]
            exact .refl _
          · exact absurd (Finset.mem_sdiff.mpr ⟨by simpa using hps, hrm⟩) hno
  | handle_handler _ _ _ PM fixProc hps hpn hM hh =>
      -- out of scope: the `fix` unrolls and prunes to the return clause
      have hrm : r ∉ pnChoreo Γ m := fun hc => hps (by
        simpa using List.mem_toFinset.mp (hmPn.1 hc))
      have hrTy : r ∉ pnTy h.retVarTy := fun hc => hps (by
        simpa using List.mem_toFinset.mp (hmPn.2.1 hc))
      obtain ⟨rfl⟩ := (lem_proj_bot hM).mpr hrm
      refine ⟨fun hact => absurd (by simpa using (Finset.mem_sdiff.mp hact).1) hps, fun _ => ?_⟩
      rcases proj_letIn_shape hQ' with ⟨P1, P2, rfl, h1, h2, hp⟩ | ⟨hp, h2⟩
      · exact absurd hp (by simp [hrTy, hrm])
      · obtain ⟨bodyEff, bodyRet, hEb, hRb, hChain, -⟩ :=
          outScope_handler_chain (D_n := D_n) (Θn := Θ \ {r}) hDn hWFFn hh .bot
        have hRetEq : bodyRet = Network.shiftProc 0 1 Q' := ProjChoreo.inj_eq hRb h2
        have hch := hChain (projCtx Γ r) (projTy T r) (projEffRow ē r)
          (by simpa [DegenerateCtx.tyCtx] using hQty)
        simpa [hRetEq, Network.lem_subst_shift_cancel] using hch
  | handle_bot _ _ _ hps hpn =>
      -- `r` is nowhere in the term: both sides are `⊥`
      have hrm : r ∉ pnChoreo Γ m := fun hc => hpn (Finset.mem_union_left _ hc)
      refine ⟨fun hact => absurd (by simpa using (Finset.mem_sdiff.mp hact).1) hps, fun _ => ?_⟩
      have hbot : Q' = .val .bot := by
        refine (lem_proj_bot hQ').mpr ?_
        intro hc
        simp only [pnChoreo, Finset.mem_union] at hc
        rcases hc with (hc | hc) | hc
        · refine hpn (Finset.mem_union_right _ ?_)
          cases h
          simp only [Choreo.pnCHandler, Choreo.CHandler.retVarTy, Finset.mem_union] at hc ⊢
          tauto
        · exact hrm hc
        · refine hpn (Finset.mem_union_right _ ?_)
          cases h
          simp only [Choreo.pnCHandler, Choreo.CHandler.retBody, Choreo.CHandler.retVarTy,
            Finset.mem_union] at hc ⊢
          tauto
      rw [hbot]
      exact .refl _

/-- All `.parts` redexes at once, at the pinned indices: at a process of the label
the projection takes a real silent step and then `⇝*`-reaches the contractum's
projection; at every process the two projections are `⇝*`-related. -/
theorem proj_parts_redex (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    {m m' : Choreo} {ps : Finset PName} {T : Choreo.Ty} {ē : List Effect} {r : PName}
    {Q Q' : Proc}
    (hT : Choreo.TypedC F D Θ Γ m T ē) (hRed : ChoreoRed F D Γ m (.parts ps) m')
    (hRT : RetTightHole Γ m (.parts ps) m') (hr : r ∈ pnChoreo Γ m)
    (hQ : ProjChoreo F D hWFF hWFD r Γ m Q) (hQ' : ProjChoreo F D hWFF hWFD r Γ m' Q') :
    (r ∈ ps → ∃ X, Network.ProcStep (projCEffSigs F) D_n Q .silent X ∧
        ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r)
          (projTy T r) (projEffRow ē r) X Q') ∧
    ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r)
      (projTy T r) (projEffRow ē r) Q Q' := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  have hQty := proj_type_preservation F D hWFF hWFD hΓ D_n hDn hT r Q hQ
  -- pin a `RedStarAt`-shaped redex lemma at `Q`'s indices
  have pin : ((r ∈ ps → ∃ X, Network.ProcRed (projCEffSigs F) D_n Q .silent X ∧
        RedStarAt (projCEffSigs F) D_n (Θ \ {r}) X Q') ∧
      (r ∉ ps → RedStarAt (projCEffSigs F) D_n (Θ \ {r}) Q Q')) →
      (r ∈ ps → ∃ X, Network.ProcStep (projCEffSigs F) D_n Q .silent X ∧
        ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r)
          (projTy T r) (projEffRow ē r) X Q') ∧
      ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r)
        (projTy T r) (projEffRow ē r) Q Q' := by
    rintro ⟨hin, hout⟩
    have hstep : r ∈ ps → ∃ X, Network.ProcStep (projCEffSigs F) D_n Q .silent X ∧
        ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r)
          (projTy T r) (projEffRow ē r) X Q' := by
      intro h
      obtain ⟨X, hX, hXQ⟩ := hin h
      exact ⟨X, .step _ _ [] _ hX, hXQ _ _ _
        (Network.procRed_preservation _ _ hWFFn hWFDn _ _ _ _ _ _ hQty hX)⟩
    refine ⟨hstep, ?_⟩
    by_cases h : r ∈ ps
    · obtain ⟨X, hX, hXQ⟩ := hin h
      exact .trans _ _ _ (.step _ _ .hole _ _ (.hole _ _ _)
        (by simpa [DegenerateCtx.tyCtx] using hQty) (.compute _ _ hX))
        (hXQ _ _ _ (Network.procRed_preservation _ _ hWFFn hWFDn _ _ _ _ _ _ hQty hX))
    · exact hout h _ _ _ hQty
  cases hRed with
  | letVal ty v m0 =>
      obtain ⟨hin, hout⟩ := proj_letVal_redex hDn hWFFn hΓ hT hQ hQ'
      refine pin ⟨fun h => hin (Finset.mem_union_right _ h), fun h => ?_⟩
      by_cases hty : r ∈ pnTy ty
      · -- slack in the annotation: `r` β-reduces `(λ x. ⟦M⟧_r) ⊥`, a prophecy step
        obtain ⟨X, hX, hXQ⟩ := hin (Finset.mem_union_left _ hty)
        intro Γn τ ēn hQt
        exact .trans _ _ _ (.step _ _ .hole _ _ (.hole _ _ _)
          (by simpa [DegenerateCtx.tyCtx] using hQt) (.compute _ _ hX))
          (hXQ _ _ _ (Network.procRed_preservation _ _ hWFFn hWFDn _ _ _ _ _ _ hQt hX))
      · exact hout (by simp [hty, h])
  | ifTrue p mt me => exact pin (proj_ite_redex (b := true) hQ (by simpa using hQ'))
  | ifFalse p mt me => exact pin (proj_ite_redex (b := false) hQ (by simpa using hQ'))
  | def_ f ps qs t ē' body hD hLen hNodup => exact pin (proj_def_redex hDn hD hLen hNodup hr hQ hQ')
  | return_ h v => exact pin (proj_return_redex hDn hWFFn hΓ hT hr hQ hQ')
  | retEarly h m hCond =>
      obtain ⟨hin, hout⟩ := proj_retEarly_redex hDn hWFFn hΓ hT hCond (hRT h m rfl rfl hCond rfl) hQ hQ'
      refine ⟨fun hp => ?_, ?_⟩
      · obtain ⟨X, hX, hXQ⟩ := hin hp
        exact ⟨X, .step _ _ [] _ hX, hXQ⟩
      · by_cases hp : r ∈ h.eff.params.toFinset \ pnChoreo Γ m
        · obtain ⟨X, hX, hXQ⟩ := hin hp
          exact .trans _ _ _ (.step _ _ .hole _ _ (.hole _ _ _)
            (by simpa [DegenerateCtx.tyCtx] using hQty) (.compute _ _ hX)) hXQ
        · exact hout hp
  | handle sig ctx h v hStep hSig hName hNB =>
      obtain ⟨hin, hout⟩ := proj_handle_redex hDn hWFFn hΓ hT hStep hSig hName hNB hr hQ hQ'
      refine ⟨fun hp => ?_, ?_⟩
      · obtain ⟨X, hX, hXQ⟩ := hin hp
        exact ⟨X, .step _ _ [] _ hX, hXQ⟩
      · by_cases hp : r ∈ h.eff.params.toFinset
        · obtain ⟨X, hX, hXQ⟩ := hin hp
          exact .trans _ _ _ (.step _ _ .hole _ _ (.hole _ _ _)
            (by simpa [DegenerateCtx.tyCtx] using hQty) (.compute _ _ hX)) hXQ
        · exact hout hp

/-- (com)  `com_{p,q} (c@p) ↦ c@q`: a `send` at `p`, a `recv` at `q`; no other
process occurs in the redex, so its projection is `⊥` on both sides.  (A
projection at `p` exists only if `p ≠ q`.) -/
theorem proj_com_redex {Γ : Choreo.TyCtx} {p q r : PName} {c : Const} {Q Q' : Proc}
    (hQ : ProjChoreo F D hWFF hWFD r Γ (.app (.com p q) (.val (.const c p))) Q)
    (hQ' : ProjChoreo F D hWFF hWFD r Γ (.val (.const c q)) Q') :
    (r = p → p ≠ q ∧ Network.ProcRed (projCEffSigs F) D_n Q (.sendL q c) Q') ∧
      (r = q → Network.ProcRed (projCEffSigs F) D_n Q (.recvL p c) Q') ∧
      (r ≠ p → r ≠ q → Q = Q') := by
  cases hQ with
  | app_in _ _ _ _ _ hp h1 h2 =>
      cases h1 with
      | com_send _ _ hpq =>
          cases h2 with
          | val _ _ _ hv =>
              cases hv with
              | const_in =>
                  rw [ProjChoreo.inj_eq hQ' (.val _ _ _ (.const_bot _ q c hpq))]
                  exact ⟨fun _ => ⟨hpq, .send q c⟩, fun h => absurd h hpq, fun h => absurd rfl h⟩
              | const_bot _ _ _ h => exact absurd rfl h
      | com_recv _ _ hpq =>
          cases h2 with
          | val _ _ _ hv =>
              cases hv with
              | const_in => exact absurd rfl hpq
              | const_bot _ _ _ _ =>
                  rw [ProjChoreo.inj_eq hQ' (.val _ _ _ (.const_in _ c))]
                  exact ⟨fun h => absurd h hpq, fun _ => .recv p c, fun _ h => absurd rfl h⟩
      | com_bot _ _ _ h1 h2 =>
          simp [pnVal, pnChoreo] at hp; tauto
  | app_bot _ _ _ _ _ hp _ _ =>
      simp only [pnVal, pnChoreo, Finset.mem_insert, Finset.mem_singleton,
        not_or] at hp
      rw [ProjChoreo.inj_eq hQ' (.val _ _ _ (.const_bot _ q c hp.1.2))]
      exact ⟨fun h => absurd h hp.1.1, fun h => absurd h hp.1.2, fun _ _ => rfl⟩

/-- (select)  `select_{p,q} l M ↦ M`: `⊕` at `p`, `&` at `q`, and every other
process already projects to `⟦M⟧`. -/
theorem proj_sel_redex {Γ : Choreo.TyCtx} {p q r : PName} {l : BrLabel} {m : Choreo}
    {Q Q' : Proc}
    (hQ : ProjChoreo F D hWFF hWFD r Γ (.select p q l m) Q)
    (hQ' : ProjChoreo F D hWFF hWFD r Γ m Q') :
    (r = p → p ≠ q ∧ Network.ProcRed (projCEffSigs F) D_n Q (.selectL q l) Q') ∧
      (r = q → Network.ProcRed (projCEffSigs F) D_n Q (.offerL p l) Q') ∧
      (r ≠ p → r ≠ q → Q = Q') := by
  cases hQ with
  | select_sender _ _ _ _ PM hpq hM =>
      rw [ProjChoreo.inj_eq hQ' hM]
      exact ⟨fun _ => ⟨hpq, .choice q l PM⟩, fun h => absurd h hpq, fun h => absurd rfl h⟩
  | select_receiver _ _ _ _ PM hpq hM =>
      rw [ProjChoreo.inj_eq hQ' hM]
      exact ⟨fun h => absurd h hpq, fun _ => .offer p l _ PM (by simp), fun _ h => absurd rfl h⟩
  | select_obs _ _ _ _ _ PM hpq hpr hM =>
      rw [ProjChoreo.inj_eq hQ' hM]
      exact ⟨fun h => absurd h hpq, fun h => absurd h hpr, fun _ _ => rfl⟩

end Redex


-- ═══ Network level ═══════════════════════════════════════════════════════════

/-- A `.parts` label only names processes of the redex. -/
theorem Choreo.ChoreoRed.parts_sub_pn {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
    {Γ : Choreo.TyCtx} {m m' : Choreo} {ps : Finset PName}
    (h : ChoreoRed F D Γ m (.parts ps) m') : ps ⊆ pnChoreo Γ m := by
  cases h with
  | letVal ty v m0 => intro x hx; simp only [pnChoreo, Finset.mem_union] at hx ⊢; tauto
  | ifTrue p mt me => simp [pnChoreo]
  | ifFalse p mt me => simp [pnChoreo]
  | def_ f ps qs t ē body _ _ _ => simp [pnChoreo]
  | handle sig ctx h v _ _ _ _ =>
      intro x hx
      simp only [pnChoreo, Finset.mem_union]
      exact Or.inr (Choreo.pnEff_sub_pnCHandler Γ h (by simpa [Choreo.pnEff] using hx))
  | return_ h v =>
      intro x hx
      simp only [pnChoreo, Finset.mem_union]
      exact Or.inr (Choreo.pnEff_sub_pnCHandler Γ h (by simpa [Choreo.pnEff] using hx))
  | retEarly h m _ =>
      intro x hx
      simp only [Finset.mem_sdiff] at hx
      simp only [pnChoreo, Finset.mem_union]
      exact Or.inr (Choreo.pnEff_sub_pnCHandler Γ h (by simpa [Choreo.pnEff] using hx.1))

/-- The network label a choreography label is observed as. -/
def Choreo.CLabel.toNLabel : Choreo.CLabel → Network.NLabel
  | .norm => .silent
  | .parts _ => .silent
  | .com p q => .com p q
  | .sel p q l => .sel p q l

section NetLevel

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D} {D_n : List ProcDef}

/-- A process that does not act on the step: its projections are `⇝*`-related,
through the context if it occurs in the redex (`proj_ctx_lift_star`), and equal
otherwise (modularity). -/
theorem proj_proc_passive (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    {T : Choreo.Ty} {ē : List Effect} {ctx : Choreo.EvalCtx} {m m' : Choreo}
    {lbl : Choreo.CLabel} {r : PName} {P₁ P₂ : Proc}
    (hT : Choreo.TypedC F D Θ Γ (ctx.fill m) T ē)
    (hRed : ChoreoRed F D (ctx.boundVariables ++ Γ) m lbl m') (hOK : True)
    (hHole : r ∈ pnChoreo (ctx.boundVariables ++ Γ) m →
      ∀ {Θ' : Choreo.PCtx} {T' : Choreo.Ty} {ē' : List Effect} {Q Q' : Proc},
        (∀ t ∈ ctx.boundVariables ++ Γ, Choreo.TyEffNodup t) →
        Choreo.TypedC F D Θ' (ctx.boundVariables ++ Γ) m T' ē' →
        ProjChoreo F D hWFF hWFD r (ctx.boundVariables ++ Γ) m Q →
        ProjChoreo F D hWFF hWFD r (ctx.boundVariables ++ Γ) m' Q' →
        ProphecyProcRedStar (projCEffSigs F) D_n (Θ' \ {r})
          (projCtx (ctx.boundVariables ++ Γ) r) (projTy T' r) (projEffRow ē' r) Q Q')
    (hP₁ : ProjChoreo F D hWFF hWFD r Γ (ctx.fill m) P₁)
    (hP₂ : ProjChoreo F D hWFF hWFD r Γ (ctx.fill m') P₂) :
    ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r)
      (projTy T r) (projEffRow ē r) P₁ P₂ := by
  by_cases hrm : r ∈ pnChoreo (ctx.boundVariables ++ Γ) m
  · exact proj_ctx_lift_star hDn hWFFn ctx hΓ hT hRed hOK hrm (hHole hrm) hP₁ hP₂
  · -- `r` is not in the redex, nor (`pn` only shrinks) in the contractum
    obtain ⟨Θ', T', ē', -, hTm, hbvNd⟩ := Choreo.lem_effectsToContexts hWFF hWFD hΓ hT
    have hΓ' : ∀ t ∈ ctx.boundVariables ++ Γ, Choreo.TyEffNodup t := by
      intro t ht
      rcases List.mem_append.mp ht with h | h
      exacts [hbvNd t h, hΓ t h]
    obtain ⟨Qm, hQm⟩ := proj_evalCtx_hole ctx hΓ hT hP₁
    obtain ⟨-, hpn⟩ := proj_red_preserves hΓ' hDn.2.1 hTm hRed hQm
    rw [proj_evalCtx_modularity ctx hrm (fun h => hrm (hpn h)) hP₁ hP₂]
    exact .refl _


/-- `projection_completeness_red` for a `.parts` step, with the acting process `p` chosen
by the caller: the network step is `p`'s. -/
theorem projection_completeness_parts_at (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect}
    {ctx : Choreo.EvalCtx} {m m' : Choreo} {qs : Finset PName} {p : PName}
    {ps : Finset PName} {N₁ N₂ : Network.Network}
    (hT : Choreo.TypedC F D Θ [] (ctx.fill m) T ē)
    (hRed : ChoreoRed F D (ctx.boundVariables ++ []) m (.parts qs) m')
    (hRT : RetTightHole (ctx.boundVariables ++ []) m (.parts qs) m')
    (hp : p ∈ qs) (hStp : Choreo.SteppableA p [] ctx)
    (hN₁ : Projection F D hWFF hWFD ps (ctx.fill m) N₁)
    (hN₂ : Projection F D hWFF hWFD ps (ctx.fill m') N₂)
    (hps : pnChoreo [] (ctx.fill m) ⊆ ps) :
    ∃ P Y, N₁.lookup p = some P ∧ Network.ProcStep (projCEffSigs F) D_n P .silent Y ∧
      Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
        (fun r => (projTy T r, projEffRow ē r)) (N₁.insert p Y) N₂ := by
  have hΓ : ∀ t ∈ ([] : Choreo.TyCtx), Choreo.TyEffNodup t := by simp
  have hOK : True := trivial
  have proj₁ : ∀ {r P}, N₁.lookup r = some P → ProjChoreo F D hWFF hWFD r [] (ctx.fill m) P :=
    fun h => (hN₁.lookup_some h).2
  have proj₂ : ∀ {r P}, N₂.lookup r = some P → ProjChoreo F D hWFF hWFD r [] (ctx.fill m') P :=
    fun h => (hN₂.lookup_some h).2
  -- a process of the redex has a projection on both sides
  have lookupOf : ∀ {r}, r ∈ pnChoreo (ctx.boundVariables ++ []) m →
      ∃ P₁ P₂, N₁.lookup r = some P₁ ∧ N₂.lookup r = some P₂ := by
    intro r hr
    have hmem : r ∈ ps := hps ((Choreo.evalCtx_fill_pn [] ctx m).2.2 hr)
    obtain ⟨P₁, h1⟩ := hN₁.exists_lookup hmem
    obtain ⟨P₂, h2⟩ := hN₂.exists_lookup hmem
    exact ⟨P₁, P₂, h1, h2⟩
  -- a process that does not act
  have passive : ∀ r, (r ∈ pnChoreo (ctx.boundVariables ++ []) m →
      ∀ {Θ' : Choreo.PCtx} {T' : Choreo.Ty} {ē' : List Effect} {Q Q' : Proc},
        (∀ t ∈ ctx.boundVariables ++ [], Choreo.TyEffNodup t) →
        Choreo.TypedC F D Θ' (ctx.boundVariables ++ []) m T' ē' →
        ProjChoreo F D hWFF hWFD r (ctx.boundVariables ++ []) m Q →
        ProjChoreo F D hWFF hWFD r (ctx.boundVariables ++ []) m' Q' →
        ProphecyProcRedStar (projCEffSigs F) D_n (Θ' \ {r})
          (projCtx (ctx.boundVariables ++ []) r) (projTy T' r) (projEffRow ē' r) Q Q') →
      (N₁.lookup r = none ∧ N₂.lookup r = none) ∨
        ∃ P P', N₁.lookup r = some P ∧ N₂.lookup r = some P' ∧
          ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) [] (projTy T r) (projEffRow ē r)
            P P' := by
    intro r hHole
    cases h1 : N₁.lookup r with
    | none =>
        refine Or.inl ⟨rfl, ?_⟩
        rw [hN₂.lookup_none_iff]; exact (hN₁.lookup_none_iff r).mp h1
    | some P₁ =>
        obtain ⟨P₂, h2⟩ := hN₂.exists_lookup (hN₁.lookup_some h1).1
        exact Or.inr ⟨P₁, P₂, rfl, h2,
          proj_proc_passive hDn hWFFn hΓ hT hRed hOK hHole (proj₁ h1) (proj₂ h2)⟩

  have hpm : p ∈ pnChoreo (ctx.boundVariables ++ []) m := hRed.parts_sub_pn hp
  obtain ⟨P₁, P₂, h1, h2⟩ := lookupOf hpm
  obtain ⟨Y, hY, hYs⟩ := proj_ctx_lift_step hDn hWFFn ctx hΓ hT hRed hOK hStp hpm
    (fun {_ _ _ _ _} hΓ' hT' hQ hQ' => (proj_parts_redex hDn hWFFn hΓ' hT' hRed hRT hpm hQ hQ').1 hp)
    (proj₁ h1) (proj₂ h2)
  refine ⟨P₁, Y, h1, hY, ?_⟩
  intro r
  by_cases hrp : r = p
  · subst hrp; exact Or.inr ⟨_, _, Finmap.lookup_insert _, h2, hYs⟩
  · rw [Finmap.lookup_insert_of_ne _ hrp]
    exact passive r (fun hrm {_ _ _ _ _} hΓ' hT' hQ hQ' =>
      (proj_parts_redex hDn hWFFn hΓ' hT' hRed hRT hrm hQ hQ').2)

/-- **`thm:projection-completeness`**, for the non-`.norm` steps.  If a closed
choreography steps by a notion of reduction `lbl ≠ .norm` at the hole of `ctx`,
then its projected network takes the matching network step, after which every
process `⇝*`-reaches the projection of the result.

The processes acting on `lbl` are steppable in `ctx` (`StepOK`); for `.parts ps`
one of them — the one `ChoreoStep.tau` picks — takes the real step and the others
catch up by prophecy steps.  Every process is related at its own `Θ \ {r}`, the
context projection types it at. -/
theorem projection_completeness_red (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect}
    {ctx : Choreo.EvalCtx} {m m' : Choreo} {lbl : Choreo.CLabel}
    {ps : Finset PName} {N₁ N₂ : Network.Network}
    (hT : Choreo.TypedC F D Θ [] (ctx.fill m) T ē)
    (hRed : ChoreoRed F D (ctx.boundVariables ++ []) m lbl m')
    (hRT : RetTightHole (ctx.boundVariables ++ []) m lbl m')
    (hOKA : Choreo.StepOKA [] lbl ctx) (hNorm : lbl ≠ .norm)
    (hN₁ : Projection F D hWFF hWFD ps (ctx.fill m) N₁)
    (hN₂ : Projection F D hWFF hWFD ps (ctx.fill m') N₂)
    (hps : pnChoreo [] (ctx.fill m) ⊆ ps) :
    ∃ N', Network.NetStep (projCEffSigs F) D_n N₁ lbl.toNLabel N' ∧
      Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
        (fun r => (projTy T r, projEffRow ē r)) N' N₂ := by
  have hΓ : ∀ t ∈ ([] : Choreo.TyCtx), Choreo.TyEffNodup t := by simp
  have hOK : True := trivial
  have proj₁ : ∀ {r P}, N₁.lookup r = some P → ProjChoreo F D hWFF hWFD r [] (ctx.fill m) P :=
    fun h => (hN₁.lookup_some h).2
  have proj₂ : ∀ {r P}, N₂.lookup r = some P → ProjChoreo F D hWFF hWFD r [] (ctx.fill m') P :=
    fun h => (hN₂.lookup_some h).2
  -- a process of the redex has a projection on both sides
  have lookupOf : ∀ {r}, r ∈ pnChoreo (ctx.boundVariables ++ []) m →
      ∃ P₁ P₂, N₁.lookup r = some P₁ ∧ N₂.lookup r = some P₂ := by
    intro r hr
    have hmem : r ∈ ps := hps ((Choreo.evalCtx_fill_pn [] ctx m).2.2 hr)
    obtain ⟨P₁, h1⟩ := hN₁.exists_lookup hmem
    obtain ⟨P₂, h2⟩ := hN₂.exists_lookup hmem
    exact ⟨P₁, P₂, h1, h2⟩
  -- a process that does not act
  have passive : ∀ r, (r ∈ pnChoreo (ctx.boundVariables ++ []) m →
      ∀ {Θ' : Choreo.PCtx} {T' : Choreo.Ty} {ē' : List Effect} {Q Q' : Proc},
        (∀ t ∈ ctx.boundVariables ++ [], Choreo.TyEffNodup t) →
        Choreo.TypedC F D Θ' (ctx.boundVariables ++ []) m T' ē' →
        ProjChoreo F D hWFF hWFD r (ctx.boundVariables ++ []) m Q →
        ProjChoreo F D hWFF hWFD r (ctx.boundVariables ++ []) m' Q' →
        ProphecyProcRedStar (projCEffSigs F) D_n (Θ' \ {r})
          (projCtx (ctx.boundVariables ++ []) r) (projTy T' r) (projEffRow ē' r) Q Q') →
      (N₁.lookup r = none ∧ N₂.lookup r = none) ∨
        ∃ P P', N₁.lookup r = some P ∧ N₂.lookup r = some P' ∧
          ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) [] (projTy T r) (projEffRow ē r)
            P P' := by
    intro r hHole
    cases h1 : N₁.lookup r with
    | none =>
        refine Or.inl ⟨rfl, ?_⟩
        rw [hN₂.lookup_none_iff]; exact (hN₁.lookup_none_iff r).mp h1
    | some P₁ =>
        obtain ⟨P₂, h2⟩ := hN₂.exists_lookup (hN₁.lookup_some h1).1
        exact Or.inr ⟨P₁, P₂, rfl, h2,
          proj_proc_passive hDn hWFFn hΓ hT hRed hOK hHole (proj₁ h1) (proj₂ h2)⟩
  cases lbl with
  | norm => exact absurd rfl hNorm
  | parts qs =>
      obtain ⟨p, hp, hStp⟩ := id hOKA
      have hpm : p ∈ pnChoreo (ctx.boundVariables ++ []) m := hRed.parts_sub_pn hp
      obtain ⟨P₁, P₂, h1, h2⟩ := lookupOf hpm
      obtain ⟨Y, hY, hYs⟩ := proj_ctx_lift_step hDn hWFFn ctx hΓ hT hRed hOK hStp hpm
        (fun {_ _ _ _ _} hΓ' hT' hQ hQ' => (proj_parts_redex hDn hWFFn hΓ' hT' hRed hRT hpm hQ hQ').1 hp)
        (proj₁ h1) (proj₂ h2)
      cases hY with
      | step R R' ectx _ hR =>
          refine ⟨_, .tau p ectx R R' N₁ h1 hR, ?_⟩
          intro r
          by_cases hrp : r = p
          · subst hrp; exact Or.inr ⟨_, _, Finmap.lookup_insert _, h2, hYs⟩
          · rw [Finmap.lookup_insert_of_ne _ hrp]
            exact passive r (fun hrm {_ _ _ _ _} hΓ' hT' hQ hQ' =>
              (proj_parts_redex hDn hWFFn hΓ' hT' hRed hRT hrm hQ hQ').2)
  | com p q =>
      obtain ⟨hStpP, hStpQ⟩ := hOKA
      have hOK' : True := trivial
      have hT' := Choreo.thm_preservation_red hWFF hWFD hΓ ctx hT hRed
      cases hRed with
      | com _ _ c =>
      have hpm : p ∈ pnChoreo (ctx.boundVariables ++ []) (.app (.com p q) (.val (.const c p))) := by
        simp [pnChoreo, pnVal]
      have hqm : q ∈ pnChoreo (ctx.boundVariables ++ []) (.app (.com p q) (.val (.const c p))) := by
        simp [pnChoreo, pnVal]
      obtain ⟨P₁, P₂, h1, h2⟩ := lookupOf hpm
      obtain ⟨R₁, R₂, g1, g2⟩ := lookupOf hqm
      -- `p ≠ q`, read off `p`'s projection of the redex
      obtain ⟨Qp, hQp⟩ := proj_evalCtx_hole ctx hΓ hT (proj₁ h1)
      obtain ⟨Qp', hQp'⟩ := proj_evalCtx_hole ctx hΓ hT' (proj₂ h2)
      have hpq := ((proj_com_redex (D_n := D_n) hQp hQp').1 rfl).1
      obtain ⟨Y, hY, hYs⟩ := proj_ctx_lift_step (μ := .sendL q c) hDn hWFFn ctx hΓ hT (.com p q c)
        hOK' hStpP hpm
        (fun {_ _ _ _ _} _ _ hQ hQ' => ⟨_, .step _ _ [] _ ((proj_com_redex hQ hQ').1 rfl).2, .refl _⟩)
        (proj₁ h1) (proj₂ h2)
      obtain ⟨Z, hZ, hZs⟩ := proj_ctx_lift_step (μ := .recvL p c) hDn hWFFn ctx hΓ hT (.com p q c)
        hOK' hStpQ hqm
        (fun {_ _ _ _ _} _ _ hQ hQ' => ⟨_, .step _ _ [] _ ((proj_com_redex hQ hQ').2.1 rfl), .refl _⟩)
        (proj₁ g1) (proj₂ g2)
      cases hY with
      | step A A' c1 _ hA =>
      cases hZ with
      | step B B' c2 _ hB =>
      refine ⟨_, .com p q c1 c2 A A' B B' N₁ c h1 g1 hA hB, ?_⟩
      intro r
      by_cases hrq : r = q
      · subst hrq; exact Or.inr ⟨_, _, Finmap.lookup_insert _, g2, hZs⟩
      · rw [Finmap.lookup_insert_of_ne _ hrq]
        by_cases hrp : r = p
        · subst hrp; exact Or.inr ⟨_, _, Finmap.lookup_insert _, h2, hYs⟩
        · rw [Finmap.lookup_insert_of_ne _ hrp]
          exact passive r (fun _ {_ _ _ _ _} _ _ hQ hQ' => by
            rw [(proj_com_redex (D_n := D_n) hQ hQ').2.2 hrp hrq]; exact .refl _)
  | sel p q l =>
      obtain ⟨hStpP, hStpQ⟩ := hOKA
      have hOK' : True := trivial
      have hT' := Choreo.thm_preservation_red hWFF hWFD hΓ ctx hT hRed
      cases hRed with
      | select _ _ _ _ =>
      have hpm : p ∈ pnChoreo (ctx.boundVariables ++ []) (.select p q l m') := by
        simp [pnChoreo]
      have hqm : q ∈ pnChoreo (ctx.boundVariables ++ []) (.select p q l m') := by
        simp [pnChoreo]
      obtain ⟨P₁, P₂, h1, h2⟩ := lookupOf hpm
      obtain ⟨R₁, R₂, g1, g2⟩ := lookupOf hqm
      obtain ⟨Y, hY, hYs⟩ := proj_ctx_lift_step (μ := .selectL q l) hDn hWFFn ctx hΓ hT
        (.select p q l m') hOK' hStpP hpm
        (fun {_ _ _ _ _} _ _ hQ hQ' => ⟨_, .step _ _ [] _ ((proj_sel_redex hQ hQ').1 rfl).2, .refl _⟩)
        (proj₁ h1) (proj₂ h2)
      obtain ⟨Z, hZ, hZs⟩ := proj_ctx_lift_step (μ := .offerL p l) hDn hWFFn ctx hΓ hT
        (.select p q l m') hOK' hStpQ hqm
        (fun {_ _ _ _ _} _ _ hQ hQ' => ⟨_, .step _ _ [] _ ((proj_sel_redex hQ hQ').2.1 rfl), .refl _⟩)
        (proj₁ g1) (proj₂ g2)
      cases hY with
      | step A A' c1 _ hA =>
      cases hZ with
      | step B B' c2 _ hB =>
      refine ⟨_, .select p q c1 c2 A A' B B' N₁ l h1 g1 hA hB, ?_⟩
      -- `p ≠ q`, read off `p`'s projection of the redex
      obtain ⟨Qp, hQp⟩ := proj_evalCtx_hole ctx hΓ hT (proj₁ h1)
      obtain ⟨Qp', hQp'⟩ := proj_evalCtx_hole ctx hΓ hT' (proj₂ h2)
      have hpq := ((proj_sel_redex (D_n := D_n) hQp hQp').1 rfl).1
      intro r
      by_cases hrq : r = q
      · subst hrq; exact Or.inr ⟨_, _, Finmap.lookup_insert _, g2, hZs⟩
      · rw [Finmap.lookup_insert_of_ne _ hrq]
        by_cases hrp : r = p
        · subst hrp; exact Or.inr ⟨_, _, Finmap.lookup_insert _, h2, hYs⟩
        · rw [Finmap.lookup_insert_of_ne _ hrp]
          exact passive r (fun _ {_ _ _ _ _} _ _ hQ hQ' => by
            rw [(proj_sel_redex (D_n := D_n) hQ hQ').2.2 hrp hrq]; exact .refl _)


/-- The network label a choreography step is observed as. -/
def Choreo.EvalLabel.toNLabel : Choreo.EvalLabel → Network.NLabel
  | .tau => .silent
  | .com p q => .com p q
  | .sel p q l => .sel p q l

/-- **`thm:projection-completeness`**, for any choreography step.  A step that
is not a `.norm` step (`app`/`commute`) is matched by one network step and then
`⇝*`; a `.norm` step is matched by `⇝*` alone (`projection_normal`).  The two
cases are what the completeness half of the bisimulation needs. -/
theorem projection_completeness (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M₁ M₂ : Choreo}
    {μ : Choreo.EvalLabel} {ps : Finset PName} {N₁ N₂ : Network.Network}
    (hT : Choreo.TypedC F D Θ [] M₁ T ē) (hStep : Choreo.ChoreoStep F D [] M₁ μ M₂)
    (hN₁ : Projection F D hWFF hWFD ps M₁ N₁) (hN₂ : Projection F D hWFF hWFD ps M₂ N₂)
    (hps : pnChoreo [] M₁ ⊆ ps)
    -- the annotated view is tight at every process (see `DERIVATION_BISIM.md`)
    (hTight : ∀ r, Choreo.TightC r [] M₁) (hRT : StepRetTight M₁ M₂) :
    (∃ N', Network.NetStep (projCEffSigs F) D_n N₁ μ.toNLabel N' ∧
      Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
        (fun r => (projTy T r, projEffRow ē r)) N' N₂) ∨
    (μ = .tau ∧
      (∃ (ctx : Choreo.EvalCtx) (m m' : Choreo),
        M₁ = ctx.fill m ∧ ChoreoRed F D (ctx.boundVariables ++ []) m .norm m') ∧
      Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
        (fun r => (projTy T r, projEffRow ē r)) N₁ N₂) := by
  cases hStep with
  | tau p qs ctx m m' hRed hp hStp =>
      have tc := fun r => (Choreo.TightC.fill r ctx [] m (hTight r)).1
      exact Or.inl (projection_completeness_red hDn hWFFn hT hRed (hRT _ _ _ _ rfl rfl) ⟨p, hp, hStp.toA (tc p)⟩ (by simp)
        hN₁ hN₂ hps)
  | com p q ctx m m' hRed hSp hSq =>
      have tc := fun r => (Choreo.TightC.fill r ctx [] m (hTight r)).1
      exact Or.inl (projection_completeness_red hDn hWFFn hT hRed (hRT _ _ _ _ rfl rfl)
        ⟨hSp.toA (tc p), hSq.toA (tc q)⟩ (by simp)
        hN₁ hN₂ hps)
  | sel p q l ctx m m' hRed hSp hSq =>
      have tc := fun r => (Choreo.TightC.fill r ctx [] m (hTight r)).1
      exact Or.inl (projection_completeness_red hDn hWFFn hT hRed (hRT _ _ _ _ rfl rfl)
        ⟨hSp.toA (tc p), hSq.toA (tc q)⟩ (by simp)
        hN₁ hN₂ hps)
  | tau_norm p ctx m m' hRed =>
      refine Or.inr ⟨rfl, ⟨ctx, m, m', rfl, hRed⟩, ?_⟩
      intro r
      cases h1 : N₁.lookup r with
      | none =>
          refine Or.inl ⟨rfl, ?_⟩
          rw [hN₂.lookup_none_iff]; exact (hN₁.lookup_none_iff r).mp h1
      | some P₁ =>
          obtain ⟨P₂, h2⟩ := hN₂.exists_lookup (hN₁.lookup_some h1).1
          exact Or.inr ⟨P₁, P₂, rfl, h2, projection_normal (by simp) hT
            (.step [] ctx m m' _ hRed (.base _ _)) (hN₁.lookup_some h1).2
            (hN₂.lookup_some h2).2 hDn hWFFn⟩

end NetLevel

end Choreff

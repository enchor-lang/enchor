import Choreff.Projection.Completeness.Normal
import Choreff.Projection.Completeness.RedStarAt

/-!
# Lifting steps through contexts

`proj_ctx_lift_step`, network lookups, and substituting into prophecy chains.
-/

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

theorem Network.ProcStep.subst {F : List Network.EffSig} {D : List ProcDef}
    (hWFD : WFProcDefs F D) (i : Nat) (v : Network.Val) {P Q : Proc} {l : Network.PLabel}
    (h : Network.ProcStep F D P l Q) :
    Network.ProcStep F D (Network.substProc i v P) l (Network.substProc i v Q) := by
  cases h with
  | step R R' ctx l hRed =>
      rw [Network.substProc_evalCtx_fill, Network.substProc_evalCtx_fill]
      exact .step _ _ _ _ (Network.ProcRed.subst hWFD i v hRed)

-- ─── Lifting a real step through an evaluation context ──────────────────────

/-- The real-step counterpart of `proj_ctx_lift_star`, for the process `p` that
performs the step (so `p` is steppable in `ctx`).  If at the hole `p`'s projection
takes a real step `μ` and then `⇝*`-reaches the contractum's projection, the same
holds of the whole terms.

Since `p` is steppable, every answering context of `ctx` is dropped at `p`: a
`let` layer shifts the hole's projection under a `⊥` binder, which substituting
`⊥` undoes on both the step and the chain; a `select` layer is the identity.
Frames go through Lemma A exactly as in `proj_ctx_lift_star`. -/
theorem proj_ctx_lift_step_of_holeTyped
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
      True →  -- (was `StepOK`: only ever used for typing; see `ChoreoRed.preservation_fill`)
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
  have hWFDn := proj_wfProcDefs hWFD hDn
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
        Choreo.TypedC.decompose_fill (ctx := .frame f .nil) hWFF hWFD hΓ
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
          Network.TypedEC.fill_typed (projCEffSigs F) D_n hWFFn hWFDn _ _ [nf] _ _ _ _ hEC nN' hnN'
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
      have hOut := proj_ansCtx_out F D hWFF hWFD Γ p a hpa hP
      have hOut' := proj_ansCtx_out F D hWFF hWFD Γ p a hpa hP'
      cases a with
      | letA t m1 =>
          simp only [Choreo.AnsCtx.fill, Choreo.AnsCtx.binders, Choreo.AnsCtx.binderCount,
            Choreo.AnsCtx.pn, Finset.mem_union, not_or, List.singleton_append]
            at hT hpa hOut hOut' hRed hpm hOK' hBase hStp'
          obtain ⟨-, hNdt, -, hTN⟩ := Choreo.TypedC.inv_letIn hWFF hWFD hΓ hT
          have hΓ' : ∀ t' ∈ t :: Γ, Choreo.TyEffNodup t' := by
            intro t' ht'
            rcases List.mem_cons.mp ht' with rfl | h
            exacts [hNdt, hΓ t' h]
          obtain ⟨X, hX, hStar⟩ := ih hΓ' hTN hRed hOK' hStp' hpm hBase hOut hOut'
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
            List.nil_append, Network.shiftProc_zero] at hT hOut hOut' hRed hpm hOK' hBase hStp'
          obtain ⟨-, -, hTN⟩ := Choreo.TypedC.inv_sel hT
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
      True →  -- (was `StepOK`: only ever used for typing; see `ChoreoRed.preservation_fill`)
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
    proj_ctx_lift_step_of_holeTyped hDn hWFFn ctx hΓ hT (Choreo.HoleTyped.ofRed hWFF hWFD hRed) hOK hStp hpm hBase hP hP'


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
        Network.TypedN.decompose_fill FSig D hWFF hWFD Θ Γ [g] τ ē _ hT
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
  obtain ⟨ē0, τ0, hSub, hX⟩ := Network.TypedN.inv_lam FSig D Θ Γ t X τ ē hT
  have hCtx : Prophecy.TypedDegenerateCtx FSig D Θ Γ (.lam t .hole) τ0 ē0 (.arrow t ē0 τ0) [] :=
    .lam Γ t τ0 ē0 .hole τ0 ē0 (.hole _ _ _) (Network.TySub.pn_both Θ hSub).1
  have hU := ProphecyProcRedStar.under hWFF hWFD (.lam t .hole) hCtx
    (by simpa [DegenerateCtx.tyCtx] using h Γ τ0 ē0 hX)
  refine ProphecyProcRedStar.sub hWFF hWFD hSub
    ⟨List.nil_subset _, (Network.TypedN.pn_subset_pctx FSig D hWFF hWFD Θ Γ _ τ ē hT).2⟩ ?_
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

end Redex
end Choreff

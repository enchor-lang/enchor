import Choreff.Bisim.Collapse
import Choreff.Bisim.Transport
import Choreff.Prophecy.ProjCompleteness

/-!
# One globally tight term: re-tightening a `let` at another process is one `narrow`

Branch `global-tight`.  Instead of one view per process (`Simulation.lean`), keep a
single official term whose `let`s on the evaluation spine are tight at *every*
process, and let the network follow re-tightenings with the `narrow` prophecy rule
(`Prophecy/Defs.lean`).

The key fact: re-tightening `let x : t = M₁ in M₂` at a process `q` that has left
`M₁` changes the annotation to `eraseP q t`.  At any other process `r`:

* in/observer status is unchanged (`mem_pnTy_eraseP_iff`);
* the body's projection is *literally the same*: projection reads the context only
  through which entries mention `r` (`ProjChoreo.agree`), and `eraseP q` keeps that;
* so the projection changes only in the `let`-λ's annotation, `⟦t⟧_r ↦ ⟦eraseP q t⟧_r`,
  which is a subtype (`projTy_eraseP_sub`): exactly one `narrow` step
  (`proj_let_retighten_other`).
-/

namespace Choreff.Choreo

-- ─── `pn` only reads which context entries mention the process ─────────────

theorem CtxAgree.get {r : PName} : ∀ {Γ Γ' : TyCtx}, CtxAgree r Γ Γ' → ∀ {i : Nat} {T : Ty},
    Γ[i]? = some T → ∃ T', Γ'[i]? = some T' ∧ (r ∈ pnTy T ↔ r ∈ pnTy T')
  | [], [], .nil, _, _, h => by simp at h
  | _ :: _, _ :: _, .cons ha _, 0, _, h => by simp at h; subst h; exact ⟨_, rfl, ha⟩
  | _ :: _, _ :: _, .cons _ hr, i + 1, _, h => CtxAgree.get hr (by simpa using h)

mutual
  theorem pnVal_agree {r : PName} : ∀ {Γ Γ' : TyCtx} (V : Val), CtxAgree r Γ Γ' →
      (r ∈ pnVal Γ V ↔ r ∈ pnVal Γ' V)
    | _, _, .var x, h => by rw [pnVal_var_eq, pnVal_var_eq]; exact h.lookup x
    | _, _, .lam t b, h => by
        simp only [pnVal, Finset.mem_union]
        rw [pnChoreo_agree b (List.Forall₂.cons Iff.rfl h)]
    | _, _, .com _ _, _ => Iff.rfl
    | _, _, .const _ _, _ => Iff.rfl

  theorem pnChoreo_agree {r : PName} : ∀ {Γ Γ' : TyCtx} (M : Choreo), CtxAgree r Γ Γ' →
      (r ∈ pnChoreo Γ M ↔ r ∈ pnChoreo Γ' M)
    | _, _, .val v, h => pnVal_agree v h
    | _, _, .app v m, h => by
        simp only [pnChoreo, Finset.mem_union]; rw [pnVal_agree v h, pnChoreo_agree m h]
    | _, _, .letIn t m1 m2, h => by
        simp only [pnChoreo, Finset.mem_union]
        rw [pnChoreo_agree m1 h, pnChoreo_agree m2 (List.Forall₂.cons Iff.rfl h)]
    | _, _, .ite _ m m1 m2, h => by
        simp only [pnChoreo, Finset.mem_union]
        rw [pnChoreo_agree m h, pnChoreo_agree m1 h, pnChoreo_agree m2 h]
    | _, _, .select _ _ _ m, h => by
        simp only [pnChoreo, Finset.mem_union]; rw [pnChoreo_agree m h]
    | _, _, .handle m hd, h => by
        simp only [pnChoreo, Finset.mem_union]; rw [pnChoreo_agree m h, pnCHandler_agree hd h]
    | _, _, .raise _ v, h => by
        simp only [pnChoreo, Finset.mem_union]; rw [pnVal_agree v h]
    | _, _, .call _ _, _ => Iff.rfl

  theorem pnCHandler_agree {r : PName} : ∀ {Γ Γ' : TyCtx} (hd : CHandler), CtxAgree r Γ Γ' →
      (r ∈ pnCHandler Γ hd ↔ r ∈ pnCHandler Γ' hd)
    | _, _, .mk _ tx tk be tr br, h => by
        simp only [pnCHandler, Finset.mem_union]
        rw [pnChoreo_agree be (List.Forall₂.cons Iff.rfl (List.Forall₂.cons Iff.rfl h)),
          pnChoreo_agree br (List.Forall₂.cons Iff.rfl h)]
end

-- ─── the evaluation spine ───────────────────────────────────────────────────
--
-- Evaluation positions: `V •`, `if_p • …`, `let x = • in M`, `handle • with H`,
-- `let x = M in •`, `select_{p,q} l •`.  Values, branches and handler clauses are
-- off the spine.

/-- Every `let` on the evaluation spine is tight at `r`. -/
def SpineTight (r : PName) : TyCtx → Choreo → Prop
  | _, .val _            => True
  | Γ, .app _ m          => SpineTight r Γ m
  | Γ, .letIn t m1 m2    =>
      (r ∉ pnChoreo Γ m1 → r ∉ pnTy t) ∧ SpineTight r Γ m1 ∧ SpineTight r (t :: Γ) m2
  | Γ, .ite _ m _ _      => SpineTight r Γ m
  | Γ, .select _ _ _ m   => SpineTight r Γ m
  | Γ, .handle m _       => SpineTight r Γ m
  | _, .raise _ _        => True
  | _, .call _ _         => True

theorem SpineTight.fill (r : PName) : ∀ (ctx : EvalCtx) (Γ : TyCtx) (m : Choreo),
    SpineTight r Γ (ctx.fill m) → TightCtx r Γ ctx ∧ SpineTight r (ctx.boundVariables ++ Γ) m
  | .nil, Γ, m, h => ⟨trivial, by simpa [EvalCtx.boundVariables, EvalCtx.fill] using h⟩
  | .frame f rest, Γ, m, h => by
      have h' : SpineTight r Γ (rest.fill m) := by
        cases f <;> simp only [EvalCtx.fill, Frame.fill, SpineTight] at h
        · exact h
        · exact h
        · exact h.2.1
        · exact h
      obtain ⟨h1, h2⟩ := SpineTight.fill r rest Γ m h'
      exact ⟨h1, by simpa [EvalCtx.boundVariables] using h2⟩
  | .ans (.letA t m1) rest, Γ, m, h => by
      simp only [EvalCtx.fill, AnsCtx.fill, SpineTight] at h
      obtain ⟨h1, h2⟩ := SpineTight.fill r rest (t :: Γ) m h.2.2
      refine ⟨⟨h.1, h1⟩, ?_⟩
      simpa [EvalCtx.boundVariables, AnsCtx.binders] using h2
  | .ans (.selA _ _ _) rest, Γ, m, h => by
      simp only [EvalCtx.fill, AnsCtx.fill, SpineTight] at h
      obtain ⟨h1, h2⟩ := SpineTight.fill r rest Γ m h
      exact ⟨h1, by simpa [EvalCtx.boundVariables, AnsCtx.binders] using h2⟩

/-- Re-tighten, at `q`, every `let` on the evaluation spine whose bound term no
longer involves `q`. -/
def spineRetight (q : PName) : TyCtx → Choreo → Choreo
  | _, .val v           => .val v
  | Γ, .app v m         => .app v (spineRetight q Γ m)
  | Γ, .letIn t m1 m2   =>
      if q ∈ pnChoreo Γ (spineRetight q Γ m1) then
        .letIn t (spineRetight q Γ m1) (spineRetight q (t :: Γ) m2)
      else
        .letIn (eraseP q t) (spineRetight q Γ m1) (spineRetight q (eraseP q t :: Γ) m2)
  | Γ, .ite p m m1 m2   => .ite p (spineRetight q Γ m) m1 m2
  | Γ, .select p r l m  => .select p r l (spineRetight q Γ m)
  | Γ, .handle m h      => .handle (spineRetight q Γ m) h
  | _, .raise e v       => .raise e v
  | _, .call f ps       => .call f ps

section Narrow

variable {F : List CEffSig} {D : List CProcDef}

/-- **Choreo narrowing**: typing survives a pointwise-narrower context. -/
theorem TypedC.narrowCtx (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    {Θ : PCtx} {Γ : TyCtx} {M : Choreo} {T : Ty} {ē : List Effect}
    (hM : TypedC F D Θ Γ M T ē) : ∀ {Γ' : TyCtx}, CtxSub Γ' Γ → TypedC F D Θ Γ' M T ē := by
  induction hM with
  | com Θ Γ q r α hq hr => intro Γ' _; exact .com _ _ q r α hq hr
  | sel Θ Γ q r l m t ē hq hr hm ih => intro Γ' hs; exact .sel _ _ q r l _ t ē hq hr (ih hs)
  | var Θ Γ x t hl hpn =>
      intro Γ' hs
      obtain ⟨a, ha, hat⟩ := hs.lookup hl
      rcases hat with rfl | hsub
      · exact .var _ _ x a ha hpn
      · exact .sub _ _ _ a t [] [] (.var _ _ x a ha
          (Finset.Subset.trans (lem_pn_subset_ty_sub _ _ hsub) hpn))
          (TySub.rebase hsub hpn) ⟨by simp [pnEffRow], List.Subset.refl _, by simp [EffRowNodup]⟩
  | const Θ Γ c q hq => intro Γ' _; exact .const _ _ c q hq
  | abs Θ Γ t t' ps ē body hBody hNodup hPn ih =>
      intro Γ' hs; exact .abs _ _ t t' ps ē _ (ih (.cons (Or.inl rfl) hs)) hNodup hPn
  | app Θ Γ v m t t' ps ē hv hm ihv ihm =>
      intro Γ' hs; exact .app _ _ _ _ t t' ps ē (ihv hs) (ihm hs)
  | ite Θ Γ m m1 m2 q t ē hq hm hm1 hm2 ihm ih1 ih2 =>
      intro Γ' hs; exact .ite _ _ _ _ _ q t ē hq (ihm hs) (ih1 hs) (ih2 hs)
  | letIn Θ Γ t1 t2 m1 m2 ē ht hm1 hm2 ih1 ih2 =>
      intro Γ' hs; exact .letIn _ _ t1 t2 _ _ ē ht (ih1 hs) (ih2 (.cons (Or.inl rfl) hs))
  | call Θ Γ f ps qs t ē body hDef hLen hNodup hPn =>
      intro Γ' _; exact .call _ _ f ps qs t ē body hDef hLen hNodup hPn
  | handle Θ Γ m h t ē qs rs sig hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn hEff hRet hm
      ihEff ihRet ihm =>
      intro Γ' hs
      exact .handle _ _ _ h t ē qs rs sig hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn
        (ihEff (.cons (Or.inl rfl) (.cons (Or.inl rfl) hs))) (ihRet (.cons (Or.inl rfl) hs))
        (ihm hs)
  | raise Θ Γ sig eff v hSig hName hLen hNodup hPs hV ihV =>
      intro Γ' hs; exact .raise _ _ sig eff _ hSig hName hLen hNodup hPs (ihV hs)
  | sub Θ Γ m t₁ t₂ ē₁ ē₂ hm hts hes ih =>
      intro Γ' hs; exact .sub _ _ _ _ _ _ _ (ih hs) hts hes

/-- **The spine-retightened term is typed, at the same type, and spine-tight at `q`.** -/
theorem spineRetight_typed (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) (q : PName)
    {Θ : PCtx} {Γ : TyCtx} {M : Choreo} {T : Ty} {ē : List Effect}
    (hM : TypedC F D Θ Γ M T ē) (hΓ : ∀ t ∈ Γ, TyEffNodup t) :
    ∀ {Γ' : TyCtx}, CtxSub Γ' Γ →
      TypedC F D Θ Γ' (spineRetight q Γ' M) T ē ∧ SpineTight q Γ' (spineRetight q Γ' M) := by
  induction hM with
  | com Θ Γ a b α ha hb => intro Γ' _; exact ⟨.com _ _ a b α ha hb, trivial⟩
  | sel Θ Γ a b l m t ē ha hb hm ih =>
      intro Γ' hs
      obtain ⟨h1, h2⟩ := ih hΓ hs
      exact ⟨.sel _ _ a b l _ t ē ha hb h1, h2⟩
  | var Θ Γ x t hl hpn =>
      intro Γ' hs
      exact ⟨TypedC.narrowCtx hWFF hWFD (.var _ _ x t hl hpn) hs, trivial⟩
  | const Θ Γ c a ha => intro Γ' _; exact ⟨.const _ _ c a ha, trivial⟩
  | abs Θ Γ t t' ps ē body hBody hNodup hPn ih =>
      intro Γ' hs
      exact ⟨TypedC.narrowCtx hWFF hWFD (.abs _ _ t t' ps ē _ hBody hNodup hPn) hs, trivial⟩
  | app Θ Γ v m t t' ps ē hv hm ihv ihm =>
      intro Γ' hs
      obtain ⟨hm1, hm2⟩ := ihm hΓ hs
      exact ⟨.app _ _ _ _ t t' ps ē (TypedC.narrowCtx hWFF hWFD hv hs) hm1, hm2⟩
  | ite Θ Γ m m1 m2 a t ē ha hm hm1 hm2 ihm ih1 ih2 =>
      intro Γ' hs
      obtain ⟨a1, a2⟩ := ihm hΓ hs
      exact ⟨.ite _ _ _ _ _ a t ē ha a1 (TypedC.narrowCtx hWFF hWFD hm1 hs)
        (TypedC.narrowCtx hWFF hWFD hm2 hs), a2⟩
  | letIn Θ Γ t1 t2 m1 m2 ē ht hm1 hm2 ih1 ih2 =>
      intro Γ' hs
      have hNd := lem_well_typed_TyEffNodup_EffRowNodup hWFF hWFD hm1 hΓ
      obtain ⟨a1, a2⟩ := ih1 hΓ hs
      have hΓ1 : ∀ x ∈ t1 :: Γ, TyEffNodup x := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exacts [hNd.1, hΓ x hx]
      simp only [spineRetight]
      split
      · rename_i hin
        obtain ⟨b1, b2⟩ := ih2 hΓ1 (.cons (Or.inl rfl) hs)
        exact ⟨.letIn _ _ t1 t2 _ _ ē ht a1 b1, fun h => absurd hin h, a2, b2⟩
      · rename_i hout
        have hA := avoid_of_typed hWFF hWFD a1 hout
        have hEq := pnTy_eraseP hA
        have hPnT : pnTy (eraseP q t1) ⊆ Θ := by
          rw [hEq]; exact Finset.Subset.trans (Finset.erase_subset _ _) ht
        have hSubT : TySub (pnTy t1) (eraseP q t1) t1 :=
          eraseP_sub hA (Finset.Subset.refl _) hNd.1
        have hS := strengthen hWFF hWFD a1 hout
        have hS' := lem_pctx_extend F D _ Θ _ _ _ _ hS (Finset.erase_subset _ _)
        have hEffPn := (lem_pn_in_pctx hWFF hWFD hm1).2.2
        have a1' : TypedC F D Θ Γ' (spineRetight q Γ' m1) (eraseP q t1) ē :=
          .sub _ _ _ _ _ _ _ hS' (TySub.refl _ hPnT (eraseP_nodup hNd.1))
            ⟨hEffPn, eraseRow_sub q ē, hNd.2⟩
        obtain ⟨b1, b2⟩ := ih2 hΓ1 (.cons (Or.inr hSubT) hs)
        refine ⟨.letIn _ _ (eraseP q t1) t2 _ _ ē hPnT a1' b1, fun _ => ?_, a2, b2⟩
        rw [hEq]; simp
  | call Θ Γ f ps qs t ē body hDef hLen hNodup hPn =>
      intro Γ' _; exact ⟨.call _ _ f ps qs t ē body hDef hLen hNodup hPn, trivial⟩
  | handle Θ Γ m h t ē qs rs sig hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn hEff hRet hm
      ihEff ihRet ihm =>
      intro Γ' hs
      obtain ⟨m1, m2⟩ := ihm hΓ hs
      exact ⟨.handle _ _ _ h t ē qs rs sig hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn
        (TypedC.narrowCtx hWFF hWFD hEff (.cons (Or.inl rfl) (.cons (Or.inl rfl) hs)))
        (TypedC.narrowCtx hWFF hWFD hRet (.cons (Or.inl rfl) hs)) m1, m2⟩
  | raise Θ Γ sig eff v hSig hName hLen hNodup hPs hV ihV =>
      intro Γ' hs
      exact ⟨TypedC.narrowCtx hWFF hWFD (.raise _ _ sig eff _ hSig hName hLen hNodup hPs hV) hs,
        trivial⟩
  | sub Θ Γ m t₁ t₂ ē₁ ē₂ hm hts hes ih =>
      intro Γ' hs
      obtain ⟨h1, h2⟩ := ih hΓ hs
      exact ⟨.sub _ _ _ _ _ _ _ h1 hts hes, h2⟩

end Narrow

-- ─── re-tightening at `q` keeps every other process's view ─────────────────

theorem spineRetight_pn_ne {p q : PName} (hpq : p ≠ q) : ∀ (M : Choreo) {Γ Γ' : TyCtx},
    CtxAgree p Γ Γ' → (p ∈ pnChoreo Γ' (spineRetight q Γ' M) ↔ p ∈ pnChoreo Γ M)
  | .val v, _, _, a => by simp only [spineRetight]; exact (pnChoreo_agree (.val v) a).symm
  | .app v m, _, _, a => by
      simp only [spineRetight, pnChoreo, Finset.mem_union]
      rw [spineRetight_pn_ne hpq m a, pnVal_agree v a]
  | .letIn t m1 m2, Γ, Γ', a => by
      simp only [spineRetight]
      split
      · simp only [pnChoreo, Finset.mem_union]
        rw [spineRetight_pn_ne hpq m1 a, spineRetight_pn_ne hpq m2 (.cons Iff.rfl a)]
      · simp only [pnChoreo, Finset.mem_union]
        rw [mem_pnTy_eraseP_iff hpq, spineRetight_pn_ne hpq m1 a,
          spineRetight_pn_ne hpq m2 (.cons (mem_pnTy_eraseP_iff hpq t).symm a)]
  | .ite _ m m1 m2, _, _, a => by
      simp only [spineRetight, pnChoreo, Finset.mem_union]
      rw [spineRetight_pn_ne hpq m a, pnChoreo_agree m1 a, pnChoreo_agree m2 a]
  | .select _ _ _ m, _, _, a => by
      simp only [spineRetight, pnChoreo, Finset.mem_union]; rw [spineRetight_pn_ne hpq m a]
  | .handle m h, _, _, a => by
      simp only [spineRetight, pnChoreo, Finset.mem_union]
      rw [spineRetight_pn_ne hpq m a, pnCHandler_agree h a]
  | .raise e v, _, _, a => by simp only [spineRetight]; exact (pnChoreo_agree (.raise e v) a).symm
  | .call _ _, _, _, _ => Iff.rfl

theorem spineRetight_tight_ne {p q : PName} (hpq : p ≠ q) : ∀ (M : Choreo) {Γ Γ' : TyCtx},
    CtxAgree p Γ Γ' → SpineTight p Γ M → SpineTight p Γ' (spineRetight q Γ' M)
  | .val _, _, _, _, _ => trivial
  | .app _ m, _, _, a, h => spineRetight_tight_ne hpq m a h
  | .letIn t m1 m2, Γ, Γ', a, h => by
      simp only [SpineTight] at h
      simp only [spineRetight]
      split
      · refine ⟨fun hm => h.1 (fun x => hm ((spineRetight_pn_ne hpq m1 a).mpr x)),
          spineRetight_tight_ne hpq m1 a h.2.1, spineRetight_tight_ne hpq m2 (.cons Iff.rfl a) h.2.2⟩
      · refine ⟨fun hm x => h.1 (fun y => hm ((spineRetight_pn_ne hpq m1 a).mpr y))
            ((mem_pnTy_eraseP_iff hpq t).mp x),
          spineRetight_tight_ne hpq m1 a h.2.1,
          spineRetight_tight_ne hpq m2 (.cons (mem_pnTy_eraseP_iff hpq t).symm a) h.2.2⟩
  | .ite _ m _ _, _, _, a, h => spineRetight_tight_ne hpq m a h
  | .select _ _ _ m, _, _, a, h => spineRetight_tight_ne hpq m a h
  | .handle m _, _, _, a, h => spineRetight_tight_ne hpq m a h
  | .raise _ _, _, _, _, _ => trivial
  | .call _ _, _, _, _, _ => trivial

/-- Re-tighten the spine at every process of a list. -/
def spineRetightAll (ps : List PName) (M : Choreo) : Choreo :=
  ps.foldr (fun p M => spineRetight p [] M) M

section All

variable {F : List CEffSig} {D : List CProcDef}

theorem spineRetightAll_typed (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) {Θ : PCtx}
    {T : Ty} {ē : List Effect} : ∀ (ps : List PName) {M : Choreo}, TypedC F D Θ [] M T ē →
      TypedC F D Θ [] (spineRetightAll ps M) T ē
  | [], _, h => h
  | p :: ps, M, h => (spineRetight_typed hWFF hWFD p (spineRetightAll_typed hWFF hWFD ps h)
      (by simp) (CtxSub.refl [])).1

theorem spineRetightAll_tight (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) {Θ : PCtx}
    {T : Ty} {ē : List Effect} : ∀ (ps : List PName) {M : Choreo}, TypedC F D Θ [] M T ē →
      ∀ p ∈ ps, SpineTight p [] (spineRetightAll ps M)
  | [], _, _, _, h => by simp at h
  | q :: ps, M, hM, p, hp => by
      simp only [spineRetightAll, List.foldr_cons]
      by_cases hpq : p = q
      · subst hpq
        exact (spineRetight_typed hWFF hWFD p (spineRetightAll_typed hWFF hWFD ps hM) (by simp)
          (CtxSub.refl [])).2
      · have hp' : p ∈ ps := by simpa [hpq] using hp
        exact spineRetight_tight_ne hpq _ (CtxAgree.refl p [])
          (spineRetightAll_tight hWFF hWFD ps hM p hp')

end All

-- ─── names only shrink ──────────────────────────────────────────────────────

mutual
  theorem pnVal_mono : ∀ {Γ' Γ : TyCtx} (V : Val), CtxPnSub Γ' Γ → pnVal Γ' V ⊆ pnVal Γ V
    | _, _, .var x, h => by rw [pnVal_var_eq, pnVal_var_eq]; exact h.lookup x
    | _, _, .lam t b, h => by
        simp only [pnVal]
        exact Finset.union_subset_union (Finset.Subset.refl _)
          (pnChoreo_mono b (.cons (Finset.Subset.refl _) h))
    | _, _, .com _ _, _ => Finset.Subset.refl _
    | _, _, .const _ _, _ => Finset.Subset.refl _

  theorem pnChoreo_mono : ∀ {Γ' Γ : TyCtx} (M : Choreo), CtxPnSub Γ' Γ →
      pnChoreo Γ' M ⊆ pnChoreo Γ M
    | _, _, .val v, h => pnVal_mono v h
    | _, _, .app v m, h => Finset.union_subset_union (pnVal_mono v h) (pnChoreo_mono m h)
    | _, _, .letIn t m1 m2, h =>
        Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _)
          (pnChoreo_mono m1 h)) (pnChoreo_mono m2 (.cons (Finset.Subset.refl _) h))
    | _, _, .ite _ m m1 m2, h =>
        Finset.union_subset_union (Finset.union_subset_union (Finset.union_subset_union
          (Finset.Subset.refl _) (pnChoreo_mono m h)) (pnChoreo_mono m1 h)) (pnChoreo_mono m2 h)
    | _, _, .select _ _ _ m, h => Finset.union_subset_union (Finset.Subset.refl _) (pnChoreo_mono m h)
    | _, _, .handle m hd, h =>
        Finset.union_subset_union (pnChoreo_mono m h) (pnCHandler_mono hd h)
    | _, _, .raise _ v, h => Finset.union_subset_union (Finset.Subset.refl _) (pnVal_mono v h)
    | _, _, .call _ _, _ => Finset.Subset.refl _

  theorem pnCHandler_mono : ∀ {Γ' Γ : TyCtx} (hd : CHandler), CtxPnSub Γ' Γ →
      pnCHandler Γ' hd ⊆ pnCHandler Γ hd
    | _, _, .mk _ tx tk be tr br, h => by
        simp only [pnCHandler]
        have hb := pnChoreo_mono be (.cons (Finset.Subset.refl (pnTy tk))
          (.cons (Finset.Subset.refl (pnTy tx)) h))
        have hr := pnChoreo_mono br (.cons (Finset.Subset.refl (pnTy tr)) h)
        exact Finset.union_subset_union (Finset.union_subset_union
          (Finset.union_subset_union (Finset.Subset.refl _) hb) (Finset.Subset.refl _)) hr
end

theorem spineRetight_pn (q : PName) : ∀ {Γ' Γ : TyCtx} (M : Choreo), CtxPnSub Γ' Γ →
    pnChoreo Γ' (spineRetight q Γ' M) ⊆ pnChoreo Γ M
  | _, _, .val v, h => pnVal_mono v h
  | _, _, .app v m, h => Finset.union_subset_union (pnVal_mono v h) (spineRetight_pn q m h)
  | Γ', Γ, .letIn t m1 m2, h => by
      simp only [spineRetight]
      split
      · exact Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _)
          (spineRetight_pn q m1 h)) (spineRetight_pn q m2 (.cons (Finset.Subset.refl _) h))
      · exact Finset.union_subset_union (Finset.union_subset_union (pnTy_eraseP_sub q t)
          (spineRetight_pn q m1 h)) (spineRetight_pn q m2 (.cons (pnTy_eraseP_sub q t) h))
  | _, _, .ite _ m m1 m2, h =>
      Finset.union_subset_union (Finset.union_subset_union (Finset.union_subset_union
        (Finset.Subset.refl _) (spineRetight_pn q m h)) (pnChoreo_mono m1 h)) (pnChoreo_mono m2 h)
  | _, _, .select _ _ _ m, h =>
      Finset.union_subset_union (Finset.Subset.refl _) (spineRetight_pn q m h)
  | _, _, .handle m hd, h =>
      Finset.union_subset_union (spineRetight_pn q m h) (pnCHandler_mono hd h)
  | _, _, .raise _ v, h => Finset.union_subset_union (Finset.Subset.refl _) (pnVal_mono v h)
  | _, _, .call _ _, _ => Finset.Subset.refl _

section LetErase

variable {F : List CEffSig} {D : List CProcDef}

/-- Erasing `q` from a `let` whose bound term no longer involves `q` keeps it typed. -/
theorem letIn_erase_typed (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) {q : PName}
    {Θ : PCtx} {Γ : TyCtx} (hΓ : ∀ t ∈ Γ, TyEffNodup t) {t T : Ty} {ē : List Effect}
    {m1 m2 : Choreo} (hT : TypedC F D Θ Γ (.letIn t m1 m2) T ē) (hq : q ∉ pnChoreo Γ m1) :
    TypedC F D Θ Γ (.letIn (eraseP q t) m1 m2) T ē := by
  obtain ⟨ht, hNdt, hm1, hm2⟩ := lem_inv_letIn hWFF hWFD hΓ hT
  have hNd := lem_well_typed_TyEffNodup_EffRowNodup hWFF hWFD hm1 hΓ
  have hA := avoid_of_typed hWFF hWFD hm1 hq
  have hEq := pnTy_eraseP hA
  have hPnT : pnTy (eraseP q t) ⊆ Θ := by
    rw [hEq]; exact Finset.Subset.trans (Finset.erase_subset _ _) ht
  have hSubT : TySub (pnTy t) (eraseP q t) t := eraseP_sub hA (Finset.Subset.refl _) hNdt
  have hS' := lem_pctx_extend F D _ Θ _ _ _ _ (strengthen hWFF hWFD hm1 hq) (Finset.erase_subset _ _)
  have hEffPn := (lem_pn_in_pctx hWFF hWFD hm1).2.2
  exact .letIn _ _ (eraseP q t) T _ _ ē hPnT
    (.sub _ _ _ _ _ _ _ hS' (TySub.refl _ hPnT (eraseP_nodup hNdt))
      ⟨hEffPn, eraseRow_sub q ē, hNd.2⟩)
    (TypedC.narrowCtx hWFF hWFD hm2 (.cons (Or.inr hSubT) (CtxSub.refl Γ)))

end LetErase

end Choreff.Choreo

namespace Choreff

open Choreo (CtxAgree pnTy pnChoreo pnVal pnCHandler)

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D} {p : PName}

-- ─── projection only reads which context entries mention the process ───────

mutual

theorem ProjVal.agree : ∀ {Γ Γ' : List Choreo.Ty} {V : Choreo.Val} {v : Network.Val},
    CtxAgree p Γ Γ' → ProjVal F D hWFF hWFD p Γ V v → ProjVal F D hWFF hWFD p Γ' V v
  | _, _, _, _, a, .var_in _ i hLookup hp => by
      obtain ⟨T', h', hT⟩ := a.get hLookup
      exact .var_in _ _ h' (hT.mp hp)
  | _, _, _, _, a, .var_bot _ i hLookup hp => by
      obtain ⟨T', h', hT⟩ := a.get hLookup
      exact .var_bot _ _ h' (fun h => hp (hT.mpr h))
  | _, _, _, _, a, .lam_in _ T body bodyP hp hb => by
      have a' : CtxAgree p (T :: _) (T :: _) := List.Forall₂.cons Iff.rfl a
      exact .lam_in _ T _ _ (by rwa [← Choreo.pnChoreo_agree body a']) (ProjChoreo.agree a' hb)
  | _, _, _, _, a, .lam_bot _ T body bodyP hp hb => by
      have a' : CtxAgree p (T :: _) (T :: _) := List.Forall₂.cons Iff.rfl a
      exact .lam_bot _ T _ _ (by rwa [← Choreo.pnChoreo_agree body a']) (ProjChoreo.agree a' hb)
  | _, _, _, _, _, .com_send _ q hpq => .com_send _ q hpq
  | _, _, _, _, _, .com_recv _ q hpq => .com_recv _ q hpq
  | _, _, _, _, _, .com_bot _ q r hq hr => .com_bot _ q r hq hr
  | _, _, _, _, _, .const_in _ c => .const_in _ c
  | _, _, _, _, _, .const_bot _ q c h => .const_bot _ q c h

theorem ProjChoreo.agree : ∀ {Γ Γ' : List Choreo.Ty} {M : Choreo.Choreo} {P : Network.Proc},
    CtxAgree p Γ Γ' → ProjChoreo F D hWFF hWFD p Γ M P → ProjChoreo F D hWFF hWFD p Γ' M P
  | _, _, _, _, a, .val _ v vP hv => .val _ _ _ (ProjVal.agree a hv)
  | _, _, _, _, a, .app_in _ V M v P hp h1 h2 =>
      .app_in _ _ _ _ _ (by rwa [← Choreo.pnVal_agree V a, ← Choreo.pnChoreo_agree M a])
        (ProjVal.agree a h1) (ProjChoreo.agree a h2)
  | _, _, _, _, a, .app_bot _ V M v P hp h1 h2 =>
      .app_bot _ _ _ _ _ (by rwa [← Choreo.pnVal_agree V a, ← Choreo.pnChoreo_agree M a])
        (ProjVal.agree a h1) (ProjChoreo.agree a h2)
  | _, _, _, _, a, .letIn_in _ T M1 M2 P1 P2 hp h1 h2 =>
      .letIn_in _ T _ _ _ _ (by rwa [← Choreo.pnChoreo_agree M1 a])
        (ProjChoreo.agree a h1) (ProjChoreo.agree (List.Forall₂.cons Iff.rfl a) h2)
  | _, _, _, _, a, .letIn_obs _ T M1 M2 P2 hp h2 =>
      .letIn_obs _ T _ _ _ (by rwa [← Choreo.pnChoreo_agree M1 a])
        (ProjChoreo.agree (List.Forall₂.cons Iff.rfl a) h2)
  | _, _, _, _, a, .ite_owner _ M M1 M2 PM PM1 PM2 hM hM1 hM2 =>
      .ite_owner _ _ _ _ _ _ _ (ProjChoreo.agree a hM) (ProjChoreo.agree a hM1)
        (ProjChoreo.agree a hM2)
  | _, _, _, _, a, .ite_obs_in _ M M1 M2 PM PM1 PM2 merged hpM q hpq hM hM1 hM2 hMerge =>
      .ite_obs_in _ _ _ _ _ _ _ _ (by rwa [← Choreo.pnChoreo_agree M a]) q hpq
        (ProjChoreo.agree a hM) (ProjChoreo.agree a hM1) (ProjChoreo.agree a hM2) hMerge
  | _, _, _, _, a, .ite_obs_out _ M M1 M2 PM1 PM2 merged hpM q hpq hM1 hM2 hMerge =>
      .ite_obs_out _ _ _ _ _ _ _ (by rwa [← Choreo.pnChoreo_agree M a]) q hpq
        (ProjChoreo.agree a hM1) (ProjChoreo.agree a hM2) hMerge
  | _, _, _, _, a, .select_sender _ q l M PM hpq hM =>
      .select_sender _ q l _ _ hpq (ProjChoreo.agree a hM)
  | _, _, _, _, a, .select_receiver _ q l M PM hpq hM =>
      .select_receiver _ q l _ _ hpq (ProjChoreo.agree a hM)
  | _, _, _, _, a, .select_obs _ q r l M PM hpq hpr hM =>
      .select_obs _ q r l _ _ hpq hpr (ProjChoreo.agree a hM)
  | _, _, _, _, a, .handle_in _ M h PM nh hps hM hh =>
      .handle_in _ _ _ _ _ hps (ProjChoreo.agree a hM) (ProjHandlerInScope.agree a hh)
  | _, _, _, _, a, .handle_handler _ M h PM fixProc hps hpn hM hh =>
      .handle_handler _ _ _ _ _ hps
        (by rw [Finset.mem_union] at hpn ⊢
            rwa [← Choreo.pnChoreo_agree M a, ← Choreo.pnCHandler_agree h a])
        (ProjChoreo.agree a hM) (ProjHandlerOutOfScope.agree a hh)
  | _, _, _, _, a, .handle_bot _ M h hps hpn =>
      .handle_bot _ _ _ hps (by
        rw [Finset.mem_union] at hpn ⊢
        rwa [← Choreo.pnChoreo_agree M a, ← Choreo.pnCHandler_agree h a])
  | _, _, _, _, a, .raise_in _ eff e V v hE hv => .raise_in _ eff e _ _ hE (ProjVal.agree a hv)
  | _, _, _, _, a, .raise_bot _ eff V hE hp =>
      .raise_bot _ eff _ hE (by rwa [← Choreo.pnVal_agree V a])
  | _, _, _, _, _, .call_in _ f ps i h => .call_in _ f ps i h
  | _, _, _, _, _, .call_bot _ f ps h => .call_bot _ f ps h

theorem ProjHandlerInScope.agree : ∀ {Γ Γ' : List Choreo.Ty} {h : Choreo.CHandler}
    {nh : Network.Handler}, CtxAgree p Γ Γ' →
    ProjHandlerInScope F D hWFF hWFD p Γ h nh → ProjHandlerInScope F D hWFF hWFD p Γ' h nh
  | _, _, _, _, a, .mk _ eff tx tk tr be br eff' bodyEff bodyRet hE hBe hBr =>
      .mk _ eff tx tk tr _ _ eff' _ _ hE
        (ProjChoreo.agree (List.Forall₂.cons Iff.rfl (List.Forall₂.cons Iff.rfl a)) hBe)
        (ProjChoreo.agree (List.Forall₂.cons Iff.rfl a) hBr)

theorem ProjHandlerOutOfScope.agree : ∀ {Γ Γ' : List Choreo.Ty} {h : Choreo.CHandler}
    {fp : Network.Val}, CtxAgree p Γ Γ' →
    ProjHandlerOutOfScope F D hWFF hWFD p Γ h fp → ProjHandlerOutOfScope F D hWFF hWFD p Γ' h fp
  | _, _, _, _, a, .mk _ eff tx tk tr be br bodyEff bodyRet merged hBe hBr hM =>
      .mk _ eff tx tk tr _ _ _ _ _
        (ProjChoreo.agree (List.Forall₂.cons Iff.rfl (List.Forall₂.cons Iff.rfl a)) hBe)
        (ProjChoreo.agree (List.Forall₂.cons Iff.rfl a) hBr) hM

end

-- ─── re-tightening one `let` at another process ─────────────────────────────

/-- Re-tightening `let x : t = M₁ in M₂` at `q` is invisible at `r ≠ q` except for the
`let`-λ's annotation: an observer's projection is unchanged, a participant's changes
only from `⟦t⟧_r` to `⟦eraseP q t⟧_r`. -/
theorem proj_let_retighten_other {q r : PName} (hrq : r ≠ q) {Γ : List Choreo.Ty}
    {t : Choreo.Ty} {M₁ M₂ : Choreo.Choreo} {P : Network.Proc}
    (hP : ProjChoreo F D hWFF hWFD r Γ (.letIn t M₁ M₂) P) :
    ∃ P', ProjChoreo F D hWFF hWFD r Γ (.letIn (Choreo.eraseP q t) M₁ M₂) P' ∧
      (P' = P ∨ ∃ P1 P2, P = .app (.val (.lam (projTy t r) P2)) P1 ∧
        P' = .app (.val (.lam (projTy (Choreo.eraseP q t) r) P2)) P1) := by
  have hmem := Choreo.mem_pnTy_eraseP_iff hrq t
  have a : CtxAgree r (t :: Γ) (Choreo.eraseP q t :: Γ) := List.Forall₂.cons hmem.symm
    (Choreo.CtxAgree.refl r Γ)
  cases hP with
  | letIn_in _ _ _ _ P1 P2 hp h1 h2 =>
      exact ⟨_, .letIn_in _ _ _ _ _ _ (by rwa [hmem]) h1 (ProjChoreo.agree a h2),
        Or.inr ⟨P1, P2, rfl, rfl⟩⟩
  | letIn_obs _ _ _ _ P2 hp h2 =>
      exact ⟨_, .letIn_obs _ _ _ _ _ (by rwa [hmem]) (ProjChoreo.agree a h2), Or.inl rfl⟩

theorem projEffRow_mono {ē ē' : List Effect} (h : ē ⊆ ē') (r : PName) :
    projEffRow ē r ⊆ projEffRow ē' r := by
  intro e he
  obtain ⟨e', he', hpe⟩ := mem_projEffRow_iff.mp he
  exact mem_projEffRow_iff.mpr ⟨e', h he', hpe⟩

/-- **The network follows**: for a participant `r ≠ q` of the `let`, one `narrow` step,
at the projected indices of the `let`, turns the old projection into the new one.
The side condition is `M₁`'s projection at the tightened type, from `strengthen`. -/
theorem let_retighten_narrow {q r : PName} (hrq : r ≠ q)
    (D_n : List Network.ProcDef) (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    {Θ : Choreo.PCtx} {Γ : List Choreo.Ty} (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    {t T : Choreo.Ty} {ē : List Effect} {M₁ M₂ : Choreo.Choreo}
    (hT : Choreo.TypedC F D Θ Γ (.letIn t M₁ M₂) T ē) (hq : q ∉ pnChoreo Γ M₁)
    {P1 P2 : Network.Proc} (h1 : ProjChoreo F D hWFF hWFD r Γ M₁ P1) :
    Prophecy.ProphecyRed (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r) (projEffRow ē r)
      (.app (.val (.lam (projTy t r) P2)) P1)
      (.app (.val (.lam (projTy (Choreo.eraseP q t) r) P2)) P1) := by
  obtain ⟨ht, hNd, hT1, -⟩ := Choreo.lem_inv_letIn hWFF hWFD hΓ hT
  have hA := Choreo.avoid_of_typed hWFF hWFD hT1 hq
  have hsubC := Choreo.eraseP_sub hA ht hNd
  have hsub := lem_projTy_TySub Θ r hsubC (Choreo.eraseP_nodup hNd) hNd
  have hS := Choreo.strengthen hWFF hWFD hT1 hq
  have hP1 := proj_type_preservation F D hWFF hWFD hΓ D_n hDn hS r P1 h1
  refine .narrow _ _ _ _ hsub (Network.lem_TySub_pn_both _ hsub).1
    ⟨projEffRow (Choreo.eraseRow q ē) r, projEffRow_mono (Choreo.eraseRow_sub q ē) r, ?_⟩
  exact Network.lem_pctx_extend _ _ _ _ _ _ _ _ hP1
    (Finset.sdiff_subset_sdiff (Finset.erase_subset _ _) (Finset.Subset.refl _))


-- ─── projection completeness needs only spine tightness ─────────────────────

section Completeness

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D} {D_n : List Network.ProcDef}

/-- `projection_completeness`, assuming only that the `let`s on the evaluation spine
are tight (it only ever uses the tightness of the step's evaluation context). -/
theorem projection_completeness_spine (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M₁ M₂ : Choreo.Choreo}
    {μ : Choreo.EvalLabel} {ps : Finset PName} {N₁ N₂ : Network.Network}
    (hT : Choreo.TypedC F D Θ [] M₁ T ē) (hStep : Choreo.ChoreoStep F D [] M₁ μ M₂)
    (hN₁ : Projection F D hWFF hWFD ps M₁ N₁) (hN₂ : Projection F D hWFF hWFD ps M₂ N₂)
    (hps : pnChoreo [] M₁ ⊆ ps)
    (hTight : ∀ r, Choreo.SpineTight r [] M₁) :
    (∃ N', Network.NetStep (projCEffSigs F) D_n N₁ μ.toNLabel N' ∧
      Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
        (fun r => (projTy T r, projEffRow ē r)) N' N₂) ∨
    (μ = .tau ∧
      (∃ (ctx : Choreo.EvalCtx) (m m' : Choreo.Choreo),
        M₁ = ctx.fill m ∧ Choreo.ChoreoRed F D (ctx.boundVariables ++ []) m .norm m') ∧
      Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
        (fun r => (projTy T r, projEffRow ē r)) N₁ N₂) := by
  cases hStep with
  | tau p qs ctx m m' hRed hp hStp =>
      have tc := fun r => (Choreo.SpineTight.fill r ctx [] m (hTight r)).1
      exact Or.inl (projection_completeness_red hDn hWFFn hT hRed ⟨p, hp, hStp.toA (tc p)⟩
        (by simp) hN₁ hN₂ hps)
  | com p q ctx m m' hRed hSp hSq =>
      have tc := fun r => (Choreo.SpineTight.fill r ctx [] m (hTight r)).1
      exact Or.inl (projection_completeness_red hDn hWFFn hT hRed
        ⟨hSp.toA (tc p), hSq.toA (tc q)⟩ (by simp) hN₁ hN₂ hps)
  | sel p q l ctx m m' hRed hSp hSq =>
      have tc := fun r => (Choreo.SpineTight.fill r ctx [] m (hTight r)).1
      exact Or.inl (projection_completeness_red hDn hWFFn hT hRed
        ⟨hSp.toA (tc p), hSq.toA (tc q)⟩ (by simp) hN₁ hN₂ hps)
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

end Completeness


-- ─── the chain at another process: only `narrow` steps ─────────────────────

section Other

open Prophecy (DegenerateCtx DegenerateFrame ProphecyProcRedStar)

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D} {D_n : List Network.ProcDef}

/-- Lift a hole-level pinned chain through one evaluation frame (Lemma A, or equality
when the process has no part in the hole). -/
theorem spine_frame_lift (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) {r : PName}
    {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    (f : Choreo.Frame) {N N' : Choreo.Choreo} {T : Choreo.Ty} {ē : List Effect}
    {P nN nN' : Network.Proc}
    (hT : Choreo.TypedC F D Θ Γ (f.fill N) T ē) (hP : ProjChoreo F D hWFF hWFD r Γ (f.fill N) P)
    (hN : ProjChoreo F D hWFF hWFD r Γ N nN) (hN' : ProjChoreo F D hWFF hWFD r Γ N' nN')
    (hsub : pnChoreo Γ N' ⊆ pnChoreo Γ N) (hiff : r ∈ pnChoreo Γ N' ↔ r ∈ pnChoreo Γ N)
    (ih : ∀ {T' : Choreo.Ty} {ē' : List Effect}, Choreo.TypedC F D Θ Γ N T' ē' →
      ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r) (projTy T' r)
        (projEffRow ē' r) nN nN') :
    ∃ P', ProjChoreo F D hWFF hWFD r Γ (f.fill N') P' ∧
      ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r) (projTy T r)
        (projEffRow ē r) P P' := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  obtain ⟨⟨P', hP'⟩, -⟩ := proj_evalCtx_congr (.frame f .nil) hΓ
    (by simpa [Choreo.EvalCtx.fill] using hT) (by simpa [Choreo.EvalCtx.fill] using hP)
    (by simpa [Choreo.EvalCtx.boundVariables] using hN')
    (by simpa [Choreo.EvalCtx.boundVariables] using hsub)
  simp only [Choreo.EvalCtx.fill] at hP'
  refine ⟨P', hP', ?_⟩
  by_cases hpN : r ∈ pnChoreo Γ N
  · obtain ⟨nf, T', ē', hTN, hEC, rfl, hSil⟩ :=
      proj_frame_pair_typed hΓ hDn hWFFn hT hpN hP hP' hN hN'
    have hU := ProphecyProcRedStar.under hWFFn hWFDn (.frame nf .hole)
      (.frame _ nf .hole _ _ _ _ _ _ (.hole _ _ _) hEC)
      (by simpa [DegenerateCtx.tyCtx] using ih hTN)
    simp only [DegenerateCtx.fill] at hU
    have hPT := proj_type_preservation F D hWFF hWFD hΓ D_n hDn hT r _ hP
    exact hU.append (prophecy_of_silentSteps hWFFn hWFDn
      (preservation_prophecy_star hWFFn hWFDn hU hPT) hSil)
  · have heq := proj_evalCtx_modularity (Γ := Γ) (.frame f .nil)
      (by simpa [Choreo.EvalCtx.boundVariables] using hpN)
      (by simpa [Choreo.EvalCtx.boundVariables] using fun h => hpN (hiff.mp h))
      (by simpa [Choreo.EvalCtx.fill] using hP) (by simpa [Choreo.EvalCtx.fill] using hP')
    subst heq; exact .refl _

/-- **At a process `r ≠ q`, the network reaches the projection of the spine
re-tightening at `q` by `narrow` steps** (and the congruences to reach them), at the
projected indices. -/
theorem proj_spineRetight_other (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) {q r : PName} (hrq : r ≠ q) :
    ∀ (M : Choreo.Choreo) {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} {T : Choreo.Ty}
      {ē : List Effect} {P : Network.Proc},
      (∀ t ∈ Γ, Choreo.TyEffNodup t) → Choreo.TypedC F D Θ Γ M T ē →
      ProjChoreo F D hWFF hWFD r Γ M P →
      ∃ P', ProjChoreo F D hWFF hWFD r Γ (Choreo.spineRetight q Γ M) P' ∧
        ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r) (projTy T r)
          (projEffRow ē r) P P'
  | .val v, _, _, _, _, P, _, _, hP => ⟨P, by simpa [Choreo.spineRetight] using hP, .refl _⟩
  | .raise e v, _, _, _, _, P, _, _, hP => ⟨P, by simpa [Choreo.spineRetight] using hP, .refl _⟩
  | .call f ps, _, _, _, _, P, _, _, hP => ⟨P, by simpa [Choreo.spineRetight] using hP, .refl _⟩
  | .app v m, Θ, Γ, T, ē, P, hΓ, hT, hP => by
      obtain ⟨Θ₁, T₁, ē₁, -, hTin, -⟩ := Choreo.lem_effectsToContexts
        (ctx := .frame (.appR v) .nil) hWFF hWFD hΓ (by simpa [Choreo.EvalCtx.fill] using hT)
      simp only [Choreo.EvalCtx.boundVariables, List.nil_append] at hTin
      obtain ⟨nN, hN⟩ := proj_frame_hole hΓ (.appR v) hTin hP
      obtain ⟨nN', hN', -⟩ := proj_spineRetight_other hDn hWFFn hrq m hΓ hTin hN
      exact spine_frame_lift hDn hWFFn hΓ (.appR v) hT hP hN hN'
        (Choreo.spineRetight_pn q m (Choreo.CtxPnSub.refl Γ))
        (Choreo.spineRetight_pn_ne hrq m (Choreo.CtxAgree.refl r Γ))
        (fun hTN => by
          obtain ⟨X, hX, c⟩ := proj_spineRetight_other hDn hWFFn hrq m hΓ hTN hN
          obtain rfl := ProjChoreo.inj_eq hX hN'; exact c)
  | .ite a m m1 m2, Θ, Γ, T, ē, P, hΓ, hT, hP => by
      obtain ⟨Θ₁, T₁, ē₁, -, hTin, -⟩ := Choreo.lem_effectsToContexts
        (ctx := .frame (.ite a m1 m2) .nil) hWFF hWFD hΓ (by simpa [Choreo.EvalCtx.fill] using hT)
      simp only [Choreo.EvalCtx.boundVariables, List.nil_append] at hTin
      obtain ⟨nN, hN⟩ := proj_frame_hole hΓ (.ite a m1 m2) hTin hP
      obtain ⟨nN', hN', -⟩ := proj_spineRetight_other hDn hWFFn hrq m hΓ hTin hN
      exact spine_frame_lift hDn hWFFn hΓ (.ite a m1 m2) hT hP hN hN'
        (Choreo.spineRetight_pn q m (Choreo.CtxPnSub.refl Γ))
        (Choreo.spineRetight_pn_ne hrq m (Choreo.CtxAgree.refl r Γ))
        (fun hTN => by
          obtain ⟨X, hX, c⟩ := proj_spineRetight_other hDn hWFFn hrq m hΓ hTN hN
          obtain rfl := ProjChoreo.inj_eq hX hN'; exact c)
  | .handle m h, Θ, Γ, T, ē, P, hΓ, hT, hP => by
      obtain ⟨Θ₁, T₁, ē₁, -, hTin, -⟩ := Choreo.lem_effectsToContexts
        (ctx := .frame (.handle h) .nil) hWFF hWFD hΓ (by simpa [Choreo.EvalCtx.fill] using hT)
      simp only [Choreo.EvalCtx.boundVariables, List.nil_append] at hTin
      obtain ⟨nN, hN⟩ := proj_frame_hole hΓ (.handle h) hTin hP
      obtain ⟨nN', hN', -⟩ := proj_spineRetight_other hDn hWFFn hrq m hΓ hTin hN
      exact spine_frame_lift hDn hWFFn hΓ (.handle h) hT hP hN hN'
        (Choreo.spineRetight_pn q m (Choreo.CtxPnSub.refl Γ))
        (Choreo.spineRetight_pn_ne hrq m (Choreo.CtxAgree.refl r Γ))
        (fun hTN => by
          obtain ⟨X, hX, c⟩ := proj_spineRetight_other hDn hWFFn hrq m hΓ hTN hN
          obtain rfl := ProjChoreo.inj_eq hX hN'; exact c)
  | .select a b l m, Θ, Γ, T, ē, P, hΓ, hT, hP => by
      have hWFDn := proj_WFDef_preservation hWFD hDn
      obtain ⟨-, -, hTm⟩ := Choreo.lem_inv_sel hT
      have hP0 := hP
      cases hP with
      | select_sender _ _ _ _ PM hpb hM =>
          obtain ⟨PM', hM', c⟩ := proj_spineRetight_other hDn hWFFn hrq m hΓ hTm hM
          have hP' : ProjChoreo F D hWFF hWFD r Γ (.select r b l (Choreo.spineRetight q Γ m))
              (.select b l PM') := .select_sender _ _ _ _ _ hpb hM'
          obtain ⟨B, -, -, hCtx, hTyEq, e1, e2⟩ := proj_ansCtx_pair_typed (a := .selA r b l)
            hΓ hDn hWFFn hT (by simp [Choreo.AnsCtx.pn]) hP0 hP' hM hM'
          refine ⟨_, hP', ?_⟩
          rw [e1, e2]
          simpa [DegenerateCtx.fill] using ProphecyProcRedStar.under hWFFn hWFDn (.degFrame B .hole)
            hCtx (by rw [hTyEq]; simpa [Choreo.AnsCtx.binders] using c)
      | select_receiver _ _ _ _ PM hpa hM =>
          obtain ⟨PM', hM', c⟩ := proj_spineRetight_other hDn hWFFn hrq m hΓ hTm hM
          have hP' : ProjChoreo F D hWFF hWFD r Γ (.select a r l (Choreo.spineRetight q Γ m))
              (.offer a [(l, PM')]) := .select_receiver _ _ _ _ _ hpa hM'
          obtain ⟨B, -, -, hCtx, hTyEq, e1, e2⟩ := proj_ansCtx_pair_typed (a := .selA a r l)
            hΓ hDn hWFFn hT (by simp [Choreo.AnsCtx.pn]) hP0 hP' hM hM'
          refine ⟨_, hP', ?_⟩
          rw [e1, e2]
          simpa [DegenerateCtx.fill] using ProphecyProcRedStar.under hWFFn hWFDn (.degFrame B .hole)
            hCtx (by rw [hTyEq]; simpa [Choreo.AnsCtx.binders] using c)
      | select_obs _ _ _ _ _ PM hpa hpb hM =>
          obtain ⟨PM', hM', c⟩ := proj_spineRetight_other hDn hWFFn hrq m hΓ hTm hM
          exact ⟨PM', .select_obs _ _ _ _ _ _ hpa hpb hM', c⟩
  | .letIn t m1 m2, Θ, Γ, T, ē, P, hΓ, hT, hP => by
      have hWFDn := proj_WFDef_preservation hWFD hDn
      obtain ⟨ht, hNdt, hT1, hT2⟩ := Choreo.lem_inv_letIn hWFF hWFD hΓ hT
      have hΓt : ∀ x ∈ t :: Γ, Choreo.TyEffNodup x := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exacts [hNdt, hΓ x hx]
      have hpn1 := Choreo.spineRetight_pn_ne hrq m1 (Choreo.CtxAgree.refl r Γ)
      have hT1' := (Choreo.spineRetight_typed hWFF hWFD q hT1 hΓ (Choreo.CtxSub.refl Γ)).1
      have hTmid : Choreo.TypedC F D Θ Γ (.letIn t (Choreo.spineRetight q Γ m1) m2) T ē :=
        .letIn _ _ t T _ _ ē ht hT1' hT2
      -- the erased binder, when the bound term no longer involves `q`
      have hEr : q ∉ pnChoreo Γ (Choreo.spineRetight q Γ m1) →
          Choreo.TySub (pnTy t) (Choreo.eraseP q t) t ∧
          Choreo.TypedC F D Θ (Choreo.eraseP q t :: Γ) m2 T ē ∧
          (∀ x ∈ Choreo.eraseP q t :: Γ, Choreo.TyEffNodup x) ∧
          CtxAgree r (t :: Γ) (Choreo.eraseP q t :: Γ) := by
        intro hout
        have hA := Choreo.avoid_of_typed hWFF hWFD hT1' hout
        have hSubT := Choreo.eraseP_sub hA (Finset.Subset.refl _) hNdt
        refine ⟨hSubT, Choreo.TypedC.narrowCtx hWFF hWFD hT2
          (.cons (Or.inr hSubT) (Choreo.CtxSub.refl Γ)), ?_,
          List.Forall₂.cons (Choreo.mem_pnTy_eraseP_iff hrq t).symm (Choreo.CtxAgree.refl r Γ)⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        exacts [Choreo.eraseP_nodup hNdt, hΓ x hx]
      have hP0 := hP
      cases hP with
      | letIn_in _ _ _ _ P1 P2 hp h1 h2 =>
          obtain ⟨P1', h1', -⟩ := proj_spineRetight_other hDn hWFFn hrq m1 hΓ hT1 h1
          have hp' : r ∈ pnTy t ∨ r ∈ pnChoreo Γ (Choreo.spineRetight q Γ m1) :=
            hp.imp id hpn1.mpr
          have hPmid : ProjChoreo F D hWFF hWFD r Γ (.letIn t (Choreo.spineRetight q Γ m1) m2)
              (.app (.val (.lam (projTy t r) P2)) P1') := .letIn_in _ _ _ _ _ _ hp' h1' h2
          -- chain 1: the bound term, through the `let x = • in m2` frame
          obtain ⟨Pm, hPm, c1⟩ := spine_frame_lift hDn hWFFn hΓ (.letL t m2) hT hP0 h1 h1'
            (Choreo.spineRetight_pn q m1 (Choreo.CtxPnSub.refl Γ)) hpn1
            (fun hTN => by
              obtain ⟨X, hX, c⟩ := proj_spineRetight_other hDn hWFFn hrq m1 hΓ hTN h1
              obtain rfl := ProjChoreo.inj_eq hX h1'; exact c)
          obtain rfl := ProjChoreo.inj_eq hPm hPmid
          simp only [Choreo.spineRetight]
          split
          · -- the annotation stays: chain 2 is the body, under the `letA` frame
            obtain ⟨P2', h2', -⟩ := proj_spineRetight_other hDn hWFFn hrq m2 hΓt hT2 h2
            have hPf : ProjChoreo F D hWFF hWFD r Γ
                (.letIn t (Choreo.spineRetight q Γ m1) (Choreo.spineRetight q (t :: Γ) m2))
                (.app (.val (.lam (projTy t r) P2')) P1') := .letIn_in _ _ _ _ _ _ hp' h1' h2'
            obtain ⟨B, hTN, -, hCtx, hTyEq, e1, e2⟩ := proj_ansCtx_pair_typed
              (a := .letA t (Choreo.spineRetight q Γ m1)) hΓ hDn hWFFn hTmid
              (by simpa [Choreo.AnsCtx.pn] using hp') hPmid hPf
              (by simpa [Choreo.AnsCtx.binders] using h2) (by simpa [Choreo.AnsCtx.binders] using h2')
            obtain ⟨X, hX, c2⟩ := proj_spineRetight_other hDn hWFFn hrq m2 hΓt
              (by simpa [Choreo.AnsCtx.binders] using hTN) h2
            obtain rfl := ProjChoreo.inj_eq hX h2'
            refine ⟨_, hPf, c1.append ?_⟩
            rw [e1, e2]
            simpa [DegenerateCtx.fill] using ProphecyProcRedStar.under hWFFn hWFDn
              (.degFrame B .hole) hCtx (by rw [hTyEq]; simpa [Choreo.AnsCtx.binders] using c2)
          · -- the annotation is erased: one `narrow`, then the body under the new binder
            rename_i hout
            obtain ⟨hSubT, hT2e, hΓe, a⟩ := hEr hout
            have hTer := Choreo.letIn_erase_typed hWFF hWFD hΓ hTmid hout
            have hp'' : r ∈ pnTy (Choreo.eraseP q t) ∨
                r ∈ pnChoreo Γ (Choreo.spineRetight q Γ m1) := by
              rwa [Choreo.mem_pnTy_eraseP_iff hrq]
            have h2e := ProjChoreo.agree a h2
            have hPnar : ProjChoreo F D hWFF hWFD r Γ
                (.letIn (Choreo.eraseP q t) (Choreo.spineRetight q Γ m1) m2)
                (.app (.val (.lam (projTy (Choreo.eraseP q t) r) P2)) P1') :=
              .letIn_in _ _ _ _ _ _ hp'' h1' h2e
            have hRed := let_retighten_narrow (P2 := P2) hrq D_n hDn hΓ hTmid hout h1'
            have hPT := proj_type_preservation F D hWFF hWFD hΓ D_n hDn hTmid r _ hPmid
            have cN : ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) (projCtx Γ r)
                (projTy T r) (projEffRow ē r) (.app (.val (.lam (projTy t r) P2)) P1')
                (.app (.val (.lam (projTy (Choreo.eraseP q t) r) P2)) P1') :=
              .single (.step _ _ .hole _ _ (.hole _ _ _)
                (by simpa [DegenerateCtx.tyCtx] using hPT) (by simpa [DegenerateCtx.tyCtx] using hRed))
            obtain ⟨P2', h2', -⟩ := proj_spineRetight_other hDn hWFFn hrq m2 hΓe hT2e h2e
            have hPf : ProjChoreo F D hWFF hWFD r Γ
                (.letIn (Choreo.eraseP q t) (Choreo.spineRetight q Γ m1)
                  (Choreo.spineRetight q (Choreo.eraseP q t :: Γ) m2))
                (.app (.val (.lam (projTy (Choreo.eraseP q t) r) P2')) P1') :=
              .letIn_in _ _ _ _ _ _ hp'' h1' h2'
            obtain ⟨B, hTN, -, hCtx, hTyEq, e1, e2⟩ := proj_ansCtx_pair_typed
              (a := .letA (Choreo.eraseP q t) (Choreo.spineRetight q Γ m1)) hΓ hDn hWFFn hTer
              (by simpa [Choreo.AnsCtx.pn] using hp'') hPnar hPf
              (by simpa [Choreo.AnsCtx.binders] using h2e)
              (by simpa [Choreo.AnsCtx.binders] using h2')
            obtain ⟨X, hX, c2⟩ := proj_spineRetight_other hDn hWFFn hrq m2 hΓe
              (by simpa [Choreo.AnsCtx.binders] using hTN) h2e
            obtain rfl := ProjChoreo.inj_eq hX h2'
            refine ⟨_, hPf, (c1.append cN).append ?_⟩
            rw [e1, e2]
            simpa [DegenerateCtx.fill] using ProphecyProcRedStar.under hWFFn hWFDn
              (.degFrame B .hole) hCtx (by rw [hTyEq]; simpa [Choreo.AnsCtx.binders] using c2)
      | letIn_obs _ _ _ _ P2 hp h2 =>
          rw [not_or] at hp
          have hbot : projTy t r = .bot := projTy_bot_of_not_mem hp.1
          simp only [Choreo.spineRetight]
          split
          · obtain ⟨X, hX, c2⟩ := proj_spineRetight_other hDn hWFFn hrq m2 hΓt hT2 h2
            obtain ⟨Y, rfl⟩ := lem_proj_shift_recover hX hp.1
            refine ⟨Y, .letIn_obs _ _ _ _ Y (by rw [not_or]; exact ⟨hp.1, fun h => hp.2
              (hpn1.mp h)⟩) hX, ?_⟩
            exact prophecyStar_unshiftBot hWFDn (by simpa [projCtx, hbot] using c2)
          · rename_i hout
            obtain ⟨-, hT2e, hΓe, a⟩ := hEr hout
            have hpe : r ∉ pnTy (Choreo.eraseP q t) := by rw [Choreo.mem_pnTy_eraseP_iff hrq]; exact hp.1
            obtain ⟨X, hX, c2⟩ := proj_spineRetight_other hDn hWFFn hrq m2 hΓe hT2e
              (ProjChoreo.agree a h2)
            obtain ⟨Y, rfl⟩ := lem_proj_shift_recover hX hpe
            refine ⟨Y, .letIn_obs _ _ _ _ Y (by rw [not_or]; exact ⟨hpe, fun h => hp.2
              (hpn1.mp h)⟩) hX, ?_⟩
            exact prophecyStar_unshiftBot hWFDn
              (by simpa [projCtx, projTy_bot_of_not_mem hpe] using c2)

end Other

end Choreff

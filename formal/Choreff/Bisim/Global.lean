import Choreff.Bisim.Collapse
import Choreff.Bisim.Transport
import Choreff.Prophecy.ProjCompleteness
import Choreff.Bisim.HandlerErase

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

-- ─── the evaluation spine ───────────────────────────────────────────────────
--
-- Evaluation positions: `V •`, `if_p • …`, `let x = • in M`, `handle • with H`,
-- `let x = M in •`, `select_{p,q} l •`.  Values, branches and handler clauses are
-- off the spine.

/-- Re-tighten, at `q`, every `let` on the evaluation spine whose bound term no
longer involves `q`, and every handler on it in which `q` has no part (`HSlack`): erase
`q` from its continuation annotation (branch `handler-tight`). -/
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
  | Γ, .handle m h      =>
      if HSlack Γ q h then .handle (spineRetight q Γ m) (eraseH q h)
      else .handle (spineRetight q Γ m) h
  | _, .raise e v       => .raise e v
  | _, .call f ps       => .call f ps

section Narrow

variable {F : List CEffSig} {D : List CProcDef}

/-- **The spine-retightened term is typed, at the same type, and spine-tight at `q`.** -/
theorem spineRetight_typed (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) (q : PName)
    {Θ : PCtx} {Γ : TyCtx} {M : Choreo} {T : Ty} {ē : List Effect}
    (hM : TypedC F D Θ Γ M T ē) (hΓ : ∀ t ∈ Γ, TyEffNodup t) :
    ∀ {Γ' : TyCtx}, CtxSub Γ' Γ → (∀ t ∈ Γ', TyEffNodup t) →
      TypedC F D Θ Γ' (spineRetight q Γ' M) T ē ∧ SpineTight q Γ' (spineRetight q Γ' M) := by
  induction hM with
  | com Θ Γ a b α ha hb => intro Γ' _ _; exact ⟨.com _ _ a b α ha hb, trivial⟩
  | sel Θ Γ a b l m t ē ha hb hm ih =>
      intro Γ' hs hΓ'
      obtain ⟨h1, h2⟩ := ih hΓ hs hΓ'
      exact ⟨.sel _ _ a b l _ t ē ha hb h1, h2⟩
  | var Θ Γ x t hl hpn =>
      intro Γ' hs hΓ'
      exact ⟨TypedC.narrowCtx hWFF hWFD (.var _ _ x t hl hpn) hs, trivial⟩
  | const Θ Γ c a ha => intro Γ' _ _; exact ⟨.const _ _ c a ha, trivial⟩
  | abs Θ Γ t t' ps ē body hBody hNodup hPn ih =>
      intro Γ' hs hΓ'
      exact ⟨TypedC.narrowCtx hWFF hWFD (.abs _ _ t t' ps ē _ hBody hNodup hPn) hs, trivial⟩
  | app Θ Γ v m t t' ps ē hv hm ihv ihm =>
      intro Γ' hs hΓ'
      obtain ⟨hm1, hm2⟩ := ihm hΓ hs hΓ'
      exact ⟨.app _ _ _ _ t t' ps ē (TypedC.narrowCtx hWFF hWFD hv hs) hm1, hm2⟩
  | ite Θ Γ m m1 m2 a t ē ha hm hm1 hm2 ihm ih1 ih2 =>
      intro Γ' hs hΓ'
      obtain ⟨a1, a2⟩ := ihm hΓ hs hΓ'
      exact ⟨.ite _ _ _ _ _ a t ē ha a1 (TypedC.narrowCtx hWFF hWFD hm1 hs)
        (TypedC.narrowCtx hWFF hWFD hm2 hs), a2⟩
  | letIn Θ Γ t1 t2 m1 m2 ē ht hm1 hm2 ih1 ih2 =>
      intro Γ' hs hΓ'
      have hNd := lem_well_typed_TyEffNodup_EffRowNodup hWFF hWFD hm1 hΓ
      obtain ⟨a1, a2⟩ := ih1 hΓ hs hΓ'
      have hΓ1 : ∀ x ∈ t1 :: Γ, TyEffNodup x := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exacts [hNd.1, hΓ x hx]
      simp only [spineRetight]
      split
      · rename_i hin
        obtain ⟨b1, b2⟩ := ih2 hΓ1 (.cons (Or.inl rfl) hs) (by
          intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exacts [hNd.1, hΓ' x hx])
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
        obtain ⟨b1, b2⟩ := ih2 hΓ1 (.cons (Or.inr hSubT) hs) (by
          intro x hx; rcases List.mem_cons.mp hx with rfl | hx
          exacts [eraseP_nodup hNd.1, hΓ' x hx])
        refine ⟨.letIn _ _ (eraseP q t1) t2 _ _ ē hPnT a1' b1, fun _ => ?_, a2, b2⟩
        rw [hEq]; simp
  | call Θ Γ f ps qs t ē body hDef hLen hNodup hPn =>
      intro Γ' _ _; exact ⟨.call _ _ f ps qs t ē body hDef hLen hNodup hPn, trivial⟩
  | handle Θ Γ m h t ē qs rs sig hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn hEff hRet hm
      ihEff ihRet ihm =>
      intro Γ' hs hΓ'
      obtain ⟨m1, m2⟩ := ihm hΓ hs hΓ'
      have hH : TypedC F D Θ Γ' (.handle (spineRetight q Γ' m) h) t ē :=
        .handle _ _ _ h t ē qs rs sig hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn
          (TypedC.narrowCtx hWFF hWFD hEff (.cons (Or.inl rfl) (.cons (Or.inl rfl) hs)))
          (TypedC.narrowCtx hWFF hWFD hRet (.cons (Or.inl rfl) hs)) m1
      simp only [spineRetight]
      split
      · -- `q` has no part in the handler: erase it from `tk`
        rename_i hsl
        obtain ⟨-, -, -, hA⟩ := handle_slack_facts hWFF hWFD hΓ' hH hsl
        refine ⟨handle_erase_typed hWFF hWFD hΓ' hH hsl, m2, fun _ => ?_⟩
        rw [eraseH_contVarTy, pnTy_eraseP hA]; simp
      · rename_i hsl
        exact ⟨hH, m2, fun h' => absurd h' hsl⟩
  | raise Θ Γ sig eff v hSig hName hLen hNodup hPs hV ihV =>
      intro Γ' hs hΓ'
      exact ⟨TypedC.narrowCtx hWFF hWFD (.raise _ _ sig eff _ hSig hName hLen hNodup hPs hV) hs,
        trivial⟩
  | sub Θ Γ m t₁ t₂ ē₁ ē₂ hm hts hes ih =>
      intro Γ' hs hΓ'
      obtain ⟨h1, h2⟩ := ih hΓ hs hΓ'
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
      simp only [spineRetight]
      split
      · simp only [pnChoreo, Finset.mem_union]
        rw [spineRetight_pn_ne hpq m a, pnCHandler_eraseH_iff hpq, pnCHandler_agree h a]
      · simp only [pnChoreo, Finset.mem_union]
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
  | .handle m hd, Γ, Γ', a, h => by
      have hsl : HSlack Γ' p hd ↔ HSlack Γ p hd := by
        cases hd
        simp only [HSlack, CHandler.eff, CHandler.effVarTy, CHandler.effBody, CHandler.retVarTy,
          CHandler.retBody]
        rw [pnChoreo_agree _ (List.Forall₂.cons Iff.rfl (List.Forall₂.cons Iff.rfl a)),
          pnChoreo_agree _ (List.Forall₂.cons Iff.rfl a)]
      simp only [spineRetight]
      split
      · refine ⟨spineRetight_tight_ne hpq m a h.1, fun hs => ?_⟩
        rw [eraseH_contVarTy, mem_pnTy_eraseP_iff hpq]
        exact h.2 (hsl.mp ((HSlack_eraseH q hd).mp hs))
      · exact ⟨spineRetight_tight_ne hpq m a h.1, fun hs => h.2 (hsl.mp hs)⟩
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
      (by simp) (CtxSub.refl []) (by simp)).1

theorem spineRetightAll_tight (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) {Θ : PCtx}
    {T : Ty} {ē : List Effect} : ∀ (ps : List PName) {M : Choreo}, TypedC F D Θ [] M T ē →
      ∀ p ∈ ps, SpineTight p [] (spineRetightAll ps M)
  | [], _, _, _, h => by simp at h
  | q :: ps, M, hM, p, hp => by
      simp only [spineRetightAll, List.foldr_cons]
      by_cases hpq : p = q
      · subst hpq
        exact (spineRetight_typed hWFF hWFD p (spineRetightAll_typed hWFF hWFD ps hM) (by simp)
          (CtxSub.refl []) (by simp)).2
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
  | Γ', _, .handle m hd, h => by
      simp only [spineRetight]
      split
      · exact Finset.union_subset_union (spineRetight_pn q m h)
          ((pnCHandler_eraseH_sub q hd).trans (pnCHandler_mono hd h))
      · exact Finset.union_subset_union (spineRetight_pn q m h) (pnCHandler_mono hd h)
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


-- ─── erasing a list of processes ────────────────────────────────────────────

/-- Erase every process of `ps` (the absent handler participants of a `retEarly`). -/
def eraseAll (ps : List PName) (T : Ty) : Ty := ps.foldr eraseP T

section EraseAll

variable {F : List CEffSig} {D : List CProcDef}

/-- A term none of `ps` occurs in types at `eraseAll ps T`, at a row without their
effects. -/
theorem strengthenAll (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    {Θ : PCtx} {Γ : TyCtx} {M : Choreo} {T : Ty} {ē : List Effect}
    (hM : TypedC F D Θ Γ M T ē) : ∀ (ps : List PName), (∀ q ∈ ps, q ∉ pnChoreo Γ M) →
      ∃ ē', ē' ⊆ ē ∧ (∀ q ∈ ps, ∀ e ∈ ē', q ∉ e.params) ∧ TypedC F D Θ Γ M (eraseAll ps T) ē'
  | [], _ => ⟨ē, List.Subset.refl _, by simp, hM⟩
  | q :: ps, h => by
      obtain ⟨ē₁, hsub, hno, h1⟩ := strengthenAll hWFF hWFD hM ps (fun x hx => h x (by simp [hx]))
      have hS := strengthen hWFF hWFD h1 (h q (by simp))
      refine ⟨eraseRow q ē₁, fun x hx => hsub (eraseRow_sub q ē₁ hx), ?_,
        lem_pctx_extend F D _ Θ _ _ _ _ hS (Finset.erase_subset _ _)⟩
      intro x hx e he
      rcases List.mem_cons.mp hx with rfl | hx
      · have := (List.mem_filter.mp he).2
        simpa using this
      · exact hno x hx e (eraseRow_sub q ē₁ he)

theorem eraseAll_nodup {T : Ty} (h : TyEffNodup T) : ∀ (ps : List PName), TyEffNodup (eraseAll ps T)
  | [] => h
  | _ :: ps => eraseP_nodup (eraseAll_nodup h ps)

theorem mem_pnTy_eraseAll {x : PName} {T : Ty} : ∀ (ps : List PName), x ∉ ps →
    (x ∈ pnTy (eraseAll ps T) ↔ x ∈ pnTy T)
  | [], _ => Iff.rfl
  | q :: ps, h => by
      have hxq : x ≠ q := fun e => h (by simp [e])
      show x ∈ pnTy (eraseP q (eraseAll ps T)) ↔ _
      rw [mem_pnTy_eraseP_iff hxq]
      exact mem_pnTy_eraseAll ps (fun hx => h (by simp [hx]))

theorem pnTy_eraseAll_sub {T : Ty} : ∀ (ps : List PName), pnTy (eraseAll ps T) ⊆ pnTy T
  | [] => Finset.Subset.refl _
  | q :: ps => (pnTy_eraseP_sub q _).trans (pnTy_eraseAll_sub ps)

/-- Typed at `T` without the processes of `ps`: `eraseAll ps T` is a subtype of `T`,
and mentions none of them. -/
theorem eraseAll_props (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    {Θ : PCtx} {Γ : TyCtx} {M : Choreo} {T : Ty} {ē : List Effect}
    (hM : TypedC F D Θ Γ M T ē) (hNd : TyEffNodup T) (hT : pnTy T ⊆ Θ) :
    ∀ (ps : List PName), (∀ q ∈ ps, q ∉ pnChoreo Γ M) →
      TySub Θ (eraseAll ps T) T ∧ ∀ q ∈ ps, q ∉ pnTy (eraseAll ps T)
  | [], _ => ⟨TySub.refl T hT hNd, by simp⟩
  | q :: ps, h => by
      obtain ⟨ih1, ih2⟩ := eraseAll_props hWFF hWFD hM hNd hT ps (fun x hx => h x (by simp [hx]))
      obtain ⟨ē₁, -, -, h1⟩ := strengthenAll hWFF hWFD hM ps (fun x hx => h x (by simp [hx]))
      have hA := avoid_of_typed hWFF hWFD h1 (h q (by simp))
      have hE : pnTy (eraseAll ps T) ⊆ Θ := (pnTy_eraseAll_sub ps).trans hT
      refine ⟨TySub.trans _ _ _ (eraseP_sub hA hE (eraseAll_nodup hNd ps)) ih1, ?_⟩
      intro x hx
      show x ∉ pnTy (eraseP q (eraseAll ps T))
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [pnTy_eraseP hA]; simp
      · exact fun hc => ih2 x hx (pnTy_eraseP_sub q _ hc)

end EraseAll

section EraseAllTyped

variable {F : List CEffSig} {D : List CProcDef}

/-- `letIn_erase_typed` for a list of processes none of which occurs in the bound term. -/
theorem letIn_eraseAll_typed (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    {Θ : PCtx} {Γ : TyCtx} (hΓ : ∀ t ∈ Γ, TyEffNodup t) {t T : Ty} {ē : List Effect}
    {m1 m2 : Choreo} (hT : TypedC F D Θ Γ (.letIn t m1 m2) T ē) (ps : List PName)
    (hps : ∀ q ∈ ps, q ∉ pnChoreo Γ m1) :
    TypedC F D Θ Γ (.letIn (eraseAll ps t) m1 m2) T ē := by
  obtain ⟨ht, hNdt, hm1, hm2⟩ := lem_inv_letIn hWFF hWFD hΓ hT
  have hNd := lem_well_typed_TyEffNodup_EffRowNodup hWFF hWFD hm1 hΓ
  obtain ⟨ē', hsub, -, h1⟩ := strengthenAll hWFF hWFD hm1 ps hps
  obtain ⟨hSubT, -⟩ := eraseAll_props hWFF hWFD hm1 hNdt ht ps hps
  have hPnT : pnTy (eraseAll ps t) ⊆ Θ := (pnTy_eraseAll_sub ps).trans ht
  have hEffPn := (lem_pn_in_pctx hWFF hWFD hm1).2.2
  exact .letIn _ _ (eraseAll ps t) T _ _ ē hPnT
    (.sub _ _ _ _ _ _ _ h1 (TySub.refl _ hPnT (eraseAll_nodup hNdt ps)) ⟨hEffPn, hsub, hNd.2⟩)
    (TypedC.narrowCtx hWFF hWFD hm2
      (.cons (Or.inr (TySub.rebase hSubT (Finset.Subset.refl _))) (CtxSub.refl Γ)))

/-- The absent participants of an inert handler. -/
def absentOf (Γ : TyCtx) (h : CHandler) (m : Choreo) : List PName :=
  h.eff.params.filter (fun s => s ∉ pnChoreo Γ m)

/-- The tight result of `retEarly` is typed wherever the handler is: `retEarly`'s own
result, re-annotated without the absent participants. -/
theorem retEarly_tight_holeTyped (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    {G : TyCtx} {h : CHandler} {m : Choreo} (hCond : ¬ (h.eff.params.toFinset ⊆ pnChoreo G m)) :
    HoleTyped F D G (.handle m h) (.letIn (eraseAll (absentOf G h m) h.retVarTy) m h.retBody) := by
  intro hG Θ' τ' ē' hT
  have hLet := lem_preservationSmall F D hWFF hWFD hG _ _ _ hT (ChoreoRed.retEarly h m hCond)
  exact letIn_eraseAll_typed hWFF hWFD hG hLet _ (fun q hq => by
    simpa [absentOf] using (List.mem_filter.mp hq).2)

end EraseAllTyped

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
    (hTight : ∀ r, Choreo.SpineTight r [] M₁) (hRT : StepRetTight M₁ M₂) :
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
      exact Or.inl (projection_completeness_red hDn hWFFn hT hRed (hRT _ _ _ _ rfl rfl) ⟨p, hp, hStp.toA (tc p)⟩
        (by simp) hN₁ hN₂ hps)
  | com p q ctx m m' hRed hSp hSq =>
      have tc := fun r => (Choreo.SpineTight.fill r ctx [] m (hTight r)).1
      exact Or.inl (projection_completeness_red hDn hWFFn hT hRed (hRT _ _ _ _ rfl rfl)
        ⟨hSp.toA (tc p), hSq.toA (tc q)⟩ (by simp) hN₁ hN₂ hps)
  | sel p q l ctx m m' hRed hSp hSq =>
      have tc := fun r => (Choreo.SpineTight.fill r ctx [] m (hTight r)).1
      exact Or.inl (projection_completeness_red hDn hWFFn hT hRed (hRT _ _ _ _ rfl rfl)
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


-- ─── re-tightening a handler at another process: annotations only ──────────

/-- A choreography type projects to an arrow exactly when the process occurs in it. -/
theorem eraseTy_projTy_arrow (T1 : Choreo.Ty) (ps : List PName) (ē : List Effect)
    (T2 : Choreo.Ty) (r : PName) :
    Network.eraseTy (projTy (.arrow T1 ps ē T2) r) =
      if r ∈ pnTy (.arrow T1 ps ē T2) then .arrow .bot [] .bot else .bot := by
  have hiff : (r ∈ ps ∨ r ∈ pnTy T1 ∨ r ∈ pnTy T2 ∨ ē.any (fun e => r ∈ e.params)) ↔
      r ∈ pnTy (.arrow T1 ps ē T2) := by
    simp only [Choreo.pnTy, Finset.mem_union, List.mem_toFinset, Choreo.pnEffRow_mem_iff',
      Choreo.pnEff, List.any_eq_true, decide_eq_true_eq]
    tauto
  simp only [projTy]
  by_cases h : r ∈ pnTy (.arrow T1 ps ē T2)
  · rw [if_pos (hiff.mpr h), if_pos h]; rfl
  · rw [if_neg (fun c => h (hiff.mp c)), if_neg h]; rfl

/-- Re-tightening at `q` changes `r`'s projection of a type only inside arrows. -/
theorem eraseTy_projTy_eraseP {q r : PName} (hrq : r ≠ q) (T : Choreo.Ty) :
    Network.eraseTy (projTy (Choreo.eraseP q T) r) = Network.eraseTy (projTy T r) := by
  cases T with
  | baseat α a => rfl
  | arrow t ps e t' =>
      have h := Choreo.mem_pnTy_eraseP_iff hrq (.arrow t ps e t')
      show Network.eraseTy (projTy (.arrow t _ _ _) r) = _
      rw [eraseTy_projTy_arrow, eraseTy_projTy_arrow]
      simp only [Choreo.eraseP] at h
      rw [if_congr h rfl rfl]

section HandlerOther

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D}

/-- **Erasing `q` from a handler's continuation annotation changes `r ≠ q`'s projection
only up to annotation erasure**: `⟦tk⟧_r` appears as the in-scope handler's annotation,
or as the observer `fix`'s self type and `λk` domain, and it stays an arrow or `⊥`. -/
theorem proj_handle_eraseH {q r : PName} (hrq : r ≠ q) {Γ : Choreo.TyCtx}
    {m : Choreo.Choreo} {h : Choreo.CHandler} {P : Network.Proc}
    (hP : ProjChoreo F D hWFF hWFD r Γ (.handle m h) P) :
    ∃ P', ProjChoreo F D hWFF hWFD r Γ (.handle m (Choreo.eraseH q h)) P' ∧
      Network.eraseProc P = Network.eraseProc P' := by
  cases h with
  | mk e tx tk be tr br =>
  have hkE := eraseTy_projTy_eraseP hrq tk
  have hmem : r ∈ pnTy (Choreo.eraseP q tk) ↔ r ∈ pnTy tk := Choreo.mem_pnTy_eraseP_iff hrq tk
  have a : CtxAgree r (tk :: tx :: Γ) (Choreo.eraseP q tk :: tx :: Γ) :=
    List.Forall₂.cons hmem.symm (Choreo.CtxAgree.refl r _)
  have hpnH := Choreo.pnCHandler_eraseH_iff (Γ := Γ) hrq (.mk e tx tk be tr br)
  cases hP with
  | handle_in _ _ _ PM nh hps hM hh =>
      cases hh with
      | mk _ _ _ _ _ _ _ eff' bodyEff bodyRet hE hBe hBr =>
        refine ⟨_, .handle_in _ _ _ _ _ hps hM (ProjHandlerInScope.mk (F := F) (D := D)
          (hWFF := hWFF) (hWFD := hWFD) (p := r) Γ e tx (Choreo.eraseP q tk) tr be br eff' bodyEff
          bodyRet hE (ProjChoreo.agree a hBe) hBr), ?_⟩
        simp [Network.eraseProc, Network.eraseHandler, hkE]
  | handle_handler _ _ _ PM fixProc hps hpn hM hh =>
      cases hh with
      | mk _ _ _ _ _ _ _ bodyEff bodyRet merged hBe hBr hMerge =>
        refine ⟨_, .handle_handler _ _ _ _ _ hps
          (by simp only [Finset.mem_union] at hpn ⊢; rw [hpnH]; exact hpn) hM
          (ProjHandlerOutOfScope.mk (F := F) (D := D) (hWFF := hWFF) (hWFD := hWFD) (p := r)
            Γ e tx (Choreo.eraseP q tk) tr be br bodyEff bodyRet merged (ProjChoreo.agree a hBe)
            hBr hMerge), ?_⟩
        simp [Network.eraseProc, Network.eraseVal, Choreo.CHandler.contVarTy, hkE]
  | handle_bot _ _ _ hps hpn =>
      exact ⟨_, .handle_bot _ _ _ hps
        (by simp only [Finset.mem_union] at hpn ⊢; rw [hpnH]; exact hpn), rfl⟩

end HandlerOther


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
      have hWFDn := proj_WFDef_preservation hWFD hDn
      obtain ⟨Θ₁, T₁, ē₁, -, hTin, -⟩ := Choreo.lem_effectsToContexts
        (ctx := .frame (.handle h) .nil) hWFF hWFD hΓ (by simpa [Choreo.EvalCtx.fill] using hT)
      simp only [Choreo.EvalCtx.boundVariables, List.nil_append] at hTin
      obtain ⟨nN, hN⟩ := proj_frame_hole hΓ (.handle h) hTin hP
      obtain ⟨nN', hN', -⟩ := proj_spineRetight_other hDn hWFFn hrq m hΓ hTin hN
      obtain ⟨P₁, hP₁, c₁⟩ := spine_frame_lift hDn hWFFn hΓ (.handle h) hT hP hN hN'
        (Choreo.spineRetight_pn q m (Choreo.CtxPnSub.refl Γ))
        (Choreo.spineRetight_pn_ne hrq m (Choreo.CtxAgree.refl r Γ))
        (fun hTN => by
          obtain ⟨X, hX, c⟩ := proj_spineRetight_other hDn hWFFn hrq m hΓ hTN hN
          obtain rfl := ProjChoreo.inj_eq hX hN'; exact c)
      simp only [Choreo.Frame.fill] at hP₁
      have hTE := (Choreo.spineRetight_typed hWFF hWFD q hT hΓ (Choreo.CtxSub.refl Γ) hΓ).1
      simp only [Choreo.spineRetight] at hTE ⊢
      split
      · -- `q` has no part in the handler: its `tk` loses `q`, which changes `r`'s
        -- projection only in arrow annotations — one retyping step
        rename_i hsl
        rw [if_pos hsl] at hTE
        obtain ⟨P₂, hP₂, hE⟩ := proj_handle_eraseH hrq hP₁
        refine ⟨P₂, hP₂, c₁.append (.single (.retype _ _ ?_ ?_ hE))⟩
        · exact preservation_prophecy_star hWFFn hWFDn c₁
            (proj_type_preservation F D hWFF hWFD hΓ D_n hDn hT r P hP)
        · exact proj_type_preservation F D hWFF hWFD hΓ D_n hDn hTE r P₂ hP₂
      · exact ⟨P₁, hP₁, c₁⟩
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
      have hT1' := (Choreo.spineRetight_typed hWFF hWFD q hT1 hΓ (Choreo.CtxSub.refl Γ) hΓ).1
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


-- ─── the observer of a handler with nothing left to do ──────────────────────

/-- `RedStarAt.fixBotCollapse` at any annotations: an out-of-scope handler projection
whose merged clauses are `⊥`, applied to `⊥`, computes to `⊥` (one `pFix`, one β). -/
theorem RedStarAt.fixCollapse {FSig : List Network.EffSig} {D : List Network.ProcDef}
    {Θ : Network.PCtx} (hWFF : Network.WFEffSigs FSig) (hWFD : Network.WFProcDefs FSig D)
    (tf ta tk tx : Network.Ty) :
    RedStarAt FSig D Θ
      (.app (.val (.fix tf ta ((Network.Proc.val (.lam tk (Network.Proc.val .bot))).app
        (Network.Proc.val (.lam tx ((Network.Proc.val (.var 2)).app
          (Network.Proc.val .bot))))))) (.val .bot))
      (.val .bot) := by
  refine RedStarAt.trans hWFF hWFD
    (RedStarAt.ofRed (fun _ _ _ _ => .compute _ _ (.pFix _ _ _ _))) ?_
  simp only [Network.substProc, Network.substVal]
  refine RedStarAt.trans hWFF hWFD (RedStarAt.beta _ _ _) ?_
  simp only [Network.substProc, Network.substVal]
  exact RedStarAt.rfl' _

-- ─── the chain at the process that left: only collapses ─────────────────────

section Self

open Network (Proc WFProcDefs WFEffSigs)

variable {F : List Choreo.CEffSig} {Dc : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F Dc}
  {FSig : List Network.EffSig} {D : List Network.ProcDef} {Θn : Network.PCtx}

/-- **At the process `p` that left, the network reaches the projection of the spine
re-tightening at `p`** by β-reducing `(λx. P₂) ⊥` and collapsing (`proj_retight`,
restricted to the evaluation spine).  No annotation changes at `p`. -/
theorem proj_spineRetight_self (hWFFn : WFEffSigs FSig) (hWFDn : WFProcDefs FSig D) (p : PName) :
    ∀ (M : Choreo.Choreo) {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} {T : Choreo.Ty}
      {ē : List Effect} {P : Proc},
      Choreo.TypedC F Dc Θ Γ M T ē → (∀ t ∈ Γ, Choreo.TyEffNodup t) →
      ProjChoreo F Dc hWFF hWFD p Γ M P →
      ∃ P', ProjChoreo F Dc hWFF hWFD p Γ (Choreo.spineRetight p Γ M) P' ∧
        RedStarAt FSig D Θn P P'
  | .val V, _, _, _, _, P, _, _, hP => ⟨P, by simpa [Choreo.spineRetight] using hP, RedStarAt.rfl' _⟩
  | .raise e V, _, _, _, _, P, _, _, hP =>
      ⟨P, by simpa [Choreo.spineRetight] using hP, RedStarAt.rfl' _⟩
  | .call f ps, _, _, _, _, P, _, _, hP =>
      ⟨P, by simpa [Choreo.spineRetight] using hP, RedStarAt.rfl' _⟩
  | .app V m, Θ, Γ, T, ē, P, hT, hΓ, hP => by
      obtain ⟨t, ps, hTV, hTm⟩ := Choreo.lem_inv_app hWFF hWFD hΓ hT
      simp only [Choreo.spineRetight]
      cases hP with
      | app_in _ _ _ v P0 hpc h1 h2 =>
          obtain ⟨Q0, hQ0, r0⟩ := proj_spineRetight_self hWFFn hWFDn p m hTm hΓ h2
          by_cases hc : p ∈ pnVal Γ V ∨ p ∈ pnChoreo Γ (Choreo.spineRetight p Γ m)
          · exact ⟨_, .app_in _ _ _ _ _ hc h1 hQ0, RedStarAt.frame hWFFn hWFDn (.appR v) r0⟩
          · refine ⟨_, .app_bot _ _ _ _ _ hc h1 hQ0, ?_⟩
            rw [not_or] at hc
            rw [(lem_proj_bot_val h1).mpr hc.1] at *
            rw [(lem_proj_bot hQ0).mpr hc.2] at r0
            exact RedStarAt.appCollapse hWFFn hWFDn (RedStarAt.rfl' _) r0
      | app_bot _ _ _ v P0 hpc h1 h2 =>
          obtain ⟨Q0, hQ0, -⟩ := proj_spineRetight_self hWFFn hWFDn p m hTm hΓ h2
          have hc : ¬(p ∈ pnVal Γ V ∨ p ∈ pnChoreo Γ (Choreo.spineRetight p Γ m)) := by
            intro h; apply hpc
            exact h.imp id (Choreo.spineRetight_pn p m (Choreo.CtxPnSub.refl Γ) ·)
          exact ⟨_, .app_bot _ _ _ _ _ hc h1 hQ0, RedStarAt.rfl' _⟩
  | .letIn t m1 m2, Θ, Γ, T, ē, P, hT, hΓ, hP => by
      obtain ⟨ht, hNd, hT1, hT2⟩ := Choreo.lem_inv_letIn hWFF hWFD hΓ hT
      have hΓt : ∀ x ∈ t :: Γ, Choreo.TyEffNodup x := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exacts [hNd, hΓ x hx]
      cases hP with
      | letIn_in _ _ _ _ P1 P2 hpc h1 h2 =>
          obtain ⟨P1', hP1', r1⟩ := proj_spineRetight_self hWFFn hWFDn p m1 hT1 hΓ h1
          simp only [Choreo.spineRetight]
          split
          · rename_i hin
            obtain ⟨P2', hP2', r2⟩ := proj_spineRetight_self hWFFn hWFDn p m2 hT2 hΓt h2
            refine ⟨_, .letIn_in _ t _ _ _ _ (Or.inr hin) hP1' hP2', ?_⟩
            exact RedStarAt.trans hWFFn hWFDn
              (RedStarAt.frame hWFFn hWFDn (.appL P1) (RedStarAt.lam hWFFn hWFDn _ r2))
              (RedStarAt.frame hWFFn hWFDn (.appR (.lam _ P2')) r1)
          · rename_i hout
            have hT1r := (Choreo.spineRetight_typed hWFF hWFD p hT1 hΓ (Choreo.CtxSub.refl Γ) hΓ).1
            have hA := Choreo.avoid_of_typed hWFF hWFD hT1r hout
            have hEq := Choreo.pnTy_eraseP hA
            have hpE : p ∉ pnTy (Choreo.eraseP p t) := by rw [hEq]; simp
            rw [(lem_proj_bot hP1').mpr hout] at r1
            have hVty : Choreo.TypedC F Dc Θ (Choreo.eraseP p t :: Γ) (.val (.var 0)) t [] :=
              .sub _ _ _ _ t [] []
                (.var _ _ 0 _ rfl (by rw [hEq]; exact (Finset.erase_subset _ _).trans ht))
                (Choreo.eraseP_sub hA ht hNd)
                ⟨by simp [Choreo.pnEffRow], List.Subset.refl _, by simp [Choreo.EffRowNodup]⟩
            have hVp : ProjVal F Dc hWFF hWFD p (Choreo.eraseP p t :: Γ) (.var 0) .bot :=
              .var_bot _ 0 rfl hpE
            have h2s := ProjChoreo.shift (Γ := Γ) [Choreo.eraseP p t] [t] (M := m2)
              (by simpa using h2)
            simp only [List.length_singleton, List.singleton_append, List.cons_append] at h2s
            obtain ⟨X, hX, -⟩ := proj_choreo_subst_total F Dc hWFF hWFD Θ
              (Choreo.eraseP p t :: Γ) t (.var 0) p hVty .bot hVp [] _ _ (by simpa using h2s)
            have rX := (proj_choreo_subst_red (FSig := FSig) (D := D) (Θ := Θn) F Dc hWFF hWFD
              hWFFn hWFDn Θ (Choreo.eraseP p t :: Γ) t (.var 0) p hVty .bot hVp [] _ _
              (by simpa using h2s) X hX).1
            simp only [List.length_nil, List.nil_append] at hX rX
            rw [Choreo.substChoreo_var_shift 0 m2] at hX
            have hT2w := Choreo.lem_weakening_general F Dc Θ Γ [Choreo.eraseP p t] [t] m2 T ē
              (by simpa using hT2)
            simp only [List.length_singleton, List.singleton_append, List.cons_append] at hT2w
            have hT2E := Choreo.lem_varSub_choreo F Dc hWFF hWFD Θ Θ _ _ _ _ _ _ hT2w hVty
            rw [Choreo.substChoreo_var_shift 0 m2] at hT2E
            have hΓE : ∀ x ∈ Choreo.eraseP p t :: Γ, Choreo.TyEffNodup x := by
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              exacts [Choreo.eraseP_nodup hNd, hΓ x hx]
            obtain ⟨P2'', hP2'', r2⟩ := proj_spineRetight_self hWFFn hWFDn p m2 hT2E hΓE hX
            obtain ⟨Y, rfl⟩ := lem_proj_shift_recover hP2'' hpE
            refine ⟨Y, .letIn_obs _ _ _ _ Y (by rw [not_or]; exact ⟨hpE, hout⟩) hP2'', ?_⟩
            refine RedStarAt.trans hWFFn hWFDn
              (RedStarAt.frame hWFFn hWFDn (.appR (.lam _ P2)) r1)
              (RedStarAt.trans hWFFn hWFDn (RedStarAt.beta _ P2 .bot) ?_)
            refine RedStarAt.unshiftBot hWFDn ?_
            rw [← Network.substProc_bot_shift 0 P2]
            exact RedStarAt.trans hWFFn hWFDn rX r2
      | letIn_obs _ _ _ _ P2 hpc h2 =>
          have hout : p ∉ pnChoreo Γ (Choreo.spineRetight p Γ m1) := fun h =>
            hpc (Or.inr (Choreo.spineRetight_pn p m1 (Choreo.CtxPnSub.refl Γ) h))
          rw [not_or] at hpc
          simp only [Choreo.spineRetight]
          rw [if_neg hout, Choreo.eraseP_of_not_mem hpc.1]
          obtain ⟨P2', hP2', r2⟩ := proj_spineRetight_self hWFFn hWFDn p m2 hT2 hΓt h2
          obtain ⟨Y, rfl⟩ := lem_proj_shift_recover hP2' hpc.1
          exact ⟨Y, .letIn_obs _ _ _ _ Y (by rw [not_or]; exact ⟨hpc.1, hout⟩) hP2',
            RedStarAt.unshiftBot hWFDn r2⟩
  | .ite q m m1 m2, Θ, Γ, T, ē, P, hT, hΓ, hP => by
      obtain ⟨-, hTm, -, -⟩ := Choreo.lem_inv_ite hT
      simp only [Choreo.spineRetight]
      cases hP with
      | ite_owner _ _ _ _ PM PM1 PM2 h0 h1 h2 =>
          obtain ⟨Q0, hQ0, r0⟩ := proj_spineRetight_self hWFFn hWFDn p m hTm hΓ h0
          exact ⟨_, .ite_owner _ _ _ _ _ _ _ hQ0 h1 h2,
            RedStarAt.frame hWFFn hWFDn (.ite PM1 PM2) r0⟩
      | ite_obs_in _ _ _ _ PM PM1 PM2 merged hpM _ hpq h0 h1 h2 hMerge =>
          obtain ⟨Q0, hQ0, r0⟩ := proj_spineRetight_self hWFFn hWFDn p m hTm hΓ h0
          by_cases hc : p ∈ pnChoreo Γ (Choreo.spineRetight p Γ m)
          · exact ⟨_, .ite_obs_in _ _ _ _ _ _ _ _ hc q hpq hQ0 h1 h2 hMerge,
              RedStarAt.frame hWFFn hWFDn (.appR (.lam .bot (Network.shiftProc 0 1 merged))) r0⟩
          · refine ⟨_, .ite_obs_out _ _ _ _ _ _ _ hc q hpq h1 h2 hMerge, ?_⟩
            rw [(lem_proj_bot hQ0).mpr hc] at r0
            exact RedStarAt.lamappCollapseShift hWFFn hWFDn r0 (RedStarAt.rfl' _)
      | ite_obs_out _ _ _ _ PM1 PM2 merged hpM _ hpq h1 h2 hMerge =>
          have hc : p ∉ pnChoreo Γ (Choreo.spineRetight p Γ m) := fun h =>
            hpM (Choreo.spineRetight_pn p m (Choreo.CtxPnSub.refl Γ) h)
          exact ⟨_, .ite_obs_out _ _ _ _ _ _ _ hc q hpq h1 h2 hMerge, RedStarAt.rfl' _⟩
  | .select q r l m, Θ, Γ, T, ē, P, hT, hΓ, hP => by
      obtain ⟨-, -, hTm⟩ := Choreo.lem_inv_sel hT
      simp only [Choreo.spineRetight]
      cases hP with
      | select_sender _ _ _ _ PM hpq h0 =>
          obtain ⟨Q0, hQ0, r0⟩ := proj_spineRetight_self hWFFn hWFDn p m hTm hΓ h0
          exact ⟨_, .select_sender _ _ _ _ _ hpq hQ0, RedStarAt.select hWFFn hWFDn _ _ r0⟩
      | select_receiver _ _ _ _ PM hpq h0 =>
          obtain ⟨Q0, hQ0, r0⟩ := proj_spineRetight_self hWFFn hWFDn p m hTm hΓ h0
          exact ⟨_, .select_receiver _ _ _ _ _ hpq hQ0,
            by simpa using RedStarAt.offerBranch hWFFn hWFDn q [] [] l r0⟩
      | select_obs _ _ _ _ _ PM hpq hpr h0 =>
          obtain ⟨Q0, hQ0, r0⟩ := proj_spineRetight_self hWFFn hWFDn p m hTm hΓ h0
          exact ⟨_, .select_obs _ _ _ _ _ _ hpq hpr hQ0, r0⟩
  | .handle m hd, Θ, Γ, T, ē, P, hT, hΓ, hP => by
      obtain ⟨Θ₁, T₁, ē₁, -, hTin, -⟩ := Choreo.lem_effectsToContexts
        (ctx := .frame (.handle hd) .nil) hWFF hWFD hΓ (by simpa [Choreo.EvalCtx.fill] using hT)
      simp only [Choreo.EvalCtx.boundVariables, List.nil_append] at hTin
      simp only [Choreo.spineRetight]
      split
      · -- `p` has no part in the handler: after the erasure it leaves the term, and the
        -- observer's `(fix …) ⊥` computes to `⊥`
        rename_i hsl
        obtain ⟨hpm, hpx, hpr, hA⟩ := Choreo.handle_slack_facts hWFF hWFD hΓ hT hsl
        have hpm' : p ∉ pnChoreo Γ (Choreo.spineRetight p Γ m) := fun h =>
          hpm (Choreo.spineRetight_pn p m (Choreo.CtxPnSub.refl Γ) h)
        have hnot : p ∉ pnChoreo Γ (Choreo.spineRetight p Γ m) ∪
            Choreo.pnCHandler Γ (Choreo.eraseH p hd) := by
          simp only [Finset.mem_union, not_or]
          exact ⟨hpm', Choreo.pnCHandler_eraseH_not_mem hsl hpx hpr hA⟩
        have hps' : p ∉ (Choreo.eraseH p hd).eff.params := by cases hd; exact hsl.1
        refine ⟨_, .handle_bot _ _ _ hps' hnot, ?_⟩
        cases hP with
        | handle_in _ _ _ PM nh hps _ _ => exact absurd hps hsl.1
        | handle_bot _ _ _ _ _ => exact RedStarAt.rfl' _
        | handle_handler _ _ _ PM fixProc hps hpn hM hh =>
            rw [(lem_proj_bot hM).mpr hpm]
            cases hh with
            | mk _ eff tx tk tr eb rb bodyEff bodyRet merged hEb hRb hMerge =>
                have hRbot : bodyRet = .val .bot := (lem_proj_bot hRb).mpr hsl.2.2
                rw [hRbot] at hMerge
                simp only [Network.shiftProc, Network.shiftVal] at hMerge
                generalize Network.shiftProc 2 1 bodyEff = X at hMerge
                cases hMerge
                exact RedStarAt.fixCollapse hWFFn hWFDn _ _ _ _
      · rename_i hsl
        cases hP with
        | handle_in _ _ _ PM nh hps hM hh =>
            obtain ⟨PM', hPM', rM⟩ := proj_spineRetight_self hWFFn hWFDn p m hTin hΓ hM
            exact ⟨_, .handle_in _ _ _ _ _ hps hPM' hh, RedStarAt.frame hWFFn hWFDn (.handle _) rM⟩
        | handle_handler _ _ _ PM fixProc hps hpn hM hh =>
            obtain ⟨PM', hPM', rM⟩ := proj_spineRetight_self hWFFn hWFDn p m hTin hΓ hM
            have rTop := RedStarAt.frame hWFFn hWFDn (.appR fixProc) rM
            by_cases hc : p ∈ pnChoreo Γ (Choreo.spineRetight p Γ m) ∪ Choreo.pnCHandler Γ hd
            · exact ⟨_, .handle_handler _ _ _ _ _ hps hc hPM' hh, rTop⟩
            · -- `p` leaves the term: everything collapses to `⊥`
              simp only [Finset.mem_union, not_or] at hc
              refine ⟨_, .handle_bot _ _ _ hps (by simp only [Finset.mem_union, not_or]; exact hc),
                ?_⟩
              refine RedStarAt.trans hWFFn hWFDn rTop ?_
              rw [(lem_proj_bot hPM').mpr hc.1]
              cases hh with
              | mk _ eff tx tk tr eb rb bodyEff bodyRet merged hEb hRb hMerge =>
                  have hEbot : bodyEff = .val .bot := by
                    refine (lem_proj_bot hEb).mpr (fun hx => hc.2 ?_)
                    simp only [Choreo.pnCHandler, Finset.mem_union]
                    exact Or.inl (Or.inl (Or.inr hx))
                  have hRbot : bodyRet = .val .bot := by
                    refine (lem_proj_bot hRb).mpr (fun hx => hc.2 ?_)
                    simp only [Choreo.pnCHandler, Finset.mem_union]
                    exact Or.inr hx
                  have hmbot : merged = .val .bot := by
                    rw [hEbot, hRbot] at hMerge
                    cases hMerge with
                    | merge_bot => rfl
                  have htk : projTy tk p = .bot := projTy_bot_of_not_mem (fun hx => hc.2 (by
                    simp only [Choreo.pnCHandler, Finset.mem_union]
                    exact Or.inl (Or.inl (Or.inl (Or.inr hx)))))
                  have htx : projTy tx p = .bot := projTy_bot_of_not_mem (fun hx => hc.2 (by
                    simp only [Choreo.pnCHandler, Finset.mem_union]
                    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))))
                  have htr : projTy tr p = .bot := projTy_bot_of_not_mem (fun hx => hc.2 (by
                    simp only [Choreo.pnCHandler, Finset.mem_union]
                    exact Or.inl (Or.inr hx)))
                  rw [hmbot, htk, htx, htr]
                  exact RedStarAt.fixBotCollapse hWFFn hWFDn
        | handle_bot _ _ _ hps hpn =>
            have hc : p ∉ pnChoreo Γ (Choreo.spineRetight p Γ m) ∪ Choreo.pnCHandler Γ hd := by
              intro hx
              refine hpn ?_
              simp only [Finset.mem_union] at hx ⊢
              exact hx.imp (Choreo.spineRetight_pn p m (Choreo.CtxPnSub.refl Γ) ·) id
            exact ⟨_, .handle_bot _ _ _ hps hc, RedStarAt.rfl' _⟩

end Self


-- ─── the global relation and the completeness half ──────────────────────────

section GlobalSim

open Prophecy (ProphecyProcRedStar)

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D} {D_n : List Network.ProcDef}

variable (F D) in
/-- The official state: typed, and tight on the evaluation spine at every process.
Handlers allowed. -/
def GOfficial (Θ : Choreo.PCtx) (T : Choreo.Ty) (ē : List Effect) (M : Choreo.Choreo) : Prop :=
  Choreo.TypedC F D Θ [] M T ē ∧ ∀ r, Choreo.SpineTight r [] M

variable (F D hWFF hWFD D_n) in
/-- **One** term for every process: each process `⇝*`-reaches its projection of `M`. -/
def GRel (Θ : Choreo.PCtx) (T : Choreo.Ty) (ē : List Effect) (M : Choreo.Choreo)
    (N : Network.Network) : Prop :=
  (∀ r, N.lookup r = none ↔ r ∉ Θ) ∧
  ∀ r P, N.lookup r = some P → ∃ Q, ProjChoreo F D hWFF hWFD r [] M Q ∧
    ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) [] (projTy T r) (projEffRow ē r) P Q

theorem GRel.pre {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M : Choreo.Choreo}
    {N N' : Network.Network}
    (hS : Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
      (fun r => (projTy T r, projEffRow ē r)) N N')
    (h : GRel F D hWFF hWFD D_n Θ T ē M N') : GRel F D hWFF hWFD D_n Θ T ē M N := by
  refine ⟨fun r => ?_, fun r P hP => ?_⟩
  · rw [← h.1 r]
    rcases hS r with ⟨hn, hn'⟩ | ⟨P, X, hP, hX, -⟩
    · rw [hn, hn']
    · rw [hP, hX]; simp
  · rcases hS r with ⟨hn, -⟩ | ⟨P₀, X, hP₀, hX, hc⟩
    · rw [hP] at hn; cases hn
    · rw [hP] at hP₀; cases hP₀
      obtain ⟨Q, hQ, hc'⟩ := h.2 r X hX
      exact ⟨Q, hQ, hc.append hc'⟩

/-- The chain for re-tightening at a whole list of processes. -/
theorem retightAll_chain (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) {Θ : Choreo.PCtx} {T : Choreo.Ty}
    {ē : List Effect} {M : Choreo.Choreo} (hM : Choreo.TypedC F D Θ [] M T ē) :
    ∀ (L : List PName) {r : PName} {Q : Network.Proc}, ProjChoreo F D hWFF hWFD r [] M Q →
      ∃ Q', ProjChoreo F D hWFF hWFD r [] (Choreo.spineRetightAll L M) Q' ∧
        ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) [] (projTy T r) (projEffRow ē r) Q Q'
  | [], _, Q, hQ => ⟨Q, hQ, .refl _⟩
  | q :: L, r, Q, hQ => by
      have hWFDn := proj_WFDef_preservation hWFD hDn
      obtain ⟨Q1, h1, c1⟩ := retightAll_chain hDn hWFFn hM L hQ
      have hML := Choreo.spineRetightAll_typed hWFF hWFD L hM
      show ∃ Q', ProjChoreo F D hWFF hWFD r [] (Choreo.spineRetight q [] (Choreo.spineRetightAll L M)) Q' ∧ _
      by_cases hrq : r = q
      · subst hrq
        obtain ⟨Q2, h2, r2⟩ := proj_spineRetight_self (FSig := projCEffSigs F) (D := D_n)
          (Θn := Θ \ {r}) hWFFn hWFDn r _ hML (by simp) h1
        have hT1 := proj_type_preservation F D hWFF hWFD (by simp) D_n hDn hML r Q1 h1
        exact ⟨Q2, h2, c1.append (r2 [] _ _ (by simpa [projCtx] using hT1))⟩
      · obtain ⟨Q2, h2, c2⟩ := proj_spineRetight_other hDn hWFFn hrq _ (by simp) hML h1
        exact ⟨Q2, h2, c1.append (by simpa [projCtx] using c2)⟩

/-- The official successor of a step: step, then re-tighten the spine everywhere. -/
theorem GOfficial.step (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect}
    {M M' : Choreo.Choreo} {μ : Choreo.EvalLabel}
    (hM : GOfficial F D Θ T ē M) (hStep : Choreo.ChoreoStep F D [] M μ M') :
    GOfficial F D Θ T ē (Choreo.spineRetightAll Θ.toList M') := by
  have hT' := Choreo.thm_preservation hWFF hWFD (by simp) M M' μ hM.1 hStep
  have hT'' := Choreo.spineRetightAll_typed hWFF hWFD Θ.toList hT'
  refine ⟨hT'', fun r => ?_⟩
  by_cases hr : r ∈ Θ
  · exact Choreo.spineRetightAll_tight hWFF hWFD _ hT' r (Finset.mem_toList.mpr hr)
  · exact Choreo.SpineTight.of_not_pn _ (fun h => hr ((Choreo.lem_pn_in_pctx hWFF hWFD hT'').1 h))

/-- Finish a matched step: `net_completeness` pushes the prophecy chain past it. -/
theorem gfinish (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M' : Choreo.Choreo}
    {N N₁ Ñ : Network.Network} {lbl : Network.NLabel}
    (hT' : Choreo.TypedC F D Θ [] M' T ē)
    (hK₁ : ∀ r, N₁.lookup r = none ↔ r ∉ Θ)
    (hRel : Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
      (fun r => (projTy T r, projEffRow ē r)) N N₁)
    (hStep : Network.NetStep (projCEffSigs F) D_n N₁ lbl Ñ)
    (hPost : GRel F D hWFF hWFD D_n Θ T ē M' Ñ) :
    ∃ N₂ N', Network.NetStepSilent_Star (projCEffSigs F) D_n N N₂ ∧
      Network.NetStep (projCEffSigs F) D_n N₂ lbl N' ∧ GRel F D hWFF hWFD D_n Θ T ē M' N' := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  have hTy : ∀ r X, Ñ.lookup r = some X → Network.TypedN (projCEffSigs F) D_n (Θ \ {r}) [] X
      (projTy T r) (projEffRow ē r) := by
    intro r X hX
    obtain ⟨Q, hQ, hc⟩ := hPost.2 r X hX
    exact hc.source_typed hWFFn hWFDn (by
      simpa [projCtx] using proj_type_preservation F D hWFF hWFD (by simp) D_n hDn hT' r Q hQ)
  obtain ⟨N₂, N', h1, h2, h3⟩ := Prophecy.net_completeness hWFFn hWFDn hRel hStep hTy
  refine ⟨N₂, N', h1, h2, GRel.pre (N' := Ñ) ?_ hPost⟩
  intro r
  rcases h3 r with ⟨hn, hn'⟩ | ⟨P, X, hP, hX, hc⟩
  · exact Or.inl ⟨hn, hn'⟩
  · exact Or.inr ⟨P, X, hP, hX, hc⟩

/-- **Weak simulation with one official term, handlers included.**  A step of the
official choreography is matched by `→τ* →μ` of the network (or by nothing, for a
`.norm` step), and the relation is re-established with the spine-re-tightened
successor. -/
theorem global_simulation (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M M' : Choreo.Choreo}
    {μ : Choreo.EvalLabel} {N : Network.Network}
    (hM : GOfficial F D Θ T ē M) (hR : GRel F D hWFF hWFD D_n Θ T ē M N)
    (hStep : Choreo.ChoreoStep F D [] M μ M') (hRT : StepRetTight M M') :
    GOfficial F D Θ T ē (Choreo.spineRetightAll Θ.toList M') ∧
    ((∃ N₂ N', Network.NetStepSilent_Star (projCEffSigs F) D_n N N₂ ∧
      Network.NetStep (projCEffSigs F) D_n N₂ μ.toNLabel N' ∧
      GRel F D hWFF hWFD D_n Θ T ē (Choreo.spineRetightAll Θ.toList M') N') ∨
    (μ = .tau ∧ GRel F D hWFF hWFD D_n Θ T ē (Choreo.spineRetightAll Θ.toList M') N)) := by
  have hO'' := hM.step hWFF hWFD hStep
  refine ⟨hO'', ?_⟩
  have hT' := Choreo.thm_preservation hWFF hWFD (by simp) M M' μ hM.1 hStep
  -- the projections of `M` and of `M'`
  have hProjM : ∀ r ∈ Θ, ∃ Q, ProjChoreo F D hWFF hWFD r [] M Q := by
    intro r hr
    cases hN : N.lookup r with
    | none => exact absurd ((hR.1 r).mp hN) (not_not.mpr hr)
    | some P => obtain ⟨Q, hQ, -⟩ := hR.2 r P hN; exact ⟨Q, hQ⟩
  obtain ⟨N₁, hN₁⟩ := Projection.exists Θ hProjM
  obtain ⟨N₂', hN₂'⟩ := Projection.exists (M := M') Θ (fun r hr => by
    obtain ⟨Q, hQ⟩ := hProjM r hr
    exact proj_step_preserves (by simp) hDn.2.1 hM.1 hStep hQ)
  have hps : pnChoreo [] M ⊆ Θ := (Choreo.lem_pn_in_pctx hWFF hWFD hM.1).1
  -- the network is related to `⟦M⟧`
  have hRel : Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
      (fun r => (projTy T r, projEffRow ē r)) N N₁ := by
    intro r
    cases hN : N.lookup r with
    | none =>
        exact Or.inl ⟨rfl, (hN₁.lookup_none_iff r).mpr ((hR.1 r).mp hN)⟩
    | some P =>
        obtain ⟨Q, hQ, hc⟩ := hR.2 r P hN
        have hr : r ∈ Θ := by
          by_contra h; rw [(hR.1 r).mpr h] at hN; cases hN
        obtain ⟨Q₁, hQ₁⟩ := hN₁.exists_lookup hr
        obtain rfl := ProjChoreo.inj_eq hQ (hN₁.lookup_some hQ₁).2
        exact Or.inr ⟨P, Q, rfl, hQ₁, hc⟩
  -- `⟦M'⟧` is related to the re-tightened successor
  have hPost : GRel F D hWFF hWFD D_n Θ T ē (Choreo.spineRetightAll Θ.toList M') N₂' := by
    refine ⟨hN₂'.lookup_none_iff, fun r P hP => ?_⟩
    exact retightAll_chain hDn hWFFn hT' Θ.toList (hN₂'.lookup_some hP).2
  rcases projection_completeness_spine hDn hWFFn hM.1 hStep hN₁ hN₂' hps hM.2 hRT with
    ⟨Ñ, hNS, hStar⟩ | ⟨hτ, -, hStar⟩
  · exact Or.inl (gfinish hDn hWFFn hO''.1 hN₁.lookup_none_iff hRel hNS (GRel.pre hStar hPost))
  · exact Or.inr ⟨hτ, GRel.pre hRel (GRel.pre hStar hPost)⟩

/-- **Start**: the projection of any typed choreography is related to its official
(spine-re-tightened) form. -/
theorem GRel.init (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M : Choreo.Choreo} {N : Network.Network}
    (hT : Choreo.TypedC F D Θ [] M T ē) (hN : Projection F D hWFF hWFD Θ M N) :
    GOfficial F D Θ T ē (Choreo.spineRetightAll Θ.toList M) ∧
      GRel F D hWFF hWFD D_n Θ T ē (Choreo.spineRetightAll Θ.toList M) N := by
  have hT'' := Choreo.spineRetightAll_typed hWFF hWFD Θ.toList hT
  refine ⟨⟨hT'', fun r => ?_⟩, hN.lookup_none_iff, fun r P hP => ?_⟩
  · by_cases hr : r ∈ Θ
    · exact Choreo.spineRetightAll_tight hWFF hWFD _ hT r (Finset.mem_toList.mpr hr)
    · exact Choreo.SpineTight.of_not_pn _ (fun h => hr ((Choreo.lem_pn_in_pctx hWFF hWFD hT'').1 h))
  · exact retightAll_chain hDn hWFFn hT Θ.toList (hN.lookup_some hP).2

end GlobalSim

end Choreff

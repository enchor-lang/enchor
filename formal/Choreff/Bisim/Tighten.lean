import Choreff.Choreo.Properties

/-!
# Views: re-annotating a choreography so that it is tight at a process

The derivation-directed EPP of `M` at `p` is `ProjChoreo` of a *view*: a
re-annotation of `M`'s `let`s (same shape, `≈`) that is tight at `p`.  This file
proves that such views exist (`exists_tight`), typed at the same type.

* `eraseAnn`, `Same` (`≈`): equality up to `let` annotations.
* `TySub.rebase`: subtyping only depends on `Θ` through `pn` of the supertype.
* `eraseP p T`: `p` removed from a type — from participant lists and (with their
  effects) from effect rows; the other names of a dropped effect move to the
  participant list, so no other name is lost.  Domains are kept: they never
  mention a process absent from the term (`lem_pnTy_dom_sub_pnChoreo`).
* `strengthen`: if `p ∉ pn(M)` then `M : eraseP p T` at `Θ \ {p}`.
* `exists_tight`: every typed choreography has a typed view tight at `p`.
-/

namespace Choreff.Choreo

-- ─── shape equality ─────────────────────────────────────────────────────────

abbrev dummyTy : Ty := .baseat "" ""

mutual
  def eraseAnnV : Val → Val
    | .lam t b     => .lam t (eraseAnn b)
    | v            => v

  def eraseAnn : Choreo → Choreo
    | .val v           => .val (eraseAnnV v)
    | .app v m         => .app (eraseAnnV v) (eraseAnn m)
    | .letIn _ m1 m2   => .letIn dummyTy (eraseAnn m1) (eraseAnn m2)
    | .ite p m m1 m2   => .ite p (eraseAnn m) (eraseAnn m1) (eraseAnn m2)
    | .select p q l m  => .select p q l (eraseAnn m)
    | .handle m h      => .handle (eraseAnn m) (eraseAnnH h)
    | .raise e v       => .raise e (eraseAnnV v)
    | .call f ps       => .call f ps

  def eraseAnnH : CHandler → CHandler
    | .mk e tx tk be tr br => .mk e tx tk (eraseAnn be) tr (eraseAnn br)
end

/-- `M ≈ M'`: the same choreography up to `let` annotations. -/
def Same (M M' : Choreo) : Prop := eraseAnn M = eraseAnn M'

theorem Same.refl (M : Choreo) : Same M M := rfl
theorem Same.symm {M M' : Choreo} (h : Same M M') : Same M' M := Eq.symm h
theorem Same.trans {M M' M'' : Choreo} (h : Same M M') (h' : Same M' M'') : Same M M'' :=
  Eq.trans h h'

-- ─── subtyping is Θ-independent up to the supertype's names ────────────────

theorem TySub.rebase {Θ Θ' : PCtx} {t t' : Ty} (h : TySub Θ t t') (h' : pnTy t' ⊆ Θ') :
    TySub Θ' t t' := by
  induction h generalizing Θ' with
  | baseat α q _ => exact .baseat α q (by simpa [pnTy] using h')
  | arrow t1 t1' t2 t2' ps ps' e1 e2 _ _ hpn _ he ih1 ih2 =>
      refine .arrow _ _ _ _ _ _ _ _ (ih1 ?_) (ih2 ?_) hpn h' ⟨?_, he.2.1, he.2.2⟩
      · intro x hx
        apply h'; apply hpn
        simp only [pnTy, Finset.mem_union]; tauto
      · intro x hx; apply h'; simp only [pnTy, Finset.mem_union]; tauto
      · intro x hx; apply h'; simp only [pnTy, Finset.mem_union]; tauto

-- ─── erasing a process from a type ─────────────────────────────────────────

def eraseRow (p : PName) (ē : List Effect) : List Effect := ē.filter (fun e => p ∉ e.params)

/-- The other names of the effects that `eraseRow` drops. -/
def lostNames (p : PName) (ē : List Effect) : List PName :=
  (ē.filter (fun e => p ∈ e.params)).flatMap (·.params)

def eraseP (p : PName) : Ty → Ty
  | .baseat α q        => .baseat α q
  | .arrow t ps ē t'   =>
      .arrow t ((ps ++ lostNames p ē).filter (· ≠ p)) (eraseRow p ē) (eraseP p t')


/-- `T`'s domains and innermost base type avoid `p` — true of every type of a term
`p` does not occur in (`avoid_of_typed`). -/
def Avoid (p : PName) (T : Ty) : Prop := p ∉ pnTy_dom T ∧ p ∉ pnTy_inner T

theorem Avoid.cod {p : PName} {t ps e t'} (h : Avoid p (.arrow t ps e t')) : Avoid p t' := by
  simp only [Avoid, pnTy_dom, pnTy_inner, Finset.mem_union, not_or] at h ⊢
  exact ⟨h.1.2, h.2⟩

theorem Avoid.dom {p : PName} {t ps e t'} (h : Avoid p (.arrow t ps e t')) : p ∉ pnTy t := by
  simp only [Avoid, pnTy_dom, Finset.mem_union, not_or] at h
  exact h.1.1

theorem avoid_of_typed (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    {Θ : PCtx} {Γ : TyCtx} {M : Choreo} {T : Ty} {ē : List Effect} {p : PName}
    (hM : TypedC F D Θ Γ M T ē) (hp : p ∉ pnChoreo Γ M) : Avoid p T :=
  ⟨fun h => hp (lem_pnTy_dom_sub_pnChoreo F D hWFF hWFD _ _ _ _ _ hM h),
   fun h => hp (lem_pnTy_inner_sub_pnChoreo F D hWFF hWFD _ _ _ _ _ hM h)⟩

theorem Avoid.sub {p : PName} {Θ : PCtx} {t t' : Ty} (h : TySub Θ t t') (ha : Avoid p t) :
    Avoid p t' :=
  ⟨fun hd => ha.1 (lem_pnTy_dom_antitone h hd), by rw [← TySub_pnTy_inner h]; exact ha.2⟩

theorem mem_eraseRow {p : PName} {ē : List Effect} {e : Effect} :
    e ∈ eraseRow p ē ↔ e ∈ ē ∧ p ∉ e.params := by
  simp [eraseRow]

theorem pnEffRow_eraseRow (p : PName) (ē : List Effect) (x : PName) :
    x ∈ pnEffRow (eraseRow p ē) ↔ ∃ e ∈ ē, p ∉ e.params ∧ x ∈ e.params := by
  rw [pnEffRow_mem_iff']
  simp only [mem_eraseRow, pnEff, List.mem_toFinset]
  constructor
  · rintro ⟨e, ⟨he, hp⟩, hx⟩; exact ⟨e, he, hp, hx⟩
  · rintro ⟨e, he, hp, hx⟩; exact ⟨e, ⟨he, hp⟩, hx⟩

theorem mem_lostNames (p : PName) (ē : List Effect) (x : PName) :
    x ∈ lostNames p ē ↔ ∃ e ∈ ē, p ∈ e.params ∧ x ∈ e.params := by
  simp [lostNames, and_assoc]

theorem eraseRow_of_not_mem {p : PName} {ē : List Effect} (h : p ∉ pnEffRow ē) :
    eraseRow p ē = ē := by
  apply List.filter_eq_self.mpr
  intro e he
  simp only [decide_eq_true_eq]
  intro hp
  exact h ((pnEffRow_mem_iff' ē p).mpr ⟨e, he, by simpa [pnEff] using hp⟩)

theorem lostNames_of_not_mem {p : PName} {ē : List Effect} (h : p ∉ pnEffRow ē) :
    lostNames p ē = [] := by
  simp only [lostNames, List.flatMap_eq_nil_iff, List.mem_filter, decide_eq_true_eq]
  intro e ⟨he, hp⟩
  exact absurd ((pnEffRow_mem_iff' ē p).mpr ⟨e, he, by simpa [pnEff] using hp⟩) h

theorem eraseP_of_not_mem {p : PName} : ∀ {T : Ty}, p ∉ pnTy T → eraseP p T = T
  | .baseat _ _, _ => rfl
  | .arrow t ps e t', h => by
      simp only [pnTy, Finset.mem_union, not_or, List.mem_toFinset] at h
      obtain ⟨⟨⟨hps, -⟩, ht'⟩, he⟩ := h
      simp only [eraseP, lostNames_of_not_mem he, List.append_nil, eraseRow_of_not_mem he,
        eraseP_of_not_mem ht', Ty.arrow.injEq, and_true, true_and]
      apply List.filter_eq_self.mpr
      intro x hx; simp only [decide_eq_true_eq]; rintro rfl; exact hps hx

theorem pnTy_eraseP {p : PName} : ∀ {T : Ty}, Avoid p T → pnTy (eraseP p T) = (pnTy T).erase p
  | .baseat α q, h => by
      have : p ≠ q := by simpa [Avoid, pnTy_inner] using h.2
      ext x; simp only [eraseP, pnTy, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro rfl; exact ⟨fun h' => this h'.symm, rfl⟩
      · exact fun h' => h'.2
  | .arrow t ps e t', h => by
      have ht := h.dom
      have ih := pnTy_eraseP h.cod
      ext x
      simp only [eraseP, pnTy, Finset.mem_union, List.mem_toFinset, List.mem_filter,
        List.mem_append, decide_eq_true_eq, ih, Finset.mem_erase, pnEffRow_eraseRow,
        mem_lostNames]
      rw [pnEffRow_mem_iff']
      simp only [pnEff, List.mem_toFinset]
      constructor
      · rintro (((⟨hx | ⟨e₀, he₀, -, hx⟩, hxp⟩ | hx) | ⟨hxp, hx⟩) | ⟨e₀, he₀, hpe, hx⟩)
        · exact ⟨hxp, Or.inl (Or.inl (Or.inl hx))⟩
        · exact ⟨hxp, Or.inr ⟨e₀, he₀, hx⟩⟩
        · exact ⟨fun h' => ht (h' ▸ hx), Or.inl (Or.inl (Or.inr hx))⟩
        · exact ⟨hxp, Or.inl (Or.inr hx)⟩
        · exact ⟨fun h' => hpe (h' ▸ hx), Or.inr ⟨e₀, he₀, hx⟩⟩
      · rintro ⟨hxp, ((hx | hx) | hx) | ⟨e₀, he₀, hx⟩⟩
        · exact Or.inl (Or.inl (Or.inl ⟨Or.inl hx, hxp⟩))
        · exact Or.inl (Or.inl (Or.inr hx))
        · exact Or.inl (Or.inr ⟨hxp, hx⟩)
        · by_cases hpe : p ∈ e₀.params
          · exact Or.inl (Or.inl (Or.inl ⟨Or.inr ⟨e₀, he₀, hpe, hx⟩, hxp⟩))
          · exact Or.inr ⟨e₀, he₀, hpe, hx⟩


theorem eraseRow_sub (p : PName) (ē : List Effect) : eraseRow p ē ⊆ ē :=
  fun _ h => (mem_eraseRow.mp h).1

theorem eraseRow_nodup {p : PName} {ē : List Effect} (h : EffRowNodup ē) :
    EffRowNodup (eraseRow p ē) := fun e he => h e (mem_eraseRow.mp he).1

theorem pnEffRow_eraseRow_sub (p : PName) (ē : List Effect) :
    pnEffRow (eraseRow p ē) ⊆ (pnEffRow ē).erase p := by
  intro x hx
  obtain ⟨e, he, hp, hx⟩ := (pnEffRow_eraseRow p ē x).mp hx
  rw [Finset.mem_erase]
  exact ⟨fun h' => hp (h' ▸ hx), (pnEffRow_mem_iff' ē x).mpr ⟨e, he, by simpa [pnEff] using hx⟩⟩

theorem eraseP_nodup {p : PName} : ∀ {T : Ty}, TyEffNodup T → TyEffNodup (eraseP p T)
  | .baseat _ _, _ => trivial
  | .arrow _ _ _ _, ⟨h1, h2, h3⟩ => ⟨eraseRow_nodup h1, h2, eraseP_nodup h3⟩

/-- Erasing only forgets: `eraseP p T ≤ T`. -/
theorem eraseP_sub {p : PName} {Θ : PCtx} : ∀ {T : Ty}, Avoid p T → pnTy T ⊆ Θ → TyEffNodup T →
    TySub Θ (eraseP p T) T
  | .baseat α q, _, hΘ, _ => .baseat α q (by simpa [pnTy] using hΘ)
  | .arrow t ps e t', h, hΘ, hn => by
      have hΘt : pnTy t ⊆ Θ := fun x hx => hΘ (by simp only [pnTy, Finset.mem_union]; tauto)
      have hΘt' : pnTy t' ⊆ Θ := fun x hx => hΘ (by simp only [pnTy, Finset.mem_union]; tauto)
      have hΘe : pnEffRow e ⊆ Θ := fun x hx => hΘ (by simp only [pnTy, Finset.mem_union]; tauto)
      refine .arrow _ _ _ _ _ _ _ _ (TySub.refl t hΘt hn.2.1) (eraseP_sub h.cod hΘt' hn.2.2)
        ?_ hΘ ⟨hΘe, eraseRow_sub p e, hn.1⟩
      have hEq := pnTy_eraseP h
      simp only [eraseP] at hEq
      rw [hEq]; exact Finset.erase_subset _ _

/-- Erasing is monotone, and lands in `Θ \ {p}`. -/
theorem eraseP_mono {p : PName} {Θ : PCtx} {S T : Ty} (h : TySub Θ S T) (hS : Avoid p S) :
    TySub (Θ.erase p) (eraseP p S) (eraseP p T) := by
  induction h with
  | baseat α q hq =>
      have : q ≠ p := fun h' => hS.2 (by simp [pnTy_inner, h'])
      exact .baseat α q (Finset.mem_erase.mpr ⟨this, hq⟩)
  | arrow a a' b b' ps ps' e e' hdom hcod hpn hΘ he ih1 ih2 =>
      have hT : Avoid p (.arrow b ps' e' b') :=
        Avoid.sub (.arrow _ _ _ _ _ _ _ _ hdom hcod hpn hΘ he) hS
      have hSeq := pnTy_eraseP hS
      have hTeq := pnTy_eraseP hT
      simp only [eraseP] at hSeq hTeq ⊢
      refine .arrow _ _ _ _ _ _ _ _ (TySub.rebase hdom ?_) (ih2 hS.cod) ?_ ?_ ⟨?_, ?_, ?_⟩
      · intro x hx
        refine Finset.mem_erase.mpr ⟨fun h' => hS.dom (h' ▸ hx), hΘ (hpn ?_)⟩
        simp only [pnTy, Finset.mem_union]; tauto
      · rw [hSeq, hTeq]; exact Finset.erase_subset_erase _ hpn
      · rw [hTeq]; exact Finset.erase_subset_erase _ hΘ
      · intro x hx
        have := pnEffRow_eraseRow_sub p e' hx
        rw [Finset.mem_erase] at this ⊢
        exact ⟨this.1, he.1 this.2⟩
      · intro x hx
        rw [mem_eraseRow] at hx ⊢
        exact ⟨he.2.1 hx.1, hx.2⟩
      · exact eraseRow_nodup he.2.2


-- ─── strengthening: a process absent from a term can be dropped from Θ ─────

theorem substPName_mem {qs ps : List PName} (hlen : ps.length = qs.length) {q : PName}
    (hq : q ∈ qs) : substPName qs ps q ∈ ps := by
  unfold substPName
  have hi : qs.findIdx (· == q) < qs.length :=
    List.findIdx_lt_length_of_exists ⟨q, hq, by simp⟩
  have hi' : qs.findIdx (· == q) < ps.length := hlen ▸ hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
  exact List.getElem_mem _

theorem pnTy_subst_sub {qs ps : List PName} (hlen : ps.length = qs.length) {t : Ty}
    (ht : pnTy t ⊆ qs.toFinset) : pnTy (substPNamesTy qs ps t) ⊆ ps.toFinset := by
  rw [lem_pnTy_substPNames]
  intro x hx
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
  exact List.mem_toFinset.mpr (substPName_mem hlen (List.mem_toFinset.mp (ht hq)))

theorem pnEffRow_subst_sub {qs ps : List PName} (hlen : ps.length = qs.length) {ē : List Effect}
    (h : pnEffRow ē ⊆ qs.toFinset) : pnEffRow (substPNamesEffRow qs ps ē) ⊆ ps.toFinset := by
  rw [lem_pnEffRow_substPNames]
  intro x hx
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
  exact List.mem_toFinset.mpr (substPName_mem hlen (List.mem_toFinset.mp (h hq)))

/-- **Strengthening.**  If `p` does not occur in `M`, then `M` is typed without `p`,
at the type and row with `p` erased. -/
theorem strengthen (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) {p : PName}
    {Θ : PCtx} {Γ : TyCtx} {M : Choreo} {T : Ty} {ē : List Effect}
    (hM : TypedC F D Θ Γ M T ē) (hp : p ∉ pnChoreo Γ M) :
    TypedC F D (Θ.erase p) Γ M (eraseP p T) (eraseRow p ē) := by
  induction hM with
  | com Θ Γ q r α hq hr =>
      simp only [pnChoreo, pnVal, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      exact .com _ _ q r α (Finset.mem_erase.mpr ⟨Ne.symm hp.1, hq⟩)
        (Finset.mem_erase.mpr ⟨Ne.symm hp.2, hr⟩)
  | sel Θ Γ q r l m t ē hq hr hm ih =>
      simp only [pnChoreo, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        not_or] at hp
      exact .sel _ _ q r l m _ _ (Finset.mem_erase.mpr ⟨Ne.symm hp.1.1, hq⟩)
        (Finset.mem_erase.mpr ⟨Ne.symm hp.1.2, hr⟩) (ih hp.2)
  | var Θ Γ x t hl hpn =>
      simp only [pnChoreo, pnVal, hl] at hp
      rw [eraseP_of_not_mem hp]
      exact .var _ _ x t hl (fun y hy => Finset.mem_erase.mpr ⟨fun h' => hp (h' ▸ hy), hpn hy⟩)
  | const Θ Γ c q hq =>
      simp only [pnChoreo, pnVal, Finset.mem_singleton] at hp
      exact .const _ _ c q (Finset.mem_erase.mpr ⟨Ne.symm hp, hq⟩)
  | abs Θ Γ t t' ps ē body hBody hNodup hPn ih =>
      simp only [pnChoreo, pnVal, Finset.mem_union, not_or] at hp
      have hA : Avoid p (.arrow t ps ē t') := by
        have := avoid_of_typed hWFF hWFD hBody hp.2
        refine ⟨?_, this.2⟩
        simp only [pnTy_dom, Finset.mem_union, not_or]
        exact ⟨hp.1, this.1⟩
      have hEq := pnTy_eraseP hA
      simp only [eraseP] at hEq
      have hB := ih hp.2
      rw [← hEq] at hB
      exact .abs _ _ t (eraseP p t') _ (eraseRow p ē) body hB hNodup
        (by rw [hEq]; exact Finset.erase_subset_erase _ hPn)
  | app Θ Γ v m t t' ps ē hv hm ihv ihm =>
      simp only [pnChoreo, Finset.mem_union, not_or] at hp
      have hdom : p ∉ pnTy t := fun h' =>
        hp.1 (lem_pnTy_dom_sub_pnChoreo F D hWFF hWFD _ _ _ _ _ hv
          (by simp only [pnTy_dom, Finset.mem_union]; exact Or.inl h'))
      have hm' := ihm hp.2
      rw [eraseP_of_not_mem hdom] at hm'
      exact .app _ _ v m t (eraseP p t') _ (eraseRow p ē) (ihv hp.1) hm'
  | ite Θ Γ m m1 m2 q t ē hq hm hm1 hm2 ihm ih1 ih2 =>
      simp only [pnChoreo, Finset.mem_union, Finset.mem_singleton, not_or] at hp
      exact .ite _ _ m m1 m2 q _ _ (Finset.mem_erase.mpr ⟨Ne.symm hp.1.1.1, hq⟩)
        (ihm hp.1.1.2) (ih1 hp.1.2) (ih2 hp.2)
  | letIn Θ Γ t1 t2 m1 m2 ē ht hm1 hm2 ih1 ih2 =>
      simp only [pnChoreo, Finset.mem_union, not_or] at hp
      have h1 := ih1 hp.1.2
      rw [eraseP_of_not_mem hp.1.1] at h1
      exact .letIn _ _ t1 _ m1 m2 _
        (fun y hy => Finset.mem_erase.mpr ⟨fun h' => hp.1.1 (h' ▸ hy), ht hy⟩) h1 (ih2 hp.2)
  | call Θ Γ f ps qs t ē body hDef hLen hNodup hPn =>
      simp only [pnChoreo, List.mem_toFinset] at hp
      obtain ⟨-, -, -, hty, heff, -, -⟩ := hWFD.2 _ hDef
      have ht : p ∉ pnTy (substPNamesTy qs ps t) := fun h' =>
        hp (List.mem_toFinset.mp (pnTy_subst_sub hLen hty h'))
      have he : p ∉ pnEffRow (substPNamesEffRow qs ps ē) := fun h' =>
        hp (List.mem_toFinset.mp (pnEffRow_subst_sub hLen heff h'))
      rw [eraseP_of_not_mem ht, eraseRow_of_not_mem he]
      exact .call _ _ f ps qs t ē body hDef hLen hNodup
        (fun y hy => Finset.mem_erase.mpr ⟨fun h' => hp (h' ▸ List.mem_toFinset.mp hy), hPn hy⟩)
  | handle Θ Γ m h t ē qs rs sig hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn hEff hRet hm
      _ _ _ =>
      have hk : p ∉ pnTy h.contVarTy := fun h' => hp (by
        simp only [pnChoreo, Finset.mem_union]; right
        cases h with
        | mk e tx tk be tr br =>
            simp only [pnCHandler, Finset.mem_union, CHandler.contVarTy] at h' ⊢; tauto)
      rw [hTk] at hk
      simp only [pnTy, Finset.mem_union, not_or] at hk
      rw [eraseP_of_not_mem hk.1.2, eraseRow_of_not_mem hk.2]
      exact .handle _ _ m h t ē qs rs sig hSig hName hSigPs hLen hNodup hT1 hTk hIn
        (fun y hy => Finset.mem_erase.mpr ⟨fun h' => by
            rw [hTk] at hy; subst h'
            simp only [pnTy, Finset.mem_union] at hy
            rcases hy with ((hy | hy) | hy) | hy
            · exact hk.1.1.1 hy
            · exact hk.1.1.2 hy
            · exact hk.1.2 hy
            · exact hk.2 hy, hTkPn hy⟩) hEff hRet hm
  | raise Θ Γ sig eff v hSig hName hLen hNodup hPs hV ihV =>
      simp only [pnChoreo, Finset.mem_union, not_or, pnEff, List.mem_toFinset] at hp
      obtain ⟨-, harg, hret, -, -⟩ := hWFF.2 _ hSig
      have hr : p ∉ pnTy (substPNamesTy sig.params eff.params sig.retType) := fun h' =>
        hp.1 (List.mem_toFinset.mp (pnTy_subst_sub hLen.symm hret h'))
      have ha : p ∉ pnTy (substPNamesTy sig.params eff.params sig.argType) := fun h' =>
        hp.1 (List.mem_toFinset.mp (pnTy_subst_sub hLen.symm harg h'))
      have he : eraseRow p [eff] = [eff] := by simp [eraseRow, hp.1]
      rw [eraseP_of_not_mem hr, he]
      have hv := ihV (by simpa [pnChoreo] using hp.2)
      rw [eraseP_of_not_mem ha] at hv
      exact .raise _ _ sig eff v hSig hName hLen hNodup
        (fun y hy => Finset.mem_erase.mpr ⟨fun h' => hp.1 (h' ▸ List.mem_toFinset.mp hy), hPs hy⟩)
        hv
  | sub Θ Γ m t₁ t₂ ē₁ ē₂ hm hts hes ih =>
      have hA := avoid_of_typed hWFF hWFD hm hp
      refine .sub _ _ _ _ _ _ _ (ih hp) (eraseP_mono hts hA) ⟨?_, ?_, eraseRow_nodup hes.2.2⟩
      · intro x hx
        have := pnEffRow_eraseRow_sub p ē₂ hx
        rw [Finset.mem_erase] at this ⊢
        exact ⟨this.1, hes.1 this.2⟩
      · intro x hx
        rw [mem_eraseRow] at hx ⊢
        exact ⟨hes.2.1 hx.1, hx.2⟩


-- ─── the tight view ─────────────────────────────────────────────────────────

mutual
  /-- Re-annotate every `let` so that it is tight at `p`: a `let` whose bound term
  does not involve `p` gets its annotation with `p` erased. -/
  def retightV (p : PName) (Γ : TyCtx) : Val → Val
    | .lam t b => .lam t (retight p (t :: Γ) b)
    | v        => v

  def retight (p : PName) (Γ : TyCtx) : Choreo → Choreo
    | .val v           => .val (retightV p Γ v)
    | .app v m         => .app (retightV p Γ v) (retight p Γ m)
    | .letIn t m1 m2   =>
        if p ∈ pnChoreo Γ (retight p Γ m1) then .letIn t (retight p Γ m1) (retight p (t :: Γ) m2)
        else .letIn (eraseP p t) (retight p Γ m1) (retight p (eraseP p t :: Γ) m2)
    | .ite q m m1 m2   => .ite q (retight p Γ m) (retight p Γ m1) (retight p Γ m2)
    | .select q r l m  => .select q r l (retight p Γ m)
    | .handle m h      => .handle (retight p Γ m) (retightH p Γ h)
    | .raise e v       => .raise e (retightV p Γ v)
    | .call f ps       => .call f ps

  def retightH (p : PName) (Γ : TyCtx) : CHandler → CHandler
    | .mk e tx tk be tr br => .mk e tx tk (retight p (tk :: tx :: Γ) be) tr (retight p (tr :: Γ) br)
end

mutual
  theorem retightV_same (p : PName) : ∀ (Γ : TyCtx) (v : Val), eraseAnnV (retightV p Γ v) = eraseAnnV v
    | Γ, .lam t b => by simp only [retightV, eraseAnnV]; rw [retight_same p (t :: Γ) b]
    | _, .var _ => rfl
    | _, .com _ _ => rfl
    | _, .const _ _ => rfl

  theorem retight_same (p : PName) : ∀ (Γ : TyCtx) (M : Choreo), Same (retight p Γ M) M
    | Γ, .val v => by simp only [Same, retight, eraseAnn]; rw [retightV_same]
    | Γ, .app v m => by simp only [Same, retight, eraseAnn]; rw [retightV_same, retight_same p Γ m]
    | Γ, .letIn t m1 m2 => by
        simp only [Same, retight]
        split
        · simp only [eraseAnn]; rw [retight_same p Γ m1, retight_same p (t :: Γ) m2]
        · simp only [eraseAnn]; rw [retight_same p Γ m1, retight_same p (eraseP p t :: Γ) m2]
    | Γ, .ite q m m1 m2 => by
        simp only [Same, retight, eraseAnn]
        rw [retight_same p Γ m, retight_same p Γ m1, retight_same p Γ m2]
    | Γ, .select q r l m => by simp only [Same, retight, eraseAnn]; rw [retight_same p Γ m]
    | Γ, .handle m h => by
        simp only [Same, retight, eraseAnn]; rw [retight_same p Γ m, retightH_same p Γ h]
    | Γ, .raise e v => by simp only [Same, retight, eraseAnn]; rw [retightV_same]
    | _, .call _ _ => rfl

  theorem retightH_same (p : PName) : ∀ (Γ : TyCtx) (h : CHandler),
      eraseAnnH (retightH p Γ h) = eraseAnnH h
    | Γ, .mk e tx tk be tr br => by
        simp only [retightH, eraseAnnH]
        rw [retight_same p (tk :: tx :: Γ) be, retight_same p (tr :: Γ) br]
end

/-- `Γ'` is pointwise a (possibly equal) subtype of `Γ`. -/
def CtxSub (Γ' Γ : TyCtx) : Prop := List.Forall₂ (fun a b => a = b ∨ TySub (pnTy b) a b) Γ' Γ

theorem CtxSub.refl : ∀ (Γ : TyCtx), CtxSub Γ Γ
  | [] => .nil
  | _ :: Γ => .cons (Or.inl rfl) (CtxSub.refl Γ)

theorem CtxSub.lookup : ∀ {Γ' Γ : TyCtx}, CtxSub Γ' Γ → ∀ {x : Nat} {t : Ty}, Γ[x]? = some t →
    ∃ a, Γ'[x]? = some a ∧ (a = t ∨ TySub (pnTy t) a t)
  | _, _, .nil, _, _, h => by simp at h
  | a :: _, _ :: _, .cons hab hrest, 0, t, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
      exact ⟨a, rfl, hab⟩
  | _ :: _, _ :: _, .cons _ hrest, x + 1, t, h => by
      simp only [List.getElem?_cons_succ] at h ⊢
      exact CtxSub.lookup hrest h


/-- **The tight view is typed, and tight.**  Stated over a pointwise-narrower
context `Γ'`, which is what the erased annotation of a `let` needs for its body. -/
theorem retight_typed (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) (p : PName)
    {Θ : PCtx} {Γ : TyCtx} {M : Choreo} {T : Ty} {ē : List Effect}
    (hM : TypedC F D Θ Γ M T ē) (hΓ : ∀ t ∈ Γ, TyEffNodup t) :
    ∀ {Γ' : TyCtx}, CtxSub Γ' Γ →
      TypedC F D Θ Γ' (retight p Γ' M) T ē ∧ TightC p Γ' (retight p Γ' M) := by
  induction hM with
  | com Θ Γ q r α hq hr =>
      intro Γ' _; exact ⟨.com _ _ q r α hq hr, trivial⟩
  | sel Θ Γ q r l m t ē hq hr hm ih =>
      intro Γ' hs
      obtain ⟨h1, h2⟩ := ih hΓ hs
      exact ⟨.sel _ _ q r l _ t ē hq hr h1, h2⟩
  | var Θ Γ x t hl hpn =>
      intro Γ' hs
      refine ⟨?_, trivial⟩
      obtain ⟨a, ha, hat⟩ := hs.lookup hl
      rcases hat with rfl | hsub
      · exact .var _ _ x a ha hpn
      · exact .sub _ _ _ a t [] [] (.var _ _ x a ha
          (Finset.Subset.trans (lem_pn_subset_ty_sub _ _ hsub) hpn))
          (TySub.rebase hsub hpn) ⟨by simp [pnEffRow], List.Subset.refl _, by simp [EffRowNodup]⟩
  | const Θ Γ c q hq => intro Γ' _; exact ⟨.const _ _ c q hq, trivial⟩
  | abs Θ Γ t t' ps ē body hBody hNodup hPn ih =>
      intro Γ' hs
      have hΓ' : ∀ x ∈ t :: Γ, TyEffNodup x := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exacts [hNodup, hΓ x hx]
      obtain ⟨h1, h2⟩ := ih hΓ' (.cons (Or.inl rfl) hs)
      exact ⟨.abs _ _ t t' ps ē _ h1 hNodup hPn, h2⟩
  | app Θ Γ v m t t' ps ē hv hm ihv ihm =>
      intro Γ' hs
      obtain ⟨hv1, hv2⟩ := ihv hΓ hs
      obtain ⟨hm1, hm2⟩ := ihm hΓ hs
      exact ⟨.app _ _ _ _ t t' ps ē hv1 hm1, hv2, hm2⟩
  | ite Θ Γ m m1 m2 q t ē hq hm hm1 hm2 ihm ih1 ih2 =>
      intro Γ' hs
      obtain ⟨a1, a2⟩ := ihm hΓ hs
      obtain ⟨b1, b2⟩ := ih1 hΓ hs
      obtain ⟨c1, c2⟩ := ih2 hΓ hs
      exact ⟨.ite _ _ _ _ _ q t ē hq a1 b1 c1, a2, b2, c2⟩
  | letIn Θ Γ t1 t2 m1 m2 ē ht hm1 hm2 ih1 ih2 =>
      intro Γ' hs
      have hNd := lem_well_typed_TyEffNodup_EffRowNodup hWFF hWFD hm1 hΓ
      obtain ⟨a1, a2⟩ := ih1 hΓ hs
      simp only [retight]
      split
      · rename_i hin
        have hΓ1 : ∀ x ∈ t1 :: Γ, TyEffNodup x := by
          intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exacts [hNd.1, hΓ x hx]
        obtain ⟨b1, b2⟩ := ih2 hΓ1 (.cons (Or.inl rfl) hs)
        exact ⟨.letIn _ _ t1 t2 _ _ ē ht a1 b1, fun h => absurd hin h, a2, b2⟩
      · rename_i hout
        have hA := avoid_of_typed hWFF hWFD a1 hout
        have hEq := pnTy_eraseP hA
        have hPnT : pnTy (eraseP p t1) ⊆ Θ := by rw [hEq]; exact Finset.Subset.trans (Finset.erase_subset _ _) ht
        have hSubT : TySub (pnTy t1) (eraseP p t1) t1 := eraseP_sub hA (Finset.Subset.refl _) hNd.1
        -- the bound term, re-typed without `p`
        have hS := strengthen hWFF hWFD a1 hout
        have hS' := lem_pctx_extend F D _ Θ _ _ _ _ hS (Finset.erase_subset _ _)
        have hEffPn := (lem_pn_in_pctx hWFF hWFD hm1).2.2
        have a1' : TypedC F D Θ Γ' (retight p Γ' m1) (eraseP p t1) ē :=
          .sub _ _ _ _ _ _ _ hS' (TySub.refl _ hPnT (eraseP_nodup hNd.1))
            ⟨hEffPn, eraseRow_sub p ē, hNd.2⟩
        have hΓ1 : ∀ x ∈ t1 :: Γ, TyEffNodup x := by
          intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exacts [hNd.1, hΓ x hx]
        obtain ⟨b1, b2⟩ := ih2 hΓ1 (.cons (Or.inr hSubT) hs)
        refine ⟨.letIn _ _ (eraseP p t1) t2 _ _ ē hPnT a1' b1, fun _ => ?_, a2, b2⟩
        rw [hEq]; simp
  | call Θ Γ f ps qs t ē body hDef hLen hNodup hPn =>
      intro Γ' _; exact ⟨.call _ _ f ps qs t ē body hDef hLen hNodup hPn, trivial⟩
  | handle Θ Γ m h t ē qs rs sig hSig hName hSigPs hLen hNodup hT1 hTk hIn hTkPn hEff hRet hm
      ihEff ihRet ihm =>
      intro Γ' hs
      obtain ⟨-, -, -, -, -, -, -, hNdx, hNdr, hNdk, -⟩ :=
        lem_inv_handle hWFF hWFD hΓ (.handle Θ Γ m h t ē qs rs sig hSig hName hSigPs hLen hNodup
          hT1 hTk hIn hTkPn hEff hRet hm)
      have hΓk : ∀ x ∈ h.contVarTy :: h.effVarTy :: Γ, TyEffNodup x := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hNdk
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hNdx
        exact hΓ x hx
      have hΓr : ∀ x ∈ h.retVarTy :: Γ, TyEffNodup x := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exacts [hNdr, hΓ x hx]
      obtain ⟨e1, e2⟩ := ihEff hΓk (.cons (Or.inl rfl) (.cons (Or.inl rfl) hs))
      obtain ⟨r1, r2⟩ := ihRet hΓr (.cons (Or.inl rfl) hs)
      obtain ⟨m1, m2⟩ := ihm hΓ hs
      cases h with
      | mk e tx tk be tr br =>
      simp only [CHandler.eff, CHandler.effVarTy, CHandler.contVarTy, CHandler.effBody,
        CHandler.retVarTy, CHandler.retBody] at *
      refine ⟨?_, m2, e2, r2⟩
      exact .handle _ _ _ (retightH p Γ' (.mk e tx tk be tr br)) t ē qs rs sig hSig hName hSigPs
        hLen hNodup hT1 hTk hIn hTkPn e1 r1 m1
  | raise Θ Γ sig eff v hSig hName hLen hNodup hPs hV ihV =>
      intro Γ' hs
      obtain ⟨h1, h2⟩ := ihV hΓ hs
      exact ⟨.raise _ _ sig eff _ hSig hName hLen hNodup hPs h1, h2⟩
  | sub Θ Γ m t₁ t₂ ē₁ ē₂ hm hts hes ih =>
      intro Γ' hs
      obtain ⟨h1, h2⟩ := ih hΓ hs
      exact ⟨.sub _ _ _ _ _ _ _ h1 hts hes, h2⟩

/-- **Every typed choreography has a typed view tight at `p`.** -/
theorem exists_tight (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) (p : PName)
    {Θ : PCtx} {Γ : TyCtx} {M : Choreo} {T : Ty} {ē : List Effect}
    (hM : TypedC F D Θ Γ M T ē) (hΓ : ∀ t ∈ Γ, TyEffNodup t) :
    ∃ M', Same M' M ∧ TypedC F D Θ Γ M' T ē ∧ TightC p Γ M' :=
  ⟨retight p Γ M, retight_same p Γ M, retight_typed hWFF hWFD p hM hΓ (CtxSub.refl Γ)⟩

end Choreff.Choreo

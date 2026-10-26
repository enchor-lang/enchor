import Choreff.Network.Semantics
import Choreff.Network.Typing

/-!
# Basic typing facts

`TypedEC` (evaluation-context typing), effect-free values, and process-name lemmas for types and effect sets.
-/

namespace Choreff.Network

inductive TypedEC (F : List EffSig) (D : List ProcDef) (Θ : PCtx) (Γ : TyCtx)
    : EvalCtx → Ty → Ty → List Effect → List Effect → Prop where

  -- [EEmpty]
  -- The pn side conditions match Choreo's `TypedEC.empty`.  They record that
  -- the hole's type and row are well scoped, which is what makes `TySub.refl`
  -- available when inverting a context typing through its `sub` wrappers.
  | empty (τ : Ty) (ē : List Effect) :
      pnTy τ ⊆ Θ → pnEffSet ē ⊆ Θ →
      TypedEC F D Θ Γ [] τ τ ē ē

  -- [EAppL]   P₂ : τ₂ | ē     rest : τ₃ ∣ ē → τresult | ēresult
  --           ─────────────────────────────────────────────────────
  --           (appL P₂ :: rest) : (τ₂ →^ē τ₃) ∣ ē → τresult | ēresult
  | appL (rest : EvalCtx) (P2 : Proc) (τ2 τ3 τresult : Ty) (ē ēresult : List Effect) :
      TypedN F D Θ Γ P2 τ2 ē →
      TypedEC F D Θ Γ rest τ3 τresult ē ēresult →
      TypedEC F D Θ Γ (.appL P2 :: rest) (.arrow τ2 ē τ3) τresult ē ēresult

  -- [EAppR]   v : τ₂ →^ē τ₃     rest : τ₃ ∣ ē → τresult | ēresult
  --           ─────────────────────────────────────────────────────
  --           (appR v :: rest) : τ₂ ∣ ē → τresult | ēresult
  | appR (rest : EvalCtx) (v : Val) (τ2 τ3 τresult : Ty) (ē ēresult : List Effect) :
      TypedN F D Θ Γ (.val v) (.arrow τ2 ē τ3) [] →
      TypedEC F D Θ Γ rest τ3 τresult ē ēresult →
      TypedEC F D Θ Γ (.appR v :: rest) τ2 τresult ē ēresult

  -- [EAppLBot]   P₂ : ⊥ | ē     rest : ⊥ ∣ ē → τresult | ēresult
  | appLBot (rest : EvalCtx) (P2 : Proc) (τresult : Ty) (ē ēresult : List Effect) :
      TypedN F D Θ Γ P2 .bot ē →
      TypedEC F D Θ Γ rest .bot τresult ē ēresult →
      TypedEC F D Θ Γ (.appL P2 :: rest) .bot τresult ē ēresult

  -- [EAppRBot]   v : ⊥     rest : ⊥ ∣ ē → τresult | ēresult
  | appRBot (rest : EvalCtx) (v : Val) (τresult : Ty) (ē ēresult : List Effect) :
      TypedN F D Θ Γ (.val v) .bot [] →
      TypedEC F D Θ Γ rest .bot τresult ē ēresult →
      TypedEC F D Θ Γ (.appR v :: rest) .bot τresult ē ēresult

  -- [EIf]   Pt : τ2 | ē     Pe : τ2 | ē     rest : τ2 ∣ ē → τresult | ēresult
  --         ─────────────────────────────────────────────────────────────────
  --         (ite Pt Pe :: rest) : Bool ∣ ē → τresult | ēresult
  | ite (rest : EvalCtx) (Pt Pe : Proc) (τ2 τresult : Ty) (ē ēresult : List Effect) :
      TypedN F D Θ Γ Pt τ2 ē →
      TypedN F D Θ Γ Pe τ2 ē →
      TypedEC F D Θ Γ rest τ2 τresult ē ēresult →
      TypedEC F D Θ Γ (.ite Pt Pe :: rest) (.base "Bool") τresult ē ēresult

  -- [EHandle]   h well-formed handler for effect F(p̄); τ2 = handler's result type
  --             effBody : τ2 | ē     retBody : τ2 | ē
  --             rest : τ2 ∣ ē → τresult | ēresult
  --             ────────────────────────────────────────────────────────────────
  --             (handle h :: rest) : τ2 ∣ (F(p̄) :: ē) → τresult | ēresult
  | handle (rest : EvalCtx) (h : Handler) (τ2 τresult : Ty) (ē ēresult : List Effect) (sig : EffSig) :
      sig ∈ F →
      sig.name = h.eff.name →
      h.eff.params.length = sig.params.length →
      h.eff.params.Nodup →
      h.effVarTy = substPNamesTy sig.params h.eff.params sig.argType →
      h.contVarTy = .arrow (substPNamesTy sig.params h.eff.params sig.retType) ē τ2 →
      h.eff.params.toFinset ⊆ Θ →
      -- as with `empty`, the hole's type is otherwise unconstrained here (it is
      -- the handled body's type, and the body is the hole)
      pnTy h.retVarTy ⊆ Θ →
      TypedN F D Θ (h.contVarTy :: h.effVarTy :: Γ) h.effBody τ2 ē →
      TypedN F D Θ (h.retVarTy :: Γ) h.retBody τ2 ē →
      TypedEC F D Θ Γ rest τ2 τresult ē ēresult →
      TypedEC F D Θ Γ (.handle h :: rest) h.retVarTy τresult (h.eff :: ē) ēresult

  -- [ERaise]   the hole is the raise's argument, typed at the effect's argument
  --            type; the frame *adds* `eff` going outward.
  | raise (rest : EvalCtx) (τresult : Ty) (ē ēresult : List Effect)
          (sig : EffSig) (eff : Effect) :
      sig ∈ F →
      sig.name = eff.name →
      sig.params.length = eff.params.length →
      eff.params.Nodup →
      eff.params.toFinset ⊆ Θ →
      TypedEC F D Θ Γ rest (substPNamesTy sig.params eff.params sig.retType)
        τresult (eff :: ē) ēresult →
      TypedEC F D Θ Γ (.raise eff :: rest)
        (substPNamesTy sig.params eff.params sig.argType) τresult ē ēresult

  -- [ESub]
  | sub (ctx : EvalCtx) (τ1 τ2 τ1' τ2' : Ty) (ē1 ē2 ē1' ē2' : List Effect) :
      TySub Θ τ1' τ1 →
      TySub Θ τ2 τ2' →
      EffSet.Sub Θ ē1' ē1 →
      EffSet.Sub Θ ē2 ē2' →
      TypedEC F D Θ Γ ctx τ1 τ2 ē1 ē2 →
      TypedEC F D Θ Γ ctx τ1' τ2' ē1' ē2'

/-- [EHandle] with the signature's parameters named `qs` (as `TypedN.handle_qs`). -/
theorem TypedEC.handle_qs {F : List EffSig} {D : List ProcDef} {Θ : PCtx} {Γ : TyCtx}
    (rest : EvalCtx) (h : Handler) (τ2 τresult : Ty) (ē ēresult : List Effect)
    (qs : List PName) (sig : EffSig)
    (hSig : sig ∈ F) (hName : sig.name = h.eff.name) (hSigPs : sig.params = qs)
    (hLen : h.eff.params.length = qs.length) (hNodup : h.eff.params.Nodup)
    (hEffTy : h.effVarTy = substPNamesTy qs h.eff.params sig.argType)
    (hContTy : h.contVarTy = .arrow (substPNamesTy qs h.eff.params sig.retType) ē τ2)
    (hΘ : h.eff.params.toFinset ⊆ Θ) (hPnRet : pnTy h.retVarTy ⊆ Θ)
    (hEff : TypedN F D Θ (h.contVarTy :: h.effVarTy :: Γ) h.effBody τ2 ē)
    (hRet : TypedN F D Θ (h.retVarTy :: Γ) h.retBody τ2 ē)
    (hRest : TypedEC F D Θ Γ rest τ2 τresult ē ēresult) :
    TypedEC F D Θ Γ (.handle h :: rest) h.retVarTy τresult (h.eff :: ē) ēresult := by
  subst hSigPs
  exact .handle rest h τ2 τresult ē ēresult sig hSig hName hLen hNodup hEffTy hContTy hΘ hPnRet
    hEff hRet hRest

-- ─── Values are effect-free ───────────────────────────────────────────────────

lemma TypedN.val_effectFree
    (F : List EffSig) (D : List ProcDef)
    (Θ : PCtx) (Γ : TyCtx) (V : Val) (τ : Ty) (ē : List Effect)
    (h : TypedN F D Θ Γ (.val V) τ ē) :
    TypedN F D Θ Γ (.val V) τ [] := by
  generalize h' : (Proc.val V) = p at h
  induction h generalizing V with
  | bot Γ => simpa [h'] using TypedN.bot (F := F) (D := D) Θ Γ
  | var Γ x t hx hPn => simpa [h'] using TypedN.var (F := F) (D := D) Θ Γ x t hx hPn
  | const Γ c => simpa [h'] using TypedN.const (F := F) (D := D) Θ Γ c
  | send Γ p τ hp hPn => simpa [h'] using TypedN.send (F := F) (D := D) Θ Γ p τ hp hPn
  | recv Γ p τ hp hPn => simpa [h'] using TypedN.recv (F := F) (D := D) Θ Γ p τ hp hPn
  | abs Γ τ τ' ē body hBody hPn =>
      simpa [h'] using TypedN.abs (F := F) (D := D) Θ Γ τ τ' ē body hBody hPn
  | mu => cases h'
  | fix Γ τ τ' ē body hBody hPn =>
      simpa [h'] using TypedN.fix (F := F) (D := D) Θ Γ τ τ' ē body hBody hPn
  | app => cases h'
  | appBot => cases h'
  | ite => cases h'
  | choose => cases h'
  | offer => cases h'
  | call => cases h'
  | handle => cases h'
  | raise => cases h'
  | sub Γ P τ1 τ2 ē1 ē2 hInner hTySub hEffSub ihInner =>
      exact TypedN.sub _ _ _ _ _ _ _ (ihInner V h') hTySub ⟨List.nil_subset _, by simp [pnEffSet]⟩

-- ─── Process names respect the process context ───────────────────────────────
--
-- The global invariant that lets us reconstruct TySub-reflexivity witnesses:
-- every type/effect-row appearing in a valid TypedN judgement respects Θ.
-- (This mirrors Choreff.Choreo.TypedC.pn_subset_pctx; it needed the extra pn side
-- conditions just added to var/send/recv/abs/fix/offer/WFEffSig/WFProcDef.)

private lemma foldl_union_mem {α β : Type*} [DecidableEq α]
    (init : Finset α) (l : List β) (f : β → Finset α) (p : α) :
    p ∈ l.foldl (fun acc e => acc ∪ f e) init ↔ p ∈ init ∨ ∃ e ∈ l, p ∈ f e := by
  induction l generalizing init with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl, ih, Finset.mem_union, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨e', he', hp⟩)
      · exact Or.inl h
      · exact Or.inr ⟨e, Or.inl rfl, h⟩
      · exact Or.inr ⟨e', Or.inr he', hp⟩
    · rintro (h | ⟨e', (rfl | he'), hp⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr hp)
      · exact Or.inr ⟨e', he', hp⟩

private lemma pnEffSet_mem_iff (ē : List Effect) (p : PName) :
    p ∈ pnEffSet ē ↔ ∃ e ∈ ē, p ∈ pnEff e := by
  unfold pnEffSet
  rw [foldl_union_mem]
  simp

lemma pnEffSet_cons (e : Effect) (ē : List Effect) :
    pnEffSet (e :: ē) = pnEff e ∪ pnEffSet ē := by
  ext p
  simp only [pnEffSet_mem_iff, Finset.mem_union, List.mem_cons]
  constructor
  · rintro ⟨e', rfl | he', hp⟩
    · exact Or.inl hp
    · exact Or.inr ⟨e', he', hp⟩
  · rintro (hp | ⟨e', he', hp⟩)
    · exact ⟨e, Or.inl rfl, hp⟩
    · exact ⟨e', Or.inr he', hp⟩

lemma pnEffSet_mono {ē1 ē2 : List Effect} (h : ē1 ⊆ ē2) :
    pnEffSet ē1 ⊆ pnEffSet ē2 := by
  intro p hp
  rw [pnEffSet_mem_iff] at hp ⊢
  obtain ⟨e, he, hpe⟩ := hp
  exact ⟨e, h he, hpe⟩

lemma procsub_in_p (qs ps : List PName) (p : PName)
    (hp : p ∈ qs) (hLen : ps.length = qs.length) :
    substPName qs ps p ∈ ps := by
  have hIdx : qs.findIdx (· == p) < ps.length := by simp [hLen, hp]
  have hEq : substPName qs ps p = ps.get ⟨qs.findIdx (· == p), hIdx⟩ := by
    simp [substPName, hIdx]
  exact hEq ▸ List.get_mem _ _

lemma procsub_in_effrow (qs ps : List PName) (ē : List Effect)
    (hLen : ps.length = qs.length) (hPnContain : pnEffSet ē ⊆ qs.toFinset) :
    pnEffSet (substPNamesEffSet qs ps ē) ⊆ ps.toFinset := by
  intro p hp
  rw [pnEffSet_mem_iff] at hp
  obtain ⟨e', he'mem, hp'⟩ := hp
  simp only [substPNamesEffSet, List.mem_map] at he'mem
  obtain ⟨e, hemem, rfl⟩ := he'mem
  simp only [pnEff, substPNamesEffect, List.mem_toFinset, List.mem_map] at hp'
  obtain ⟨q, hqmem, rfl⟩ := hp'
  apply List.mem_toFinset.mpr
  apply procsub_in_p qs ps q _ hLen
  apply List.mem_toFinset.mp
  apply hPnContain
  exact (pnEffSet_mem_iff ē q).mpr ⟨e, hemem, by simp [pnEff, List.mem_toFinset, hqmem]⟩

lemma procsub_in_ty (qs ps : List PName) (τ : Ty)
    (hLen : ps.length = qs.length) (hPnContain : pnTy τ ⊆ qs.toFinset) :
    pnTy (substPNamesTy qs ps τ) ⊆ ps.toFinset := by
  induction τ with
  | base α => simp [pnTy, substPNamesTy]
  | bot => simp [pnTy, substPNamesTy]
  | arrow τ1 ē τ2 iht1 iht2 =>
    simp only [pnTy, substPNamesTy]
    simp only [pnTy] at hPnContain
    have ht1 : pnTy τ1 ⊆ qs.toFinset :=
      Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
        hPnContain
    have ht2 : pnTy τ2 ⊆ qs.toFinset :=
      Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
        hPnContain
    have hē : pnEffSet ē ⊆ qs.toFinset := Finset.Subset.trans Finset.subset_union_right hPnContain
    exact Finset.union_subset (Finset.union_subset (iht1 ht1) (iht2 ht2))
      (procsub_in_effrow qs ps ē hLen hē)

-- Unconditional (no length/Nodup hypotheses needed): pnTy/pnEffSet commute
-- exactly with substPNames, since substitution is applied pointwise to names.
lemma pnEff_substPNames (qs ps : List PName) (eff : Effect) :
    pnEff (substPNamesEffect qs ps eff) = (pnEff eff).image (substPName qs ps) := by
  simp only [pnEff, substPNamesEffect]
  ext p; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]

lemma pnEffSet_substPNames (qs ps : List PName) (ē : List Effect) :
    pnEffSet (substPNamesEffSet qs ps ē) = (pnEffSet ē).image (substPName qs ps) := by
  ext p
  simp only [Finset.mem_image, pnEffSet_mem_iff, substPNamesEffSet, List.mem_map]
  constructor
  · rintro ⟨_, ⟨e, hmem, rfl⟩, hp⟩
    rw [pnEff_substPNames] at hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨q, ⟨e, hmem, hq⟩, rfl⟩
  · rintro ⟨q, ⟨e, hmem, hq⟩, rfl⟩
    exact ⟨substPNamesEffect qs ps e, ⟨e, hmem, rfl⟩,
           pnEff_substPNames qs ps e ▸ Finset.mem_image_of_mem _ hq⟩

lemma pnTy_substPNames (qs ps : List PName) (τ : Ty) :
    pnTy (substPNamesTy qs ps τ) = (pnTy τ).image (substPName qs ps) := by
  induction τ with
  | base α => simp [pnTy, substPNamesTy]
  | bot => simp [pnTy, substPNamesTy]
  | arrow τ1 ē τ2 iht1 iht2 =>
      simp only [pnTy, substPNamesTy, iht1, iht2, pnEffSet_substPNames,
        Finset.image_union]

-- ─── Composing two process-name substitutions ────────────────────────────────
-- Applying outer qs/ps after inner qs'/ps' equals applying qs'/ps'' where
-- ps'' = ps'.map (substPName qs ps), as long as the inner substitution's
-- domain (qs') covers everything being renamed. Needed for the `call`/
-- `handle`/`raise` cases of TypedN.substPNames, where the term already
-- embeds one process-name substitution (from D or F) before we apply ours.

private lemma substPName_comm (qs ps qs' ps' : List PName)
    (hLen' : ps'.length = qs'.length) {p : PName} (hp : p ∈ qs') :
    substPName qs ps (substPName qs' ps' p) = substPName qs' (ps'.map (substPName qs ps)) p := by
  unfold substPName
  have hi : qs'.findIdx (· == p) < qs'.length := List.findIdx_lt_length.mpr ⟨p, hp, by simp⟩
  have hi' : qs'.findIdx (· == p) < ps'.length := hLen' ▸ hi
  rw [show ps'.getD (qs'.findIdx (· == p)) p = ps'[qs'.findIdx (· == p)]'hi' from
    by simp [List.getD, List.getElem?_eq_getElem hi']]
  simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hi']

private lemma substPNamesEffect_comm (qs ps qs' ps' : List PName)
    (hLen' : ps'.length = qs'.length) (e : Effect)
    (hpnEff : pnEff e ⊆ qs'.toFinset) :
    substPNamesEffect qs ps (substPNamesEffect qs' ps' e) =
    substPNamesEffect qs' (ps'.map (substPName qs ps)) e := by
  simp only [substPNamesEffect, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hpmem
  apply substPName_comm _ _ _ _ hLen'
  exact List.mem_toFinset.mp (hpnEff (by simp [pnEff, List.mem_toFinset, hpmem]))

lemma substPNamesEffSet_comm (qs ps qs' ps' : List PName)
    (hLen' : ps'.length = qs'.length) (ē : List Effect)
    (hpnEffSet : pnEffSet ē ⊆ qs'.toFinset) :
    substPNamesEffSet qs ps (substPNamesEffSet qs' ps' ē) =
    substPNamesEffSet qs' (ps'.map (substPName qs ps)) ē := by
  simp only [substPNamesEffSet, List.map_map]
  apply List.map_congr_left
  intro e hemem
  apply substPNamesEffect_comm _ _ _ _ hLen'
  intro p hp
  exact hpnEffSet ((pnEffSet_mem_iff ē p).mpr ⟨e, hemem, hp⟩)

lemma substPNamesTy_comm (qs ps qs' ps' : List PName)
    (hLen' : ps'.length = qs'.length) (τ : Ty)
    (hpnTy : pnTy τ ⊆ qs'.toFinset) :
    substPNamesTy qs ps (substPNamesTy qs' ps' τ) =
    substPNamesTy qs' (ps'.map (substPName qs ps)) τ := by
  induction τ with
  | base α => simp [substPNamesTy]
  | bot => simp [substPNamesTy]
  | arrow τ1 ē τ2 ih1 ih2 =>
      simp only [pnTy] at hpnTy
      have ht1 : pnTy τ1 ⊆ qs'.toFinset :=
        (Finset.subset_union_left.trans Finset.subset_union_left).trans hpnTy
      have ht2 : pnTy τ2 ⊆ qs'.toFinset :=
        (Finset.subset_union_right.trans Finset.subset_union_left).trans hpnTy
      have hEffSet : pnEffSet ē ⊆ qs'.toFinset := Finset.subset_union_right.trans hpnTy
      simp only [substPNamesTy, Ty.arrow.injEq]
      exact ⟨ih1 ht1, substPNamesEffSet_comm qs ps qs' ps' hLen' ē hEffSet, ih2 ht2⟩

-- substPNames preserves TySub/EffSet.sub.
lemma EffSet.Sub.substPNames (qs ps : List PName) {Θ : PCtx} {ē1 ē2 : List Effect}
    (h : EffSet.Sub Θ ē1 ē2) :
    EffSet.Sub (Θ.image (substPName qs ps)) (substPNamesEffSet qs ps ē1)
      (substPNamesEffSet qs ps ē2) :=
  ⟨List.map_subset _ h.1, pnEffSet_substPNames qs ps ē2 ▸ Finset.image_subset_image h.2⟩

lemma TySub.substPNames (qs ps : List PName) {Θ : PCtx} {τ1 τ2 : Ty} (h : TySub Θ τ1 τ2) :
    TySub (Θ.image (substPName qs ps)) (substPNamesTy qs ps τ1) (substPNamesTy qs ps τ2) := by
  induction h with
  | base α => simpa [substPNamesTy] using TySub.base α
  | bot => simpa [substPNamesTy] using TySub.bot
  | arrow t2 t1 t1' t2' e1 e2 hCont hCo hEffSub ihCont ihCo =>
      simpa only [substPNamesTy] using
        TySub.arrow _ _ _ _ _ _ ihCont ihCo (EffSet.Sub.substPNames qs ps hEffSub)
  | trans t1 t2 t3 h12 h23 ih12 ih23 => exact TySub.trans _ _ _ ih12 ih23

lemma TySub.pn_both (Θ : PCtx) {τ1 τ2 : Ty} (h : TySub Θ τ1 τ2) :
    pnTy τ1 ⊆ Θ ∧ pnTy τ2 ⊆ Θ := by
  induction h with
  | base α => exact ⟨by simp [pnTy], by simp [pnTy]⟩
  | bot => exact ⟨by simp [pnTy], by simp [pnTy]⟩
  | arrow t2 t1 t1' t2' e1 e2 hCont hCo hEffSub ihCont ihCo =>
      have he1 : pnEffSet e1 ⊆ Θ := (pnEffSet_mono hEffSub.1).trans hEffSub.2
      refine ⟨?_, ?_⟩
      · simp only [pnTy]; exact Finset.union_subset (Finset.union_subset ihCont.2 ihCo.1) he1
      · simp only [pnTy]; exact Finset.union_subset (Finset.union_subset ihCont.1 ihCo.2) hEffSub.2
  | trans t1 t2 t3 h12 h23 ih12 ih23 => exact ⟨ih12.1, ih23.2⟩

-- TySub's `trans` constructor means a single-step `cases` cannot invert the shape
-- of an arrow subtype (unlike Choreo's TySub, which has no `trans` constructor).
-- This lemma collapses any `trans`-chain down to a single `arrow` decomposition.
lemma TySub.inv_arrow_left {Θ : PCtx} {t1 t1' : Ty} {e1 : List Effect} {X : Ty}
    (h : TySub Θ (.arrow t1 e1 t1') X) :
    ∃ t2 e2 t2', X = .arrow t2 e2 t2' ∧ TySub Θ t2 t1 ∧ TySub Θ t1' t2' ∧ EffSet.Sub Θ e1 e2 := by
  generalize hEq : (Ty.arrow t1 e1 t1') = Y at h
  induction h generalizing t1 e1 t1' with
  | base α => cases hEq
  | bot => cases hEq
  | arrow t2 t1'' t1''' t2' e1' e2 hCont hCo hEffSub =>
      simp only [Ty.arrow.injEq] at hEq
      obtain ⟨rfl, rfl, rfl⟩ := hEq
      exact ⟨t2, e2, t2', rfl, hCont, hCo, hEffSub⟩
  | trans u1 u2 u3 h12 h23 ih12 ih23 =>
      obtain ⟨t2, e2, t2', hEq2, hCont2, hCo2, hEffSub2⟩ := ih12 hEq
      obtain ⟨t3, e3, t3', hEq3, hCont3, hCo3, hEffSub3⟩ := ih23 hEq2.symm
      exact ⟨t3, e3, t3', hEq3, TySub.trans _ _ _ hCont3 hCont2, TySub.trans _ _ _ hCo2 hCo3,
             ⟨hEffSub2.1.trans hEffSub3.1, hEffSub3.2⟩⟩

end Choreff.Network

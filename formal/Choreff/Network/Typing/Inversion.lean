import Choreff.Network.Typing.Basic

/-!
# Inversion

`TypedN.pn_subset_pctx`, `⊥` subtyping (`TySub.bot_left`/`_right`) and the `TypedN.inv_*` inversion lemmas.
-/

namespace Choreff.Network

lemma TypedN.pn_subset_pctx
    (F : List EffSig) (D : List ProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (P : Proc) (τ : Ty) (ē : List Effect)
    (h : TypedN F D Θ Γ P τ ē) :
    pnTy τ ⊆ Θ ∧ pnEffSet ē ⊆ Θ := by
  induction h with
  | bot Γ => exact ⟨by simp [pnTy], by simp [pnEffSet]⟩
  | var Γ x t hx hPn => exact ⟨hPn, by simp [pnEffSet]⟩
  | const Γ c => exact ⟨by simp [pnTy], by simp [pnEffSet]⟩
  | send Γ p τ hp hPn => exact ⟨by simpa [pnTy, pnEffSet] using hPn, by simp [pnEffSet]⟩
  | recv Γ p τ hp hPn => exact ⟨by simpa [pnTy, pnEffSet] using hPn, by simp [pnEffSet]⟩
  | abs Γ τ τ' ē body hBody hPn => exact ⟨hPn, by simp [pnEffSet]⟩
  | app Γ P1 P2 τ τ' ē hP1 hP2 ihP1 ihP2 =>
      simp only [pnTy] at ihP1
      exact ⟨Finset.Subset.trans Finset.subset_union_right
        (Finset.Subset.trans Finset.subset_union_left ihP1.1), ihP1.2⟩
  | appBot Γ P1 P2 ē hP1 hP2 ihP1 ihP2 => exact ihP1
  | ite Γ P P1 P2 τ ē hP hP1 hP2 ihP ihP1 ihP2 => exact ihP1
  | choose Γ p l P τ ē hp hP ihP => exact ihP
  | offer Γ p branches τ ē hp hNe hBrs ihBrs =>
      cases branches with
      | nil => exact absurd rfl hNe
      | cons hd rest =>
        obtain ⟨l, P0⟩ := hd
        exact ihBrs l P0 List.mem_cons_self
  | mu Γ τk τ ē P _ _ _ _ ih => exact ih
  | fix Γ τ τ' ē body hBody hPn => exact ⟨hPn, by simp [pnEffSet]⟩
  | call Γ f ps qs τ ē body hDef hLen hNodup hIn =>
      have hWF := hWFD.2 _ hDef
      have hpsTheta : ps.toFinset ⊆ Θ := fun x hx => hIn x (List.mem_toFinset.mp hx)
      exact ⟨(procsub_in_ty qs ps τ hLen hWF.2.2.1).trans hpsTheta,
             (procsub_in_effrow qs ps ē hLen hWF.2.2.2).trans hpsTheta⟩
  | handle Γ P h τ ē sig hSig hName hLen hNodup hEffTy hContTy hEffBody hRetBody hP ihP =>
      generalize hSigPs : sig.params = qs at hLen hEffTy hContTy
      exact ihP
  | raise Γ sig eff v ē0 hSig hName hLen hNodup hPs hv ihv =>
      have hWFsig := hWFF.2 sig hSig
      refine ⟨(procsub_in_ty sig.params eff.params sig.retType hLen.symm
        hWFsig.2.2).trans hPs, ?_⟩
      rw [pnEffSet_cons]
      exact Finset.union_subset hPs ihv.2
  | sub Γ P τ1 τ2 ē1 ē2 hInner hTySub hEffSub ihInner =>
      exact ⟨(TySub.pn_both Θ hTySub).2, hEffSub.2⟩

/-- [NTHandle]'s parameters are in scope: the handled body is typed with `h.eff` among its
effects, and a typed term's effects only mention processes in scope. -/
lemma TypedN.handle_params_subset {F : List EffSig} {D : List ProcDef}
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    {Θ : PCtx} {Γ : TyCtx} {P : Proc} {τ : Ty} {e : Effect} {ē : List Effect}
    (hP : TypedN F D Θ Γ P τ (e :: ē)) : e.params.toFinset ⊆ Θ := by
  have h1 := (TypedN.pn_subset_pctx F D hWFF hWFD Θ Γ P τ _ hP).2
  have h2 : pnEffSet [e] ⊆ pnEffSet (e :: ē) := pnEffSet_mono (by simp)
  have h3 : pnEffSet [e] = e.params.toFinset := by simp [pnEffSet, pnEff]
  exact h3 ▸ h2.trans h1

-- ─── Inversion lemmas ─────────────────────────────────────────────────────────
--
-- Each lemma inverts a specific Proc/Val constructor, threading through any
-- number of TypedN.sub layers by inducting on the derivation.

-- `⊥` is related only to itself, on either side.
lemma TySub.bot_left {Θ : PCtx} {Z Y : Ty} (h : TySub Θ Z Y) (hZ : Z = .bot) :
    Y = .bot := by
  induction h with
  | base α => cases hZ
  | bot => rfl
  | arrow => cases hZ
  | trans u1 u2 u3 h12 h23 ih12 ih23 => exact ih23 (ih12 hZ)

lemma TySub.bot_right {Θ : PCtx} {Z Y : Ty} (h : TySub Θ Z Y) (hY : Y = .bot) :
    Z = .bot := by
  induction h with
  | base α    => cases hY
  | bot       => rfl
  | arrow     => cases hY
  | trans u1 u2 u3 h12 h23 ih12 ih23 => exact ih12 (ih23 hY)

/-- Inversion for an application: either the function has an arrow type
(`NTApp`), or the function, argument and result are all `⊥` (`NTAppBot`). -/
lemma TypedN.inv_app
    (F : List EffSig) (D : List ProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (P1 P2 : Proc) (τ : Ty) (ē : List Effect)
    (hM : TypedN F D Θ Γ (.app P1 P2) τ ē) :
    (∃ t, TypedN F D Θ Γ P1 (.arrow t ē τ) ē ∧ TypedN F D Θ Γ P2 t ē) ∨
    (τ = .bot ∧ TypedN F D Θ Γ P1 .bot ē ∧ TypedN F D Θ Γ P2 .bot ē) := by
  generalize h : (Proc.app P1 P2) = M at hM
  induction hM generalizing P1 P2 with
  | app Γ Q1 Q2 t τ' ē hQ1 hQ2 =>
      simp only [Proc.app.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inl ⟨t, hQ1, hQ2⟩
  | appBot Γ Q1 Q2 ē hQ1 hQ2 =>
      simp only [Proc.app.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr ⟨rfl, hQ1, hQ2⟩
  | sub Γ P τ1 τ2 ē1 ē2 hInner hTySub hEffSub ihInner =>
      rcases ihInner P1 P2 h with ⟨t, hP1, hP2⟩ | ⟨rfl, hP1, hP2⟩
      · have hPnT : pnTy t ⊆ Θ := by
          have hPn := (TypedN.pn_subset_pctx F D hWFF hWFD Θ Γ P1 _ _ hP1).1
          simp only [pnTy] at hPn
          exact (Finset.subset_union_left.trans Finset.subset_union_left).trans hPn
        exact Or.inl ⟨t, TypedN.sub _ _ _ _ _ _ _ hP1
          (TySub.arrow t t τ1 τ2 ē1 ē2 (TySub.refl Θ t hPnT) hTySub hEffSub) hEffSub,
          TypedN.sub _ _ _ _ _ _ _ hP2 (TySub.refl Θ t hPnT) hEffSub⟩
      · obtain rfl := TySub.bot_left hTySub rfl
        exact Or.inr ⟨rfl, TypedN.sub _ _ _ _ _ _ _ hP1 TySub.bot hEffSub,
          TypedN.sub _ _ _ _ _ _ _ hP2 TySub.bot hEffSub⟩
  | _ => simp at h

-- Canonical forms at ⊥: a well-typed *value* of type ⊥ is either a variable or
-- `⊥` itself. Every other value form (`const`/`send`/`recv`/`lam`/`fix`)
-- is introduced at a `base` or `arrow` type, and `TypedN.sub` cannot lower any
-- of those to `⊥` because only `⊥` subtypes into `⊥` (`TySub.bot_right`).
-- A variable survives because `Γ` may bind it at type `⊥`.
lemma val_bot_shape {F : List EffSig} {D : List ProcDef}
    {Θ : PCtx} {Γ : TyCtx} {v : Val} {τ : Ty} {ē : List Effect}
    (hV : TypedN F D Θ Γ (.val v) τ ē) (hτ : τ = .bot) :
    (∃ i, v = .var i) ∨ v = .bot := by
  generalize hP : (Proc.val v) = P at hV
  induction hV generalizing v with
  | bot Γ => exact Or.inr (by simpa using hP)
  | var Γ x τ' hLook hPn => exact Or.inl ⟨x, by simpa using hP⟩
  | const => exact absurd hτ (by simp)
  | send  => exact absurd hτ (by simp)
  | recv  => exact absurd hτ (by simp)
  | abs   => exact absurd hτ (by simp)
  | fix   => exact absurd hτ (by simp)
  | sub Γ P τ1 τ2 ē1 ē2 hInner hTySub hEffSub ih =>
      exact ih (TySub.bot_right hTySub hτ) hP
  | _ => exact absurd hP (by simp)

-- Convenience form with the type fixed to ⊥.
lemma val_bot {F : List EffSig} {D : List ProcDef}
    {Θ : PCtx} {Γ : TyCtx} {v : Val} {ē : List Effect}
    (hV : TypedN F D Θ Γ (.val v) .bot ē) :
    (∃ i, v = .var i) ∨ v = .bot :=
  val_bot_shape hV rfl

/-- `TypedN.inv_app` for a function value that is neither a variable nor `⊥`
(`const`/`send`/`recv`/`lam`/`fix`): such a value has no type `⊥`, so the
application is typed by `NTApp`. -/
lemma TypedN.inv_app_val
    (F : List EffSig) (D : List ProcDef)
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (v : Val) (P2 : Proc) (τ : Ty) (ē : List Effect)
    (hM : TypedN F D Θ Γ (.app (.val v) P2) τ ē)
    (hv : ¬ ((∃ i, v = .var i) ∨ v = .bot) := by simp) :
    ∃ t, TypedN F D Θ Γ (.val v) (.arrow t ē τ) ē ∧ TypedN F D Θ Γ P2 t ē := by
  rcases TypedN.inv_app F D hWFF hWFD Θ Γ _ _ τ ē hM with h | ⟨-, h1, -⟩
  · exact h
  · exact absurd (val_bot h1) hv

lemma TypedN.inv_ite
    (F : List EffSig) (D : List ProcDef)
    (Θ : PCtx) (Γ : TyCtx) (P P1 P2 : Proc) (τ : Ty) (ē : List Effect)
    (hM : TypedN F D Θ Γ (.ite P P1 P2) τ ē) :
    TypedN F D Θ Γ P (.base "Bool") ē ∧ TypedN F D Θ Γ P1 τ ē ∧ TypedN F D Θ Γ P2 τ ē := by
  generalize h : (Proc.ite P P1 P2) = M at hM
  induction hM generalizing P P1 P2 with
  | ite Γ Q Q1 Q2 τ ē hQ hQ1 hQ2 =>
      simp only [Proc.ite.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨hQ, hQ1, hQ2⟩
  | sub Γ P' τ1 τ2 ē1 ē2 hInner hTySub hEffSub ihInner =>
      obtain ⟨hQ, hQ1, hQ2⟩ := ihInner P P1 P2 h
      exact ⟨TypedN.sub _ _ _ _ _ _ _ hQ (TySub.base "Bool") hEffSub,
             TypedN.sub _ _ _ _ _ _ _ hQ1 hTySub hEffSub,
             TypedN.sub _ _ _ _ _ _ _ hQ2 hTySub hEffSub⟩
  | _ => simp at h

lemma TypedN.inv_bot
    (F : List EffSig) (D : List ProcDef)
    (Θ : PCtx) (Γ : TyCtx) (τ : Ty) (ē : List Effect)
    (hM : TypedN F D Θ Γ (.val .bot) τ ē) :
    TySub Θ .bot τ := by
  generalize h : (Proc.val Val.bot) = M at hM
  induction hM with
  | bot => exact TySub.bot
  | sub Γ P τ1 τ2 ē1 ē2 hInner hTySub hEffSub ihInner =>
      exact TySub.trans _ _ _ (ihInner h) hTySub
  | _ => simp at h

-- Rather than decomposing the arrow shape at every `.sub` layer (which would force
-- reconciling `body`'s fixed internal context with the layer's outer type — a real
-- mismatch for `fix`, whose context embeds the result type via the self-binding),
-- we accumulate the *whole* TySub chain relating the original arrow shape to the
-- final observed type, and decompose it once (via TySub.inv_arrow_left) at the
-- use site.
lemma TypedN.inv_lam
    (F : List EffSig) (D : List ProcDef)
    (Θ : PCtx) (Γ : TyCtx) (ty : Ty) (body : Proc) (τ : Ty) (ē_outer : List Effect)
    (hM : TypedN F D Θ Γ (.val (.lam ty body)) τ ē_outer) :
    ∃ ē τ', TySub Θ (.arrow ty ē τ') τ ∧ TypedN F D Θ (ty :: Γ) body τ' ē := by
  generalize h : (Proc.val (Val.lam ty body)) = M at hM
  induction hM with
  | abs Γ ty_abs τ'_abs ē_abs body_abs hBody_abs hPn_abs =>
      simp only [Proc.val.injEq, Val.lam.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨ē_abs, τ'_abs, TySub.refl Θ _ hPn_abs, hBody_abs⟩
  | sub Γ P τ1 τ2 ē1 ē2 hInner hTySub hEffSub ihInner =>
      obtain ⟨ē, τ', hSub, hBody⟩ := ihInner h
      exact ⟨ē, τ', TySub.trans _ _ _ hSub hTySub, hBody⟩
  | _ => simp at h

-- The self-type annotation `tf` on a well-typed `fix` is forced to be the arrow
-- type `ty →^ē τ'` by [NTFix], so inversion also yields that equation.
lemma TypedN.inv_fix
    (F : List EffSig) (D : List ProcDef)
    (Θ : PCtx) (Γ : TyCtx) (tf ty : Ty) (body : Proc) (τ : Ty) (ē_outer : List Effect)
    (hM : TypedN F D Θ Γ (.val (.fix tf ty body)) τ ē_outer) :
    ∃ ē τ', tf = .arrow ty ē τ' ∧ TySub Θ (.arrow ty ē τ') τ ∧
      TypedN F D Θ (ty :: .arrow ty ē τ' :: Γ) body τ' ē := by
  generalize h : (Proc.val (Val.fix tf ty body)) = M at hM
  induction hM with
  | fix Γ ty_abs τ'_abs ē_abs body_abs hBody_abs hPn_abs =>
      simp only [Proc.val.injEq, Val.fix.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨ē_abs, τ'_abs, rfl, TySub.refl Θ _ hPn_abs, hBody_abs⟩
  | sub Γ P τ1 τ2 ē1 ē2 hInner hTySub hEffSub ihInner =>
      obtain ⟨ē, τ', hTf, hSub, hBody⟩ := ihInner h
      exact ⟨ē, τ', hTf, TySub.trans _ _ _ hSub hTySub, hBody⟩
  | _ => simp at h

lemma TypedN.inv_call
    (F : List EffSig) (D : List ProcDef) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (f : ProcName) (ps : List PName) (τ : Ty) (ē : List Effect)
    (hM : TypedN F D Θ Γ (.call f ps) τ ē) :
    ∃ qs τ' ē' body, ⟨f, qs, τ', ē', body⟩ ∈ D ∧ ps.length = qs.length ∧ ps.Nodup ∧
      (∀ p, p ∈ ps → p ∈ Θ) ∧
      TySub Θ (substPNamesTy qs ps τ') τ ∧ EffSet.Sub Θ (substPNamesEffSet qs ps ē') ē := by
  generalize h : (Proc.call f ps) = M at hM
  induction hM generalizing ps with
  | call Γ f' ps' qs τ' ē' body hDef hLen hNodup hIn =>
      simp only [Proc.call.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hWF := hWFD.2 _ hDef
      have hpsTheta : ps.toFinset ⊆ Θ := fun x hx => hIn x (List.mem_toFinset.mp hx)
      exact ⟨qs, τ', ē', body, hDef, hLen, hNodup, hIn,
        TySub.refl Θ _ ((procsub_in_ty qs ps τ' hLen hWF.2.2.1).trans hpsTheta),
        ⟨List.Subset.refl _, (procsub_in_effrow qs ps ē' hLen hWF.2.2.2).trans hpsTheta⟩⟩
  | sub Γ P τ1 τ2 ē1 ē2 hInner hTySub hEffSub ihInner =>
      obtain ⟨qs, τ', ē', body, hDef, hLen, hNodup, hIn, hSub, hESub⟩ := ihInner ps h
      exact ⟨qs, τ', ē', body, hDef, hLen, hNodup, hIn,
        TySub.trans _ _ _ hSub hTySub, ⟨hESub.1.trans hEffSub.1, hEffSub.2⟩⟩
  | _ => simp at h

lemma TypedN.inv_raise
    (F : List EffSig) (D : List ProcDef) (hWFF : WFEffSigs F)
    (Θ : PCtx) (Γ : TyCtx) (eff : Effect) (P : Proc) (τ : Ty) (ē_outer : List Effect)
    (hM : TypedN F D Θ Γ (.raise eff P) τ ē_outer) :
    ∃ sig : EffSig,
      sig ∈ F ∧
      sig.name = eff.name ∧
      sig.params.length = eff.params.length ∧
      eff.params.Nodup ∧
      eff.params.toFinset ⊆ Θ ∧
      eff ∈ ē_outer ∧
      (∃ ē' : List Effect, ē' ⊆ ē_outer ∧
        TypedN F D Θ Γ P (substPNamesTy sig.params eff.params sig.argType) ē') ∧
      TySub Θ (substPNamesTy sig.params eff.params sig.retType) τ := by
  generalize h : (Proc.raise eff P) = M at hM
  induction hM with
  | raise Γ sig eff0 P0 ē0 hSig hName hLen hNodup hPs hv ihv =>
      simp only [Proc.raise.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hWFsig := hWFF.2 sig hSig
      have hRetPn : pnTy (substPNamesTy sig.params eff.params sig.retType) ⊆ Θ :=
        (procsub_in_ty sig.params eff.params sig.retType hLen.symm hWFsig.2.2).trans hPs
      exact ⟨sig, hSig, hName, hLen, hNodup, hPs, by simp, ⟨ē0, by simp, hv⟩,
        TySub.refl Θ _ hRetPn⟩
  | sub Γ P τ1 τ2 ē1 ē2 hInner hTySub hEffSub ihInner =>
      obtain ⟨sig, hSig, hName, hLen, hNodup, hPs, hEffMem, ⟨ē', hē', hv⟩, hT2Sub⟩ := ihInner h
      exact ⟨sig, hSig, hName, hLen, hNodup, hPs, hEffSub.1 hEffMem,
        ⟨ē', hē'.trans hEffSub.1, hv⟩, TySub.trans _ _ _ hT2Sub hTySub⟩
  | _ => simp at h

/-- `TypedN.inv_raise` for a raised value: the value is typed with no effects. -/
lemma TypedN.inv_raise_val
    (F : List EffSig) (D : List ProcDef) (hWFF : WFEffSigs F)
    (Θ : PCtx) (Γ : TyCtx) (eff : Effect) (v : Val) (τ : Ty) (ē_outer : List Effect)
    (hM : TypedN F D Θ Γ (.raise eff (.val v)) τ ē_outer) :
    ∃ sig : EffSig,
      sig ∈ F ∧
      sig.name = eff.name ∧
      sig.params.length = eff.params.length ∧
      eff.params.Nodup ∧
      eff.params.toFinset ⊆ Θ ∧
      eff ∈ ē_outer ∧
      TypedN F D Θ Γ (.val v) (substPNamesTy sig.params eff.params sig.argType) [] ∧
      TySub Θ (substPNamesTy sig.params eff.params sig.retType) τ := by
  obtain ⟨sig, hSig, hName, hLen, hNodup, hPs, hMem, ⟨ē', -, hv⟩, hT⟩ :=
    TypedN.inv_raise F D hWFF Θ Γ eff (.val v) τ ē_outer hM
  exact ⟨sig, hSig, hName, hLen, hNodup, hPs, hMem, TypedN.val_effectFree F D _ _ _ _ _ hv, hT⟩

lemma TypedN.inv_handle
    (F : List EffSig) (D : List ProcDef) (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (Θ : PCtx) (Γ : TyCtx) (P : Proc) (h : Handler) (τ : Ty) (ē : List Effect)
    (hM : TypedN F D Θ Γ (.handle P h) τ ē) :
    ∃ (τ0 : Ty) (ē0 : List Effect) (qs : List PName) (sig : EffSig),
      TySub Θ τ0 τ ∧ EffSet.Sub Θ ē0 ē ∧
      sig ∈ F ∧ sig.name = h.eff.name ∧ sig.params = qs ∧
      h.eff.params.length = qs.length ∧ h.eff.params.Nodup ∧
      h.effVarTy = substPNamesTy qs h.eff.params sig.argType ∧
      h.contVarTy = .arrow (substPNamesTy qs h.eff.params sig.retType) ē0 τ0 ∧
      h.eff.params.toFinset ⊆ Θ ∧
      TypedN F D Θ (h.contVarTy :: h.effVarTy :: Γ) h.effBody τ0 ē0 ∧
      TypedN F D Θ (h.retVarTy :: Γ) h.retBody τ0 ē0 ∧
      TypedN F D Θ Γ P h.retVarTy (h.eff :: ē0) := by
  generalize heq : (Proc.handle P h) = M at hM
  induction hM generalizing P h with
  | handle Γ P' h' τ0 ē0 sig hSig hName hLen hNodup hEffTy hContTy hEffBody hRetBody hP =>
      generalize hSigPs : sig.params = qs' at hLen hEffTy hContTy
      have hSub := TypedN.handle_params_subset hWFF hWFD hP
      simp only [Proc.handle.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      have hPn := TypedN.pn_subset_pctx F D hWFF hWFD Θ _ _ _ _ hEffBody
      exact ⟨τ0, ē0, qs', sig, TySub.refl Θ τ0 hPn.1, ⟨List.Subset.refl _, hPn.2⟩,
        hSig, hName, hSigPs, hLen, hNodup, hEffTy, hContTy, hSub, hEffBody, hRetBody, hP⟩
  | sub Γ P'' τ1 τ2 ē1 ē2 hInner hTySub hEffSub ihInner =>
      obtain ⟨τ0, ē0, qs', sig, hSub0, hESub0, hSig, hName, hSigPs, hLen, hNodup, hEffTy, hContTy,
        hSub, hEffBody, hRetBody, hP⟩ := ihInner P h heq
      exact ⟨τ0, ē0, qs', sig, TySub.trans _ _ _ hSub0 hTySub,
        ⟨hESub0.1.trans hEffSub.1, hEffSub.2⟩,
        hSig, hName, hSigPs, hLen, hNodup, hEffTy, hContTy, hSub, hEffBody, hRetBody, hP⟩
  | _ => simp at heq

lemma TypedN.inv_offer
    (F : List EffSig) (D : List ProcDef)
    (Θ : PCtx) (Γ : TyCtx) (p : PName) (branches : List (BrLabel × Proc)) (τ : Ty) (ē : List Effect)
    (hM : TypedN F D Θ Γ (.offer p branches) τ ē) :
    p ∈ Θ ∧ branches ≠ [] ∧ ∀ l P, (l, P) ∈ branches → TypedN F D Θ Γ P τ ē := by
  generalize h : (Proc.offer p branches) = M at hM
  induction hM generalizing branches with
  | offer Γ p' branches' τ' ē' hp hNe hBrs =>
      simp only [Proc.offer.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hp, hNe, hBrs⟩
  | sub Γ P τ1 τ2 ē1 ē2 hInner hTySub hEffSub ihInner =>
      obtain ⟨hp, hNe, hBrs⟩ := ihInner branches h
      exact ⟨hp, hNe, fun l P hmem => TypedN.sub _ _ _ _ _ _ _ (hBrs l P hmem) hTySub hEffSub⟩
  | _ => simp at h

-- ─── Weakening ────────────────────────────────────────────────────────────────

lemma shiftBrs_mem (c d : Nat) (l : BrLabel) (P : Proc)
    (brs : List (BrLabel × Proc)) :
    (l, P) ∈ shiftBrs c d brs ↔ ∃ P', (l, P') ∈ brs ∧ P = shiftProc c d P' := by
  induction brs with
  | nil => simp [shiftBrs]
  | cons hd rest ih =>
      obtain ⟨l', P'⟩ := hd
      simp only [shiftBrs, List.mem_cons, Prod.mk.injEq, ih]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨P'', hmem, rfl⟩)
        · exact ⟨P', Or.inl ⟨rfl, rfl⟩, rfl⟩
        · exact ⟨P'', Or.inr hmem, rfl⟩
      · rintro ⟨P'', (⟨rfl, rfl⟩ | hmem), rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨P'', hmem, rfl⟩

end Choreff.Network

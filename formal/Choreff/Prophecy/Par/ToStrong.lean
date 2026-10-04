import Choreff.Prophecy.Par.Internal

/-!
# Every parallel step is real steps then an internal step

`ParRed.toStrong` (Crary's Lemma 6), and inversions of `ParRed` into values.
-/

namespace Choreff
open Network (Proc Ty TyCtx PCtx TypedN EffSig ProcDef WFProcDefs WFEffSigs)
open Prophecy (DegenerateCtx DegenerateFrame DegenerateHdlCtx TypedDegenerateCtx
  ProphecyRed ProphecyProcRed ProphecyProcRedStar)

namespace Prophecy
variable {FSig : List Network.EffSig} {D : List Network.ProcDef} {Θ : Network.PCtx}

theorem ParRed.toStrong (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P P' : Proc}
    (hΓ : Γ = []) (h : ParRed FSig D Θ Γ τ ē P P') :
    StrongPar FSig D Θ Γ τ ē P P' := by
  induction h with
  | bot Γ' => exact ⟨.bot _, _, .refl, .val _ _ _ _ _ (.bot _)⟩
  | var Γ' x t hx hPn => exact ⟨.var _ x t hx hPn, _, .refl, .val _ _ _ _ _ (.var _ x t hx hPn)⟩
  | const Γ' c => exact ⟨.const _ c, _, .refl, .val _ _ _ _ _ (.const _ c)⟩
  | send Γ' p t hp hPn => exact ⟨.send _ p t hp hPn, _, .refl, .val _ _ _ _ _ (.send _ p t hp hPn)⟩
  | recv Γ' p t hp hPn => exact ⟨.recv _ p t hp hPn, _, .refl, .val _ _ _ _ _ (.recv _ p t hp hPn)⟩
  | abs Γ' t τ' ē' body body' hb hPn _ =>
      exact ⟨.abs _ t τ' ē' _ _ hb hPn, _, .refl, .val _ _ _ _ _ (.abs _ t τ' ē' _ _ hb hPn)⟩
  | fix Γ' t τ' ē' body body' hb hPn _ =>
      exact ⟨.fix _ t τ' ē' _ _ hb hPn, _, .refl, .val _ _ _ _ _ (.fix _ t τ' ē' _ _ hb hPn)⟩
  | call Γ' f ps qs t ē' body hD hLen hNodup hΘ =>
      exact ⟨.call _ f ps qs t ē' body hD hLen hNodup hΘ, _, .refl,
        .call _ f ps qs t ē' body hD hLen hNodup hΘ⟩
  | choose Γ' p l Q Q' t ē' hp hQ _ =>
      exact ⟨.choose _ p l _ _ t ē' hp hQ, _, .refl, .choose _ p l _ _ t ē' hp hQ⟩
  | offer Γ' p brs brs' t ē' hp hNe hLbl hBrs _ =>
      exact ⟨.offer _ p brs brs' t ē' hp hNe hLbl hBrs, _, .refl,
        .offer _ p brs brs' t ē' hp hNe hLbl hBrs⟩
  | mu Γ' τk t ē' q brs brs' hk hPn hq hNe hLbl hBrs _ =>
      exact ⟨.mu _ τk t ē' q brs brs' hk hPn hq hNe hLbl hBrs, _, .refl,
        .mu _ τk t ē' q brs brs' hk hPn hq hNe hLbl hBrs⟩
  | muBot Γ' τk t ē' hk hPn hB =>
      exact ⟨.muBot _ τk t ē' hk hPn hB, _, .refl, .muBot _ τk t ē' hk hPn hB⟩
  | app Γ' P1 P1' P2 P2' t τ' ē' _ _ ih1 ih2 => exact (ih1 hΓ).app (ih2 hΓ)
  | appBot Γ' P1 P1' P2 P2' ē' _ _ ih1 ih2 => exact (ih1 hΓ).appBot (ih2 hΓ)
  | ite Γ' Pc Pc' P1 P1' P2 P2' t ē' _ h1 h2 ihc _ _ => exact (ihc hΓ).ite h1 h2
  | raise Γ' sig eff Q Q' hSig hName hLen hNodup hPs _ ih =>
      exact StrongPar.raise hSig hName hLen hNodup hPs (ih hΓ)
  | handle Γ' qs Q Q' eff tx tk tr eb eb' rb rb' t ē' sig
      hSig hName hPs hLen hNodup hTx hTk hΘ hEff hRet _ _ _ ihBody =>
      exact StrongPar.handle hSig hName hPs hLen hNodup hTx hTk hΘ hEff hRet (ihBody hΓ)
  | sub Γ' Q Q' τ₁ τ₂ ē₁ ē₂ _ hT hE ih =>
      obtain ⟨hPar, S, hStar, hInt⟩ := ih hΓ
      exact ⟨.sub _ _ _ τ₁ τ₂ ē₁ ē₂ hPar hT hE, S, hStar, .sub _ _ _ τ₁ τ₂ ē₁ ē₂ hInt hT hE⟩
  | step Γ' t ē' Q Q₁ Q' hQ hRed hRest ih =>
      subst hΓ
      obtain ⟨hPar, S, hStar, hInt⟩ := ih rfl
      refine ⟨.step _ t ē' _ _ _ hQ hRed hPar, ?_⟩
      cases hRed with
      | compute _ _ hProcRed =>
          -- a root `compute` IS a real step: prefix it
          exact ⟨S, hStar.head (.step Q Q₁ [] .silent hProcRed), hInt⟩
      | prune q brs brs' hSub hNe =>
          obtain ⟨Y, hPY, hYcase⟩ :=
            ncStep_postpone_star hWFF hWFD hQ (.prune q brs brs' hSub hNe) hStar
          exact ⟨Y, hPY, ncTail hWFF hWFD hQ hPY hYcase hInt⟩
      | handleRet A hd hSide =>
          obtain ⟨Y, hPY, hYcase⟩ :=
            ncStep_postpone_star hWFF hWFD hQ (.handleRet A hd hSide) hStar
          exact ⟨Y, hPY, ncTail hWFF hWFD hQ hPY hYcase hInt⟩
      | bottom A =>
          obtain ⟨Y, hPY, hYcase⟩ := ncStep_postpone_star hWFF hWFD hQ (.bottom A) hStar
          exact ⟨Y, hPY, ncTail hWFF hWFD hQ hPY hYcase hInt⟩
      | muUnfold tk q brs =>
          obtain ⟨Y, hPY, hYcase⟩ := ncStep_postpone_star hWFF hWFD hQ (.muUnfold tk q brs) hStar
          exact ⟨Y, hPY, ncTail hWFF hWFD hQ hPY hYcase hInt⟩
      | botVar i hi =>
          obtain ⟨Y, hPY, hYcase⟩ := ncStep_postpone_star hWFF hWFD hQ (.botVar i hi) hStar
          exact ⟨Y, hPY, ncTail hWFF hWFD hQ hPY hYcase hInt⟩
      | commute Fr B A hSide =>
          obtain ⟨Y, hPY, hYcase⟩ :=
            ncStep_postpone_star hWFF hWFD hQ (.commute Fr B A hSide) hStar
          exact ⟨Y, hPY, ncTail hWFF hWFD hQ hPY hYcase hInt⟩

/-- Inversion into a constant.  A `ParRed` out of a value can only contract at
the root by `botVar` (`ProphecyRed.from_val`), and that lands on `⊥`, so a
constant target forces the same constant at the source. -/
theorem ParRed.val_target_const {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect}
    {u : Network.Val} {c : Const}
    (h : ParRed FSig D Θ Γ τ ē (.val u) (.val (.const c))) : u = .const c := by
  generalize hS : (Proc.val u) = S at h
  generalize hT : (Proc.val (Network.Val.const c)) = T at h
  induction h generalizing u with
  | const Γ' c' => cases hS; cases hT; rfl
  | sub Γ' A A' τ₁ τ₂ ē₁ ē₂ _ _ _ ih => exact ih hS hT
  | step Γ' τ' ē' A A₁ A' hA hRed _ ih =>
      subst hS
      obtain ⟨-, rfl⟩ := ProphecyRed.from_val hRed
      exact absurd (ih rfl hT) (by simp)
  | _ => exfalso; simp at hT

/-- A `ParRed` out of a value can be re-indexed at the empty row: every value
rule already concludes at `[]`, `sub` only widens, and the one root rule
available on a value (`botVar`) does not touch the row. -/
theorem ParRed.effRow_nil_of_isVal {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {A B : Proc}
    (h : ParRed FSig D Θ Γ τ ē A B) (hA : IsVal A) : ParRed FSig D Θ Γ τ [] A B := by
  induction h with
  | bot Γ' => exact .bot _
  | var Γ' x t hx hPn => exact .var _ x t hx hPn
  | const Γ' c => exact .const _ c
  | send Γ' p t hp hPn => exact .send _ p t hp hPn
  | recv Γ' p t hp hPn => exact .recv _ p t hp hPn
  | abs Γ' t τ' ē' b b' hb hPn _ => exact .abs _ t τ' ē' b b' hb hPn
  | fix Γ' t τ' ē' b b' hb hPn _ => exact .fix _ t τ' ē' b b' hb hPn
  | sub Γ' A' B' τ₁ τ₂ ē₁ ē₂ _ hT hE ih =>
      exact .sub _ _ _ τ₁ τ₂ [] [] (ih hA) hT ⟨List.Subset.refl _, by simp [Network.pnEffRow]⟩
  | step Γ' τ' ē' X X₁ X' hX hRed _ ih =>
      -- `ProphecyRed.from_val`: the only root rule on a value is `botVar`
      match X, hA with
      | .val v, _ =>
          obtain ⟨⟨i, rfl, hi⟩, rfl⟩ := ProphecyRed.from_val hRed
          exact .step _ τ' [] _ _ _
            (Network.TypedN.val_effectFree FSig D Θ _ _ τ' ē' hX) (.botVar i hi)
            (ih (by simp [IsVal]))
  | _ => exact absurd hA (by simp [IsVal])

/-- Inversion into a `λ`: the domain annotation is carried through unchanged. -/
theorem ParRed.val_target_lam {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect}
    {u : Network.Val} {t : Ty} {body' : Proc}
    (h : ParRed FSig D Θ Γ τ ē (.val u) (.val (.lam t body'))) :
    ∃ (body : Proc) (τb : Ty) (ēb : List Effect),
      u = .lam t body ∧ ParRed FSig D Θ (t :: Γ) τb ēb body body' ∧
      Network.TySub Θ (.arrow t ēb τb) τ := by
  generalize hS : (Proc.val u) = S at h
  generalize hT : (Proc.val (Network.Val.lam t body')) = T at h
  induction h generalizing u with
  | abs Γ' t' τ' ē' b b' hb hPn _ =>
      cases hS; cases hT
      exact ⟨b, τ', ē', rfl, hb, Network.TySub.refl Θ _ hPn⟩
  | sub Γ' A B τ₁ τ₂ ē₁ ē₂ _ hT2 hE ih =>
      obtain ⟨body, τb, ēb, rfl, hBody, hSub⟩ := ih hS hT
      exact ⟨body, τb, ēb, rfl, hBody, Network.TySub.trans _ _ _ hSub hT2⟩
  | step Γ' τ' ē' A A₁ A' hA hRed _ ih =>
      subst hS
      obtain ⟨-, rfl⟩ := ProphecyRed.from_val hRed
      obtain ⟨body, τb, ēb, hEq, -, -⟩ := ih rfl hT
      simp at hEq
  | _ => exfalso; simp at hT

/-- Inversion into a `fix`.  Returns the reconstructed value-level step too, which
is what the (fix) contraction substitutes for the recursive variable. -/
theorem ParRed.val_target_fix {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect}
    {u : Network.Val} {tf t : Ty} {body' : Proc}
    (h : ParRed FSig D Θ Γ τ ē (.val u) (.val (.fix tf t body'))) :
    ∃ (body : Proc) (τb : Ty) (ēb : List Effect),
      tf = .arrow t ēb τb ∧ u = .fix tf t body ∧
      ParRed FSig D Θ (t :: tf :: Γ) τb ēb body body' ∧
      ParRed FSig D Θ Γ tf [] (.val (.fix tf t body)) (.val (.fix tf t body')) ∧
      Network.TySub Θ tf τ := by
  generalize hS : (Proc.val u) = S at h
  generalize hT : (Proc.val (Network.Val.fix tf t body')) = T at h
  induction h generalizing u with
  | fix Γ' t' τ' ē' b b' hb hPn _ =>
      cases hS; cases hT
      exact ⟨b, τ', ē', rfl, rfl, hb, .fix _ _ τ' ē' _ _ hb hPn,
        Network.TySub.refl Θ _ hPn⟩
  | sub Γ' A B τ₁ τ₂ ē₁ ē₂ _ hT2 hE ih =>
      obtain ⟨body, τb, ēb, rfl, rfl, hBody, hFix, hSub⟩ := ih hS hT
      exact ⟨body, τb, ēb, rfl, rfl, hBody, hFix, Network.TySub.trans _ _ _ hSub hT2⟩
  | step Γ' τ' ē' A A₁ A' hA hRed _ ih =>
      subst hS
      obtain ⟨-, rfl⟩ := ProphecyRed.from_val hRed
      obtain ⟨body, τb, ēb, -, hEq, -, -, -⟩ := ih rfl hT
      simp at hEq
  | _ => exfalso; simp at hT

/-- Inversion into `⊥`: either it was `⊥` already, or `botVar` fired. -/
theorem ParRed.val_target_bot {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {u : Network.Val}
    (h : ParRed FSig D Θ Γ τ ē (.val u) (.val .bot)) :
    u = .bot ∨ ∃ i, u = .var i ∧ Γ[i]? = some .bot := by
  generalize hS : (Proc.val u) = S at h
  generalize hT : (Proc.val Network.Val.bot) = T at h
  induction h generalizing u with
  | bot Γ' => cases hS; exact Or.inl rfl
  | sub Γ' A B τ₁ τ₂ ē₁ ē₂ _ _ _ ih => exact ih hS hT
  | step Γ' τ' ē' A A₁ A' hA hRed _ ih =>
      subst hS
      exact Or.inr (ProphecyRed.from_val hRed).1
  | _ => exfalso; simp at hT

-- ─── Where a step of a compound term can happen ─────────────────────────────

theorem ProcStep.app_decomp {A B R : Proc} {l : Network.PLabel}
    (h : Network.ProcStep FSig D (.app A B) l R) :
    (∃ A₁, R = .app A₁ B ∧ Network.ProcStep FSig D A l A₁) ∨
    (∃ B₁, R = .app A B₁ ∧ Network.ProcStep FSig D B l B₁ ∧ IsVal A) ∨
    (Network.ProcRed FSig D (.app A B) l R ∧ IsVal A ∧ IsVal B) := by
  generalize hS : (Proc.app A B) = S at h
  cases h with
  | step X X' ctx lbl hRed =>
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, f, rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hS ⊢
        subst hS
        exact Or.inr (Or.inr ⟨hRed, by cases hRed <;> simp [IsVal], by cases hRed <;> simp [IsVal]⟩)
      · rw [Network.EvalCtx.fill_snoc] at hS ⊢
        cases f with
        | appL Q =>
            simp only [Network.Frame.fill, Proc.app.injEq] at hS
            obtain ⟨hA, hB⟩ := hS
            exact Or.inl ⟨rest.fill X', by simp [Network.Frame.fill, hB], hA ▸ .step X X' rest l hRed⟩
        | appR u =>
            simp only [Network.Frame.fill, Proc.app.injEq] at hS
            obtain ⟨hA, hB⟩ := hS
            exact Or.inr (Or.inl ⟨rest.fill X', by simp [Network.Frame.fill, hA],
              hB ▸ .step X X' rest l hRed, by rw [hA]; simp [IsVal]⟩)
        | ite _ _ => simp [Network.Frame.fill] at hS
        | handle _ => simp [Network.Frame.fill] at hS
        | raise _ => simp [Network.Frame.fill] at hS

theorem ProcStep.ite_decomp {C A B R : Proc} {l : Network.PLabel}
    (h : Network.ProcStep FSig D (.ite C A B) l R) :
    (∃ C₁, R = .ite C₁ A B ∧ Network.ProcStep FSig D C l C₁) ∨
    (Network.ProcRed FSig D (.ite C A B) l R ∧ IsVal C) := by
  generalize hS : (Proc.ite C A B) = S at h
  cases h with
  | step X X' ctx lbl hRed =>
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, f, rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hS ⊢
        subst hS
        exact Or.inr ⟨hRed, by cases hRed <;> simp [IsVal]⟩
      · rw [Network.EvalCtx.fill_snoc] at hS ⊢
        cases f with
        | ite Pt Pe =>
            simp only [Network.Frame.fill, Proc.ite.injEq] at hS
            obtain ⟨hC, hA, hB⟩ := hS
            exact Or.inl ⟨rest.fill X', by simp [Network.Frame.fill, hA, hB],
              hC ▸ .step X X' rest l hRed⟩
        | appL _ => simp [Network.Frame.fill] at hS
        | appR _ => simp [Network.Frame.fill] at hS
        | handle _ => simp [Network.Frame.fill] at hS
        | raise _ => simp [Network.Frame.fill] at hS

theorem ProcStep.handle_decomp {A R : Proc} {hd : Network.Handler} {l : Network.PLabel}
    (h : Network.ProcStep FSig D (.handle A hd) l R) :
    (∃ A₁, R = .handle A₁ hd ∧ Network.ProcStep FSig D A l A₁) ∨
    Network.ProcRed FSig D (.handle A hd) l R := by
  generalize hS : (Proc.handle A hd) = S at h
  cases h with
  | step X X' ctx lbl hRed =>
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, f, rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hS ⊢; subst hS; exact Or.inr hRed
      · rw [Network.EvalCtx.fill_snoc] at hS ⊢
        cases f with
        | handle h' =>
            simp only [Network.Frame.fill, Proc.handle.injEq] at hS
            obtain ⟨hA, hh⟩ := hS
            exact Or.inl ⟨rest.fill X', by simp [Network.Frame.fill, hh],
              hA ▸ .step X X' rest l hRed⟩
        | appL _ => simp [Network.Frame.fill] at hS
        | appR _ => simp [Network.Frame.fill] at hS
        | ite _ _ => simp [Network.Frame.fill] at hS
        | raise _ => simp [Network.Frame.fill] at hS

theorem ProcStep.raise_decomp {e : Effect} {A R : Proc} {l : Network.PLabel}
    (h : Network.ProcStep FSig D (.raise e A) l R) :
    ∃ A₁, R = .raise e A₁ ∧ Network.ProcStep FSig D A l A₁ := by
  generalize hS : (Proc.raise e A) = S at h
  cases h with
  | step X X' ctx lbl hRed =>
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, f, rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hS; subst hS; cases hRed
      · rw [Network.EvalCtx.fill_snoc] at hS ⊢
        cases f with
        | raise e' =>
            simp only [Network.Frame.fill, Proc.raise.injEq] at hS
            obtain ⟨he, hA⟩ := hS
            exact ⟨rest.fill X', by simp [Network.Frame.fill, he], hA ▸ .step X X' rest l hRed⟩
        | appL _ => simp [Network.Frame.fill] at hS
        | appR _ => simp [Network.Frame.fill] at hS
        | ite _ _ => simp [Network.Frame.fill] at hS
        | handle _ => simp [Network.Frame.fill] at hS

theorem ProcStep.call_decomp {f : ProcName} {ps : List PName} {R : Proc} {l : Network.PLabel}
    (h : Network.ProcStep FSig D (.call f ps) l R) :
    Network.ProcRed FSig D (.call f ps) l R := by
  generalize hS : (Proc.call f ps) = S at h
  cases h with
  | step X X' ctx lbl hRed =>
      rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨rest, f', rfl⟩
      · rw [Network.EvalCtx.fill_nil] at hS ⊢; subst hS; exact hRed
      · rw [Network.EvalCtx.fill_snoc] at hS
        cases f' <;> simp [Network.Frame.fill] at hS

-- ─── The parallel raise inversion ───────────────────────────────────────────
--
-- `raise_prophecy_converse` (Prophecy/Substitution) run at `ParRedInt` instead
-- of a single prophecy step.  Postponement needs it in this form because its
-- conclusion must be ONE parallel step: the existing lemma's continuation clause
-- produces `⇝*`, which would reintroduce the unbounded chain bifurcation exists
-- to avoid.
--
-- Reading: if an internal parallel step lands on a raise configuration whose
-- effect is not caught on the way out, the source was already such a
-- configuration, with a parallel step relating the two raised values and another
-- relating the two contexts (stated at the filler `#0` that `ProcRed.pHandle`
-- builds its continuation from).

theorem EvalCtx.fill_raise_ite_shape {ctx : Network.EvalCtx} {eff : Effect}
    {v : Network.Val} {C A B : Proc}
    (hEq : ctx.fill (.raise eff (.val v)) = .ite C A B) :
    ∃ ctx₀ : Network.EvalCtx, ctx = ctx₀ ++ [.ite A B] ∧
      C = ctx₀.fill (.raise eff (.val v)) := by
  rcases Network.EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
  · rw [Network.EvalCtx.fill_nil] at hEq; simp at hEq
  · rw [Network.EvalCtx.fill_snoc] at hEq
    cases g <;> simp only [Network.Frame.fill, Proc.ite.injEq, reduceCtorEq] at hEq
    exact ⟨ctx₀, by rw [hEq.2.1, hEq.2.2], hEq.1.symm⟩

/-- Signatures are identified by name (`WFEffSigs` keeps the names distinct). -/
theorem effSig_unique (hWFF : WFEffSigs FSig) {s1 s2 : Network.EffSig}
    (h1 : s1 ∈ FSig) (h2 : s2 ∈ FSig) (hn : s1.name = s2.name) : s1 = s2 := by
  obtain ⟨hNodup, -⟩ := hWFF
  have := List.inj_on_of_nodup_map hNodup h1 h2 hn
  exact this

end Prophecy
end Choreff

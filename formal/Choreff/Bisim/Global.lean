import Choreff.Bisim.Collapse
import Choreff.Bisim.Transport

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

end Choreff

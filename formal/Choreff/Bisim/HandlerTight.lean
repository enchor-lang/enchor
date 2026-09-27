import Choreff.Bisim.Global
import Choreff.Deriv.EraseProj

/-!
# Tight handler annotations: projection side

Branch `handler-tight`.  The Choreo side (`eraseH`, `handle_erase_typed`) is in
`HandlerErase.lean`.  Here: erasing `r` from `tk` is literally invisible at a process
sharing no effect with `r` (`proj_handle_erase_other`).
-/



-- ─── Erasure is invisible at a process sharing no effect with `r` ────────────

namespace Choreff

open Choreo (CtxAgree pnTy pnChoreo pnCHandler)

theorem Choreo.eraseP_eq_deriv (q : PName) : ∀ T : Choreo.Ty,
    Deriv.EraseProj.eraseP q T = Choreo.eraseP q T
  | .baseat _ _ => rfl
  | .arrow t ps ē t' => by
      simp only [Deriv.EraseProj.eraseP, Choreo.eraseP, Choreo.eraseP_eq_deriv q t']
      rfl

/-- `projTy_eraseP` (branch `derivation-combos`) for `Choreo.eraseP`. -/
theorem projTy_eraseP_noShared {q r : PName} (hqr : q ≠ r) (T : Choreo.Ty)
    (h : Deriv.EraseProj.NoShared q r T) : projTy (Choreo.eraseP q T) r = projTy T r := by
  rw [← Choreo.eraseP_eq_deriv]; exact Deriv.EraseProj.projTy_eraseP hqr T h

section HandlerErase

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D}

/-- **Erasing `r` from a handler's continuation annotation does not change any other
process's projection**, provided no effect of the annotation mentions both. -/
theorem proj_handle_erase_other {s r : PName} (hrs : r ≠ s) {Γ : Choreo.TyCtx}
    {m : Choreo.Choreo} {h : Choreo.CHandler}
    (hNS : Deriv.EraseProj.NoShared r s h.contVarTy) {P : Network.Proc}
    (hP : ProjChoreo F D hWFF hWFD s Γ (.handle m h) P) :
    ProjChoreo F D hWFF hWFD s Γ (.handle m (Choreo.eraseH r h)) P := by
  cases h with
  | mk e tx tk be tr br =>
  simp only [Choreo.CHandler.contVarTy] at hNS
  have hk : projTy (Choreo.eraseP r tk) s = projTy tk s := projTy_eraseP_noShared hrs tk hNS
  have hmem : s ∈ pnTy (Choreo.eraseP r tk) ↔ s ∈ pnTy tk :=
    Choreo.mem_pnTy_eraseP_iff (Ne.symm hrs) tk
  have a : CtxAgree s (tk :: tx :: Γ) (Choreo.eraseP r tk :: tx :: Γ) :=
    List.Forall₂.cons hmem.symm (Choreo.CtxAgree.refl s _)
  have hpnH : s ∈ pnCHandler Γ (Choreo.eraseH r (.mk e tx tk be tr br)) ↔
      s ∈ pnCHandler Γ (.mk e tx tk be tr br) := by
    show s ∈ pnCHandler Γ (.mk e tx (Choreo.eraseP r tk) be tr br) ↔ _
    simp only [pnCHandler, Finset.mem_union, hmem, Choreo.pnChoreo_agree be a]
  cases hP with
  | handle_in _ _ _ PM nh hps hM hh =>
      cases hh with
      | mk _ _ _ _ _ _ _ eff' bodyEff bodyRet hE hBe hBr =>
        have hh' := ProjHandlerInScope.mk (F := F) (D := D) (hWFF := hWFF) (hWFD := hWFD) (p := s)
          Γ e tx (Choreo.eraseP r tk) tr be br eff' bodyEff bodyRet hE (ProjChoreo.agree a hBe) hBr
        rw [hk] at hh'
        exact .handle_in _ _ _ _ _ hps hM hh'
  | handle_handler _ _ _ PM fixProc hps hpn hM hh =>
      cases hh with
      | mk _ _ _ _ _ _ _ bodyEff bodyRet merged hBe hBr hMerge =>
        have hh' := ProjHandlerOutOfScope.mk (F := F) (D := D) (hWFF := hWFF) (hWFD := hWFD) (p := s)
          Γ e tx (Choreo.eraseP r tk) tr be br bodyEff bodyRet merged (ProjChoreo.agree a hBe) hBr
          hMerge
        rw [hk] at hh'
        exact .handle_handler _ _ _ _ _ hps
          (by simp only [Finset.mem_union] at hpn ⊢; rw [hpnH]; exact hpn) hM hh'
  | handle_bot _ _ _ hps hpn =>
      exact .handle_bot _ _ _ hps (by simp only [Finset.mem_union] at hpn ⊢; rw [hpnH]; exact hpn)

end HandlerErase

end Choreff

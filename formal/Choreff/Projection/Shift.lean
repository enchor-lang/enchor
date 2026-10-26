import Choreff.Choreo.Semantics
import Choreff.Network.Shift
import Choreff.Projection.Bot

/-!
# Projection commutes with shifting

`ProjChoreo.shift` (and the `ProjVal`/handler/`_nil` variants), plus `ProcSilentSteps`.
-/

namespace Choreff
open Choreo (pnTy pnChoreo pnCHandler pnVal AnsCtx Frame EvalCtx TypedC PCtx Steppable)
open Network  (ProcRed PLabel Proc)

-- ─── Projection commutes with shifting ───────────────────────────────────────
--
-- Weakening a projection by a block of binders: if `M` projects to `P` in `Γ₁ ++ Γ`
-- then `M` shifted past `Δ` projects to `P` shifted past `Δ` in `Γ₁ ++ Δ ++ Γ`.
-- Needed wherever a choreography reduction moves a term under a binder without
-- changing it — notably `ChoreoRed.commute`, whose contractum contains
-- `shiftFrame 0 𝒜.binderCount ℱ`.  The `_nil` corollaries at the end (`Γ₁ = []`)
-- are the instances that use has.

section ProjShift

open Choreo (Ty Val Choreo CHandler pnVal pnChoreo pnCHandler
  shiftVal shiftChoreo shiftCHandler)

-- ─── Context insertion does not change a de Bruijn lookup ────────────────────

theorem Choreo.getElem?_ctx_insert (Γ₁ Δ Γ : List Choreo.Ty) (i : Nat) :
    (Γ₁ ++ Δ ++ Γ)[if i < Γ₁.length then i else i + Δ.length]? = (Γ₁ ++ Γ)[i]? := by
  by_cases h : i < Γ₁.length
  · rw [if_pos h]
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left h,
      List.getElem?_append_left h]
  · rw [if_neg h]
    simp only [Nat.not_lt] at h
    rw [List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by omega)]
    simp only [List.length_append]
    congr 1
    omega

-- ─── `pn` is invariant under shifting into an extended context ───────────────

mutual

theorem Choreo.pnVal_shift (Δ Γ : List Ty) : ∀ (v : Val) (Γ₁ : List Ty),
    pnVal (Γ₁ ++ Δ ++ Γ) (shiftVal Γ₁.length Δ.length v) = pnVal (Γ₁ ++ Γ) v
  | .var i, Γ₁ => by
      simp only [shiftVal, pnVal, Choreo.getElem?_ctx_insert]
  | .lam t body, Γ₁ => by
      have h := Choreo.pnChoreo_shift Δ Γ body (t :: Γ₁)
      simp only [List.length_cons, List.cons_append] at h ⊢
      simp only [shiftVal, pnVal, h]
  | .com _ _, _ => rfl
  | .const _ _, _ => rfl

theorem Choreo.pnChoreo_shift (Δ Γ : List Ty) : ∀ (M : Choreo) (Γ₁ : List Ty),
    pnChoreo (Γ₁ ++ Δ ++ Γ) (shiftChoreo Γ₁.length Δ.length M) = pnChoreo (Γ₁ ++ Γ) M
  | .val v, Γ₁ => by simp only [shiftChoreo, pnChoreo, Choreo.pnVal_shift Δ Γ v Γ₁]
  | .app v m, Γ₁ => by
      simp only [shiftChoreo, pnChoreo, Choreo.pnVal_shift Δ Γ v Γ₁, Choreo.pnChoreo_shift Δ Γ m Γ₁]
  | .letIn t m1 m2, Γ₁ => by
      have h := Choreo.pnChoreo_shift Δ Γ m2 (t :: Γ₁)
      simp only [List.length_cons, List.cons_append] at h ⊢
      simp only [shiftChoreo, pnChoreo, Choreo.pnChoreo_shift Δ Γ m1 Γ₁, h]
  | .ite q m1 m2 m3, Γ₁ => by
      simp only [shiftChoreo, pnChoreo, Choreo.pnChoreo_shift Δ Γ m1 Γ₁,
        Choreo.pnChoreo_shift Δ Γ m2 Γ₁, Choreo.pnChoreo_shift Δ Γ m3 Γ₁]
  | .select _ _ _ m, Γ₁ => by simp only [shiftChoreo, pnChoreo, Choreo.pnChoreo_shift Δ Γ m Γ₁]
  | .handle m h, Γ₁ => by
      simp only [shiftChoreo, pnChoreo, Choreo.pnChoreo_shift Δ Γ m Γ₁, Choreo.pnCHandler_shift Δ Γ h Γ₁]
  | .raise _ v, Γ₁ => by simp only [shiftChoreo, pnChoreo, Choreo.pnVal_shift Δ Γ v Γ₁]
  | .call _ _, _ => rfl

theorem Choreo.pnCHandler_shift (Δ Γ : List Ty) : ∀ (h : CHandler) (Γ₁ : List Ty),
    pnCHandler (Γ₁ ++ Δ ++ Γ) (shiftCHandler Γ₁.length Δ.length h) = pnCHandler (Γ₁ ++ Γ) h
  | .mk eff tx tk be tr br, Γ₁ => by
      have he := Choreo.pnChoreo_shift Δ Γ be (tk :: tx :: Γ₁)
      have hr := Choreo.pnChoreo_shift Δ Γ br (tr :: Γ₁)
      simp only [List.length_cons, List.cons_append] at he hr ⊢
      have e2 : Γ₁.length + 1 + 1 = Γ₁.length + 2 := by omega
      rw [e2] at he
      simp only [shiftCHandler, pnCHandler, he, hr]

end

-- ─── `MergeProc` survives shifting ───────────────────────────────────────────

theorem Network.shiftBrs_map_eq (c d : Nat) : ∀ (brs : List (BrLabel × Network.Proc)),
    Network.shiftBrs c d brs = brs.map (fun b => (b.1, Network.shiftProc c d b.2))
  | [] => rfl
  | (_, _) :: rest => by simp [Network.shiftBrs, Network.shiftBrs_map_eq c d rest]

theorem MergeProc.shift (c d : Nat) {P1 P2 P : Network.Proc} (h : MergeProc P1 P2 P) :
    MergeProc (Network.shiftProc c d P1) (Network.shiftProc c d P2)
      (Network.shiftProc c d P) := by
  cases h with
  | merge_bot => exact .merge_bot
  | merge_offer bs1 bs2 q hne1 hne2 hDisj =>
      simp only [Network.shiftProc, Network.shiftBrs_map_eq, List.map_append]
      refine .merge_offer _ _ q (by simpa using hne1) (by simpa using hne2) ?_
      simpa [labelsDisjoint, List.map_map, Function.comp] using hDisj

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef} {p : PName}
  {Γ : List Choreo.Ty}

theorem Choreo.shiftCHandler_eff (c d : Nat) (h : Choreo.CHandler) :
    (Choreo.shiftCHandler c d h).eff = h.eff := by
  cases h; rfl

theorem Network.shiftProc_comm_zero (c d : Nat) (P : Network.Proc) :
    Network.shiftProc (c + 1) d (Network.shiftProc 0 1 P)
      = Network.shiftProc 0 1 (Network.shiftProc c d P) := by
  have h := Network.shift_comm_proc c d 1 0 P
  simpa using h.symm

mutual

theorem ProjVal.shift (Δ : List Choreo.Ty) :
    ∀ (Γ₁ : List Choreo.Ty) {V : Choreo.Val} {v : Network.Val},
      ProjVal F D p (Γ₁ ++ Γ) V v →
      ProjVal F D p (Γ₁ ++ Δ ++ Γ)
        (Choreo.shiftVal Γ₁.length Δ.length V) (Network.shiftVal Γ₁.length Δ.length v)
  | Γ₁, _, _, .var_in _ i hLookup hp => by
      simp only [Choreo.shiftVal, Network.shiftVal]
      exact .var_in _ _ (by rw [Choreo.getElem?_ctx_insert]; exact hLookup) hp
  | Γ₁, _, _, .var_bot _ i hLookup hp => by
      simp only [Choreo.shiftVal, Network.shiftVal]
      exact .var_bot _ _ (by rw [Choreo.getElem?_ctx_insert]; exact hLookup) hp
  | Γ₁, _, _, .lam_in _ T body bodyP hp hb => by
      have hb' := ProjChoreo.shift Δ (T :: Γ₁) hb
      have hpn := Choreo.pnChoreo_shift Δ Γ body (T :: Γ₁)
      simp only [List.length_cons, List.cons_append] at hb' hpn ⊢
      simp only [Choreo.shiftVal, Network.shiftVal]
      exact .lam_in _ T _ _ (by rw [hpn]; exact hp) hb'
  | Γ₁, _, _, .lam_bot _ T body bodyP hp hb => by
      have hb' := ProjChoreo.shift Δ (T :: Γ₁) hb
      have hpn := Choreo.pnChoreo_shift Δ Γ body (T :: Γ₁)
      simp only [List.length_cons, List.cons_append] at hb' hpn ⊢
      simp only [Choreo.shiftVal, Network.shiftVal]
      exact .lam_bot _ T _ _ (by rw [hpn]; exact hp) hb'
  | Γ₁, _, _, .com_send _ q hpq => by exact .com_send _ q hpq
  | Γ₁, _, _, .com_recv _ q hpq => by exact .com_recv _ q hpq
  | Γ₁, _, _, .com_bot _ q r hq hr => by exact .com_bot _ q r hq hr
  | Γ₁, _, _, .const_in _ c => by exact .const_in _ c
  | Γ₁, _, _, .const_bot _ q c h => by exact .const_bot _ q c h

theorem ProjChoreo.shift (Δ : List Choreo.Ty) :
    ∀ (Γ₁ : List Choreo.Ty) {M : Choreo.Choreo} {P : Network.Proc},
      ProjChoreo F D p (Γ₁ ++ Γ) M P →
      ProjChoreo F D p (Γ₁ ++ Δ ++ Γ)
        (Choreo.shiftChoreo Γ₁.length Δ.length M) (Network.shiftProc Γ₁.length Δ.length P)
  | Γ₁, _, _, .val _ v vP hv => by
      simp only [Choreo.shiftChoreo, Network.shiftProc]
      exact .val _ _ _ (ProjVal.shift Δ Γ₁ hv)
  | Γ₁, _, _, .app_in _ V M v P hp h1 h2 => by
      simp only [Choreo.shiftChoreo, Network.shiftProc]
      exact .app_in _ _ _ _ _
        (by rw [Choreo.pnVal_shift Δ Γ V Γ₁, Choreo.pnChoreo_shift Δ Γ M Γ₁]; exact hp)
        (ProjVal.shift Δ Γ₁ h1) (ProjChoreo.shift Δ Γ₁ h2)
  | Γ₁, _, _, .app_bot _ V M v P hp h1 h2 => by
      simp only [Choreo.shiftChoreo, Network.shiftProc, Network.shiftVal]
      exact .app_bot _ _ _ _ _
        (by rw [Choreo.pnVal_shift Δ Γ V Γ₁, Choreo.pnChoreo_shift Δ Γ M Γ₁]; exact hp)
        (ProjVal.shift Δ Γ₁ h1) (ProjChoreo.shift Δ Γ₁ h2)
  | Γ₁, _, _, .letIn_in _ T M1 M2 P1 P2 hp h1 h2 => by
      have h2' := ProjChoreo.shift Δ (T :: Γ₁) h2
      simp only [List.length_cons, List.cons_append] at h2'
      simp only [Choreo.shiftChoreo, Network.shiftProc, Network.shiftVal]
      exact .letIn_in _ T _ _ _ _
        (by rw [Choreo.pnChoreo_shift Δ Γ M1 Γ₁]; exact hp) (ProjChoreo.shift Δ Γ₁ h1) h2'
  | Γ₁, _, _, .letIn_obs _ T M1 M2 P2 hp h2 => by
      have h2' := ProjChoreo.shift Δ (T :: Γ₁) h2
      simp only [List.length_cons, List.cons_append, Network.shiftProc_comm_zero] at h2'
      simp only [Choreo.shiftChoreo]
      exact .letIn_obs _ T _ _ _ (by rw [Choreo.pnChoreo_shift Δ Γ M1 Γ₁]; exact hp) h2'
  | Γ₁, _, _, .ite_owner _ M M1 M2 PM PM1 PM2 hM hM1 hM2 => by
      simp only [Choreo.shiftChoreo, Network.shiftProc]
      exact .ite_owner _ _ _ _ _ _ _ (ProjChoreo.shift Δ Γ₁ hM)
        (ProjChoreo.shift Δ Γ₁ hM1) (ProjChoreo.shift Δ Γ₁ hM2)
  | Γ₁, _, _, .ite_obs_in _ M M1 M2 PM PM1 PM2 merged hpM q hpq hM hM1 hM2 hMerge => by
      simp only [Choreo.shiftChoreo, Network.shiftProc, Network.shiftVal,
        Network.shiftProc_comm_zero]
      exact .ite_obs_in _ _ _ _ _ _ _ _
        (by rw [Choreo.pnChoreo_shift Δ Γ M Γ₁]; exact hpM) q hpq
        (ProjChoreo.shift Δ Γ₁ hM) (ProjChoreo.shift Δ Γ₁ hM1) (ProjChoreo.shift Δ Γ₁ hM2)
        (MergeProc.shift Γ₁.length Δ.length hMerge)
  | Γ₁, _, _, .ite_obs_out _ M M1 M2 PM1 PM2 merged hpM q hpq hM1 hM2 hMerge => by
      simp only [Choreo.shiftChoreo]
      exact .ite_obs_out _ _ _ _ _ _ _
        (by rw [Choreo.pnChoreo_shift Δ Γ M Γ₁]; exact hpM) q hpq
        (ProjChoreo.shift Δ Γ₁ hM1) (ProjChoreo.shift Δ Γ₁ hM2)
        (MergeProc.shift Γ₁.length Δ.length hMerge)
  | Γ₁, _, _, .select_sender _ q l M PM hpq hM => by
      simp only [Choreo.shiftChoreo, Network.shiftProc]
      exact .select_sender _ q l _ _ hpq (ProjChoreo.shift Δ Γ₁ hM)
  | Γ₁, _, _, .select_receiver _ q l M PM hpq hM => by
      simp only [Choreo.shiftChoreo, Network.shiftProc, Network.shiftBrs]
      exact .select_receiver _ q l _ _ hpq (ProjChoreo.shift Δ Γ₁ hM)
  | Γ₁, _, _, .select_obs _ q r l M PM hpq hpr hM => by
      simp only [Choreo.shiftChoreo]
      exact .select_obs _ q r l _ _ hpq hpr (ProjChoreo.shift Δ Γ₁ hM)
  | Γ₁, _, _, .handle_in _ M h PM nh hps hM hh => by
      simp only [Choreo.shiftChoreo, Network.shiftProc]
      exact .handle_in _ _ _ _ _ (by rw [Choreo.shiftCHandler_eff]; exact hps)
        (ProjChoreo.shift Δ Γ₁ hM) (ProjHandlerInScope.shift Δ Γ₁ hh)
  | Γ₁, _, _, .handle_handler _ M h P hps hpm hpn hh => by
      simp only [Choreo.shiftChoreo]
      exact .handle_handler _ _ _ _ (by rw [Choreo.shiftCHandler_eff]; exact hps)
        (by rw [Choreo.pnChoreo_shift Δ Γ M Γ₁]; exact hpm)
        (by rw [Choreo.pnCHandler_shift Δ Γ h Γ₁]; exact hpn)
        (ProjHandlerOutOfScope.shift Δ Γ₁ hh)
  | Γ₁, _, _, .handle_bot _ M h hps hpn => by
      simp only [Choreo.shiftChoreo, Network.shiftProc, Network.shiftVal]
      exact .handle_bot _ _ _ (by rw [Choreo.shiftCHandler_eff]; exact hps)
        (by rw [Choreo.pnChoreo_shift Δ Γ M Γ₁, Choreo.pnCHandler_shift Δ Γ h Γ₁]; exact hpn)
  | Γ₁, _, _, .raise_in _ eff e V v hE hv => by
      simp only [Choreo.shiftChoreo, Network.shiftProc]
      exact .raise_in _ eff e _ _ hE (ProjVal.shift Δ Γ₁ hv)
  | Γ₁, _, _, .raise_bot _ eff V hE hp => by
      simp only [Choreo.shiftChoreo, Network.shiftProc, Network.shiftVal]
      exact .raise_bot _ eff _ hE (by rw [Choreo.pnVal_shift Δ Γ V Γ₁]; exact hp)
  | Γ₁, _, _, .call_in _ f ps i h => by exact .call_in _ f ps i h
  | Γ₁, _, _, .call_bot _ f ps h => by exact .call_bot _ f ps h

theorem ProjHandlerInScope.shift (Δ : List Choreo.Ty) :
    ∀ (Γ₁ : List Choreo.Ty) {h : Choreo.CHandler} {nh : Network.Handler},
      ProjHandlerInScope F D p (Γ₁ ++ Γ) h nh →
      ProjHandlerInScope F D p (Γ₁ ++ Δ ++ Γ)
        (Choreo.shiftCHandler Γ₁.length Δ.length h) (Network.shiftHandler Γ₁.length Δ.length nh)
  | Γ₁, _, _, .mk _ eff tx tk tr be br eff' bodyEff bodyRet hE hBe hBr => by
      have hBe' := ProjChoreo.shift Δ (tk :: tx :: Γ₁) hBe
      have hBr' := ProjChoreo.shift Δ (tr :: Γ₁) hBr
      simp only [List.length_cons, List.cons_append] at hBe' hBr'
      rw [show Γ₁.length + 1 + 1 = Γ₁.length + 2 from by omega] at hBe'
      simp only [Choreo.shiftCHandler, Network.shiftHandler]
      exact .mk _ eff tx tk tr _ _ eff' _ _ hE hBe' hBr'

theorem ProjHandlerOutOfScope.shift (Δ : List Choreo.Ty) :
    ∀ (Γ₁ : List Choreo.Ty) {h : Choreo.CHandler} {fp : Network.Proc},
      ProjHandlerOutOfScope F D p (Γ₁ ++ Γ) h fp →
      ProjHandlerOutOfScope F D p (Γ₁ ++ Δ ++ Γ)
        (Choreo.shiftCHandler Γ₁.length Δ.length h) (Network.shiftProc Γ₁.length Δ.length fp)
  | Γ₁, _, _, .mk _ eff tx tk tr be br bodyEff bodyRet merged hBe hBr hM hNe => by
      have hBe' := ProjChoreo.shift Δ (tk :: tx :: Γ₁) hBe
      have hBr' := ProjChoreo.shift Δ (tr :: Γ₁) hBr
      simp only [List.length_cons, List.cons_append] at hBe' hBr'
      rw [show Γ₁.length + 1 + 1 = Γ₁.length + 2 from by omega] at hBe'
      -- the merge lives two binders in (the effect clause's `k` and `x`)
      have e2 : ∀ X : Network.Proc,
          Network.shiftProc (Γ₁.length + 2) Δ.length (Network.shiftProc 0 1 X)
            = Network.shiftProc 0 1 (Network.shiftProc (Γ₁.length + 1) Δ.length X) := by
        intro X
        have h := Network.shift_comm_proc (Γ₁.length + 1) Δ.length 1 0 X
        simp only [Nat.add_zero] at h
        rw [show Γ₁.length + 1 + 1 = Γ₁.length + 2 from by omega] at h
        exact h.symm
      have hM' := MergeProc.shift (Γ₁.length + 2) Δ.length hM
      rw [e2] at hM'
      -- `x := ⊥` (at index 1) commutes with the shift
      have e3 := Network.subst_shift_comm2_proc 1 Γ₁.length Δ.length .bot merged
      simp only [Network.shiftVal, show Γ₁.length + 1 + 1 = Γ₁.length + 2 from by omega] at e3
      simp only [Choreo.shiftCHandler, Network.shiftProc]
      rw [← e3]
      exact .mk _ eff tx tk tr _ _ _ _ _ hBe' hBr' hM'
        (fun h => hNe (Network.shiftProc_eq_bot_iff.mp h))

end

-- The instances actually used downstream: weakening a projection by a block of
-- binders pushed in at the *front* of the context (`Γ₁ = []`), which is what a
-- Choreo `AnsCtx` does to the frame it commutes past.

theorem ProjVal.shift_nil (Δ : List Choreo.Ty) {V : Choreo.Val} {v : Network.Val}
    (h : ProjVal F D p Γ V v) :
    ProjVal F D p (Δ ++ Γ)
      (Choreo.shiftVal 0 Δ.length V) (Network.shiftVal 0 Δ.length v) := by
  simpa using ProjVal.shift Δ [] h

theorem ProjChoreo.shift_nil (Δ : List Choreo.Ty) {M : Choreo.Choreo} {P : Network.Proc}
    (h : ProjChoreo F D p Γ M P) :
    ProjChoreo F D p (Δ ++ Γ)
      (Choreo.shiftChoreo 0 Δ.length M) (Network.shiftProc 0 Δ.length P) := by
  simpa using ProjChoreo.shift Δ [] h

theorem ProjHandlerInScope.shift_nil (Δ : List Choreo.Ty)
    {h : Choreo.CHandler} {nh : Network.Handler}
    (hh : ProjHandlerInScope F D p Γ h nh) :
    ProjHandlerInScope F D p (Δ ++ Γ)
      (Choreo.shiftCHandler 0 Δ.length h) (Network.shiftHandler 0 Δ.length nh) := by
  simpa using ProjHandlerInScope.shift Δ [] hh

theorem ProjHandlerOutOfScope.shift_nil (Δ : List Choreo.Ty)
    {h : Choreo.CHandler} {fp : Network.Proc}
    (hh : ProjHandlerOutOfScope F D p Γ h fp) :
    ProjHandlerOutOfScope F D p (Δ ++ Γ)
      (Choreo.shiftCHandler 0 Δ.length h) (Network.shiftProc 0 Δ.length fp) := by
  simpa using ProjHandlerOutOfScope.shift Δ [] hh

end ProjShift

-- ─── Silent multi-step reduction on processes ─────────────────────────────────

-- (public: the `p ∉ pn` clauses of `proj_frame*` are consumed in `Prophecy/`)
inductive ProcSilentSteps (F: List Network.EffSig) (D : List Network.ProcDef) :
    Network.Proc → Network.Proc → Prop where
  | refl (P : Network.Proc) : ProcSilentSteps F D P P
  | step {P Q R : Network.Proc} :
      Network.ProcStep F D P .silent Q →
      ProcSilentSteps F D Q R →
      ProcSilentSteps F D P R

-- Silent reduction is preserved under wrapping by an arbitrary Network.Frame,
-- since ProcStep (unlike raw ProcRed) is already closed under EvalCtx = List Frame.
theorem ProcSilentSteps.frame_cong {F : List Network.EffSig} {D : List Network.ProcDef}
    {P Q : Network.Proc} (nf : Network.Frame) (h : ProcSilentSteps F D P Q) :
    ProcSilentSteps F D (nf.fill P) (nf.fill Q) := by
  induction h with
  | refl P => exact ProcSilentSteps.refl _
  | step hStep _ ih =>
    cases hStep with
    | step P' Q' ctx _ hRed =>
      have hEq : ∀ P'' : Network.Proc, nf.fill (ctx.fill P'') = (ctx ++ [nf]).fill P'' := by
        intro P''
        simp [Network.EvalCtx.fill, List.foldl_append]
      rw [hEq] at ih
      rw [hEq]
      exact ProcSilentSteps.step (Network.ProcStep.step P' Q' (ctx ++ [nf]) .silent hRed) ih

-- Embed a root-level ProcRed step as a ProcStep under the empty context.
theorem Network.ProcStep.ofRed {F : List Network.EffSig} {D : List Network.ProcDef}
    {P Q : Network.Proc} {l : PLabel} (hRed : Network.ProcRed F D P l Q) :
    Network.ProcStep F D P l Q :=
  Network.ProcStep.step P Q [] l hRed

theorem ProcSilentSteps.trans {F : List Network.EffSig} {D : List Network.ProcDef}
    {P Q R : Network.Proc} (h1 : ProcSilentSteps F D P Q) (h2 : ProcSilentSteps F D Q R) :
    ProcSilentSteps F D P R := by
  induction h1 with
  | refl => exact h2
  | step hStep _ ih => exact ProcSilentSteps.step hStep (ih h2)

-- Silent multi-step reduction is preserved under shiftProc, by induction on the
-- chain, using Network.ProcStep.shift for each individual step.
theorem ProcSilentSteps.shift {F : List Network.EffSig} {D : List Network.ProcDef}
    (c d : Nat) {P Q : Network.Proc} (hWFD : Network.WFProcDefs F D) (h : ProcSilentSteps F D P Q) :
    ProcSilentSteps F D (Network.shiftProc c d P) (Network.shiftProc c d Q) := by
  induction h with
  | refl => exact ProcSilentSteps.refl _
  | step hStep _ ih => exact ProcSilentSteps.step (Network.ProcStep.shift hWFD c d hStep) ih

-- ─── Bound handlers ───────────────────────────────────────────────────────────

def Choreo.Frame.boundHandler : Choreo.Frame → List Effect
  | .handle h => [h.eff]
  | _         => []

def Network.Frame.boundHandler : Network.Frame → List Effect
  | .handle h => [h.eff]
  | _         => []

-- ─── §5.2 Lemma 1 ────────────────────────────────────────────────────────────
-- Encoded in the definition: ProjVal F D returns a Network.Val.

-- ─── §5.2 Lemma 2: Bottom iff not-participant ────────────────────────────────
-- TODO: Replace pnChoreo with pnChoreoCtx (context-aware).

end Choreff

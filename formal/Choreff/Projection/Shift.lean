import Choreff.Choreo.Semantics
import Choreff.Network.Shift
import Choreff.Projection.Defs

/-!
# Projection commutes with shifting

`ProjCExp.shift` (and the `ProjVal`/handler/`_nil` variants), plus `Network.ProcEpsStar`.
-/

namespace Choreff
open Choreo (pnTy pnCExp pnCHandler pnVal AnsCtx Frame EvalCtx TypedC PCtx Steppable)
open Network  (ProcRed Action Exp)

-- ─── Projection commutes with shifting ───────────────────────────────────────
--
-- Weakening a projection by a block of binders: if `M` projects to `P` in `Γ₁ ++ Γ`
-- then `M` shifted past `Δ` projects to `P` shifted past `Δ` in `Γ₁ ++ Δ ++ Γ`.
-- Needed wherever a choreography reduction moves a term under a binder without
-- changing it — notably `ChoreoRed.commute`, whose contractum contains
-- `shiftFrame 0 𝒜.binderCount ℱ`.  The `_nil` corollaries at the end (`Γ₁ = []`)
-- are the instances that use has.

section ProjShift

open Choreo (Ty Val CExp CHandler pnVal pnCExp pnCHandler
  shiftVal shiftCExp shiftCHandler)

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

theorem Choreo.pnVal_shift (Δ Γ : List Ty) : ∀ (V : Val) (Γ₁ : List Ty),
    pnVal (Γ₁ ++ Δ ++ Γ) (shiftVal Γ₁.length Δ.length V) = pnVal (Γ₁ ++ Γ) V
  | .var i, Γ₁ => by
      simp only [shiftVal, pnVal, Choreo.getElem?_ctx_insert]
  | .lam t body, Γ₁ => by
      have h := Choreo.pnCExp_shift Δ Γ body (t :: Γ₁)
      simp only [List.length_cons, List.cons_append] at h ⊢
      simp only [shiftVal, pnVal, h]
  | .com _ _, _ => rfl
  | .const _ _, _ => rfl

theorem Choreo.pnCExp_shift (Δ Γ : List Ty) : ∀ (M : CExp) (Γ₁ : List Ty),
    pnCExp (Γ₁ ++ Δ ++ Γ) (shiftCExp Γ₁.length Δ.length M) = pnCExp (Γ₁ ++ Γ) M
  | .val V, Γ₁ => by simp only [shiftCExp, pnCExp, Choreo.pnVal_shift Δ Γ V Γ₁]
  | .app V m, Γ₁ => by
      simp only [shiftCExp, pnCExp, Choreo.pnVal_shift Δ Γ V Γ₁, Choreo.pnCExp_shift Δ Γ m Γ₁]
  | .letIn t M₁ M₂, Γ₁ => by
      have h := Choreo.pnCExp_shift Δ Γ M₂ (t :: Γ₁)
      simp only [List.length_cons, List.cons_append] at h ⊢
      simp only [shiftCExp, pnCExp, Choreo.pnCExp_shift Δ Γ M₁ Γ₁, h]
  | .ite q M₁ M₂ M₃, Γ₁ => by
      simp only [shiftCExp, pnCExp, Choreo.pnCExp_shift Δ Γ M₁ Γ₁,
        Choreo.pnCExp_shift Δ Γ M₂ Γ₁, Choreo.pnCExp_shift Δ Γ M₃ Γ₁]
  | .select _ _ _ m, Γ₁ => by simp only [shiftCExp, pnCExp, Choreo.pnCExp_shift Δ Γ m Γ₁]
  | .handle m H, Γ₁ => by
      simp only [shiftCExp, pnCExp, Choreo.pnCExp_shift Δ Γ m Γ₁, Choreo.pnCHandler_shift Δ Γ H Γ₁]
  | .raise _ V, Γ₁ => by simp only [shiftCExp, pnCExp, Choreo.pnVal_shift Δ Γ V Γ₁]
  | .call _ _, _ => rfl

theorem Choreo.pnCHandler_shift (Δ Γ : List Ty) : ∀ (H : CHandler) (Γ₁ : List Ty),
    pnCHandler (Γ₁ ++ Δ ++ Γ) (shiftCHandler Γ₁.length Δ.length H) = pnCHandler (Γ₁ ++ Γ) H
  | .mk eff tx tk be tr br, Γ₁ => by
      have he := Choreo.pnCExp_shift Δ Γ be (tk :: tx :: Γ₁)
      have hr := Choreo.pnCExp_shift Δ Γ br (tr :: Γ₁)
      simp only [List.length_cons, List.cons_append] at he hr ⊢
      have e2 : Γ₁.length + 1 + 1 = Γ₁.length + 2 := by omega
      rw [e2] at he
      simp only [shiftCHandler, pnCHandler, he, hr]

end

-- ─── `MergeExp` survives shifting ───────────────────────────────────────────

theorem Network.shiftBrs_map_eq (c d : Nat) : ∀ (brs : List (BrLabel × Network.Exp)),
    Network.shiftBrs c d brs = brs.map (fun b => (b.1, Network.shiftExp c d b.2))
  | [] => rfl
  | (_, _) :: rest => by simp [Network.shiftBrs, Network.shiftBrs_map_eq c d rest]

theorem MergeExp.shift (c d : Nat) {P1 P2 P : Network.Exp} (h : MergeExp P1 P2 P) :
    MergeExp (Network.shiftExp c d P1) (Network.shiftExp c d P2)
      (Network.shiftExp c d P) := by
  cases h with
  | merge_bot => exact .merge_bot
  | merge_offer bs1 bs2 q hne1 hne2 hDisj =>
      simp only [Network.shiftExp, Network.shiftBrs_map_eq, List.map_append]
      refine .merge_offer _ _ q (by simpa using hne1) (by simpa using hne2) ?_
      simpa [labelsDisjoint, List.map_map, Function.comp] using hDisj

variable {𝔽 : List Choreo.CEffSig} {𝔻 : List Choreo.CProcDef} {p : PName}
  {Γ : List Choreo.Ty}

theorem Choreo.shiftCHandler_eff (c d : Nat) (H : Choreo.CHandler) :
    (Choreo.shiftCHandler c d H).eff = H.eff := by
  cases H; rfl

theorem Network.shiftExp_comm_zero (c d : Nat) (P : Network.Exp) :
    Network.shiftExp (c + 1) d (Network.shiftExp 0 1 P)
      = Network.shiftExp 0 1 (Network.shiftExp c d P) := by
  have h := Network.shift_comm_exp c d 1 0 P
  simpa using h.symm

mutual

theorem ProjVal.shift (Δ : List Choreo.Ty) :
    ∀ (Γ₁ : List Choreo.Ty) {V : Choreo.Val} {v : Network.Val},
      ProjVal 𝔽 𝔻 p (Γ₁ ++ Γ) V v →
      ProjVal 𝔽 𝔻 p (Γ₁ ++ Δ ++ Γ)
        (Choreo.shiftVal Γ₁.length Δ.length V) (Network.shiftVal Γ₁.length Δ.length v)
  | Γ₁, _, _, .var_in _ i hLookup hp => by
      simp only [Choreo.shiftVal, Network.shiftVal]
      exact .var_in _ _ (by rw [Choreo.getElem?_ctx_insert]; exact hLookup) hp
  | Γ₁, _, _, .var_bot _ i hLookup hp => by
      simp only [Choreo.shiftVal, Network.shiftVal]
      exact .var_bot _ _ (by rw [Choreo.getElem?_ctx_insert]; exact hLookup) hp
  | Γ₁, _, _, .lam_in _ T body bodyP hp hb => by
      have hb' := ProjCExp.shift Δ (T :: Γ₁) hb
      have hpn := Choreo.pnCExp_shift Δ Γ body (T :: Γ₁)
      simp only [List.length_cons, List.cons_append] at hb' hpn ⊢
      simp only [Choreo.shiftVal, Network.shiftVal]
      exact .lam_in _ T _ _ (by rw [hpn]; exact hp) hb'
  | Γ₁, _, _, .lam_bot _ T body bodyP hp hb => by
      have hb' := ProjCExp.shift Δ (T :: Γ₁) hb
      have hpn := Choreo.pnCExp_shift Δ Γ body (T :: Γ₁)
      simp only [List.length_cons, List.cons_append] at hb' hpn ⊢
      simp only [Choreo.shiftVal, Network.shiftVal]
      exact .lam_bot _ T _ _ (by rw [hpn]; exact hp) hb'
  | Γ₁, _, _, .com_send _ q hpq => by exact .com_send _ q hpq
  | Γ₁, _, _, .com_recv _ q hpq => by exact .com_recv _ q hpq
  | Γ₁, _, _, .com_bot _ q r hq hr => by exact .com_bot _ q r hq hr
  | Γ₁, _, _, .const_in _ c => by exact .const_in _ c
  | Γ₁, _, _, .const_bot _ q c h => by exact .const_bot _ q c h

theorem ProjCExp.shift (Δ : List Choreo.Ty) :
    ∀ (Γ₁ : List Choreo.Ty) {M : Choreo.CExp} {P : Network.Exp},
      ProjCExp 𝔽 𝔻 p (Γ₁ ++ Γ) M P →
      ProjCExp 𝔽 𝔻 p (Γ₁ ++ Δ ++ Γ)
        (Choreo.shiftCExp Γ₁.length Δ.length M) (Network.shiftExp Γ₁.length Δ.length P)
  | Γ₁, _, _, .val _ v vP hv => by
      simp only [Choreo.shiftCExp, Network.shiftExp]
      exact .val _ _ _ (ProjVal.shift Δ Γ₁ hv)
  | Γ₁, _, _, .app_in _ V M v P hp h1 h2 => by
      simp only [Choreo.shiftCExp, Network.shiftExp]
      exact .app_in _ _ _ _ _
        (by rw [Choreo.pnVal_shift Δ Γ V Γ₁, Choreo.pnCExp_shift Δ Γ M Γ₁]; exact hp)
        (ProjVal.shift Δ Γ₁ h1) (ProjCExp.shift Δ Γ₁ h2)
  | Γ₁, _, _, .app_bot _ V M v P hp h1 h2 => by
      simp only [Choreo.shiftCExp, Network.shiftExp, Network.shiftVal]
      exact .app_bot _ _ _ _ _
        (by rw [Choreo.pnVal_shift Δ Γ V Γ₁, Choreo.pnCExp_shift Δ Γ M Γ₁]; exact hp)
        (ProjVal.shift Δ Γ₁ h1) (ProjCExp.shift Δ Γ₁ h2)
  | Γ₁, _, _, .letIn_in _ T M1 M2 P1 P2 hp h1 h2 => by
      have h2' := ProjCExp.shift Δ (T :: Γ₁) h2
      simp only [List.length_cons, List.cons_append] at h2'
      simp only [Choreo.shiftCExp, Network.shiftExp, Network.shiftVal]
      exact .letIn_in _ T _ _ _ _
        (by rw [Choreo.pnCExp_shift Δ Γ M1 Γ₁]; exact hp) (ProjCExp.shift Δ Γ₁ h1) h2'
  | Γ₁, _, _, .letIn_obs _ T M1 M2 P2 hp h2 => by
      have h2' := ProjCExp.shift Δ (T :: Γ₁) h2
      simp only [List.length_cons, List.cons_append, Network.shiftExp_comm_zero] at h2'
      simp only [Choreo.shiftCExp]
      exact .letIn_obs _ T _ _ _ (by rw [Choreo.pnCExp_shift Δ Γ M1 Γ₁]; exact hp) h2'
  | Γ₁, _, _, .ite_owner _ M M1 M2 PM PM1 PM2 hM hM1 hM2 => by
      simp only [Choreo.shiftCExp, Network.shiftExp]
      exact .ite_owner _ _ _ _ _ _ _ (ProjCExp.shift Δ Γ₁ hM)
        (ProjCExp.shift Δ Γ₁ hM1) (ProjCExp.shift Δ Γ₁ hM2)
  | Γ₁, _, _, .ite_obs_in _ M M1 M2 PM PM1 PM2 merged hpM q hpq hM hM1 hM2 hMerge => by
      simp only [Choreo.shiftCExp, Network.shiftExp, Network.shiftVal,
        Network.shiftExp_comm_zero]
      exact .ite_obs_in _ _ _ _ _ _ _ _
        (by rw [Choreo.pnCExp_shift Δ Γ M Γ₁]; exact hpM) q hpq
        (ProjCExp.shift Δ Γ₁ hM) (ProjCExp.shift Δ Γ₁ hM1) (ProjCExp.shift Δ Γ₁ hM2)
        (MergeExp.shift Γ₁.length Δ.length hMerge)
  | Γ₁, _, _, .ite_obs_out _ M M1 M2 PM1 PM2 merged hpM q hpq hM1 hM2 hMerge => by
      simp only [Choreo.shiftCExp]
      exact .ite_obs_out _ _ _ _ _ _ _
        (by rw [Choreo.pnCExp_shift Δ Γ M Γ₁]; exact hpM) q hpq
        (ProjCExp.shift Δ Γ₁ hM1) (ProjCExp.shift Δ Γ₁ hM2)
        (MergeExp.shift Γ₁.length Δ.length hMerge)
  | Γ₁, _, _, .select_sender _ q l M PM hpq hM => by
      simp only [Choreo.shiftCExp, Network.shiftExp]
      exact .select_sender _ q l _ _ hpq (ProjCExp.shift Δ Γ₁ hM)
  | Γ₁, _, _, .select_receiver _ q l M PM hpq hM => by
      simp only [Choreo.shiftCExp, Network.shiftExp, Network.shiftBrs]
      exact .select_receiver _ q l _ _ hpq (ProjCExp.shift Δ Γ₁ hM)
  | Γ₁, _, _, .select_obs _ q r l M PM hpq hpr hM => by
      simp only [Choreo.shiftCExp]
      exact .select_obs _ q r l _ _ hpq hpr (ProjCExp.shift Δ Γ₁ hM)
  | Γ₁, _, _, .handle_in _ M H PM Hn hps hM hh => by
      simp only [Choreo.shiftCExp, Network.shiftExp]
      exact .handle_in _ _ _ _ _ (by rw [Choreo.shiftCHandler_eff]; exact hps)
        (ProjCExp.shift Δ Γ₁ hM) (ProjHandlerInScope.shift Δ Γ₁ hh)
  | Γ₁, _, _, .handle_handler _ M H P hps hpm hpn hh => by
      simp only [Choreo.shiftCExp]
      exact .handle_handler _ _ _ _ (by rw [Choreo.shiftCHandler_eff]; exact hps)
        (by rw [Choreo.pnCExp_shift Δ Γ M Γ₁]; exact hpm)
        (by rw [Choreo.pnCHandler_shift Δ Γ H Γ₁]; exact hpn)
        (ProjHandlerOutOfScope.shift Δ Γ₁ hh)
  | Γ₁, _, _, .handle_bot _ M H hps hpn => by
      simp only [Choreo.shiftCExp, Network.shiftExp, Network.shiftVal]
      exact .handle_bot _ _ _ (by rw [Choreo.shiftCHandler_eff]; exact hps)
        (by rw [Choreo.pnCExp_shift Δ Γ M Γ₁, Choreo.pnCHandler_shift Δ Γ H Γ₁]; exact hpn)
  | Γ₁, _, _, .raise_in _ eff e V v hE hv => by
      simp only [Choreo.shiftCExp, Network.shiftExp]
      exact .raise_in _ eff e _ _ hE (ProjVal.shift Δ Γ₁ hv)
  | Γ₁, _, _, .raise_bot _ eff V hE hp => by
      simp only [Choreo.shiftCExp, Network.shiftExp, Network.shiftVal]
      exact .raise_bot _ eff _ hE (by rw [Choreo.pnVal_shift Δ Γ V Γ₁]; exact hp)
  | Γ₁, _, _, .call_in _ f ps i h => by exact .call_in _ f ps i h
  | Γ₁, _, _, .call_bot _ f ps h => by exact .call_bot _ f ps h

theorem ProjHandlerInScope.shift (Δ : List Choreo.Ty) :
    ∀ (Γ₁ : List Choreo.Ty) {H : Choreo.CHandler} {Hn : Network.Handler},
      ProjHandlerInScope 𝔽 𝔻 p (Γ₁ ++ Γ) H Hn →
      ProjHandlerInScope 𝔽 𝔻 p (Γ₁ ++ Δ ++ Γ)
        (Choreo.shiftCHandler Γ₁.length Δ.length H) (Network.shiftHandler Γ₁.length Δ.length Hn)
  | Γ₁, _, _, .mk _ eff tx tk tr be br eff' bodyEff bodyRet hE hBe hBr => by
      have hBe' := ProjCExp.shift Δ (tk :: tx :: Γ₁) hBe
      have hBr' := ProjCExp.shift Δ (tr :: Γ₁) hBr
      simp only [List.length_cons, List.cons_append] at hBe' hBr'
      rw [show Γ₁.length + 1 + 1 = Γ₁.length + 2 from by omega] at hBe'
      simp only [Choreo.shiftCHandler, Network.shiftHandler]
      exact .mk _ eff tx tk tr _ _ eff' _ _ hE hBe' hBr'

theorem ProjHandlerOutOfScope.shift (Δ : List Choreo.Ty) :
    ∀ (Γ₁ : List Choreo.Ty) {H : Choreo.CHandler} {fp : Network.Exp},
      ProjHandlerOutOfScope 𝔽 𝔻 p (Γ₁ ++ Γ) H fp →
      ProjHandlerOutOfScope 𝔽 𝔻 p (Γ₁ ++ Δ ++ Γ)
        (Choreo.shiftCHandler Γ₁.length Δ.length H) (Network.shiftExp Γ₁.length Δ.length fp)
  | Γ₁, _, _, .mk _ eff tx tk tr be br bodyEff bodyRet q brs hBe hBr hM => by
      have hBe' := ProjCExp.shift Δ (tk :: tx :: Γ₁) hBe
      have hBr' := ProjCExp.shift Δ (tr :: Γ₁) hBr
      simp only [List.length_cons, List.cons_append] at hBe' hBr'
      rw [show Γ₁.length + 1 + 1 = Γ₁.length + 2 from by omega] at hBe'
      -- the merge lives two binders in (the effect clause's `k` and `x`)
      have e2 : ∀ X : Network.Exp,
          Network.shiftExp (Γ₁.length + 2) Δ.length (Network.shiftExp 0 1 X)
            = Network.shiftExp 0 1 (Network.shiftExp (Γ₁.length + 1) Δ.length X) := by
        intro X
        have h := Network.shift_comm_exp (Γ₁.length + 1) Δ.length 1 0 X
        simp only [Nat.add_zero] at h
        rw [show Γ₁.length + 1 + 1 = Γ₁.length + 2 from by omega] at h
        exact h.symm
      have hM' := MergeExp.shift (Γ₁.length + 2) Δ.length hM
      rw [e2] at hM'
      -- `x := ⊥` (at index 1) commutes with the shift
      have e3 := Network.subst_shift_comm2_exp 1 Γ₁.length Δ.length .bot (.offer q brs)
      simp only [Network.shiftVal, show Γ₁.length + 1 + 1 = Γ₁.length + 2 from by omega] at e3
      simp only [Network.shiftExp, Network.substExp, Network.Exp.offer.injEq, true_and] at e3 hM'
      simp only [Choreo.shiftCHandler, Network.shiftExp]
      rw [← e3]
      exact .mk _ eff tx tk tr _ _ _ _ _ _ hBe' hBr' hM'

end

-- The instances actually used downstream: weakening a projection by a block of
-- binders pushed in at the *front* of the context (`Γ₁ = []`), which is what a
-- Choreo `AnsCtx` does to the frame it commutes past.

theorem ProjVal.shift_nil (Δ : List Choreo.Ty) {V : Choreo.Val} {v : Network.Val}
    (h : ProjVal 𝔽 𝔻 p Γ V v) :
    ProjVal 𝔽 𝔻 p (Δ ++ Γ)
      (Choreo.shiftVal 0 Δ.length V) (Network.shiftVal 0 Δ.length v) := by
  simpa using ProjVal.shift Δ [] h

theorem ProjCExp.shift_nil (Δ : List Choreo.Ty) {M : Choreo.CExp} {P : Network.Exp}
    (h : ProjCExp 𝔽 𝔻 p Γ M P) :
    ProjCExp 𝔽 𝔻 p (Δ ++ Γ)
      (Choreo.shiftCExp 0 Δ.length M) (Network.shiftExp 0 Δ.length P) := by
  simpa using ProjCExp.shift Δ [] h

theorem ProjHandlerInScope.shift_nil (Δ : List Choreo.Ty)
    {H : Choreo.CHandler} {Hn : Network.Handler}
    (hh : ProjHandlerInScope 𝔽 𝔻 p Γ H Hn) :
    ProjHandlerInScope 𝔽 𝔻 p (Δ ++ Γ)
      (Choreo.shiftCHandler 0 Δ.length H) (Network.shiftHandler 0 Δ.length Hn) := by
  simpa using ProjHandlerInScope.shift Δ [] hh

theorem ProjHandlerOutOfScope.shift_nil (Δ : List Choreo.Ty)
    {H : Choreo.CHandler} {fp : Network.Exp}
    (hh : ProjHandlerOutOfScope 𝔽 𝔻 p Γ H fp) :
    ProjHandlerOutOfScope 𝔽 𝔻 p (Δ ++ Γ)
      (Choreo.shiftCHandler 0 Δ.length H) (Network.shiftExp 0 Δ.length fp) := by
  simpa using ProjHandlerOutOfScope.shift Δ [] hh

end ProjShift

-- Embed a root-level ProcRed step as a ProcStep under the empty context.
theorem Network.ProcStep.ofRed {𝔽 : List Network.EffSig} {𝔻 : List Network.ProcDef}
    {P Q : Network.Exp} {a : Action} (hRed : Network.ProcRed 𝔽 𝔻 P a Q) :
    Network.ProcStep 𝔽 𝔻 P a Q :=
  Network.ProcStep.step P Q [] a hRed

-- ─── Bound handlers ───────────────────────────────────────────────────────────

def Choreo.Frame.boundHandler : Choreo.Frame → EffSet
  | .handle H => {H.eff}
  | _         => ∅

def Network.Frame.boundHandler : Network.Frame → EffSet
  | .handle H => {H.eff}
  | _         => ∅

end Choreff

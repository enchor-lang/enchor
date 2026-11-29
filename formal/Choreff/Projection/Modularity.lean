import Choreff.Projection.Bot
import Choreff.Projection.Determinism

/-!
# Modularity

`ProjCExp.modularity` (Theorem 3): projection only depends on the parts of `M` mentioning `p`.  Full choreography contexts `Context` / `HdlContext`.
-/

namespace Choreff
open Choreo (pnTy pnCExp pnCHandler pnVal TypedC PCtx)
open Network  (ProcRed Action Exp)

mutual
inductive Context: Type where
  | nil  : Context
  | sel  : PName → PName → BrLabel → Context → Context -- select p, q l (·)
  | appR : Choreo.Val → Context → Context -- V (·)
  | ite  : PName → Context → Choreo.CExp → Choreo.CExp → Context -- if_q (·) then M1 else M2
  | iteL : PName → Choreo.CExp → Context → Choreo.CExp → Context -- if_q M then (·) else M2
  | iteR : PName → Choreo.CExp → Choreo.CExp → Context → Context -- if_q M then M1 else (·)
  | letL : Choreo.Ty →  Context → Choreo.CExp → Context -- let x : t = (·) in M
  | letR : Choreo.Ty → Choreo.CExp → Context → Context -- let x : t = M in (·)
  | handle : Context → Choreo.CHandler → Context -- handle (·) with H
  | handler : Choreo.CExp → HdlContext → Context -- handle M with H(·)

inductive HdlContext: Type where
  | eff: Effect → Choreo.Ty → Choreo.Ty → Context → Choreo.Ty → Choreo.CExp → HdlContext -- (eff -> ·, return -> M1)
  | ret: Effect → Choreo.Ty → Choreo.Ty → Choreo.CExp → Choreo.Ty → Context → HdlContext -- (eff -> M_eff, return -> ·)
end

mutual

def Context.fill : Context → Choreo.CExp → Choreo.CExp
  | .nil, M => M
  | .sel p q l C, M => .select p q l (C.fill M)
  | .appR V C, M => .app V (C.fill M)
  | .ite q C M1 M2, M => .ite q (C.fill M) M1 M2
  | .iteL q M0 C M2, M => .ite q M0 (C.fill M) M2
  | .iteR q M0 M1 C, M => .ite q M0 M1 (C.fill M)
  | .letL t C M', M => .letIn t (C.fill M) M'
  | .letR t M' C, M => .letIn t M' (C.fill M)
  | .handle C H, M => .handle (C.fill M) H
  | .handler m hdlCtx, M => .handle m (hdlCtx.fill M)

def HdlContext.fill : HdlContext → Choreo.CExp → Choreo.CHandler
  | .eff eff tx tk C tr body_ret, M =>
      Choreo.CHandler.mk eff tx tk (C.fill M) tr body_ret
  | .ret eff tx tk body_eff tr C, M =>
      Choreo.CHandler.mk eff tx tk body_eff tr (C.fill M)

end

mutual

def Context.pn (Γ : Choreo.TyCtx) : Context → Finset PName
  | .nil => ∅
  | .sel p q _ C => {p, q} ∪ C.pn Γ
  | .appR V C => pnVal Γ V ∪ C.pn Γ
  | .ite q C M1 M2 => {q} ∪ C.pn Γ ∪ pnCExp Γ M1 ∪ pnCExp Γ M2
  | .iteL q M0 C M2 => {q} ∪ pnCExp Γ M0 ∪ C.pn Γ ∪ pnCExp Γ M2
  | .iteR q M0 M1 C => {q} ∪ pnCExp Γ M0 ∪ pnCExp Γ M1 ∪ C.pn Γ
  | .letL t C M' => pnTy t ∪ C.pn Γ ∪ pnCExp (t :: Γ) M'
  | .letR t M' C => pnTy t ∪ pnCExp Γ M' ∪ C.pn (t :: Γ)
  | .handle C H => C.pn Γ ∪ pnCHandler Γ H
  | .handler M hdlCtx => pnCExp Γ M ∪ hdlCtx.pn Γ

def HdlContext.pn (Γ : Choreo.TyCtx) : HdlContext → Finset PName
  | .eff eff tx tk C tr body_ret =>
      Choreo.pnEff eff ∪ pnTy tx ∪ pnTy tk ∪ C.pn (tk :: tx :: Γ) ∪ pnTy tr ∪ pnCExp (tr :: Γ) body_ret
  | .ret eff tx tk body_eff tr C =>
      Choreo.pnEff eff ∪ pnTy tx ∪ pnTy tk ∪ pnCExp (tk :: tx :: Γ) body_eff ∪ pnTy tr ∪ C.pn (tr :: Γ)

end

mutual

def Context.binders : Context → List Choreo.Ty
  | .nil => []
  | .sel _ _ _ C => C.binders
  -- | .appL C _ => C.binders
  | .appR _ C => C.binders
  | .ite _ C _ _ => C.binders
  | .iteL _ _ C _ => C.binders
  | .iteR _ _ _ C => C.binders
  | .letL _ C _ => C.binders
  | .letR t _ C => C.binders ++ [t]
  | .handle C _ => C.binders
  | .handler _ hdlCtx => hdlCtx.binders

def HdlContext.binders : HdlContext → List Choreo.Ty
  | .eff _ tx tk C _ _ => C.binders ++ [tk, tx]
  | .ret _ _ _ _ tr C => C.binders ++ [tr]

end

mutual

theorem context_fill_pn (Γ : Choreo.TyCtx) (C : Context) (M : Choreo.CExp) :
  pnCExp Γ (C.fill M) = C.pn Γ ∪ pnCExp (C.binders ++ Γ) M := by
  cases C with
  | nil => simp [Context.binders,Context.fill, Context.pn]
  | sel p q l C =>
    simp [Context.binders, Context.fill, Context.pn, pnCExp]
    rw [context_fill_pn Γ C M]
  | appR V C =>
    simp [Context.binders, Context.fill, Context.pn, pnCExp]
    rw [context_fill_pn Γ C M]
  | ite q C M1 M2 =>
    simp [Context.binders, Context.fill, Context.pn, pnCExp]
    rw [context_fill_pn Γ C M]
    ac_rfl
  | iteL q M0 C M2 =>
    simp [Context.binders, Context.fill, Context.pn, pnCExp]
    rw [context_fill_pn Γ C M]
    ac_rfl
  | iteR q M0 M1 C =>
    simp [Context.binders, Context.fill, Context.pn, pnCExp]
    rw [context_fill_pn Γ C M]
  | letL t C M' =>
    simp [Context.binders, Context.fill, Context.pn, pnCExp]
    rw [context_fill_pn Γ C M]
    ac_rfl
  | letR t M' C =>
    simp [Context.binders, Context.fill, Context.pn, pnCExp]
    rw [context_fill_pn (t :: Γ) C M]
  | handle C H =>
    simp [Context.binders, Context.fill, Context.pn, pnCExp]
    rw [context_fill_pn Γ C M]
    ac_rfl
  | handler M' hdlCtx =>
    simp [Context.binders, Context.fill, Context.pn, pnCExp]
    rw [hdlContext_fill_pn Γ hdlCtx M]

theorem hdlContext_fill_pn (Γ : Choreo.TyCtx) (hdlCtx : HdlContext) (M : Choreo.CExp) :
  pnCHandler Γ (hdlCtx.fill M) = hdlCtx.pn Γ ∪ pnCExp (hdlCtx.binders ++ Γ) M := by
  cases hdlCtx with
  | eff eff tx tk C tr body_ret =>
    simp [HdlContext.binders, HdlContext.fill, HdlContext.pn, pnCHandler]
    rw [context_fill_pn (tk :: tx :: Γ) C M]
    ac_rfl
  | ret eff tx tk body_eff tr C =>
    simp [HdlContext.binders, HdlContext.fill, HdlContext.pn, pnCHandler]
    rw [context_fill_pn (tr :: Γ) C M]

end

mutual

/-- Projection is modular: if `p ∉ pn(M1)` and `p ∉ pn(M2)`, then plugging
`M1` or `M2` into the same choreography context `C` gives the same
projection for `p`. So `p`'s projected code only depends on the parts of
the choreography that mention `p`. -/
lemma ProjCExp.modularity
    (𝔽 : List Choreo.CEffSig) (𝔻 : List Choreo.CProcDef)
    (Γ : List Choreo.Ty) (C : Context)
    (M1 M2 : Choreo.CExp) (p : PName)
    (h1 : p ∉ pnCExp (C.binders ++ Γ) M1) (h2 : p ∉ pnCExp (C.binders ++ Γ) M2)
    (hP1 : ProjCExp 𝔽 𝔻 p Γ (C.fill M1) P1)
    (hP2 : ProjCExp 𝔽 𝔻 p Γ (C.fill M2) P2) :
    P1 = P2 := by
  cases C with
  | nil =>
    simp [Context.fill] at hP1 hP2
    obtain ⟨rfl⟩ := (ProjCExp.eq_bot_iff hP1).mpr h1
    obtain ⟨rfl⟩ := (ProjCExp.eq_bot_iff hP2).mpr h2
    rfl
  | sel p' q l C' =>
    simp [Context.binders] at h1 h2
    simp [Context.fill] at hP1 hP2
    cases hP1 with
    | select_sender Γ _ l _ PM1 hpq hM1 =>
      cases hP2 with
      | select_sender Γ _ l _ PM2 _ hM2 =>
        rw [ProjCExp.modularity 𝔽 𝔻 Γ C' M1 M2 p h1 h2 hM1 hM2]
      | select_receiver Γ _ l _ PM2 hpq hM2 => contradiction
      | select_obs Γ _ _ _ _ PM2 hpq hpr hM2 => contradiction
    | select_receiver Γ _ l _ PM hpq hM1 =>
      cases hP2 with
      | select_sender Γ _ l _ PM2 hpq hM2 => contradiction
      | select_receiver Γ _ l _ PM2 _ hM2 =>
        rw [ProjCExp.modularity 𝔽 𝔻 Γ C' M1 M2 _ h1 h2 hM1 hM2]
      | select_obs Γ _ _ _ _ PM2 hpq hpr hM2 => contradiction
    | select_obs Γ _ _ _ _ PM hp hq hM1 =>
      cases hP2 with
      | select_sender Γ _ l _ PM2 hpq hM2 => contradiction
      | select_receiver Γ _ l _ PM2 hpq hM2 => contradiction
      | select_obs Γ _ _ _ _ PM2 hpq hpr hM2 =>
        rw [ProjCExp.modularity 𝔽 𝔻 Γ C' M1 M2 _ h1 h2 hM1 hM2]
  | appR V C' =>
    simp [Context.binders] at h1 h2
    simp [Context.fill] at hP1 hP2
    cases hP1 with
    | app_in Γ V' _ vP1 PM'1 hp hV'1 hM'1 =>
      cases hP2 with
      | app_in Γ _ _ vP2 PM'2 hp hV'2 hM'2 =>
        simp [context_fill_pn] at hp
        rw [ProjCExp.modularity 𝔽 𝔻 Γ C' M1 M2 p h1 h2 hM'1 hM'2]
        rw [ProjVal.inj_eq hV'1 hV'2]
      | app_bot Γ _ _ PM2 PM'2 hp' hM2 hM'2 =>
        simp [context_fill_pn, h1, h2] at hp hp'
        rw [←not_or] at hp'
        contradiction
    | app_bot Γ M' _ PM1 PM'1 hp' hM1 hM'1 =>
      cases hP2 with
      | app_in Γ _ _ PM2 PM'2 hp hM2 hM'2 =>
        simp [context_fill_pn, h1, h2] at hp hp'
        rw [←not_or] at hp'
        contradiction
      | app_bot Γ _ _ PM2 PM'2 hp' hM2 hM'2 => rfl
  | ite q_ite C' M₁ M₂ =>
    simp [Context.binders] at h1 h2
    simp [Context.fill] at hP1 hP2
    cases hP1 with
     | ite_owner Γ _ M₁ M₂ PM PM1 PM2 hM hM1 hM2 =>
       cases hP2 with
       | ite_owner Γ _ _ _ PM' PM1' PM2' hM' hM1' hM2' =>
         rw [ProjCExp.modularity 𝔽 𝔻 Γ C' M1 M2 p h1 h2 hM hM']
         rw [ProjCExp.inj_eq hM1 hM1', ProjCExp.inj_eq hM2 hM2']
       | ite_obs_in Γ _ _ _ PM' PM1' PM2' merged hp q hpq hM' hM1' hM2' hMerge =>
         exact absurd rfl hpq
       | ite_obs_out Γ _ _ _ PM1' PM2' merged hpM' q hpq hM1' hM2' hMerge =>
         exact absurd rfl hpq
     | ite_obs_in Γ _ M₁ M₂ PM PM1 PM2 merged hp q hpq hM hM1 hM2 hMerge =>
        cases hP2 with
        | ite_owner Γ _ _ _ PM' PM1' PM2' hM' hM1' hM2' =>
          exact absurd rfl hpq
        | ite_obs_in Γ _ _ _ PM' PM1' PM2' merged' hp' q' hpq' hM' hM1' hM2' hMerge' =>
          rw [ProjCExp.modularity 𝔽 𝔻 Γ C' M1 M2 p h1 h2 hM hM']
          rw [ProjCExp.inj_eq hM1 hM1', ProjCExp.inj_eq hM2 hM2'] at hMerge
          simp [MergeExp.inj_eq hMerge hMerge']
        | ite_obs_out Γ _ M1 M2 PM1 PM2 merged' hpM q' hpq' hM1 hM2 hMerge' =>
          rw [context_fill_pn] at hp hpM
          simp [h1] at hp
          simp [h2] at hpM
          contradiction
      | ite_obs_out Γ _ M₁ M₂ PM1 PM2 merged hpM q hpq hM1 hM2 hMerge =>
        cases hP2 with
        | ite_owner Γ _ _ _ PM' PM1' PM2' hM' hM1' hM2' =>
          exact absurd rfl hpq
        | ite_obs_in Γ _ _ _ PM' PM1' PM2' merged' hpM' q' hpq' hM' hM1' hM2' hMerge' =>
          rw [context_fill_pn] at hpM' hpM
          simp [h1] at hpM
          simp [h2] at hpM'
          contradiction
        | ite_obs_out Γ _  M1 M2 PM1' PM2' merged' hpM' q' hpq' hM1' hM2' hMerge' =>
          rw [ProjCExp.inj_eq hM1 hM1', ProjCExp.inj_eq hM2 hM2'] at hMerge
          simp [MergeExp.inj_eq hMerge hMerge']
  | iteL q_ite M1' C' M2' =>
    simp [Context.binders] at h1 h2
    simp [Context.fill] at hP1 hP2
    cases hP1 with
    | ite_owner Γ _ M1' M2' PM PM1 PM2 hM hM1 hM2 =>
      cases hP2 with
      | ite_owner Γ _ _ _ PM' PM1' PM2' hM' hM1' hM2' =>
        rw [ProjCExp.modularity 𝔽 𝔻 Γ C' M1 M2 p h1 h2 hM1 hM1']
        rw [ProjCExp.inj_eq hM hM', ProjCExp.inj_eq hM2 hM2']
      | ite_obs_in Γ _ _ _ PM' PM1' PM2' merged hp q hpq hM' hM1' hM2' hMerge =>
        exact absurd rfl hpq
      | ite_obs_out Γ _  M1 M2 PM1' PM2' merged hpM' q hpq hM1' hM2' hMerge =>
        exact absurd rfl hpq
    | ite_obs_in Γ _ M1' M2' PM PM1 PM2 merged hp q hpq hM hM1 hM2 hMerge =>
      cases hP2 with
      | ite_owner Γ _ _ _ PM' PM1' PM2' hM' hM1' hM2' =>
        exact absurd rfl hpq
      | ite_obs_in Γ _ _ _ PM' PM1' PM2' merged' hp' q' hpq' hM' hM1' hM2' hMerge' =>
        rw [ProjCExp.modularity 𝔽 𝔻 Γ C' M1 M2 p h1 h2 hM1 hM1', ProjCExp.inj_eq hM2 hM2'] at hMerge
        rw [ProjCExp.inj_eq hM hM']
        simp [MergeExp.inj_eq hMerge hMerge']
      | ite_obs_out Γ _  M1 M2 PM1' PM2' merged' hpM' q' hpq' hM1' hM2' hMerge' => contradiction
    | ite_obs_out Γ _ M1' M2' PM1 PM2 merged hpM q hpq hM1 hM2 hMerge =>
      cases hP2 with
      | ite_owner Γ _ _ _ PM' PM1' PM2' hM' hM1' hM2' =>
        exact absurd rfl hpq
      | ite_obs_in Γ _ _ _ PM' PM1' PM2' merged' hp' q' hpq' hM' hM1' hM2' hMerge' => contradiction
      | ite_obs_out Γ _  M1 M2 PM1' PM2' merged' hpM' q' hpq' hM1' hM2' hMerge' =>
        rw [ProjCExp.modularity 𝔽 𝔻 Γ C' M1 M2 p h1 h2 hM1 hM1', ProjCExp.inj_eq hM2 hM2'] at hMerge
        simp [MergeExp.inj_eq hMerge hMerge']
  | iteR q_ite M1' M2' C' =>
    simp [Context.binders] at h1 h2
    simp [Context.fill] at hP1 hP2
    cases hP1 with
    | ite_owner Γ _ M1' M2' PM PM1 PM2 hM hM1 hM2 =>
      cases hP2 with
      | ite_owner Γ _ _ _ PM' PM1' PM2' hM' hM1' hM2' =>
        rw [ProjCExp.modularity 𝔽 𝔻 Γ C' M1 M2 p h1 h2 hM2 hM2']
        rw [ProjCExp.inj_eq hM hM', ProjCExp.inj_eq hM1 hM1']
      | ite_obs_in Γ _ _ _ PM' PM1' PM2' merged hp q hpq hM' hM1' hM2' hMerge =>
        exact absurd rfl hpq
      | ite_obs_out Γ _  M1 M2 PM1' PM2' merged hpM' q hpq hM1' hM2' hMerge =>
        exact absurd rfl hpq
    | ite_obs_in Γ _ M1' M2' PM PM1 PM2 merged hp q hpq hM hM1 hM2 hMerge =>
      cases hP2 with
      | ite_owner Γ _ _ _ PM' PM1' PM2' hM' hM1' hM2' =>
        exact absurd rfl hpq
      | ite_obs_in Γ _ _ _ PM' PM1' PM2' merged' hp' q' hpq' hM' hM1' hM2' hMerge' =>
        rw [ProjCExp.modularity 𝔽 𝔻 Γ C' M1 M2 p h1 h2 hM2 hM2', ProjCExp.inj_eq hM1 hM1'] at hMerge
        rw [MergeExp.inj_eq hMerge hMerge']
        rw [ProjCExp.inj_eq hM hM']
      | ite_obs_out Γ _  M1 M2 PM1' PM2' merged' hpM' q' hpq' hM1' hM2' hMerge' => contradiction
    | ite_obs_out Γ _ M1' M2' PM1 PM2 merged hpM q hpq hM1 hM2 hMerge =>
      cases hP2 with
      | ite_owner Γ _ _ _ PM' PM1' PM2' hM' hM1' hM2' =>
        exact absurd rfl hpq
      | ite_obs_in Γ _ _ _ PM' PM1' PM2' merged' hp' q' hpq' hM' hM1' hM2' hMerge' => contradiction
      | ite_obs_out Γ _  M1 M2 PM1' PM2' merged' hpM' q' hpq' hM1' hM2' hMerge' =>
        rw [ProjCExp.modularity 𝔽 𝔻 Γ C' M1 M2 p h1 h2 hM2 hM2'] at hMerge
        rw [ProjCExp.inj_eq hM1 hM1'] at hMerge
        simp [MergeExp.inj_eq hMerge hMerge']
  | letL τ C' M' =>
    simp [Context.binders] at h1 h2
    simp [Context.fill] at hP1 hP2
    cases hP1 with
    | letIn_in Γ τ M' _ PM1 PM2 hp hM hM2 =>
      cases hP2 with
      | letIn_in Γ τ M' _ PM1' PM2' hp' hM' hM2' =>
        rw [ProjCExp.modularity 𝔽 𝔻 Γ C' M1 M2 p h1 h2 hM hM']
        rw [ProjCExp.inj_eq hM2 hM2']
      | letIn_obs Γ τ _ M' P2' hp' hM2 =>
        simp [context_fill_pn, h2] at hp'
        rw [←not_or] at hp'
        rw [context_fill_pn] at hp
        simp [h1] at hp
        contradiction
    | letIn_obs Γ τ M' _ P2 hp hM2 =>
      cases hP2 with
      | letIn_in Γ τ _ M' P1' P2' hp' hM' hM2 =>
        simp [context_fill_pn, h2] at hp'
        simp [context_fill_pn, h1] at hp
        rw [←not_or] at hp
        contradiction
      | letIn_obs Γ τ _ M' P2' hp' hM2' =>
          -- outer vars P1, P2 survive; hM2 : ... (shiftExp 0 1 P1), hM2' : ... (shiftExp 0 1 P2)
          -- MergeExp.inj_eq gives shiftExp 0 1 P1 = shiftExp 0 1 P2; recover P1 = P2 via subst_shift_cancel
          have heq := ProjCExp.inj_eq hM2 hM2'
          have hh := Network.subst_shift_cancel 0 Network.Val.bot P1
          rw [heq] at hh
          exact hh.symm.trans (Network.subst_shift_cancel 0 Network.Val.bot P2)
  | letR τ M' C' =>
    simp [Context.binders] at h1 h2
    simp [Context.fill] at hP1 hP2
    cases hP1 with
    | letIn_in Γ τ M' _ PM1 PM2 hp hM hM2 =>
      cases hP2 with
      | letIn_in Γ τ M' _ PM1' PM2' hp' hM' hM2' =>
        rw [ProjCExp.modularity 𝔽 𝔻 (τ :: Γ) C' M1 M2 p h1 h2 hM2 hM2']
        rw [ProjCExp.inj_eq hM hM']
      | letIn_obs Γ τ M' _ P2' hp' hM2 => contradiction
    | letIn_obs Γ τ M' _ P2 hp hM2 =>
      cases hP2 with
      | letIn_in Γ τ M' _ P1' P2' hp' hM' hM2 => contradiction
      | letIn_obs Γ τ M' _ P2' hp' hM2' =>
          -- outer vars P1, P2 survive; hM2 : ... (shiftExp 0 1 P1), hM2' : ... (shiftExp 0 1 P2)
          -- modularity gives shiftExp 0 1 P1 = shiftExp 0 1 P2; recover P1 = P2
          have heq := ProjCExp.modularity 𝔽 𝔻 (τ :: Γ) C' M1 M2 p h1 h2 hM2 hM2'
          have hh := Network.subst_shift_cancel 0 Network.Val.bot P1
          rw [heq] at hh
          exact hh.symm.trans (Network.subst_shift_cancel 0 Network.Val.bot P2)
  | handle C' H =>
    simp [Context.binders] at h1 h2
    simp [Context.fill] at hP1 hP2
    cases hP1 with
    | handle_in Γ _ H PM Hn hps hM hh =>
      cases hP2 with
      | handle_in Γ _ _ PM' Hn' hps' hM' hh' =>
        rw [ProjCExp.modularity 𝔽 𝔻 Γ C' M1 M2 p h1 h2 hM hM']
        rw [ProjHandlerInScope.inj_eq hh hh']
      | _ => contradiction
    | handle_handler Γ _ H hdlCtx' hps _ hpn hh =>
      cases hP2 with
      | handle_handler Γ _ _ hdlCtx' hps' _ hpn' hh' =>
        exact ProjHandlerOutOfScope.inj_eq hh hh'
      | handle_bot Γ _ _ hps' hpn' =>
        simp [context_fill_pn] at hpn hpn'
        simp [hpn'] at hpn
      | _ => contradiction
     | handle_bot Γ _ H hps hpn =>
      cases hP2 with
      | handle_bot Γ _ _ hps' hpn' => rfl
      | handle_handler Γ _ _ hdlCtx' hps' _ hpn' hh' =>
        simp [context_fill_pn] at hpn hpn'
        simp [hpn] at hpn'
      | _ => contradiction
  | handler M' hdlCtx =>
    simp [Context.binders] at h1 h2
    simp [Context.fill] at hP1 hP2
    cases hP1 with
    | handle_handler Γ M' hdlCtx hdlCtx' hps _ hpn hh =>
      cases hP2 with
      | handle_handler Γ _ _ hdlCtx' hps' _ hpn' hh' =>
        exact ProjHandlerOutOfScope.modularity 𝔽 𝔻 Γ hdlCtx M1 M2 p h1 h2 hh hh'
      | handle_in Γ _ H PM' Hn' hps' hM' hh' =>
        cases hdlCtx with
        | _ =>
          simp [hdlContext_fill_pn, HdlContext.pn] at hpn
          contradiction
      | handle_bot Γ _ _ hps' hpn' =>
        cases hdlCtx with
        | _ =>
          simp [HdlContext.binders] at h1 h2
          simp [HdlContext.fill, pnCHandler, context_fill_pn] at hpn hpn'
          simp [h1] at hpn
          simp [h2] at hpn'
          rw [←not_or, ←not_or, ←not_or, ←not_or, ←not_or, ←not_or] at hpn'
          exact absurd (Or.inr hpn) hpn'
    | handle_in Γ M' H PM Hn hps hM hh =>
      cases hP2 with
      | handle_handler Γ _ _ fixProc hps' _ hpn' hh' =>
        cases hdlCtx with
        | _ =>
          simp [hdlContext_fill_pn, h2, HdlContext.pn] at hpn'
          contradiction
      | handle_in Γ _ _ PM' Hn' hps' hM' hh' =>
        rw [ProjCExp.inj_eq hM hM']
        rw [ProjHandlerInScope.modularity 𝔽 𝔻 Γ hdlCtx M1 M2 p h1 h2 hh hh']
      | handle_bot Γ _ _ hps' hpn' =>
        cases hdlCtx with
        | _ =>
          simp [hdlContext_fill_pn, HdlContext.pn] at hpn'
          contradiction
    | handle_bot Γ M' H hps hpn =>
      cases hP2 with
      | handle_handler Γ _ _ _ hps' _ hpn' hh' =>
        cases hdlCtx with
        | _ =>
          simp [hdlContext_fill_pn, HdlContext.pn, h1, h2] at hpn hpn'
          rw [←not_or, ←not_or, ←not_or, ←not_or, ←not_or, ←not_or] at hpn
          exact absurd (Or.inr hpn') hpn
      | handle_in Γ _ _ PM' Hn' hps' hM' hh' =>
        cases hdlCtx with
        | _ =>
          simp [hdlContext_fill_pn, HdlContext.pn] at hpn
          contradiction
      | handle_bot Γ _ _ hps' hp'n => rfl

lemma ProjHandlerInScope.modularity
    (𝔽 : List Choreo.CEffSig) (𝔻 : List Choreo.CProcDef)
    (Γ : List Choreo.Ty) (HC : HdlContext)
    (M1 M2 : Choreo.CExp) (p : PName)
    (h1 : p ∉ pnCExp (HC.binders ++ Γ) M1) (h2 : p ∉ pnCExp (HC.binders ++ Γ) M2)
    (hP1 : ProjHandlerInScope 𝔽 𝔻 p Γ (HC.fill M1) P1)
    (hP2 : ProjHandlerInScope 𝔽 𝔻 p Γ (HC.fill M2) P2) :
    P1 = P2 := by
  cases HC with
  | eff eff tx tk C tr body_ret =>
    cases hP1 with
    | mk Γ eff tx tk tr effBody retBody eff1 PeffBody PretBody hEff hEffBody hRetBody =>
      cases hP2 with
      | mk Γ' eff' tx' tk' tr' effBody' retBody' eff2 PeffBody' PretBody' hEff' hEffBody' hRetBody' =>
        rw [Option.some.inj (hEff.symm.trans hEff')]
        simp [HdlContext.binders] at h1 h2
        rw [ProjCExp.modularity 𝔽 𝔻 (tk :: tx :: Γ) C M1 M2 p h1 h2 hEffBody hEffBody']
        rw [ProjCExp.inj_eq hRetBody hRetBody']
  | ret eff tx tk body_eff tr C =>
      cases hP1 with
      | mk Γ eff tx tk tr effBody retBody eff1 PeffBody PretBody hEff hEffBody hRetBody =>
        cases hP2 with
        | mk Γ' eff' tx' tk' tr' effBody' retBody' eff2 PeffBody' PretBody' hEff' hEffBody' hRetBody' =>
          rw [Option.some.inj (hEff.symm.trans hEff')]
          simp [HdlContext.binders] at h1 h2
          rw [ProjCExp.modularity 𝔽 𝔻 (tr :: Γ) C M1 M2 p h1 h2 hRetBody hRetBody']
          rw [ProjCExp.inj_eq hEffBody hEffBody']

lemma ProjHandlerOutOfScope.modularity
    (𝔽 : List Choreo.CEffSig) (𝔻 : List Choreo.CProcDef)
    (Γ : List Choreo.Ty) (HC : HdlContext)
    (M1 M2 : Choreo.CExp) (p : PName)
    (h1 : p ∉ pnCExp (HC.binders ++ Γ) M1) (h2 : p ∉ pnCExp (HC.binders ++ Γ) M2)
    (hP1 : ProjHandlerOutOfScope 𝔽 𝔻 p Γ (HC.fill M1) P1)
    (hP2 : ProjHandlerOutOfScope 𝔽 𝔻 p Γ (HC.fill M2) P2) :
    P1 = P2 := by
  cases HC with
  | eff eff tx tk C tr body_ret =>
    cases hP1 with
    | mk Γ eff tx tk tr effBody retBody PeffBody PretBody q brs hEffBody hRetBody hMerged =>
      cases hP2 with
      | mk Γ' eff' tx' tk' tr' effBody' retBody' PeffBody' PretBody' q' brs' hEffBody' hRetBody' hMerged' =>
        simp [HdlContext.binders] at h1 h2
        rw [ProjCExp.modularity 𝔽 𝔻 (tk :: tx :: Γ) C M1 M2 p h1 h2 hEffBody hEffBody'] at hMerged
        rw [ProjCExp.inj_eq hRetBody hRetBody'] at hMerged
        obtain ⟨rfl, rfl⟩ := Network.Exp.offer.inj (MergeExp.inj_eq hMerged hMerged')
        rfl
  | ret eff tx tk body_eff tr C =>
      cases hP1 with
      | mk Γ eff tx tk tr effBody retBody PeffBody PretBody q brs hEffBody hRetBody hMerged =>
        cases hP2 with
        | mk Γ' eff' tx' tk' tr' effBody' retBody' PeffBody' PretBody' q' brs' hEffBody' hRetBody' hMerged' =>
          simp [HdlContext.binders] at h1 h2
          rw [ProjCExp.modularity 𝔽 𝔻 (tr :: Γ) C M1 M2 p h1 h2 hRetBody hRetBody'] at hMerged
          rw [ProjCExp.inj_eq hEffBody hEffBody'] at hMerged
          obtain ⟨rfl, rfl⟩ := Network.Exp.offer.inj (MergeExp.inj_eq hMerged hMerged')
          rfl

end

end Choreff

import Choreff.Projection.Bot
import Choreff.Projection.Determinism

/-!
# Modularity

`ProjChoreo.modularity` (§5.2 Lemma 4): projection only depends on the parts of `M` mentioning `p`.  Full choreography contexts `Context` / `HdlContext`.
-/

namespace Choreff
open Choreo (pnTy pnChoreo pnCHandler pnVal TypedC PCtx)
open Network  (ProcRed PLabel Proc)

mutual
inductive Context: Type where
  | nil  : Context
  | sel  : PName → PName → BrLabel → Context → Context -- select p, q l (·)
  -- | appL : Context → Choreo.Choreo → Context -- (·) M
  | appR : Choreo.Val → Context → Context -- V (·)
  | ite  : PName → Context → Choreo.Choreo → Choreo.Choreo → Context -- if_q (·) then M1 else M2
  | iteL : PName → Choreo.Choreo → Context → Choreo.Choreo → Context -- if_q M then (·) else M2
  | iteR : PName → Choreo.Choreo → Choreo.Choreo → Context → Context -- if_q M then M1 else (·)
  | letL : Choreo.Ty →  Context → Choreo.Choreo → Context -- let x : t = (·) in M
  | letR : Choreo.Ty → Choreo.Choreo → Context → Context -- let x : t = M in (·)
  | handle : Context → Choreo.CHandler → Context -- handle (·) with h
  | handler : Choreo.Choreo → HdlContext → Context -- handle M with h(·)

inductive HdlContext: Type where
  | eff: Effect → Choreo.Ty → Choreo.Ty → Context → Choreo.Ty → Choreo.Choreo → HdlContext -- (eff -> ·, return -> M1)
  | ret: Effect → Choreo.Ty → Choreo.Ty → Choreo.Choreo → Choreo.Ty → Context → HdlContext -- (eff -> M_eff, return -> ·)
end

mutual

def Context.fill : Context → Choreo.Choreo → Choreo.Choreo
  | .nil, M => M
  | .sel p q l ctx, M => .select p q l (ctx.fill M)
  -- | .appL ctx M', M => .app (ctx.fill M) M'
  | .appR V ctx, M => .app V (ctx.fill M)
  | .ite q ctx M1 M2, M => .ite q (ctx.fill M) M1 M2
  | .iteL q M0 ctx M2, M => .ite q M0 (ctx.fill M) M2
  | .iteR q M0 M1 ctx, M => .ite q M0 M1 (ctx.fill M)
  | .letL t ctx M', M => .letIn t (ctx.fill M) M'
  | .letR t M' ctx, M => .letIn t M' (ctx.fill M)
  | .handle ctx h, M => .handle (ctx.fill M) h
  | .handler m hdlCtx, M => .handle m (hdlCtx.fill M)

def HdlContext.fill : HdlContext → Choreo.Choreo → Choreo.CHandler
  | .eff eff tx tk ctx tr body_ret, M =>
      Choreo.CHandler.mk eff tx tk (ctx.fill M) tr body_ret
  | .ret eff tx tk body_eff tr ctx, M =>
      Choreo.CHandler.mk eff tx tk body_eff tr (ctx.fill M)

end

mutual

def Context.pn (Γ : Choreo.TyCtx) : Context → Finset PName
  | .nil => ∅
  | .sel p q _ ctx => {p, q} ∪ ctx.pn Γ
  -- | .appL ctx M' => ctx.pn Γ ∪ pnChoreo Γ M'
  | .appR V ctx => pnVal Γ V ∪ ctx.pn Γ
  | .ite q ctx M1 M2 => {q} ∪ ctx.pn Γ ∪ pnChoreo Γ M1 ∪ pnChoreo Γ M2
  | .iteL q M0 ctx M2 => {q} ∪ pnChoreo Γ M0 ∪ ctx.pn Γ ∪ pnChoreo Γ M2
  | .iteR q M0 M1 ctx => {q} ∪ pnChoreo Γ M0 ∪ pnChoreo Γ M1 ∪ ctx.pn Γ
  | .letL t ctx M' => pnTy t ∪ ctx.pn Γ ∪ pnChoreo (t :: Γ) M'
  | .letR t M' ctx => pnTy t ∪ pnChoreo Γ M' ∪ ctx.pn (t :: Γ)
  | .handle ctx h => ctx.pn Γ ∪ pnCHandler Γ h
  | .handler m hdlCtx => pnChoreo Γ m ∪ hdlCtx.pn Γ

def HdlContext.pn (Γ : Choreo.TyCtx) : HdlContext → Finset PName
  | .eff eff tx tk ctx tr body_ret =>
      Choreo.pnEff eff ∪ pnTy tx ∪ pnTy tk ∪ ctx.pn (tk :: tx :: Γ) ∪ pnTy tr ∪ pnChoreo (tr :: Γ) body_ret
  | .ret eff tx tk body_eff tr ctx =>
      Choreo.pnEff eff ∪ pnTy tx ∪ pnTy tk ∪ pnChoreo (tk :: tx :: Γ) body_eff ∪ pnTy tr ∪ ctx.pn (tr :: Γ)

end

mutual

def Context.binders : Context → List Choreo.Ty
  | .nil => []
  | .sel _ _ _ ctx => ctx.binders
  -- | .appL ctx _ => ctx.binders
  | .appR _ ctx => ctx.binders
  | .ite _ ctx _ _ => ctx.binders
  | .iteL _ _ ctx _ => ctx.binders
  | .iteR _ _ _ ctx => ctx.binders
  | .letL _ ctx _ => ctx.binders
  | .letR t _ ctx => ctx.binders ++ [t]
  | .handle ctx _ => ctx.binders
  | .handler _ hdlCtx => hdlCtx.binders

def HdlContext.binders : HdlContext → List Choreo.Ty
  | .eff _ tx tk ctx _ _ => ctx.binders ++ [tk, tx]
  | .ret _ _ _ _ tr ctx => ctx.binders ++ [tr]

end

mutual

theorem context_fill_pn (Γ : Choreo.TyCtx) (C : Context) (m : Choreo.Choreo) :
  pnChoreo Γ (C.fill m) = C.pn Γ ∪ pnChoreo (C.binders ++ Γ) m := by
  cases C with
  | nil => simp [Context.binders,Context.fill, Context.pn]
  | sel p q l ctx =>
    simp [Context.binders, Context.fill, Context.pn, pnChoreo]
    rw [context_fill_pn Γ ctx m]
  -- | appL ctx M' =>
  --   simp [Context.binders, Context.fill, Context.pn, pnChoreo]
  --   rw [context_fill_pn Γ ctx m]
  --   ac_rfl
  | appR V ctx =>
    simp [Context.binders, Context.fill, Context.pn, pnChoreo]
    rw [context_fill_pn Γ ctx m]
  | ite q ctx M1 M2 =>
    simp [Context.binders, Context.fill, Context.pn, pnChoreo]
    rw [context_fill_pn Γ ctx m]
    ac_rfl
  | iteL q M0 ctx M2 =>
    simp [Context.binders, Context.fill, Context.pn, pnChoreo]
    rw [context_fill_pn Γ ctx m]
    ac_rfl
  | iteR q M0 M1 ctx =>
    simp [Context.binders, Context.fill, Context.pn, pnChoreo]
    rw [context_fill_pn Γ ctx m]
  | letL t ctx M' =>
    simp [Context.binders, Context.fill, Context.pn, pnChoreo]
    rw [context_fill_pn Γ ctx m]
    ac_rfl
  | letR t M' ctx =>
    simp [Context.binders, Context.fill, Context.pn, pnChoreo]
    rw [context_fill_pn (t :: Γ) ctx m]
  | handle ctx h =>
    simp [Context.binders, Context.fill, Context.pn, pnChoreo]
    rw [context_fill_pn Γ ctx m]
    ac_rfl
  | handler M' hdlCtx =>
    simp [Context.binders, Context.fill, Context.pn, pnChoreo]
    rw [hdlContext_fill_pn Γ hdlCtx m]

theorem hdlContext_fill_pn (Γ : Choreo.TyCtx) (hdlCtx : HdlContext) (m : Choreo.Choreo) :
  pnCHandler Γ (hdlCtx.fill m) = hdlCtx.pn Γ ∪ pnChoreo (hdlCtx.binders ++ Γ) m := by
  cases hdlCtx with
  | eff eff tx tk ctx tr body_ret =>
    simp [HdlContext.binders, HdlContext.fill, HdlContext.pn, pnCHandler]
    rw [context_fill_pn (tk :: tx :: Γ) ctx m]
    ac_rfl
  | ret eff tx tk body_eff tr ctx =>
    simp [HdlContext.binders, HdlContext.fill, HdlContext.pn, pnCHandler]
    rw [context_fill_pn (tr :: Γ) ctx m]

end

mutual

/-- Projection is modular: if `p ∉ pn(M1)` and `p ∉ pn(M2)`, then plugging
`M1` or `M2` into the same choreography context `C` gives the same
projection for `p`. So `p`'s projected code only depends on the parts of
the choreography that mention `p`. -/
lemma ProjChoreo.modularity
    (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (Γ : List Choreo.Ty) (C : Context)
    (M1 M2 : Choreo.Choreo) (p : PName)
    (h1 : p ∉ pnChoreo (C.binders ++ Γ) M1) (h2 : p ∉ pnChoreo (C.binders ++ Γ) M2)
    (hP1 : ProjChoreo F D hWFF hWFD p Γ (C.fill M1) P1)
    (hP2 : ProjChoreo F D hWFF hWFD p Γ (C.fill M2) P2) :
    P1 = P2 := by
  cases C with
  | nil =>
    simp [Context.fill] at hP1 hP2
    obtain ⟨rfl⟩ := (ProjChoreo.eq_bot_iff hP1).mpr h1
    obtain ⟨rfl⟩ := (ProjChoreo.eq_bot_iff hP2).mpr h2
    rfl
  | sel p' q l ctx' =>
    simp [Context.binders] at h1 h2
    simp [Context.fill] at hP1 hP2
    cases hP1 with
    | select_sender Γ _ l _ PM1 hpq hM1 =>
      cases hP2 with
      | select_sender Γ _ l _ PM2 _ hM2 =>
        rw [ProjChoreo.modularity F D hWFF hWFD Γ ctx' M1 M2 p h1 h2 hM1 hM2]
      | select_receiver Γ _ l _ PM2 hpq hM2 => contradiction
      | select_obs Γ _ _ _ _ PM2 hpq hpr hM2 => contradiction
    | select_receiver Γ _ l _ PM hpq hM1 =>
      cases hP2 with
      | select_sender Γ _ l _ PM2 hpq hM2 => contradiction
      | select_receiver Γ _ l _ PM2 _ hM2 =>
        rw [ProjChoreo.modularity F D hWFF hWFD Γ ctx' M1 M2 _ h1 h2 hM1 hM2]
      | select_obs Γ _ _ _ _ PM2 hpq hpr hM2 => contradiction
    | select_obs Γ _ _ _ _ PM hp hq hM1 =>
      cases hP2 with
      | select_sender Γ _ l _ PM2 hpq hM2 => contradiction
      | select_receiver Γ _ l _ PM2 hpq hM2 => contradiction
      | select_obs Γ _ _ _ _ PM2 hpq hpr hM2 =>
        rw [ProjChoreo.modularity F D hWFF hWFD Γ ctx' M1 M2 _ h1 h2 hM1 hM2]
  | appR V C' =>
    simp [Context.binders] at h1 h2
    simp [Context.fill] at hP1 hP2
    cases hP1 with
    | app_in Γ V' _ vP1 PM'1 hp hV'1 hM'1 =>
      cases hP2 with
      | app_in Γ _ _ vP2 PM'2 hp hV'2 hM'2 =>
        simp [context_fill_pn] at hp
        rw [ProjChoreo.modularity F D hWFF hWFD Γ C' M1 M2 p h1 h2 hM'1 hM'2]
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
  | ite q_ite C' m1 m2 =>
    simp [Context.binders] at h1 h2
    simp [Context.fill] at hP1 hP2
    cases hP1 with
     | ite_owner Γ _ m1 m2 PM PM1 PM2 hM hM1 hM2 =>
       cases hP2 with
       | ite_owner Γ _ _ _ PM' PM1' PM2' hM' hM1' hM2' =>
         rw [ProjChoreo.modularity F D hWFF hWFD Γ C' M1 M2 p h1 h2 hM hM']
         rw [ProjChoreo.inj_eq hM1 hM1', ProjChoreo.inj_eq hM2 hM2']
       | ite_obs_in Γ _ _ _ PM' PM1' PM2' merged hp q hpq hM' hM1' hM2' hMerge =>
         exact absurd rfl hpq
       | ite_obs_out Γ _ _ _ PM1' PM2' merged hpM' q hpq hM1' hM2' hMerge =>
         exact absurd rfl hpq
     | ite_obs_in Γ _ m1 m2 PM PM1 PM2 merged hp q hpq hM hM1 hM2 hMerge =>
        cases hP2 with
        | ite_owner Γ _ _ _ PM' PM1' PM2' hM' hM1' hM2' =>
          exact absurd rfl hpq
        | ite_obs_in Γ _ _ _ PM' PM1' PM2' merged' hp' q' hpq' hM' hM1' hM2' hMerge' =>
          rw [ProjChoreo.modularity F D hWFF hWFD Γ C' M1 M2 p h1 h2 hM hM']
          rw [ProjChoreo.inj_eq hM1 hM1', ProjChoreo.inj_eq hM2 hM2'] at hMerge
          simp [MergeProc.inj_eq hMerge hMerge']
        | ite_obs_out Γ _ M1 M2 PM1 PM2 merged' hpM q' hpq' hM1 hM2 hMerge' =>
          rw [context_fill_pn] at hp hpM
          simp [h1] at hp
          simp [h2] at hpM
          contradiction
      | ite_obs_out Γ _ m1 m2 PM1 PM2 merged hpM q hpq hM1 hM2 hMerge =>
        cases hP2 with
        | ite_owner Γ _ _ _ PM' PM1' PM2' hM' hM1' hM2' =>
          exact absurd rfl hpq
        | ite_obs_in Γ _ _ _ PM' PM1' PM2' merged' hpM' q' hpq' hM' hM1' hM2' hMerge' =>
          rw [context_fill_pn] at hpM' hpM
          simp [h1] at hpM
          simp [h2] at hpM'
          contradiction
        | ite_obs_out Γ _  M1 M2 PM1' PM2' merged' hpM' q' hpq' hM1' hM2' hMerge' =>
          rw [ProjChoreo.inj_eq hM1 hM1', ProjChoreo.inj_eq hM2 hM2'] at hMerge
          simp [MergeProc.inj_eq hMerge hMerge']
  | iteL q_ite M1' C' M2' =>
    simp [Context.binders] at h1 h2
    simp [Context.fill] at hP1 hP2
    cases hP1 with
    | ite_owner Γ _ M1' M2' PM PM1 PM2 hM hM1 hM2 =>
      cases hP2 with
      | ite_owner Γ _ _ _ PM' PM1' PM2' hM' hM1' hM2' =>
        rw [ProjChoreo.modularity F D hWFF hWFD Γ C' M1 M2 p h1 h2 hM1 hM1']
        rw [ProjChoreo.inj_eq hM hM', ProjChoreo.inj_eq hM2 hM2']
      | ite_obs_in Γ _ _ _ PM' PM1' PM2' merged hp q hpq hM' hM1' hM2' hMerge =>
        exact absurd rfl hpq
      | ite_obs_out Γ _  M1 M2 PM1' PM2' merged hpM' q hpq hM1' hM2' hMerge =>
        exact absurd rfl hpq
    | ite_obs_in Γ _ M1' M2' PM PM1 PM2 merged hp q hpq hM hM1 hM2 hMerge =>
      cases hP2 with
      | ite_owner Γ _ _ _ PM' PM1' PM2' hM' hM1' hM2' =>
        exact absurd rfl hpq
      | ite_obs_in Γ _ _ _ PM' PM1' PM2' merged' hp' q' hpq' hM' hM1' hM2' hMerge' =>
        rw [ProjChoreo.modularity F D hWFF hWFD Γ C' M1 M2 p h1 h2 hM1 hM1', ProjChoreo.inj_eq hM2 hM2'] at hMerge
        rw [ProjChoreo.inj_eq hM hM']
        simp [MergeProc.inj_eq hMerge hMerge']
      | ite_obs_out Γ _  M1 M2 PM1' PM2' merged' hpM' q' hpq' hM1' hM2' hMerge' => contradiction
    | ite_obs_out Γ _ M1' M2' PM1 PM2 merged hpM q hpq hM1 hM2 hMerge =>
      cases hP2 with
      | ite_owner Γ _ _ _ PM' PM1' PM2' hM' hM1' hM2' =>
        exact absurd rfl hpq
      | ite_obs_in Γ _ _ _ PM' PM1' PM2' merged' hp' q' hpq' hM' hM1' hM2' hMerge' => contradiction
      | ite_obs_out Γ _  M1 M2 PM1' PM2' merged' hpM' q' hpq' hM1' hM2' hMerge' =>
        rw [ProjChoreo.modularity F D hWFF hWFD Γ C' M1 M2 p h1 h2 hM1 hM1', ProjChoreo.inj_eq hM2 hM2'] at hMerge
        simp [MergeProc.inj_eq hMerge hMerge']
  | iteR q_ite M1' M2' C' =>
    simp [Context.binders] at h1 h2
    simp [Context.fill] at hP1 hP2
    cases hP1 with
    | ite_owner Γ _ M1' M2' PM PM1 PM2 hM hM1 hM2 =>
      cases hP2 with
      | ite_owner Γ _ _ _ PM' PM1' PM2' hM' hM1' hM2' =>
        rw [ProjChoreo.modularity F D hWFF hWFD Γ C' M1 M2 p h1 h2 hM2 hM2']
        rw [ProjChoreo.inj_eq hM hM', ProjChoreo.inj_eq hM1 hM1']
      | ite_obs_in Γ _ _ _ PM' PM1' PM2' merged hp q hpq hM' hM1' hM2' hMerge =>
        exact absurd rfl hpq
      | ite_obs_out Γ _  M1 M2 PM1' PM2' merged hpM' q hpq hM1' hM2' hMerge =>
        exact absurd rfl hpq
    | ite_obs_in Γ _ M1' M2' PM PM1 PM2 merged hp q hpq hM hM1 hM2 hMerge =>
      cases hP2 with
      | ite_owner Γ _ _ _ PM' PM1' PM2' hM' hM1' hM2' =>
        exact absurd rfl hpq
      | ite_obs_in Γ _ _ _ PM' PM1' PM2' merged' hp' q' hpq' hM' hM1' hM2' hMerge' =>
        rw [ProjChoreo.modularity F D hWFF hWFD Γ C' M1 M2 p h1 h2 hM2 hM2', ProjChoreo.inj_eq hM1 hM1'] at hMerge
        rw [MergeProc.inj_eq hMerge hMerge']
        rw [ProjChoreo.inj_eq hM hM']
      | ite_obs_out Γ _  M1 M2 PM1' PM2' merged' hpM' q' hpq' hM1' hM2' hMerge' => contradiction
    | ite_obs_out Γ _ M1' M2' PM1 PM2 merged hpM q hpq hM1 hM2 hMerge =>
      cases hP2 with
      | ite_owner Γ _ _ _ PM' PM1' PM2' hM' hM1' hM2' =>
        exact absurd rfl hpq
      | ite_obs_in Γ _ _ _ PM' PM1' PM2' merged' hp' q' hpq' hM' hM1' hM2' hMerge' => contradiction
      | ite_obs_out Γ _  M1 M2 PM1' PM2' merged' hpM' q' hpq' hM1' hM2' hMerge' =>
        rw [ProjChoreo.modularity F D hWFF hWFD Γ C' M1 M2 p h1 h2 hM2 hM2'] at hMerge
        rw [ProjChoreo.inj_eq hM1 hM1'] at hMerge
        simp [MergeProc.inj_eq hMerge hMerge']
  | letL T C' M' =>
    simp [Context.binders] at h1 h2
    simp [Context.fill] at hP1 hP2
    cases hP1 with
    | letIn_in Γ T M' _ PM1 PM2 hp hM hM2 =>
      cases hP2 with
      | letIn_in Γ T M' _ PM1' PM2' hp' hM' hM2' =>
        rw [ProjChoreo.modularity F D hWFF hWFD Γ C' M1 M2 p h1 h2 hM hM']
        rw [ProjChoreo.inj_eq hM2 hM2']
      | letIn_obs Γ T _ M' P2' hp' hM2 =>
        simp [context_fill_pn, h2] at hp'
        rw [←not_or] at hp'
        rw [context_fill_pn] at hp
        simp [h1] at hp
        contradiction
    | letIn_obs Γ T M' _ P2 hp hM2 =>
      cases hP2 with
      | letIn_in Γ T _ M' P1' P2' hp' hM' hM2 =>
        simp [context_fill_pn, h2] at hp'
        simp [context_fill_pn, h1] at hp
        rw [←not_or] at hp
        contradiction
      | letIn_obs Γ T _ M' P2' hp' hM2' =>
          -- outer vars P1, P2 survive; hM2 : ... (shiftProc 0 1 P1), hM2' : ... (shiftProc 0 1 P2)
          -- inj_eq gives shiftProc 0 1 P1 = shiftProc 0 1 P2; recover P1 = P2 via subst_shift_cancel
          have heq := ProjChoreo.inj_eq hM2 hM2'
          have hh := Network.subst_shift_cancel 0 Network.Val.bot P1
          rw [heq] at hh
          exact hh.symm.trans (Network.subst_shift_cancel 0 Network.Val.bot P2)
  | letR T M' C' =>
    simp [Context.binders] at h1 h2
    simp [Context.fill] at hP1 hP2
    cases hP1 with
    | letIn_in Γ T M' _ PM1 PM2 hp hM hM2 =>
      cases hP2 with
      | letIn_in Γ T M' _ PM1' PM2' hp' hM' hM2' =>
        rw [ProjChoreo.modularity F D hWFF hWFD (T :: Γ) C' M1 M2 p h1 h2 hM2 hM2']
        rw [ProjChoreo.inj_eq hM hM']
      | letIn_obs Γ T M' _ P2' hp' hM2 => contradiction
    | letIn_obs Γ T M' _ P2 hp hM2 =>
      cases hP2 with
      | letIn_in Γ T M' _ P1' P2' hp' hM' hM2 => contradiction
      | letIn_obs Γ T M' _ P2' hp' hM2' =>
          -- outer vars P1, P2 survive; hM2 : ... (shiftProc 0 1 P1), hM2' : ... (shiftProc 0 1 P2)
          -- modularity gives shiftProc 0 1 P1 = shiftProc 0 1 P2; recover P1 = P2
          have heq := ProjChoreo.modularity F D hWFF hWFD (T :: Γ) C' M1 M2 p h1 h2 hM2 hM2'
          have hh := Network.subst_shift_cancel 0 Network.Val.bot P1
          rw [heq] at hh
          exact hh.symm.trans (Network.subst_shift_cancel 0 Network.Val.bot P2)
  | handle C' h =>
    simp [Context.binders] at h1 h2
    simp [Context.fill] at hP1 hP2
    cases hP1 with
    | handle_in Γ _ h PM nh hps hM hh =>
      cases hP2 with
      | handle_in Γ _ _ PM' nh' hps' hM' hh' =>
        rw [ProjChoreo.modularity F D hWFF hWFD Γ C' M1 M2 p h1 h2 hM hM']
        rw [ProjHandlerInScope.inj_eq hh hh']
      | _ => contradiction
    | handle_handler Γ _ h hdlCtx' hps _ hpn hh =>
      cases hP2 with
      | handle_handler Γ _ _ hdlCtx' hps' _ hpn' hh' =>
        exact ProjHandlerOutOfScope.inj_eq hh hh'
      | handle_bot Γ _ _ hps' hpn' =>
        simp [context_fill_pn] at hpn hpn'
        simp [hpn', h1] at hpn
      | _ => contradiction
     | handle_bot Γ _ h hps hpn =>
      cases hP2 with
      | handle_bot Γ _ _ hps' hpn' => rfl
      | handle_handler Γ _ _ hdlCtx' hps' _ hpn' hh' =>
        simp [context_fill_pn] at hpn hpn'
        simp [hpn, h2] at hpn'
      | _ => contradiction
  | handler M' hdlCtx =>
    simp [Context.binders] at h1 h2
    simp [Context.fill] at hP1 hP2
    cases hP1 with
    | handle_handler Γ M' hdlCtx hdlCtx' hps _ hpn hh =>
      cases hP2 with
      | handle_handler Γ _ _ hdlCtx' hps' _ hpn' hh' =>
        exact ProjHandlerOutOfScope.modularity F D hWFF hWFD Γ hdlCtx M1 M2 p h1 h2 hh hh'
      | handle_in Γ _ h PM' nh' hps' hM' hh' =>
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
          contradiction
    | handle_in Γ M' h PM nh hps hM hh =>
      cases hP2 with
      | handle_handler Γ _ _ fixProc hps' _ hpn' hh' =>
        cases hdlCtx with
        | _ =>
          simp [hdlContext_fill_pn, h2, HdlContext.pn] at hpn'
          contradiction
      | handle_in Γ _ _ PM' nh' hps' hM' hh' =>
        rw [ProjChoreo.inj_eq hM hM']
        rw [ProjHandlerInScope.modularity F D hWFF hWFD Γ hdlCtx M1 M2 p h1 h2 hh hh']
      | handle_bot Γ _ _ hps' hpn' =>
        cases hdlCtx with
        | _ =>
          simp [hdlContext_fill_pn, HdlContext.pn] at hpn'
          contradiction
    | handle_bot Γ M' h hps hpn =>
      cases hP2 with
      | handle_handler Γ _ _ _ hps' _ hpn' hh' =>
        cases hdlCtx with
        | _ =>
          simp [hdlContext_fill_pn, HdlContext.pn, h1, h2] at hpn hpn'
          rw [←not_or, ←not_or, ←not_or, ←not_or, ←not_or, ←not_or] at hpn
          contradiction
      | handle_in Γ _ _ PM' nh' hps' hM' hh' =>
        cases hdlCtx with
        | _ =>
          simp [hdlContext_fill_pn, HdlContext.pn] at hpn
          contradiction
      | handle_bot Γ _ _ hps' hp'n => rfl

lemma ProjHandlerInScope.modularity
    (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (Γ : List Choreo.Ty) (HC : HdlContext)
    (M1 M2 : Choreo.Choreo) (p : PName)
    (h1 : p ∉ pnChoreo (HC.binders ++ Γ) M1) (h2 : p ∉ pnChoreo (HC.binders ++ Γ) M2)
    (hP1 : ProjHandlerInScope F D hWFF hWFD p Γ (HC.fill M1) P1)
    (hP2 : ProjHandlerInScope F D hWFF hWFD p Γ (HC.fill M2) P2) :
    P1 = P2 := by
  cases HC with
  | eff eff tx tk ctx tr body_ret =>
    cases hP1 with
    | mk Γ eff tx tk tr effBody retBody eff1 PeffBody PretBody hEff hEffBody hRetBody =>
      cases hP2 with
      | mk Γ' eff' tx' tk' tr' effBody' retBody' eff2 PeffBody' PretBody' hEff' hEffBody' hRetBody' =>
        rw [Option.some.inj (hEff.symm.trans hEff')]
        simp [HdlContext.binders] at h1 h2
        rw [ProjChoreo.modularity F D hWFF hWFD (tk :: tx :: Γ) ctx M1 M2 p h1 h2 hEffBody hEffBody']
        rw [ProjChoreo.inj_eq hRetBody hRetBody']
  | ret eff tx tk body_eff tr ctx =>
      cases hP1 with
      | mk Γ eff tx tk tr effBody retBody eff1 PeffBody PretBody hEff hEffBody hRetBody =>
        cases hP2 with
        | mk Γ' eff' tx' tk' tr' effBody' retBody' eff2 PeffBody' PretBody' hEff' hEffBody' hRetBody' =>
          rw [Option.some.inj (hEff.symm.trans hEff')]
          simp [HdlContext.binders] at h1 h2
          rw [ProjChoreo.modularity F D hWFF hWFD (tr :: Γ) ctx M1 M2 p h1 h2 hRetBody hRetBody']
          rw [ProjChoreo.inj_eq hEffBody hEffBody']

lemma ProjHandlerOutOfScope.modularity
    (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (Γ : List Choreo.Ty) (HC : HdlContext)
    (M1 M2 : Choreo.Choreo) (p : PName)
    (h1 : p ∉ pnChoreo (HC.binders ++ Γ) M1) (h2 : p ∉ pnChoreo (HC.binders ++ Γ) M2)
    (hP1 : ProjHandlerOutOfScope F D hWFF hWFD p Γ (HC.fill M1) P1)
    (hP2 : ProjHandlerOutOfScope F D hWFF hWFD p Γ (HC.fill M2) P2) :
    P1 = P2 := by
  cases HC with
  | eff eff tx tk ctx tr body_ret =>
    cases hP1 with
    | mk Γ eff tx tk tr effBody retBody PeffBody PretBody merged hEffBody hRetBody hMerged =>
      cases hP2 with
      | mk Γ' eff' tx' tk' tr' effBody' retBody' PeffBody' PretBody' merged' hEffBody' hRetBody' hMerged' =>
        simp [HdlContext.binders] at h1 h2
        rw [ProjChoreo.modularity F D hWFF hWFD (tk :: tx :: Γ) ctx M1 M2 p h1 h2 hEffBody hEffBody'] at hMerged
        rw [ProjChoreo.inj_eq hRetBody hRetBody'] at hMerged
        simp [MergeProc.inj_eq hMerged hMerged']
  | ret eff tx tk body_eff tr ctx =>
      cases hP1 with
      | mk Γ eff tx tk tr effBody retBody PeffBody PretBody merged hEffBody hRetBody hMerged =>
        cases hP2 with
        | mk Γ' eff' tx' tk' tr' effBody' retBody' PeffBody' PretBody' merged' hEffBody' hRetBody' hMerged' =>
          simp [HdlContext.binders] at h1 h2
          rw [ProjChoreo.modularity F D hWFF hWFD (tr :: Γ) ctx M1 M2 p h1 h2 hRetBody hRetBody'] at hMerged
          rw [ProjChoreo.inj_eq hEffBody hEffBody'] at hMerged
          simp [MergeProc.inj_eq hMerged hMerged']

end

-- ─── §5.2 Lemma 5: Projection of answering contexts ─────────────────────────

end Choreff

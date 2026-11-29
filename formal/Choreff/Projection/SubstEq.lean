import Choreff.Projection.Completeness.RedStarAt
import Choreff.Projection.Determinism
import Choreff.Projection.Substitution

/-!
# Projection commutes with substitution *exactly*

A typed value mentions exactly the participants of its type
(`Choreo.TypedC.pnVal_eq_pnTy`).  Substituting such a value for a variable therefore changes no
subterm's `pn` (`varSub_pn_cexp` / `varSub_pn_cexp_sup`), so every `_in`/`_bot`
decision of the projection, and every merge, is the same before and after.  The result:

    ⟦M[x := V]⟧_p = ⟦M⟧_p[x := ⟦V⟧_p]

as an equation.

Only `V`'s typing is needed (not `M`'s); `hT : pnTy T ⊆ pnVal Γ V` is the tightness
of `V`, which `TypedC.pnVal_eq_pnTy` supplies.
-/

namespace Choreff

open Choreo (pnTy pnCExp pnCHandler pnVal)

theorem MergeExp.subst_eq {A B C : Network.Exp} (h : MergeExp A B C) (i : Nat)
    (w : Network.Val) :
    MergeExp (Network.substExp i w A) (Network.substExp i w B) (Network.substExp i w C) := by
  cases h with
  | merge_bot => simpa [Network.substExp, Network.substVal] using MergeExp.merge_bot
  | merge_offer bs1 bs2 q hne1 hne2 hdisj =>
      simp only [Network.substExp, Network.substBrs_append]
      refine MergeExp.merge_offer _ _ q ?_ ?_ ?_
      · simpa [Network.substBrs_eq_map] using hne1
      · simpa [Network.substBrs_eq_map] using hne2
      · simpa [labelsDisjoint, Network.substBrs_eq_map, List.map_map, Function.comp] using hdisj

variable {𝔽 : List Choreo.CEffSig} {𝔻 : List Choreo.CProcDef}

private theorem cexp_substVal_var_eq' (c : Nat) (W : Choreo.Val) :
    Choreo.substVal c W (.var c) = Choreo.shiftVal 0 c W := by
  simp [Choreo.substVal]

private theorem network_substVal_var_eq' (c : Nat) (w : Network.Val) :
    Network.substVal c w (.var c) = Network.shiftVal 0 c w := by
  simp [Network.substVal]

private theorem cexp_substVal_var_ne' {i c : Nat} (W : Choreo.Val) (h : i ≠ c) :
    Choreo.substVal c W (.var i) = .var (if i < c then i else i - 1) := by
  simp only [Choreo.substVal, beq_iff_eq, if_neg h]
  split_ifs <;> rfl

private theorem network_substVal_var_ne' {i c : Nat} (w : Network.Val) (h : i ≠ c) :
    Network.substVal c w (.var i) = .var (if i < c then i else i - 1) := by
  simp only [Network.substVal, beq_iff_eq, if_neg h]
  split_ifs <;> rfl

mutual

theorem proj_val_subst_eq (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻)
    (Θc : Choreo.PCtx) (Γ : List Choreo.Ty) (T : Choreo.Ty) (V : Choreo.Val) (p : PName)
    (hTV : Choreo.TypedC 𝔽 𝔻 Θc Γ (.val V) T ∅) (hT : pnTy T ⊆ pnVal Γ V)
    (v : Network.Val) (hPV : ProjVal 𝔽 𝔻 p Γ V v)
    (Δ : List Choreo.Ty) (U : Choreo.Val) (u : Network.Val)
    (hU : ProjVal 𝔽 𝔻 p (Δ ++ T :: Γ) U u) :
    ProjVal 𝔽 𝔻 p (Δ ++ Γ) (Choreo.substVal Δ.length V U)
      (Network.substVal Δ.length v u) :=
  match hU with
  | .var_in _ i hLookup hp => by
      by_cases hEq : i = Δ.length
      · subst hEq
        have hsh := ProjVal.shift (𝔽 := 𝔽) (𝔻 := 𝔻)
          (p := p) (Γ := Γ) Δ [] hPV
        simp only [List.nil_append, List.length_nil] at hsh
        rw [cexp_substVal_var_eq', network_substVal_var_eq']
        exact hsh
      · have hL := Choreo.getElem?_ctx_erase Δ Γ T i hEq
        rw [hLookup] at hL
        rw [cexp_substVal_var_ne' V hEq, network_substVal_var_ne' v hEq]
        exact .var_in _ _ hL hp
  | .var_bot _ i hLookup hp => by
      by_cases hEq : i = Δ.length
      · subst hEq
        have hT' : p ∉ pnTy T := by
          have hTT : (Δ ++ T :: Γ)[Δ.length]? = some T := by
            rw [List.getElem?_append_right (Nat.le_refl _)]; simp
          rw [hTT] at hLookup
          rw [Option.some.inj hLookup]; exact hp
        have hvbot : v = .bot :=
          (ProjVal.eq_bot_iff hPV).mpr
            (fun hx => hT' (Choreo.pn_subset_val 𝔽 𝔻 hWFF hWFD Θc Γ V T ∅ hTV hx))
        subst hvbot
        have hsh := ProjVal.shift (𝔽 := 𝔽) (𝔻 := 𝔻)
          (p := p) (Γ := Γ) Δ [] hPV
        simp only [List.nil_append, List.length_nil] at hsh
        rw [cexp_substVal_var_eq']
        simpa [Network.shiftVal, Network.substVal] using hsh
      · have hL := Choreo.getElem?_ctx_erase Δ Γ T i hEq
        rw [hLookup] at hL
        rw [cexp_substVal_var_ne' V hEq]
        simpa [Network.substVal] using (ProjVal.var_bot (𝔽 := 𝔽) (𝔻 := 𝔻)
 (p := p) _ _ hL hp)
  | .lam_in _ T' body bodyP hpc hb => by
      have hbody := proj_cexp_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV (T' :: Δ) body bodyP hb
      simp only [List.cons_append, List.length_cons] at hbody
      simp only [Choreo.substVal, Network.substVal]
      refine .lam_in _ T' _ _ ?_ hbody
      rcases hpc with h | h
      · exact Or.inl h
      · right
        have := Choreo.varSub_pn_cexp_sup Γ V T hT (T' :: Δ) body
        simp only [List.cons_append, List.length_cons] at this
        exact this h
  | .lam_bot _ T' body bodyP hpc hb => by
      have hbody := proj_cexp_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV (T' :: Δ) body bodyP hb
      simp only [List.cons_append, List.length_cons] at hbody
      simp only [Choreo.substVal, Network.substVal]
      refine .lam_bot _ T' _ _ ?_ hbody
      rintro (h | h)
      · exact hpc (Or.inl h)
      · refine hpc (Or.inr ?_)
        have := Choreo.varSub_pn_cexp 𝔽 𝔻 hWFF hWFD Θc (T' :: Δ) Γ body V T hTV
        simp only [List.cons_append, List.length_cons] at this
        exact this h
  | .com_send _ q hpq => by simpa [Choreo.substVal, Network.substVal] using
      (ProjVal.com_send (𝔽 := 𝔽) (𝔻 := 𝔻) (Δ ++ Γ) q hpq)
  | .com_recv _ q hpq => by simpa [Choreo.substVal, Network.substVal] using
      (ProjVal.com_recv (𝔽 := 𝔽) (𝔻 := 𝔻) (Δ ++ Γ) q hpq)
  | .com_bot _ q r hq hr => by simpa [Choreo.substVal, Network.substVal] using
      (ProjVal.com_bot (𝔽 := 𝔽) (𝔻 := 𝔻) (Δ ++ Γ) q r hq hr)
  | .const_in _ c => by simpa [Choreo.substVal, Network.substVal] using
      (ProjVal.const_in (𝔽 := 𝔽) (𝔻 := 𝔻) (p := p) (Δ ++ Γ) c)
  | .const_bot _ q c hne => by simpa [Choreo.substVal, Network.substVal] using
      (ProjVal.const_bot (𝔽 := 𝔽) (𝔻 := 𝔻) (Δ ++ Γ) q c hne)

theorem proj_cexp_subst_eq (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻)
    (Θc : Choreo.PCtx) (Γ : List Choreo.Ty) (T : Choreo.Ty) (V : Choreo.Val) (p : PName)
    (hTV : Choreo.TypedC 𝔽 𝔻 Θc Γ (.val V) T ∅) (hT : pnTy T ⊆ pnVal Γ V)
    (v : Network.Val) (hPV : ProjVal 𝔽 𝔻 p Γ V v)
    (Δ : List Choreo.Ty) (M : Choreo.CExp) (PM : Network.Exp)
    (hPM : ProjCExp 𝔽 𝔻 p (Δ ++ T :: Γ) M PM) :
    ProjCExp 𝔽 𝔻 p (Δ ++ Γ) (Choreo.substCExp Δ.length V M)
      (Network.substExp Δ.length v PM) :=
  match hPM with
  | .val _ w wP hw => by
      simpa [Choreo.substCExp, Network.substExp] using
        ProjCExp.val _ _ _ (proj_val_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ w wP hw)
  | .app_in _ W M0 w P0 hpc h1 h2 => by
      simp only [Choreo.substCExp, Network.substExp]
      refine .app_in _ _ _ _ _ ?_ (proj_val_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ W w h1)
        (proj_cexp_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ M0 P0 h2)
      rcases hpc with h | h
      · exact Or.inl (Choreo.varSub_pn_val_sup Γ V T hT Δ W h)
      · exact Or.inr (Choreo.varSub_pn_cexp_sup Γ V T hT Δ M0 h)
  | .app_bot _ W M0 w P0 hpc h1 h2 => by
      simp only [Choreo.substCExp]
      simpa [Network.substExp, Network.substVal] using
        (ProjCExp.app_bot _ _ _ _ _ (fun hx => hpc (by
          rcases hx with h | h
          · exact Or.inl (Choreo.varSub_pn_cexp_val 𝔽 𝔻 hWFF hWFD Θc Δ Γ W V T hTV h)
          · exact Or.inr (Choreo.varSub_pn_cexp 𝔽 𝔻 hWFF hWFD Θc Δ Γ M0 V T hTV h)))
          (proj_val_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ W w h1)
          (proj_cexp_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ M0 P0 h2))
  | .letIn_in _ T' M1 M2 P1 P2 hpc h1 h2 => by
      have hb := proj_cexp_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV (T' :: Δ) M2 P2 h2
      simp only [List.cons_append, List.length_cons] at hb
      simp only [Choreo.substCExp, Network.substExp, Network.substVal]
      refine .letIn_in _ T' _ _ _ _ ?_ (proj_cexp_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ M1 P1 h1) hb
      rcases hpc with h | h
      · exact Or.inl h
      · exact Or.inr (Choreo.varSub_pn_cexp_sup Γ V T hT Δ M1 h)
  | .letIn_obs _ T' M1 M2 P2 hpc h2 => by
      have hb := proj_cexp_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV (T' :: Δ) M2 _ h2
      simp only [List.cons_append, List.length_cons] at hb
      rw [show Δ.length + 1 = Δ.length + 1 from rfl,
        Network.subst_shift_comm_zero Δ.length v P2 1] at hb
      simp only [Choreo.substCExp]
      refine .letIn_obs _ T' _ _ _ (fun hx => hpc (by
        rcases hx with h | h
        · exact Or.inl h
        · exact Or.inr (Choreo.varSub_pn_cexp 𝔽 𝔻 hWFF hWFD Θc Δ Γ M1 V T hTV h))) hb
  | .ite_owner _ M0 M1 M2 PM0 PM1 PM2 h0 h1 h2 => by
      simp only [Choreo.substCExp, Network.substExp]
      exact .ite_owner _ _ _ _ _ _ _ (proj_cexp_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ M0 PM0 h0)
        (proj_cexp_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ M1 PM1 h1)
        (proj_cexp_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ M2 PM2 h2)
  | .ite_obs_in _ M0 M1 M2 PM0 PM1 PM2 merged hpM q hpq h0 h1 h2 hMerge => by
      simp only [Choreo.substCExp, Network.substExp, Network.substVal]
      rw [Network.subst_shift_comm_zero Δ.length v merged 1]
      exact .ite_obs_in _ _ _ _ _ _ _ _ (Choreo.varSub_pn_cexp_sup Γ V T hT Δ M0 hpM) q hpq
        (proj_cexp_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ M0 PM0 h0)
        (proj_cexp_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ M1 PM1 h1)
        (proj_cexp_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ M2 PM2 h2)
        (MergeExp.subst_eq hMerge Δ.length v)
  | .ite_obs_out _ M0 M1 M2 PM1 PM2 merged hpM q hpq h1 h2 hMerge => by
      simp only [Choreo.substCExp]
      exact .ite_obs_out _ _ _ _ _ _ _
        (fun hx => hpM (Choreo.varSub_pn_cexp 𝔽 𝔻 hWFF hWFD Θc Δ Γ M0 V T hTV hx)) q hpq
        (proj_cexp_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ M1 PM1 h1)
        (proj_cexp_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ M2 PM2 h2)
        (MergeExp.subst_eq hMerge Δ.length v)
  | .select_sender _ q l M0 PM0 hpq h0 => by
      simp only [Choreo.substCExp, Network.substExp]
      exact .select_sender _ q l _ _ hpq (proj_cexp_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ M0 PM0 h0)
  | .select_receiver _ q l M0 PM0 hpq h0 => by
      simpa [Choreo.substCExp, Network.substExp, Network.substBrs] using
        (ProjCExp.select_receiver _ q l _ _ hpq
          (proj_cexp_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ M0 PM0 h0))
  | .select_obs _ q r l M0 PM0 hpq hpr h0 => by
      simp only [Choreo.substCExp]
      exact .select_obs _ q r l _ _ hpq hpr (proj_cexp_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ M0 PM0 h0)
  | .handle_in _ M0 H PM0 Hn hps h0 hh => by
      cases hh with
      | mk _ eff tx tk tr effBody retBody eff' bodyEff bodyRet hEff' hEffBody hRetBody =>
      have hE := proj_cexp_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV (tk :: tx :: Δ) effBody bodyEff
        hEffBody
      have hR := proj_cexp_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV (tr :: Δ) retBody bodyRet hRetBody
      simp only [List.cons_append, List.length_cons] at hE hR
      simp only [Choreo.substCExp, Choreo.substCHandler, Network.substExp,
        Network.substHandler]
      exact .handle_in _ _ _ _ _ hps (proj_cexp_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ M0 PM0 h0)
        (.mk _ eff tx tk tr _ _ eff' _ _ hEff' hE hR)
  | .handle_handler _ M0 H muProc hps hpm hpn hh => by
      cases hh with
      | mk _ eff tx tk tr effBody retBody bodyEff bodyRet q brs hEffBody hRetBody hMerge =>
      have hE := proj_cexp_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV (tk :: tx :: Δ) effBody bodyEff
        hEffBody
      have hR := proj_cexp_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV (tr :: Δ) retBody bodyRet hRetBody
      simp only [List.cons_append, List.length_cons] at hE hR
      have hM' := MergeExp.subst_eq hMerge (Δ.length + 1 + 1) v
      rw [Network.subst_shift_comm_zero (Δ.length + 1) v bodyRet 1] at hM'
      simp only [Choreo.substCExp, Choreo.substCHandler, Network.substExp]
      -- substituting `v` commutes with the effect argument's `x := ⊥`
      have hc := Network.substExp_comp 1 Δ.length v .bot (.offer q brs)
      simp only [Network.substVal, Network.substExp, Network.Exp.offer.injEq, true_and] at hc hM'
      rw [show 1 + Δ.length = Δ.length + 1 from by omega,
        show Δ.length + 1 + 1 = Δ.length + 1 + 1 from rfl] at hc
      rw [hc]
      exact .handle_handler _ _ _ _ hps
        (fun hx => hpm (Choreo.varSub_pn_cexp 𝔽 𝔻 hWFF hWFD Θc Δ Γ M0 V T hTV hx))
        (Choreo.varSub_pn_handler_sup Γ V T hT Δ (.mk eff tx tk effBody tr retBody) hpn)
        (.mk _ eff tx tk tr _ _ _ _ _ _ hE hR hM')
  | .handle_bot _ M0 H hps hpn => by
      have hPn := Choreo.varSub_pn_cexp 𝔽 𝔻 hWFF hWFD Θc Δ Γ (.handle M0 H) V T hTV
      simp only [Choreo.substCExp, pnCExp] at hPn
      simp only [Choreo.substCExp]
      simpa [Network.substExp, Network.substVal] using
        (ProjCExp.handle_bot (𝔽 := 𝔽) (𝔻 := 𝔻) (p := p) _ _ _
          (by rw [Choreo.substCHandler_eff]; exact hps) (fun hx => hpn (hPn hx)))
  | .raise_in _ eff e W w hE hw => by
      simp only [Choreo.substCExp, Network.substExp]
      exact .raise_in _ eff e _ _ hE (proj_val_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ W w hw)
  | .raise_bot _ eff W hE hpc => by
      simp only [Choreo.substCExp]
      simpa [Network.substExp, Network.substVal] using
        (ProjCExp.raise_bot (𝔽 := 𝔽) (𝔻 := 𝔻) (p := p) _ eff _ hE
          (fun hx => hpc (Choreo.varSub_pn_cexp_val 𝔽 𝔻 hWFF hWFD Θc Δ Γ W V T hTV hx)))
  | .call_in _ f ps i hidx => by
      simpa [Choreo.substCExp, Network.substExp] using
        (ProjCExp.call_in (𝔽 := 𝔽) (𝔻 := 𝔻) (Δ ++ Γ) f ps i hidx)
  | .call_bot _ f ps hidx => by
      simpa [Choreo.substCExp, Network.substExp, Network.substVal] using
        (ProjCExp.call_bot (𝔽 := 𝔽) (𝔻 := 𝔻) (Δ ++ Γ) f ps hidx)

end

/-- **The substitution lemma, exact.**  With `V` typed at `T`, the projection of
`M[x := V]` is the substitution of `V`'s projection into `M`'s projection. -/
theorem proj_subst_eq (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻)
    {Θc : Choreo.PCtx} {Γ : List Choreo.Ty} {T : Choreo.Ty} {V : Choreo.Val} {p : PName}
    (hTV : Choreo.TypedC 𝔽 𝔻 Θc Γ (.val V) T ∅)
    {v : Network.Val} (hPV : ProjVal 𝔽 𝔻 p Γ V v)
    (Δ : List Choreo.Ty) {M : Choreo.CExp} {PM Q : Network.Exp}
    (hPM : ProjCExp 𝔽 𝔻 p (Δ ++ T :: Γ) M PM)
    (hQ : ProjCExp 𝔽 𝔻 p (Δ ++ Γ) (Choreo.substCExp Δ.length V M) Q) :
    Q = Network.substExp Δ.length v PM :=
  ProjCExp.inj_eq hQ (proj_cexp_subst_eq hWFF hWFD Θc Γ T V p hTV
    (Choreo.TypedC.pnVal_eq_pnTy hWFF hWFD hTV).symm.subset v hPV Δ M PM hPM)

/-- `proj_subst_eq` in the `RedStarAt` shape of the old `proj_choreo_subst_red`: the
substituted projection *is* the projection of the substitution, so no step is needed. -/
theorem proj_cexp_subst_redAt (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) {𝔽n : List Network.EffSig} {𝔻n : List Network.ProcDef}
    {Θ : Network.PCtx}
    (Θc : Choreo.PCtx) (Γ : List Choreo.Ty) (T : Choreo.Ty) (V : Choreo.Val) (p : PName)
    (hTV : Choreo.TypedC 𝔽 𝔻 Θc Γ (.val V) T ∅)
    (v : Network.Val) (hPV : ProjVal 𝔽 𝔻 p Γ V v)
    (Δ : List Choreo.Ty) (M : Choreo.CExp) (PM : Network.Exp)
    (hPM : ProjCExp 𝔽 𝔻 p (Δ ++ T :: Γ) M PM)
    (Q : Network.Exp)
    (hQ : ProjCExp 𝔽 𝔻 p (Δ ++ Γ) (Choreo.substCExp Δ.length V M) Q) :
    RedStarAt 𝔽n 𝔻n Θ (Network.substExp Δ.length v PM) Q := by
  rw [proj_subst_eq hWFF hWFD hTV hPV Δ hPM hQ]; exact RedStarAt.rfl' _

end Choreff

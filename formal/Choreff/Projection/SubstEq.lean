import Choreff.Projection.Completeness.RedStarAt
import Choreff.Projection.Determinism
import Choreff.Projection.Substitution

/-!
# pn-tight: projection commutes with substitution *exactly*

Under pn-tight typing a value mentions exactly the participants of its type
(`Choreo.TypedC.pnVal_eq_pnTy`).  Substituting such a value for a variable therefore changes no
subterm's `pn` (`varSub_pn_choreo` / `varSub_pn_choreo_sup`), so every `_in`/`_bot`
decision of the projection, and every merge, is the same before and after.  The result:

    ⟦M[x := V]⟧_p = ⟦M⟧_p[x := ⟦V⟧_p]

as an equation.  It replaces the old `⇝*` version (`proj_choreo_subst_red`), whose gap
was a `⊥`-skeleton collapsing; that gap is why the removed `botLam` rule existed.

Only `V`'s typing is needed (not `M`'s); `hT : pnTy T ⊆ pnVal Γ V` is the tightness
of `V`, which `TypedC.pnVal_eq_pnTy` supplies.
-/

namespace Choreff

open Choreo (pnTy pnChoreo pnCHandler pnVal)

/-- A merge other than `⊥` is an offer, and substitution keeps it one. -/
theorem MergeProc.subst_ne_bot {A B C : Network.Proc} (h : MergeProc A B C)
    (hNe : C ≠ .val .bot) (i : Nat) (w : Network.Val) : Network.substProc i w C ≠ .val .bot := by
  cases h with
  | merge_bot => exact absurd rfl hNe
  | merge_offer => simp [Network.substProc]

theorem MergeProc.subst_eq {A B C : Network.Proc} (h : MergeProc A B C) (i : Nat)
    (w : Network.Val) :
    MergeProc (Network.substProc i w A) (Network.substProc i w B) (Network.substProc i w C) := by
  cases h with
  | merge_bot => simpa [Network.substProc, Network.substVal] using MergeProc.merge_bot
  | merge_offer bs1 bs2 q hne1 hne2 hdisj =>
      simp only [Network.substProc, Network.substBrs_append]
      refine MergeProc.merge_offer _ _ q ?_ ?_ ?_
      · simpa [Network.substBrs_eq_map] using hne1
      · simpa [Network.substBrs_eq_map] using hne2
      · simpa [labelsDisjoint, Network.substBrs_eq_map, List.map_map, Function.comp] using hdisj

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}

private theorem choreo_substVal_var_eq' (c : Nat) (W : Choreo.Val) :
    Choreo.substVal c W (.var c) = Choreo.shiftVal 0 c W := by
  simp [Choreo.substVal]

private theorem network_substVal_var_eq' (c : Nat) (w : Network.Val) :
    Network.substVal c w (.var c) = Network.shiftVal 0 c w := by
  simp [Network.substVal]

private theorem choreo_substVal_var_ne' {i c : Nat} (W : Choreo.Val) (h : i ≠ c) :
    Choreo.substVal c W (.var i) = .var (if i < c then i else i - 1) := by
  simp only [Choreo.substVal, beq_iff_eq, if_neg h]
  split_ifs <;> rfl

private theorem network_substVal_var_ne' {i c : Nat} (w : Network.Val) (h : i ≠ c) :
    Network.substVal c w (.var i) = .var (if i < c then i else i - 1) := by
  simp only [Network.substVal, beq_iff_eq, if_neg h]
  split_ifs <;> rfl

mutual

theorem proj_val_subst_eq (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (Θc : Choreo.PCtx) (Γ : List Choreo.Ty) (T : Choreo.Ty) (V : Choreo.Val) (p : PName)
    (hTV : Choreo.TypedC F D Θc Γ (.val V) T []) (hT : pnTy T ⊆ pnVal Γ V)
    (v : Network.Val) (hPV : ProjVal F D p Γ V v)
    (Δ : List Choreo.Ty) (U : Choreo.Val) (u : Network.Val)
    (hU : ProjVal F D p (Δ ++ T :: Γ) U u) :
    ProjVal F D p (Δ ++ Γ) (Choreo.substVal Δ.length V U)
      (Network.substVal Δ.length v u) :=
  match hU with
  | .var_in _ i hLookup hp => by
      by_cases hEq : i = Δ.length
      · subst hEq
        have hsh := ProjVal.shift (F := F) (D := D)
          (p := p) (Γ := Γ) Δ [] hPV
        simp only [List.nil_append, List.length_nil] at hsh
        rw [choreo_substVal_var_eq', network_substVal_var_eq']
        exact hsh
      · have hL := Choreo.getElem?_ctx_erase Δ Γ T i hEq
        rw [hLookup] at hL
        rw [choreo_substVal_var_ne' V hEq, network_substVal_var_ne' v hEq]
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
            (fun hx => hT' (Choreo.pn_subset_val F D hWFF hWFD Θc Γ V T [] hTV hx))
        subst hvbot
        have hsh := ProjVal.shift (F := F) (D := D)
          (p := p) (Γ := Γ) Δ [] hPV
        simp only [List.nil_append, List.length_nil] at hsh
        rw [choreo_substVal_var_eq']
        simpa [Network.shiftVal, Network.substVal] using hsh
      · have hL := Choreo.getElem?_ctx_erase Δ Γ T i hEq
        rw [hLookup] at hL
        rw [choreo_substVal_var_ne' V hEq]
        simpa [Network.substVal] using (ProjVal.var_bot (F := F) (D := D)
 (p := p) _ _ hL hp)
  | .lam_in _ T' body bodyP hpc hb => by
      have hbody := proj_choreo_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV (T' :: Δ) body bodyP hb
      simp only [List.cons_append, List.length_cons] at hbody
      simp only [Choreo.substVal, Network.substVal]
      refine .lam_in _ T' _ _ ?_ hbody
      rcases hpc with h | h
      · exact Or.inl h
      · right
        have := Choreo.varSub_pn_choreo_sup Γ V T hT (T' :: Δ) body
        simp only [List.cons_append, List.length_cons] at this
        exact this h
  | .lam_bot _ T' body bodyP hpc hb => by
      have hbody := proj_choreo_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV (T' :: Δ) body bodyP hb
      simp only [List.cons_append, List.length_cons] at hbody
      simp only [Choreo.substVal, Network.substVal]
      refine .lam_bot _ T' _ _ ?_ hbody
      rintro (h | h)
      · exact hpc (Or.inl h)
      · refine hpc (Or.inr ?_)
        have := Choreo.varSub_pn_choreo F D hWFF hWFD Θc (T' :: Δ) Γ body V T hTV
        simp only [List.cons_append, List.length_cons] at this
        exact this h
  | .com_send _ q hpq => by simpa [Choreo.substVal, Network.substVal] using
      (ProjVal.com_send (F := F) (D := D) (Δ ++ Γ) q hpq)
  | .com_recv _ q hpq => by simpa [Choreo.substVal, Network.substVal] using
      (ProjVal.com_recv (F := F) (D := D) (Δ ++ Γ) q hpq)
  | .com_bot _ q r hq hr => by simpa [Choreo.substVal, Network.substVal] using
      (ProjVal.com_bot (F := F) (D := D) (Δ ++ Γ) q r hq hr)
  | .const_in _ c => by simpa [Choreo.substVal, Network.substVal] using
      (ProjVal.const_in (F := F) (D := D) (p := p) (Δ ++ Γ) c)
  | .const_bot _ q c hne => by simpa [Choreo.substVal, Network.substVal] using
      (ProjVal.const_bot (F := F) (D := D) (Δ ++ Γ) q c hne)

theorem proj_choreo_subst_eq (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (Θc : Choreo.PCtx) (Γ : List Choreo.Ty) (T : Choreo.Ty) (V : Choreo.Val) (p : PName)
    (hTV : Choreo.TypedC F D Θc Γ (.val V) T []) (hT : pnTy T ⊆ pnVal Γ V)
    (v : Network.Val) (hPV : ProjVal F D p Γ V v)
    (Δ : List Choreo.Ty) (M : Choreo.Choreo) (PM : Network.Proc)
    (hPM : ProjChoreo F D p (Δ ++ T :: Γ) M PM) :
    ProjChoreo F D p (Δ ++ Γ) (Choreo.substChoreo Δ.length V M)
      (Network.substProc Δ.length v PM) :=
  match hPM with
  | .val _ w wP hw => by
      simpa [Choreo.substChoreo, Network.substProc] using
        ProjChoreo.val _ _ _ (proj_val_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ w wP hw)
  | .app_in _ W M0 w P0 hpc h1 h2 => by
      simp only [Choreo.substChoreo, Network.substProc]
      refine .app_in _ _ _ _ _ ?_ (proj_val_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ W w h1)
        (proj_choreo_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ M0 P0 h2)
      rcases hpc with h | h
      · exact Or.inl (Choreo.varSub_pn_val_sup Γ V T hT Δ W h)
      · exact Or.inr (Choreo.varSub_pn_choreo_sup Γ V T hT Δ M0 h)
  | .app_bot _ W M0 w P0 hpc h1 h2 => by
      simp only [Choreo.substChoreo]
      simpa [Network.substProc, Network.substVal] using
        (ProjChoreo.app_bot _ _ _ _ _ (fun hx => hpc (by
          rcases hx with h | h
          · exact Or.inl (Choreo.varSub_pn_choreo_val F D hWFF hWFD Θc Δ Γ W V T hTV h)
          · exact Or.inr (Choreo.varSub_pn_choreo F D hWFF hWFD Θc Δ Γ M0 V T hTV h)))
          (proj_val_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ W w h1)
          (proj_choreo_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ M0 P0 h2))
  | .letIn_in _ T' M1 M2 P1 P2 hpc h1 h2 => by
      have hb := proj_choreo_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV (T' :: Δ) M2 P2 h2
      simp only [List.cons_append, List.length_cons] at hb
      simp only [Choreo.substChoreo, Network.substProc, Network.substVal]
      refine .letIn_in _ T' _ _ _ _ ?_ (proj_choreo_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ M1 P1 h1) hb
      rcases hpc with h | h
      · exact Or.inl h
      · exact Or.inr (Choreo.varSub_pn_choreo_sup Γ V T hT Δ M1 h)
  | .letIn_obs _ T' M1 M2 P2 hpc h2 => by
      have hb := proj_choreo_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV (T' :: Δ) M2 _ h2
      simp only [List.cons_append, List.length_cons] at hb
      rw [show Δ.length + 1 = Δ.length + 1 from rfl,
        Network.subst_shift_comm_zero Δ.length v P2 1] at hb
      simp only [Choreo.substChoreo]
      refine .letIn_obs _ T' _ _ _ (fun hx => hpc (by
        rcases hx with h | h
        · exact Or.inl h
        · exact Or.inr (Choreo.varSub_pn_choreo F D hWFF hWFD Θc Δ Γ M1 V T hTV h))) hb
  | .ite_owner _ M0 M1 M2 PM0 PM1 PM2 h0 h1 h2 => by
      simp only [Choreo.substChoreo, Network.substProc]
      exact .ite_owner _ _ _ _ _ _ _ (proj_choreo_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ M0 PM0 h0)
        (proj_choreo_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ M1 PM1 h1)
        (proj_choreo_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ M2 PM2 h2)
  | .ite_obs_in _ M0 M1 M2 PM0 PM1 PM2 merged hpM q hpq h0 h1 h2 hMerge => by
      simp only [Choreo.substChoreo, Network.substProc, Network.substVal]
      rw [Network.subst_shift_comm_zero Δ.length v merged 1]
      exact .ite_obs_in _ _ _ _ _ _ _ _ (Choreo.varSub_pn_choreo_sup Γ V T hT Δ M0 hpM) q hpq
        (proj_choreo_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ M0 PM0 h0)
        (proj_choreo_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ M1 PM1 h1)
        (proj_choreo_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ M2 PM2 h2)
        (MergeProc.subst_eq hMerge Δ.length v)
  | .ite_obs_out _ M0 M1 M2 PM1 PM2 merged hpM q hpq h1 h2 hMerge => by
      simp only [Choreo.substChoreo]
      exact .ite_obs_out _ _ _ _ _ _ _
        (fun hx => hpM (Choreo.varSub_pn_choreo F D hWFF hWFD Θc Δ Γ M0 V T hTV hx)) q hpq
        (proj_choreo_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ M1 PM1 h1)
        (proj_choreo_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ M2 PM2 h2)
        (MergeProc.subst_eq hMerge Δ.length v)
  | .select_sender _ q l M0 PM0 hpq h0 => by
      simp only [Choreo.substChoreo, Network.substProc]
      exact .select_sender _ q l _ _ hpq (proj_choreo_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ M0 PM0 h0)
  | .select_receiver _ q l M0 PM0 hpq h0 => by
      simpa [Choreo.substChoreo, Network.substProc, Network.substBrs] using
        (ProjChoreo.select_receiver _ q l _ _ hpq
          (proj_choreo_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ M0 PM0 h0))
  | .select_obs _ q r l M0 PM0 hpq hpr h0 => by
      simp only [Choreo.substChoreo]
      exact .select_obs _ q r l _ _ hpq hpr (proj_choreo_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ M0 PM0 h0)
  | .handle_in _ M0 h PM0 nh hps h0 hh => by
      cases hh with
      | mk _ eff tx tk tr effBody retBody eff' bodyEff bodyRet hEff' hEffBody hRetBody =>
      have hE := proj_choreo_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV (tk :: tx :: Δ) effBody bodyEff
        hEffBody
      have hR := proj_choreo_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV (tr :: Δ) retBody bodyRet hRetBody
      simp only [List.cons_append, List.length_cons] at hE hR
      simp only [Choreo.substChoreo, Choreo.substCHandler, Network.substProc,
        Network.substHandler]
      exact .handle_in _ _ _ _ _ hps (proj_choreo_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ M0 PM0 h0)
        (.mk _ eff tx tk tr _ _ eff' _ _ hEff' hE hR)
  | .handle_handler _ M0 h muProc hps hpm hpn hh => by
      cases hh with
      | mk _ eff tx tk tr effBody retBody bodyEff bodyRet merged hEffBody hRetBody hMerge hNe =>
      have hE := proj_choreo_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV (tk :: tx :: Δ) effBody bodyEff
        hEffBody
      have hR := proj_choreo_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV (tr :: Δ) retBody bodyRet hRetBody
      simp only [List.cons_append, List.length_cons] at hE hR
      have hM' := MergeProc.subst_eq hMerge (Δ.length + 1 + 1) v
      rw [Network.subst_shift_comm_zero (Δ.length + 1) v bodyRet 1] at hM'
      simp only [Choreo.substChoreo, Choreo.substCHandler, Network.substProc]
      -- substituting `v` commutes with the effect argument's `x := ⊥`
      have hc := Network.substProc_comp 1 Δ.length v .bot merged
      simp only [Network.substVal] at hc
      rw [show 1 + Δ.length = Δ.length + 1 from by omega,
        show Δ.length + 1 + 1 = Δ.length + 1 + 1 from rfl] at hc
      rw [hc]
      exact .handle_handler _ _ _ _ hps
        (fun hx => hpm (Choreo.varSub_pn_choreo F D hWFF hWFD Θc Δ Γ M0 V T hTV hx))
        (Choreo.varSub_pn_handler_sup Γ V T hT Δ (.mk eff tx tk effBody tr retBody) hpn)
        (.mk _ eff tx tk tr _ _ _ _ _ hE hR hM' (hMerge.subst_ne_bot hNe _ _))
  | .handle_bot _ M0 h hps hpn => by
      have hPn := Choreo.varSub_pn_choreo F D hWFF hWFD Θc Δ Γ (.handle M0 h) V T hTV
      simp only [Choreo.substChoreo, pnChoreo] at hPn
      simp only [Choreo.substChoreo]
      simpa [Network.substProc, Network.substVal] using
        (ProjChoreo.handle_bot (F := F) (D := D) (p := p) _ _ _
          (by rw [Choreo.substCHandler_eff]; exact hps) (fun hx => hpn (hPn hx)))
  | .raise_in _ eff e W w hE hw => by
      simp only [Choreo.substChoreo, Network.substProc]
      exact .raise_in _ eff e _ _ hE (proj_val_subst_eq hWFF hWFD Θc Γ T V p hTV hT v hPV Δ W w hw)
  | .raise_bot _ eff W hE hpc => by
      simp only [Choreo.substChoreo]
      simpa [Network.substProc, Network.substVal] using
        (ProjChoreo.raise_bot (F := F) (D := D) (p := p) _ eff _ hE
          (fun hx => hpc (Choreo.varSub_pn_choreo_val F D hWFF hWFD Θc Δ Γ W V T hTV hx)))
  | .call_in _ f ps i hidx => by
      simpa [Choreo.substChoreo, Network.substProc] using
        (ProjChoreo.call_in (F := F) (D := D) (Δ ++ Γ) f ps i hidx)
  | .call_bot _ f ps hidx => by
      simpa [Choreo.substChoreo, Network.substProc, Network.substVal] using
        (ProjChoreo.call_bot (F := F) (D := D) (Δ ++ Γ) f ps hidx)

end

/-- **The substitution lemma, exact.**  With `V` typed at `T`, the projection of
`M[x := V]` is the substitution of `V`'s projection into `M`'s projection. -/
theorem proj_subst_eq (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    {Θc : Choreo.PCtx} {Γ : List Choreo.Ty} {T : Choreo.Ty} {V : Choreo.Val} {p : PName}
    (hTV : Choreo.TypedC F D Θc Γ (.val V) T [])
    {v : Network.Val} (hPV : ProjVal F D p Γ V v)
    (Δ : List Choreo.Ty) {M : Choreo.Choreo} {PM Q : Network.Proc}
    (hPM : ProjChoreo F D p (Δ ++ T :: Γ) M PM)
    (hQ : ProjChoreo F D p (Δ ++ Γ) (Choreo.substChoreo Δ.length V M) Q) :
    Q = Network.substProc Δ.length v PM :=
  ProjChoreo.inj_eq hQ (proj_choreo_subst_eq hWFF hWFD Θc Γ T V p hTV
    (Choreo.TypedC.pnVal_eq_pnTy hWFF hWFD hTV).symm.subset v hPV Δ M PM hPM)

/-- `proj_subst_eq` in the `RedStarAt` shape of the old `proj_choreo_subst_red`: the
substituted projection *is* the projection of the substitution, so no step is needed. -/
theorem proj_choreo_subst_redAt (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) {FSig : List Network.EffSig} {Dn : List Network.ProcDef}
    {Θ : Network.PCtx}
    (Θc : Choreo.PCtx) (Γ : List Choreo.Ty) (T : Choreo.Ty) (V : Choreo.Val) (p : PName)
    (hTV : Choreo.TypedC F D Θc Γ (.val V) T [])
    (v : Network.Val) (hPV : ProjVal F D p Γ V v)
    (Δ : List Choreo.Ty) (M : Choreo.Choreo) (PM : Network.Proc)
    (hPM : ProjChoreo F D p (Δ ++ T :: Γ) M PM)
    (Q : Network.Proc)
    (hQ : ProjChoreo F D p (Δ ++ Γ) (Choreo.substChoreo Δ.length V M) Q) :
    RedStarAt FSig Dn Θ (Network.substProc Δ.length v PM) Q := by
  rw [proj_subst_eq hWFF hWFD hTV hPV Δ hPM hQ]; exact RedStarAt.rfl' _

end Choreff

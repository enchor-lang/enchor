import Choreff.Projection.Properties

-- Projection under process-name renaming.
--
-- `ChoreoRed.def_` unfolds `f(p̄)` to `body[q̄ := p̄]`, and `IsProjProcDefs` only
-- gives projections of `body` itself (at each formal parameter).  The main result
-- here, `proj_substPNames`, transports such a projection along the renaming.
--
-- Note for a later reorganization: the renaming facts this builds on
-- (`lem_projTy_substPNames`, `lem_projEffect_substPNames`,
-- `substPName_eq_r_iff`, `substPName_eraseIdx_eq`) live in
-- `Projection/Properties.lean`, next to `proj_WFDef_preservation`; the
-- Choreo-level `lem_pnTy_substPNames` / `lem_procsub_in_choreo` live in
-- `Choreo/Properties.lean`.

namespace Choreff

open Choreo (pnTy pnChoreo pnCHandler pnVal TypedC PCtx substPName substPNamesTy
  substPNamesVal substPNamesChoreo substPNamesCHandler substPNamesEffect)

-- ─── `pn` commutes with renaming ─────────────────────────────────────────────

mutual

theorem pnVal_substPNames (qs ps : List PName) :
    ∀ (Γ : Choreo.TyCtx) (v : Choreo.Val),
      pnVal (Γ.map (substPNamesTy qs ps)) (substPNamesVal qs ps v)
        = (pnVal Γ v).image (substPName qs ps)
  | Γ, .var i => by
      simp only [substPNamesVal, pnVal, List.getElem?_map]
      cases Γ[i]? <;> simp [Choreo.lem_pnTy_substPNames]
  | Γ, .lam t b => by
      simp only [substPNamesVal, pnVal, Finset.image_union, Choreo.lem_pnTy_substPNames]
      rw [← List.map_cons, pnChoreo_substPNames qs ps (t :: Γ) b]
  | Γ, .com p q => by simp [substPNamesVal, pnVal, Finset.image_insert]
  | Γ, .const c p => by simp [substPNamesVal, pnVal]

theorem pnChoreo_substPNames (qs ps : List PName) :
    ∀ (Γ : Choreo.TyCtx) (M : Choreo.Choreo),
      pnChoreo (Γ.map (substPNamesTy qs ps)) (substPNamesChoreo qs ps M)
        = (pnChoreo Γ M).image (substPName qs ps)
  | Γ, .val v => by simp only [substPNamesChoreo, pnChoreo, pnVal_substPNames]
  | Γ, .app v m => by
      simp only [substPNamesChoreo, pnChoreo, Finset.image_union, pnVal_substPNames,
        pnChoreo_substPNames qs ps Γ m]
  | Γ, .letIn t m1 m2 => by
      simp only [substPNamesChoreo, pnChoreo, Finset.image_union, Choreo.lem_pnTy_substPNames,
        pnChoreo_substPNames qs ps Γ m1]
      rw [← List.map_cons, pnChoreo_substPNames qs ps (t :: Γ) m2]
  | Γ, .ite p m m1 m2 => by
      simp only [substPNamesChoreo, pnChoreo, Finset.image_union, Finset.image_singleton,
        pnChoreo_substPNames qs ps Γ m, pnChoreo_substPNames qs ps Γ m1,
        pnChoreo_substPNames qs ps Γ m2]
  | Γ, .select p q l m => by
      simp only [substPNamesChoreo, pnChoreo, Finset.image_union, Finset.image_insert,
        Finset.image_singleton, pnChoreo_substPNames qs ps Γ m]
  | Γ, .handle m h => by
      simp only [substPNamesChoreo, pnChoreo, Finset.image_union,
        pnChoreo_substPNames qs ps Γ m, pnCHandler_substPNames qs ps Γ h]
  | Γ, .raise e v => by
      simp only [substPNamesChoreo, pnChoreo, Finset.image_union, Choreo.lem_pnEff_substPName,
        pnVal_substPNames]
  | Γ, .call f ps' => by
      simp only [substPNamesChoreo, pnChoreo]
      ext x; simp [List.mem_map]

theorem pnCHandler_substPNames (qs ps : List PName) :
    ∀ (Γ : Choreo.TyCtx) (h : Choreo.CHandler),
      pnCHandler (Γ.map (substPNamesTy qs ps)) (substPNamesCHandler qs ps h)
        = (pnCHandler Γ h).image (substPName qs ps)
  | Γ, .mk eff tx tk be tr br => by
      simp only [substPNamesCHandler, pnCHandler, Finset.image_union, Choreo.lem_pnEff_substPName,
        Choreo.lem_pnTy_substPNames]
      rw [← List.map_cons, ← List.map_cons, pnChoreo_substPNames qs ps (tk :: tx :: Γ) be,
        ← List.map_cons, pnChoreo_substPNames qs ps (tr :: Γ) br]

end

-- ─── Merges survive renaming ─────────────────────────────────────────────────

theorem Network.substPNamesBrs_map_fst (qs ps : List PName) :
    ∀ (bs : List (BrLabel × Network.Proc)),
      (Network.substPNamesBrs qs ps bs).map Prod.fst = bs.map Prod.fst
  | [] => rfl
  | (_, _) :: rest => by
      simp only [Network.substPNamesBrs, List.map_cons, Network.substPNamesBrs_map_fst qs ps rest]

theorem Network.substPNamesBrs_append (qs ps : List PName) :
    ∀ (bs1 bs2 : List (BrLabel × Network.Proc)),
      Network.substPNamesBrs qs ps (bs1 ++ bs2)
        = Network.substPNamesBrs qs ps bs1 ++ Network.substPNamesBrs qs ps bs2
  | [], _ => rfl
  | (_, _) :: rest, bs2 => by
      simp only [List.cons_append, Network.substPNamesBrs, Network.substPNamesBrs_append qs ps rest]

theorem MergeProc.substPNames (qs ps : List PName) {A B C : Network.Proc}
    (h : MergeProc A B C) :
    MergeProc (Network.substPNamesProc qs ps A) (Network.substPNamesProc qs ps B)
      (Network.substPNamesProc qs ps C) := by
  cases h with
  | merge_bot => exact .merge_bot
  | merge_offer bs1 bs2 q h1 h2 hd =>
      simp only [Network.substPNamesProc, Network.substPNamesBrs_append]
      refine .merge_offer _ _ _ ?_ ?_ ?_
      · intro hx; apply h1
        have := congrArg (List.map Prod.fst) hx
        rw [Network.substPNamesBrs_map_fst] at this; simpa using this
      · intro hx; apply h2
        have := congrArg (List.map Prod.fst) hx
        rw [Network.substPNamesBrs_map_fst] at this; simpa using this
      · simpa [labelsDisjoint, Network.substPNamesBrs_map_fst] using hd

-- ─── The renaming ────────────────────────────────────────────────────────────

section Rename

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D}
  {qs ps : List PName} {i : Nat} {q r : PName}

/-- On names drawn from `qs`, the renaming hits `r` exactly at `q`. -/
theorem rename_guard (hNDqs : qs.Nodup) (hNDps : ps.Nodup) (hLen : ps.length = qs.length)
    (hq : qs[i]? = some q) (hr : ps[i]? = some r) {A : Finset PName} (hA : A ⊆ qs.toFinset) :
    r ∈ A.image (substPName qs ps) ↔ q ∈ A := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, hxr⟩
    rwa [(substPName_eq_r_iff hNDqs hNDps hLen hq hr (List.mem_toFinset.mp (hA hx))).mp hxr] at hx
  · intro hqA
    exact ⟨q, hqA, (substPName_eq_r_iff hNDqs hNDps hLen hq hr
      (List.mem_toFinset.mp (hA hqA))).mpr rfl⟩

theorem rename_self (hNDqs : qs.Nodup) (hNDps : ps.Nodup) (hLen : ps.length = qs.length)
    (hq : qs[i]? = some q) (hr : ps[i]? = some r) : substPName qs ps q = r :=
  (substPName_eq_r_iff hNDqs hNDps hLen hq hr (List.mem_of_getElem? hq)).mpr rfl

theorem rename_ne (hNDqs : qs.Nodup) (hNDps : ps.Nodup) (hLen : ps.length = qs.length)
    (hq : qs[i]? = some q) (hr : ps[i]? = some r) {x : PName} (hx : x ∈ qs) (hxq : x ≠ q) :
    substPName qs ps x ≠ r :=
  fun h => hxq ((substPName_eq_r_iff hNDqs hNDps hLen hq hr hx).mp h)

/-- Away from `q`, the full renaming and the one the local projection uses agree. -/
theorem rename_other (hNDqs : qs.Nodup) (hq : qs[i]? = some q) {x : PName} (hx : x ∈ qs)
    (hxq : x ≠ q) :
    Network.substPName (qs.eraseIdx i) (ps.eraseIdx i) x = substPName qs ps x :=
  (substPName_eraseIdx_eq hNDqs hq hx hxq).symm

/-- Projection commutes with process-name renaming.  If `q = q̄[i]` and
`r = p̄[i]`, projecting `M[q̄ := p̄]` at `r` gives the projection of `M` at `q`
with the *other* names renamed.  The typing supplies what the renaming needs to
be injective on everything it touches (`Θ ⊆ q̄`) and the `Nodup` effect rows
that `projEffect` relies on. -/
theorem proj_substPNames
    (hNDqs : qs.Nodup) (hNDps : ps.Nodup) (hLen : ps.length = qs.length)
    (hq : qs[i]? = some q) (hr : ps[i]? = some r)
    {Θ : PCtx} {Γ : Choreo.TyCtx} {M : Choreo.Choreo} {τ : Choreo.Ty} {ē : List Effect}
    (hT : TypedC F D Θ Γ M τ ē) :
    Θ ⊆ qs.toFinset → (∀ t ∈ Γ, Choreo.TyEffNodup t) → (∀ t ∈ Γ, pnTy t ⊆ qs.toFinset) →
    ∀ P, ProjChoreo F D hWFF hWFD q Γ M P →
      ProjChoreo F D hWFF hWFD r (Γ.map (substPNamesTy qs ps)) (substPNamesChoreo qs ps M)
        (Network.substPNamesProc (qs.eraseIdx i) (ps.eraseIdx i) P) := by
  have hqqs : q ∈ qs := List.mem_of_getElem? hq
  have hself := rename_self hNDqs hNDps hLen hq hr
  induction hT with
  | sub Θ Γ m t t' e1 e2 hm _ _ ih => exact ih
  | com Θ Γ p1 p2 α hp1 hp2 =>
      intro hΘ _ _ P hP
      have hp1q : p1 ∈ qs := List.mem_toFinset.mp (hΘ hp1)
      have hp2q : p2 ∈ qs := List.mem_toFinset.mp (hΘ hp2)
      cases hP with
      | val _ _ _ hv =>
          cases hv with
          | com_send _ _ hpq =>
              simp only [substPNamesChoreo, substPNamesVal, Network.substPNamesProc,
                Network.substPNamesVal, hself, rename_other hNDqs hq hp2q (Ne.symm hpq)]
              exact .val _ _ _ (.com_send _ _ (Ne.symm (rename_ne hNDqs hNDps hLen hq hr hp2q
                (Ne.symm hpq))))
          | com_recv _ _ hpq =>
              simp only [substPNamesChoreo, substPNamesVal, Network.substPNamesProc,
                Network.substPNamesVal, hself, rename_other hNDqs hq hp1q (Ne.symm hpq)]
              exact .val _ _ _ (.com_recv _ _ (Ne.symm (rename_ne hNDqs hNDps hLen hq hr hp1q
                (Ne.symm hpq))))
          | com_bot _ _ _ h1 h2 =>
              simp only [substPNamesChoreo, substPNamesVal, Network.substPNamesProc,
                Network.substPNamesVal]
              exact .val _ _ _ (.com_bot _ _ _
                (Ne.symm (rename_ne hNDqs hNDps hLen hq hr hp1q (Ne.symm h1)))
                (Ne.symm (rename_ne hNDqs hNDps hLen hq hr hp2q (Ne.symm h2))))
  | const Θ Γ c p1 hp1 =>
      intro hΘ _ _ P hP
      have hp1q : p1 ∈ qs := List.mem_toFinset.mp (hΘ hp1)
      cases hP with
      | val _ _ _ hv =>
          cases hv with
          | const_in _ _ =>
              simp only [substPNamesChoreo, substPNamesVal, Network.substPNamesProc,
                Network.substPNamesVal, hself]
              exact .val _ _ _ (.const_in _ _)
          | const_bot _ _ _ hne =>
              simp only [substPNamesChoreo, substPNamesVal, Network.substPNamesProc,
                Network.substPNamesVal]
              exact .val _ _ _ (.const_bot _ _ _
                (Ne.symm (rename_ne hNDqs hNDps hLen hq hr hp1q (Ne.symm hne))))
  | var Θ Γ x t hL hPn =>
      intro hΘ _ hΓpn P hP
      have hL' : (Γ.map (substPNamesTy qs ps))[x]? = some (substPNamesTy qs ps t) := by
        simp [List.getElem?_map, hL]
      have ht : pnTy t ⊆ qs.toFinset := hΓpn t (List.mem_of_getElem? hL)
      cases hP with
      | val _ _ _ hv =>
          cases hv with
          | var_in _ _ hL0 hp =>
              rw [hL] at hL0; cases hL0
              simp only [substPNamesChoreo, substPNamesVal, Network.substPNamesProc,
                Network.substPNamesVal]
              exact .val _ _ _ (.var_in _ _ hL'
                (by rw [Choreo.lem_pnTy_substPNames]; exact (rename_guard hNDqs hNDps hLen hq hr ht).mpr hp))
          | var_bot _ _ hL0 hp =>
              rw [hL] at hL0; cases hL0
              simp only [substPNamesChoreo, substPNamesVal, Network.substPNamesProc,
                Network.substPNamesVal]
              exact .val _ _ _ (.var_bot _ _ hL'
                (by rw [Choreo.lem_pnTy_substPNames]; exact fun h => hp ((rename_guard hNDqs hNDps hLen hq hr ht).mp h)))
  | sel Θ Γ p1 p2 l m t ē hp1 hp2 hm ih =>
      intro hΘ hΓ hΓpn P hP
      have hp1q : p1 ∈ qs := List.mem_toFinset.mp (hΘ hp1)
      have hp2q : p2 ∈ qs := List.mem_toFinset.mp (hΘ hp2)
      cases hP with
      | select_sender _ _ _ _ PM hpq h0 =>
          simp only [substPNamesChoreo, Network.substPNamesProc, hself,
            rename_other hNDqs hq hp2q (Ne.symm hpq)]
          exact .select_sender _ _ _ _ _
            (Ne.symm (rename_ne hNDqs hNDps hLen hq hr hp2q (Ne.symm hpq))) (ih hΘ hΓ hΓpn _ h0)
      | select_receiver _ _ _ _ PM hpq h0 =>
          simp only [substPNamesChoreo, Network.substPNamesProc, Network.substPNamesBrs, hself,
            rename_other hNDqs hq hp1q (Ne.symm hpq)]
          exact .select_receiver _ _ _ _ _
            (Ne.symm (rename_ne hNDqs hNDps hLen hq hr hp1q (Ne.symm hpq))) (ih hΘ hΓ hΓpn _ h0)
      | select_obs =>
          rename_i hpq hpr h0
          simp only [substPNamesChoreo]
          exact .select_obs _ _ _ _ _ _
            (Ne.symm (rename_ne hNDqs hNDps hLen hq hr hp1q (Ne.symm hpq)))
            (Ne.symm (rename_ne hNDqs hNDps hLen hq hr hp2q (Ne.symm hpr))) (ih hΘ hΓ hΓpn _ h0)
  | abs Θ Γ t t' ps' ē body hBody hNd hPn ih =>
      intro hΘ hΓ hΓpn P hP
      have htq : pnTy t ⊆ qs.toFinset := fun x hx =>
        hΘ (hPn (by simp only [pnTy, Finset.mem_union]; tauto))
      have hΘ' := hPn.trans hΘ
      have hΓ' : ∀ x ∈ t :: Γ, Choreo.TyEffNodup x := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exacts [hNd, hΓ x hx]
      have hΓpn' : ∀ x ∈ t :: Γ, pnTy x ⊆ qs.toFinset := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exacts [htq, hΓpn x hx]
      have hbody : pnChoreo (t :: Γ) body ⊆ qs.toFinset :=
        (Choreo.lem_pn_in_pctx hWFF hWFD hBody).1.trans hΘ'
      have hguard : r ∈ pnTy (substPNamesTy qs ps t) ∨
            r ∈ pnChoreo (substPNamesTy qs ps t :: Γ.map (substPNamesTy qs ps))
              (substPNamesChoreo qs ps body) ↔
          q ∈ pnTy t ∨ q ∈ pnChoreo (t :: Γ) body := by
        rw [Choreo.lem_pnTy_substPNames, ← List.map_cons, pnChoreo_substPNames,
          rename_guard hNDqs hNDps hLen hq hr htq, rename_guard hNDqs hNDps hLen hq hr hbody]
      cases hP with
      | val _ _ _ hv =>
          cases hv with
          | lam_in _ _ _ bodyP hp hb =>
              simp only [substPNamesChoreo, substPNamesVal, Network.substPNamesProc,
                Network.substPNamesVal]
              rw [← lem_projTy_substPNames hNDqs hNDps hLen hq hr htq hNd]
              exact .val _ _ _ (.lam_in _ _ _ _ (hguard.mpr hp)
                (by simpa using ih hΘ' hΓ' hΓpn' _ hb))
          | lam_bot _ _ _ bodyP hp hb =>
              simp only [substPNamesChoreo, substPNamesVal, Network.substPNamesProc,
                Network.substPNamesVal]
              exact .val _ _ _ (.lam_bot _ _ _ _ (fun h => hp (hguard.mp h))
                (by simpa using ih hΘ' hΓ' hΓpn' _ hb))
  | app Θ Γ v m t t' ps' ē hv hm ihv ihm =>
      intro hΘ hΓ hΓpn P hP
      have hvq : pnVal Γ v ⊆ qs.toFinset := by
        have := (Choreo.lem_pn_in_pctx hWFF hWFD hv).1; simp only [pnChoreo] at this
        exact this.trans hΘ
      have hmq : pnChoreo Γ m ⊆ qs.toFinset := (Choreo.lem_pn_in_pctx hWFF hWFD hm).1.trans hΘ
      have hguard : r ∈ pnVal (Γ.map (substPNamesTy qs ps)) (substPNamesVal qs ps v) ∨
            r ∈ pnChoreo (Γ.map (substPNamesTy qs ps)) (substPNamesChoreo qs ps m) ↔
          q ∈ pnVal Γ v ∨ q ∈ pnChoreo Γ m := by
        rw [pnVal_substPNames, pnChoreo_substPNames, rename_guard hNDqs hNDps hLen hq hr hvq,
          rename_guard hNDqs hNDps hLen hq hr hmq]
      have hval : ∀ {w}, ProjVal F D hWFF hWFD q Γ v w →
          ProjVal F D hWFF hWFD r (Γ.map (substPNamesTy qs ps)) (substPNamesVal qs ps v)
            (Network.substPNamesVal (qs.eraseIdx i) (ps.eraseIdx i) w) := by
        intro w hw
        have := ihv hΘ hΓ hΓpn _ (.val _ _ _ hw)
        simp only [substPNamesChoreo, Network.substPNamesProc] at this
        cases this with
        | val _ _ _ h => exact h
      cases hP with
      | app_in _ _ _ w P0 hp h1 h2 =>
          simp only [substPNamesChoreo, Network.substPNamesProc]
          exact .app_in _ _ _ _ _ (hguard.mpr hp) (hval h1) (ihm hΘ hΓ hΓpn _ h2)
      | app_bot _ _ _ w P0 hp h1 h2 =>
          simp only [substPNamesChoreo, Network.substPNamesProc, Network.substPNamesVal]
          exact .app_bot _ _ _ _ _ (fun h => hp (hguard.mp h)) (hval h1) (ihm hΘ hΓ hΓpn _ h2)
  | letIn Θ Γ t1 t2 m1 m2 ē hpn1 hm1 hm2 ih1 ih2 =>
      intro hΘ hΓ hΓpn P hP
      have hNd := (Choreo.lem_well_typed_TyEffNodup_EffRowNodup hWFF hWFD hm1 hΓ).1
      have htq : pnTy t1 ⊆ qs.toFinset := hpn1.trans hΘ
      have hΓ' : ∀ x ∈ t1 :: Γ, Choreo.TyEffNodup x := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exacts [hNd, hΓ x hx]
      have hΓpn' : ∀ x ∈ t1 :: Γ, pnTy x ⊆ qs.toFinset := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exacts [htq, hΓpn x hx]
      have hm1q : pnChoreo Γ m1 ⊆ qs.toFinset := (Choreo.lem_pn_in_pctx hWFF hWFD hm1).1.trans hΘ
      have hguard : r ∈ pnTy (substPNamesTy qs ps t1) ∨
            r ∈ pnChoreo (Γ.map (substPNamesTy qs ps)) (substPNamesChoreo qs ps m1) ↔
          q ∈ pnTy t1 ∨ q ∈ pnChoreo Γ m1 := by
        rw [Choreo.lem_pnTy_substPNames, pnChoreo_substPNames,
          rename_guard hNDqs hNDps hLen hq hr htq, rename_guard hNDqs hNDps hLen hq hr hm1q]
      cases hP with
      | letIn_in _ _ _ _ P1 P2 hp h1 h2 =>
          simp only [substPNamesChoreo, Network.substPNamesProc, Network.substPNamesVal]
          rw [← lem_projTy_substPNames hNDqs hNDps hLen hq hr htq hNd]
          exact .letIn_in _ _ _ _ _ _ (hguard.mpr hp) (ih1 hΘ hΓ hΓpn _ h1)
            (by simpa using ih2 hΘ hΓ' hΓpn' _ h2)
      | letIn_obs =>
          rename_i hp h2
          simp only [substPNamesChoreo]
          refine .letIn_obs _ _ _ _ _ (fun h => hp (hguard.mp h)) ?_
          rw [Network.lem_shift_substPNames_comm]
          simpa using ih2 hΘ hΓ' hΓpn' _ h2
  | ite Θ Γ m m1 m2 p1 t ē hp1 hm hm1 hm2 ih ih1 ih2 =>
      intro hΘ hΓ hΓpn P hP
      have hp1q : p1 ∈ qs := List.mem_toFinset.mp (hΘ hp1)
      have hmq : pnChoreo Γ m ⊆ qs.toFinset := (Choreo.lem_pn_in_pctx hWFF hWFD hm).1.trans hΘ
      have hguard : r ∈ pnChoreo (Γ.map (substPNamesTy qs ps)) (substPNamesChoreo qs ps m) ↔
          q ∈ pnChoreo Γ m := by
        rw [pnChoreo_substPNames, rename_guard hNDqs hNDps hLen hq hr hmq]
      cases hP with
      | ite_owner _ _ _ _ PM PM1 PM2 h0 h1 h2 =>
          simp only [substPNamesChoreo, Network.substPNamesProc, hself]
          exact .ite_owner _ _ _ _ _ _ _ (ih hΘ hΓ hΓpn _ h0) (ih1 hΘ hΓ hΓpn _ h1)
            (ih2 hΘ hΓ hΓpn _ h2)
      | ite_obs_in _ _ _ _ PM PM1 PM2 merged hpM _ hpq h0 h1 h2 hMerge =>
          simp only [substPNamesChoreo, Network.substPNamesProc, Network.substPNamesVal,
            Network.substPNamesTy]
          rw [← Network.lem_shift_substPNames_comm]
          exact .ite_obs_in _ _ _ _ _ _ _ _ (hguard.mpr hpM) _
            (Ne.symm (rename_ne hNDqs hNDps hLen hq hr hp1q (Ne.symm hpq)))
            (ih hΘ hΓ hΓpn _ h0) (ih1 hΘ hΓ hΓpn _ h1) (ih2 hΘ hΓ hΓpn _ h2)
            (MergeProc.substPNames _ _ hMerge)
      | ite_obs_out =>
          have hpM : q ∉ pnChoreo Γ m := by assumption
          have hpq : q ≠ p1 := by assumption
          rename_i PM1 PM2 _ _ h1 h2 hMerge
          simp only [substPNamesChoreo]
          exact .ite_obs_out _ _ _ _ _ _ _ (fun h => hpM (hguard.mp h)) _
            (Ne.symm (rename_ne hNDqs hNDps hLen hq hr hp1q (Ne.symm hpq)))
            (ih1 hΘ hΓ hΓpn _ h1) (ih2 hΘ hΓ hΓpn _ h2) (MergeProc.substPNames _ _ hMerge)
  | call Θ Γ f ps1 qs1 t ē body hD hLen1 hNd1 hSub =>
      intro hΘ _ _ P hP
      have hps1 : ∀ x ∈ ps1, x ∈ qs := fun x hx => List.mem_toFinset.mp (hΘ (hSub (List.mem_toFinset.mpr hx)))
      have hfind : (ps1.map (substPName qs ps)).findIdx? (· == r) = ps1.findIdx? (· == q) := by
        rw [List.findIdx?_map]
        apply findIdx?_congr_of_mem
        intro x hx
        apply Bool.eq_iff_iff.mpr
        simp only [Function.comp, beq_iff_eq]
        exact substPName_eq_r_iff hNDqs hNDps hLen hq hr (hps1 x hx)
      cases hP with
      | call_in _ _ _ j hj =>
          have heq : (ps1.eraseIdx j).map (Network.substPName (qs.eraseIdx i) (ps.eraseIdx i))
              = (ps1.map (substPName qs ps)).eraseIdx j := by
            rw [List.eraseIdx_map]
            apply List.map_congr_left
            intro x hx
            exact rename_other hNDqs hq (hps1 x (List.eraseIdx_subset hx))
              (fun hxq => nodup_eraseIdx_findIdx_not_mem hNd1 hj (hxq ▸ hx))
          simp only [substPNamesChoreo, Network.substPNamesProc]
          rw [heq]
          exact .call_in _ _ _ _ (hfind.trans hj)
      | call_bot _ _ _ hj =>
          simp only [substPNamesChoreo, Network.substPNamesProc, Network.substPNamesVal]
          exact .call_bot _ _ _ (hfind.trans hj)
  | raise Θ Γ sig eff v hSig hName hLen' hNd hPs hv ih =>
      intro hΘ hΓ hΓpn P hP
      have heffq : eff.params.toFinset ⊆ qs.toFinset := hPs.trans hΘ
      have hproj := lem_projEffect_substPNames hNDqs hNDps hLen hq hr heffq hNd
      have hvq : pnVal Γ v ⊆ qs.toFinset := by
        have := (Choreo.lem_pn_in_pctx hWFF hWFD hv).1; simp only [pnChoreo] at this
        exact this.trans hΘ
      have hval : ∀ {w}, ProjVal F D hWFF hWFD q Γ v w →
          ProjVal F D hWFF hWFD r (Γ.map (substPNamesTy qs ps)) (substPNamesVal qs ps v)
            (Network.substPNamesVal (qs.eraseIdx i) (ps.eraseIdx i) w) := by
        intro w hw
        have := ih hΘ hΓ hΓpn _ (.val _ _ _ hw)
        simp only [substPNamesChoreo, Network.substPNamesProc] at this
        cases this with
        | val _ _ _ h => exact h
      cases hP with
      | raise_in _ _ e _ w he hw =>
          simp only [substPNamesChoreo, Network.substPNamesProc]
          exact .raise_in _ _ _ _ _ (by rw [hproj, he]; rfl) (hval hw)
      | raise_bot _ _ _ he hp =>
          simp only [substPNamesChoreo, Network.substPNamesProc, Network.substPNamesVal]
          refine .raise_bot _ _ _ (by rw [hproj, he]; rfl) ?_
          rw [pnVal_substPNames, rename_guard hNDqs hNDps hLen hq hr hvq]
          exact hp
  | handle Θ Γ m h t ē qs0 rs sig hSig hName hSigPs hLen0 hNodup hT1 hTk hIn hTkPn hEff hRet hm
      ihEff ihRet ihm =>
      intro hΘ hΓ hΓpn P hP
      have hTH : TypedC F D Θ Γ (.handle m h) t ē :=
        .handle Θ Γ m h t ē qs0 rs sig hSig hName hSigPs hLen0 hNodup hT1 hTk hIn hTkPn hEff hRet hm
      obtain ⟨-, -, -, -, -, -, -, hNdx, hNdr, hNdk, -⟩ := Choreo.lem_inv_handle hWFF hWFD hΓ hTH
      have hpnAll : pnChoreo Γ (.handle m h) ⊆ qs.toFinset :=
        (Choreo.lem_pn_in_pctx hWFF hWFD hTH).1.trans hΘ
      have hΘ1 : pnTy h.contVarTy ⊆ qs.toFinset := hTkPn.trans hΘ
      have heffq : h.eff.params.toFinset ⊆ qs.toFinset := hIn.trans hΘ1
      have hΘm : h.eff.params.toFinset ⊆ qs.toFinset := heffq
      have hHq : pnCHandler Γ h ⊆ qs.toFinset := fun x hx =>
        hpnAll (by simp only [pnChoreo, Finset.mem_union]; exact Or.inr hx)
      cases h with
      | mk eff tx tk be tr br =>
      simp only [Choreo.CHandler.eff, Choreo.CHandler.effVarTy, Choreo.CHandler.contVarTy,
        Choreo.CHandler.retVarTy, Choreo.CHandler.effBody, Choreo.CHandler.retBody]
        at hNdx hNdr hNdk hΘ1 heffq hΘm hEff hRet hm ihEff ihRet ihm hNodup
      have htx : pnTy tx ⊆ qs.toFinset := fun x hx =>
        hHq (by simp only [pnCHandler, Finset.mem_union]
                exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx)))))
      have htk : pnTy tk ⊆ qs.toFinset := fun x hx =>
        hHq (by simp only [pnCHandler, Finset.mem_union]
                exact Or.inl (Or.inl (Or.inl (Or.inr hx))))
      have htr : pnTy tr ⊆ qs.toFinset := fun x hx =>
        hHq (by simp only [pnCHandler, Finset.mem_union]; exact Or.inl (Or.inr hx))
      have hΓE : ∀ x ∈ tk :: tx :: Γ, Choreo.TyEffNodup x := by
        intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hx; exacts [hNdk, hNdx, hΓ x hx]
      have hΓEpn : ∀ x ∈ tk :: tx :: Γ, pnTy x ⊆ qs.toFinset := by
        intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hx; exacts [htk, htx, hΓpn x hx]
      have hΓR : ∀ x ∈ tr :: Γ, Choreo.TyEffNodup x := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exacts [hNdr, hΓ x hx]
      have hΓRpn : ∀ x ∈ tr :: Γ, pnTy x ⊆ qs.toFinset := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exacts [htr, hΓpn x hx]
      have hproj := lem_projEffect_substPNames hNDqs hNDps hLen hq hr heffq hNodup
      have hpsIn : r ∈ (eff.params.map (substPName qs ps)) ↔ q ∈ eff.params := by
        have := rename_guard hNDqs hNDps hLen hq hr heffq
        simpa [List.mem_map, Finset.mem_image] using this
      have hpnGuard : r ∈ pnChoreo (Γ.map (substPNamesTy qs ps)) (substPNamesChoreo qs ps m) ∪
            pnCHandler (Γ.map (substPNamesTy qs ps))
              (substPNamesCHandler qs ps (.mk eff tx tk be tr br)) ↔
          q ∈ pnChoreo Γ m ∪ pnCHandler Γ (.mk eff tx tk be tr br) := by
        rw [pnChoreo_substPNames, pnCHandler_substPNames, ← Finset.image_union,
          rename_guard hNDqs hNDps hLen hq hr (by simpa [pnChoreo] using hpnAll)]
      cases hP with
      | handle_in _ _ _ PM nh hps h0 hh =>
          cases hh with
          | mk _ _ _ _ _ _ _ eff' bodyEff bodyRet hE hBe hBr =>
              simp only [substPNamesChoreo, substPNamesCHandler, Network.substPNamesProc,
                Network.substPNamesHandler]
              rw [← lem_projTy_substPNames hNDqs hNDps hLen hq hr htx hNdx,
                ← lem_projTy_substPNames hNDqs hNDps hLen hq hr htk hNdk,
                ← lem_projTy_substPNames hNDqs hNDps hLen hq hr htr hNdr]
              refine .handle_in _ _ _ _ _ (hpsIn.mpr hps) (ihm hΘm hΓ hΓpn _ h0) ?_
              exact .mk _ _ _ _ _ _ _ _ _ _ (by rw [hproj, hE]; rfl)
                (by simpa using ihEff hΘ1 hΓE hΓEpn _ hBe)
                (by simpa using ihRet hΘ1 hΓR hΓRpn _ hBr)
      | handle_handler _ _ _ fp hps hpm hpn hh =>
          have hpmGuard : r ∈ pnChoreo (Γ.map (substPNamesTy qs ps)) (substPNamesChoreo qs ps m) ↔
              q ∈ pnChoreo Γ m := by
            rw [pnChoreo_substPNames, rename_guard hNDqs hNDps hLen hq hr
              (fun x hx => hpnAll (by simp only [pnChoreo, Finset.mem_union]; exact Or.inl hx))]
          cases hh with
          | mk _ _ _ _ _ _ _ bodyEff bodyRet merged hBe hBr hMerge =>
              simp only [substPNamesChoreo, substPNamesCHandler, Network.substPNamesProc]
              rw [← lem_projTy_substPNames hNDqs hNDps hLen hq hr htk hNdk]
              have hM' := MergeProc.substPNames (qs.eraseIdx i) (ps.eraseIdx i) hMerge
              rw [← Network.lem_shift_substPNames_comm] at hM'
              refine .handle_handler _ _ _ _ (fun h => hps (hpsIn.mp h))
                (fun h => hpm (hpmGuard.mp h)) (hpnGuard.mpr hpn) ?_
              exact .mk _ _ _ _ _ _ _ _ _ _ (by simpa using ihEff hΘ1 hΓE hΓEpn _ hBe)
                (by simpa using ihRet hΘ1 hΓR hΓRpn _ hBr) hM'
      | handle_bot _ _ _ hps hpn =>
          simp only [substPNamesChoreo, Network.substPNamesProc, Network.substPNamesVal]
          exact .handle_bot _ _ _ (fun h => hps (hpsIn.mp h)) (fun h => hpn (hpnGuard.mp h))

end Rename

end Choreff

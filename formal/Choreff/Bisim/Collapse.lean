import Choreff.Bisim.Tighten
import Choreff.Prophecy.ProjSubst

/-!
# Collapse: a view prophecies its retightening

`proj_retight`: if `M` projects to `P` at `p`, then its tight view `retight p Γ M`
projects to some `P'` with `P ⇝* P'` (`RedStarAt`).  This is what replaces ghost
contexts: a `let` whose annotation mentions `p` only as slack projects to
`(λx. P₂) ⊥`; the retightened `let` projects to `P₂` with `x` collapsed, and the
network gets there by a β and the collapses of `proj_choreo_subst_red`.

Handler-free choreographies only (`NoHandle`): the early-`return` counterexample
needs a new rule for handlers anyway.
-/

namespace Choreff.Choreo

-- ─── handler-free choreographies ────────────────────────────────────────────

mutual
  def NoHandleV : Val → Prop
    | .lam _ b => NoHandle b
    | _        => True

  def NoHandle : Choreo → Prop
    | .val v          => NoHandleV v
    | .app v m        => NoHandleV v ∧ NoHandle m
    | .letIn _ m1 m2  => NoHandle m1 ∧ NoHandle m2
    | .ite _ m m1 m2  => NoHandle m ∧ NoHandle m1 ∧ NoHandle m2
    | .select _ _ _ m => NoHandle m
    | .handle _ _     => False
    | .raise _ v      => NoHandleV v
    | .call _ _       => True
end

-- ─── retightening only removes names ────────────────────────────────────────

theorem pnTy_eraseP_sub (p : PName) : ∀ (T : Ty), pnTy (eraseP p T) ⊆ pnTy T
  | .baseat _ _ => Finset.Subset.refl _
  | .arrow t ps e t' => by
      intro x hx
      simp only [eraseP, pnTy, Finset.mem_union, List.mem_toFinset, List.mem_filter,
        List.mem_append, pnEffRow_eraseRow, mem_lostNames] at hx
      simp only [pnTy, Finset.mem_union, List.mem_toFinset]
      rw [pnEffRow_mem_iff']
      simp only [pnEff, List.mem_toFinset]
      rcases hx with ((⟨hx | ⟨e₀, he₀, -, hx⟩, -⟩ | hx) | hx) | ⟨e₀, he₀, -, hx⟩
      · exact Or.inl (Or.inl (Or.inl hx))
      · exact Or.inr ⟨e₀, he₀, hx⟩
      · exact Or.inl (Or.inl (Or.inr hx))
      · exact Or.inl (Or.inr (pnTy_eraseP_sub p t' hx))
      · exact Or.inr ⟨e₀, he₀, hx⟩

/-- Pointwise inclusion of the names of two contexts. -/
def CtxPnSub (Γ' Γ : TyCtx) : Prop := List.Forall₂ (fun a b => pnTy a ⊆ pnTy b) Γ' Γ

theorem CtxPnSub.refl : ∀ (Γ : TyCtx), CtxPnSub Γ Γ
  | [] => .nil
  | _ :: Γ => .cons (Finset.Subset.refl _) (CtxPnSub.refl Γ)

theorem CtxPnSub.lookup : ∀ {Γ' Γ : TyCtx}, CtxPnSub Γ' Γ → ∀ (x : Nat),
    ((Γ'[x]?).elim ∅ pnTy) ⊆ ((Γ[x]?).elim ∅ pnTy)
  | _, _, .nil, _ => by simp
  | _ :: _, _ :: _, .cons h _, 0 => by simpa using h
  | _ :: _, _ :: _, .cons _ hr, x + 1 => by simpa using CtxPnSub.lookup hr x

theorem pnVal_var_eq (Γ : TyCtx) (x : Nat) : pnVal Γ (.var x) = (Γ[x]?).elim ∅ pnTy := by
  simp only [pnVal]; cases Γ[x]? <;> rfl

mutual
  theorem retightV_pn (p : PName) : ∀ {Γ' Γ : TyCtx} (V : Val), CtxPnSub Γ' Γ →
      pnVal Γ' (retightV p Γ' V) ⊆ pnVal Γ V
    | Γ', Γ, .var x, h => by
        simp only [retightV]; rw [pnVal_var_eq, pnVal_var_eq]; exact h.lookup x
    | _, _, .lam t b, h => by
        simp only [retightV, pnVal]
        exact Finset.union_subset_union (Finset.Subset.refl _)
          (retight_pn p b (.cons (Finset.Subset.refl _) h))
    | _, _, .com _ _, _ => Finset.Subset.refl _
    | _, _, .const _ _, _ => Finset.Subset.refl _

  theorem retight_pn (p : PName) : ∀ {Γ' Γ : TyCtx} (M : Choreo), CtxPnSub Γ' Γ →
      pnChoreo Γ' (retight p Γ' M) ⊆ pnChoreo Γ M
    | _, _, .val v, h => by simp only [retight, pnChoreo]; exact retightV_pn p v h
    | _, _, .app v m, h => by
        simp only [retight, pnChoreo]
        exact Finset.union_subset_union (retightV_pn p v h) (retight_pn p m h)
    | Γ', Γ, .letIn t m1 m2, h => by
        simp only [retight]
        split
        · simp only [pnChoreo]
          exact Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _)
            (retight_pn p m1 h)) (retight_pn p m2 (.cons (Finset.Subset.refl _) h))
        · simp only [pnChoreo]
          exact Finset.union_subset_union (Finset.union_subset_union (pnTy_eraseP_sub p t)
            (retight_pn p m1 h)) (retight_pn p m2 (.cons (pnTy_eraseP_sub p t) h))
    | _, _, .ite q m m1 m2, h => by
        simp only [retight, pnChoreo]
        exact Finset.union_subset_union (Finset.union_subset_union (Finset.union_subset_union
          (Finset.Subset.refl _) (retight_pn p m h)) (retight_pn p m1 h)) (retight_pn p m2 h)
    | _, _, .select q r l m, h => by
        simp only [retight, pnChoreo]
        exact Finset.union_subset_union (Finset.Subset.refl _) (retight_pn p m h)
    | _, _, .handle m hd, h => by
        simp only [retight, pnChoreo]
        exact Finset.union_subset_union (retight_pn p m h) (retightH_pn p hd h)
    | _, _, .raise e v, h => by
        simp only [retight, pnChoreo]
        exact Finset.union_subset_union (Finset.Subset.refl _) (retightV_pn p v h)
    | _, _, .call _ _, _ => Finset.Subset.refl _

  theorem retightH_pn (p : PName) : ∀ {Γ' Γ : TyCtx} (hd : CHandler), CtxPnSub Γ' Γ →
      pnCHandler Γ' (retightH p Γ' hd) ⊆ pnCHandler Γ hd
    | _, _, .mk e tx tk be tr br, h => by
        simp only [retightH, pnCHandler]
        have h1 := retight_pn p be (.cons (Finset.Subset.refl (pnTy tk))
          (.cons (Finset.Subset.refl (pnTy tx)) h))
        have h2 := retight_pn p br (.cons (Finset.Subset.refl (pnTy tr)) h)
        intro x hx
        simp only [Finset.mem_union] at hx ⊢
        have a := @h1 x
        have b := @h2 x
        tauto
end

theorem retight_pn_self (p : PName) (Γ : TyCtx) (M : Choreo) :
    pnChoreo Γ (retight p Γ M) ⊆ pnChoreo Γ M := retight_pn p M (CtxPnSub.refl Γ)

-- ─── `x ↦ y` for a fresh `y` is the identity on terms ───────────────────────

mutual
  theorem substVal_var_shift (i : Nat) : ∀ (V : Val),
      substVal i (.var 0) (shiftVal (i + 1) 1 V) = V
    | .var j => by
        simp only [shiftVal]
        by_cases h1 : j < i + 1
        · rw [if_pos h1]
          by_cases h2 : j = i
          · subst h2; simp [substVal, shiftVal]
          · have h3 : j < i := by omega
            simp [substVal, h2, h3]
        · rw [if_neg h1]
          have h2 : j + 1 ≠ i := by omega
          have h3 : ¬ (j + 1 < i) := by omega
          simp [substVal, h2, h3]
    | .lam t b => by
        simp only [shiftVal, substVal]; rw [substChoreo_var_shift (i + 1) b]
    | .com _ _ => rfl
    | .const _ _ => rfl

  theorem substChoreo_var_shift (i : Nat) : ∀ (M : Choreo),
      substChoreo i (.var 0) (shiftChoreo (i + 1) 1 M) = M
    | .val v => by simp only [shiftChoreo, substChoreo]; rw [substVal_var_shift i v]
    | .app v m => by
        simp only [shiftChoreo, substChoreo]
        rw [substVal_var_shift i v, substChoreo_var_shift i m]
    | .letIn t m1 m2 => by
        simp only [shiftChoreo, substChoreo]
        rw [substChoreo_var_shift i m1, substChoreo_var_shift (i + 1) m2]
    | .ite q m m1 m2 => by
        simp only [shiftChoreo, substChoreo]
        rw [substChoreo_var_shift i m, substChoreo_var_shift i m1, substChoreo_var_shift i m2]
    | .select q r l m => by simp only [shiftChoreo, substChoreo]; rw [substChoreo_var_shift i m]
    | .handle m h => by
        simp only [shiftChoreo, substChoreo]
        rw [substChoreo_var_shift i m, substCHandler_var_shift i h]
    | .raise e v => by simp only [shiftChoreo, substChoreo]; rw [substVal_var_shift i v]
    | .call _ _ => rfl

  theorem substCHandler_var_shift (i : Nat) : ∀ (h : CHandler),
      substCHandler i (.var 0) (shiftCHandler (i + 1) 1 h) = h
    | .mk e tx tk be tr br => by
        simp only [shiftCHandler, substCHandler]
        rw [substChoreo_var_shift (i + 2) be, substChoreo_var_shift (i + 1) br]
end

end Choreff.Choreo

namespace Choreff.Network

mutual
  theorem substVal_bot_shift (c : Nat) : ∀ (u : Val),
      substVal c .bot (shiftVal (c + 1) 1 u) = shiftVal c 1 (substVal c .bot u)
    | .var j => by
        simp only [shiftVal]
        by_cases h1 : j < c + 1
        · rw [if_pos h1]
          by_cases h2 : j = c
          · subst h2; simp [substVal, shiftVal]
          · have h3 : j < c := by omega
            simp [substVal, shiftVal, h2, h3]
        · rw [if_neg h1]
          have h2 : j + 1 ≠ c := by omega
          have h3 : ¬ (j + 1 < c) := by omega
          have h4 : j ≠ c := by omega
          have h5 : ¬ (j < c) := by omega
          have h6 : ¬ (j - 1 < c) := by omega
          simp [substVal, shiftVal, h2, h3, h4, h5, h6]
          omega
    | .lam t b => by
        simp only [shiftVal, substVal]; rw [substProc_bot_shift (c + 1) b]
    | .fix t1 t2 b => by
        simp only [shiftVal, substVal]; rw [substProc_bot_shift (c + 2) b]
    | .send _ => rfl
    | .recv _ => rfl
    | .const _ => rfl
    | .bot => rfl

  theorem substProc_bot_shift (c : Nat) : ∀ (P : Proc),
      substProc c .bot (shiftProc (c + 1) 1 P) = shiftProc c 1 (substProc c .bot P)
    | .val u => by simp only [shiftProc, substProc]; rw [substVal_bot_shift c u]
    | .app a b => by
        simp only [shiftProc, substProc]; rw [substProc_bot_shift c a, substProc_bot_shift c b]
    | .ite a b e => by
        simp only [shiftProc, substProc]
        rw [substProc_bot_shift c a, substProc_bot_shift c b, substProc_bot_shift c e]
    | .select _ _ b => by simp only [shiftProc, substProc]; rw [substProc_bot_shift c b]
    | .offer _ brs => by simp only [shiftProc, substProc]; rw [substBrs_bot_shift c brs]
    | .handle b h => by
        simp only [shiftProc, substProc]; rw [substProc_bot_shift c b, substHandler_bot_shift c h]
    | .raise _ b => by simp only [shiftProc, substProc]; rw [substProc_bot_shift c b]
    | .call _ _ => rfl

  theorem substHandler_bot_shift (c : Nat) : ∀ (h : Handler),
      substHandler c .bot (shiftHandler (c + 1) 1 h) = shiftHandler c 1 (substHandler c .bot h)
    | .mk _ _ _ be _ br => by
        simp only [shiftHandler, substHandler]
        rw [substProc_bot_shift (c + 2) be, substProc_bot_shift (c + 1) br]

  theorem substBrs_bot_shift (c : Nat) : ∀ (brs : List (BrLabel × Proc)),
      substBrs c .bot (shiftBrs (c + 1) 1 brs) = shiftBrs c 1 (substBrs c .bot brs)
    | [] => rfl
    | (l, b) :: rest => by
        simp only [shiftBrs, substBrs]; rw [substProc_bot_shift c b, substBrs_bot_shift c rest]
end

end Choreff.Network

namespace Choreff

open Network (Proc WFProcDefs WFEffSigs)
open Choreo (pnTy pnChoreo pnVal retight retightV retightH NoHandle NoHandleV)

section Collapse

variable {F : List Choreo.CEffSig} {Dc : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F Dc}
  {FSig : List Network.EffSig} {D : List Network.ProcDef} {Θn : Network.PCtx}

/-- Offer heads are kept, with branches related by `⇝*`. -/
def OfferSim (FSig : List Network.EffSig) (D : List Network.ProcDef) (Θn : Network.PCtx)
    (P P' : Proc) : Prop :=
  ∀ q bs, P = .offer q bs → ∃ bs', P' = .offer q bs' ∧ BranchSim FSig D Θn bs bs'

theorem OfferSim.same {P P' : Proc} (h : OfferSim FSig D Θn P P') : SameOffer P P' :=
  fun q bs hx => let ⟨bs', h1, h2⟩ := h q bs hx; ⟨bs', h1, h2.map_fst⟩

theorem OfferSim.none {P P' : Proc} (h : ∀ q bs, P ≠ .offer q bs) : OfferSim FSig D Θn P P' :=
  fun q bs hx => absurd hx (h q bs)

/-- `merge_redStar` without a substitution. -/
theorem merge_red (hWFFn : WFEffSigs FSig) (hWFDn : WFProcDefs FSig D)
    {A B C A' B' C' : Proc}
    (hM : MergeProc A B C) (hM' : MergeProc A' B' C')
    (hbotA : A = .val .bot → A' = .val .bot) (hbotB : B = .val .bot → B' = .val .bot)
    (hoA : OfferSim FSig D Θn A A') (hoB : OfferSim FSig D Θn B B') :
    RedStarAt FSig D Θn C C' ∧ OfferSim FSig D Θn C C' := by
  cases hM with
  | merge_bot =>
      rw [hbotA rfl, hbotB rfl] at hM'
      cases hM' with
      | merge_bot => exact ⟨RedStarAt.rfl' _, OfferSim.none (by simp)⟩
  | merge_offer bs1 bs2 q hne1 hne2 hdisj =>
      obtain ⟨bs1', hA', hS1⟩ := hoA q bs1 rfl
      obtain ⟨bs2', hB', hS2⟩ := hoB q bs2 rfl
      subst hA'; subst hB'
      cases hM' with
      | merge_offer _ _ _ hne1' hne2' hdisj' =>
          refine ⟨RedStarAt.offer hWFFn hWFDn q (BranchSim.append hS1 hS2), ?_⟩
          intro q'' bs hx
          simp only [Network.Proc.offer.injEq] at hx
          obtain ⟨rfl, rfl⟩ := hx
          exact ⟨bs1' ++ bs2', rfl, BranchSim.append hS1 hS2⟩

theorem retightH_pn_self (p : PName) (Γ : Choreo.TyCtx) (hd : Choreo.CHandler) :
    Choreo.pnCHandler Γ (retightH p Γ hd) ⊆ Choreo.pnCHandler Γ hd :=
  Choreo.retightH_pn p hd (Choreo.CtxPnSub.refl Γ)

theorem shiftProc_bot_iff {c d : Nat} {P : Proc} :
    Network.shiftProc c d P = .val .bot ↔ P = .val .bot := by
  cases P with
  | val v => cases v <;> simp [Network.shiftProc, Network.shiftVal]
  | _ => simp [Network.shiftProc]

theorem OfferSim.shift (hWFFn : WFEffSigs FSig) (hWFDn : WFProcDefs FSig D) (n : Nat)
    {A B : Proc} (h : OfferSim FSig D Θn A B) :
    OfferSim FSig D Θn (Network.shiftProc n 1 A) (Network.shiftProc n 1 B) := by
  intro q bs hx
  obtain ⟨bs₀, rfl, rfl⟩ := Network.shiftProc_eq_offer_iff.mp hx
  obtain ⟨bs', hB, hS⟩ := h q bs₀ rfl
  exact ⟨Network.shiftBrs n 1 bs', by rw [hB]; rfl, BranchSim.shift hWFFn hWFDn n hS⟩

theorem retight_bot {p : PName} {Γ : Choreo.TyCtx} {M : Choreo.Choreo} {P P' : Proc}
    (hP : ProjChoreo F Dc hWFF hWFD p Γ M P) (hP' : ProjChoreo F Dc hWFF hWFD p Γ (retight p Γ M) P') :
    P = .val .bot → P' = .val .bot := fun h =>
  (lem_proj_bot hP').mpr (fun hm => (lem_proj_bot hP).mp h (Choreo.retight_pn_self p Γ M hm))

mutual

theorem projV_retight (hWFFn : WFEffSigs FSig) (hWFDn : WFProcDefs FSig D) (p : PName) :
    ∀ (V : Choreo.Val) {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} {T : Choreo.Ty} {ē : List Effect}
      {v : Network.Val},
      Choreo.TypedC F Dc Θ Γ (.val V) T ē → (∀ t ∈ Γ, Choreo.TyEffNodup t) →
      ProjVal F Dc hWFF hWFD p Γ V v →
      ∃ v', ProjVal F Dc hWFF hWFD p Γ (retightV p Γ V) v' ∧
        RedStarAt FSig D Θn (.val v) (.val v')
  | .var _, _, _, _, _, v, _, _, hv => ⟨v, hv, RedStarAt.rfl' _⟩
  | .com _ _, _, _, _, _, v, _, _, hv => ⟨v, hv, RedStarAt.rfl' _⟩
  | .const _ _, _, _, _, _, v, _, _, hv => ⟨v, hv, RedStarAt.rfl' _⟩
  | .lam t b, Θ, Γ, T, ē, v, hT, hΓ, hv => by
      obtain ⟨t0, t', ps, ē', rfl, hNd, -, -, hB⟩ := Choreo.lem_inv_lam hT
      have hΓ' : ∀ x ∈ t :: Γ, Choreo.TyEffNodup x := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exacts [hNd, hΓ x hx]
      cases hv with
      | lam_in _ _ _ B hp hb =>
          obtain ⟨B', hB', hr, -⟩ := proj_retight hWFFn hWFDn p b hB hΓ' hb
          by_cases hc : p ∈ pnTy t ∨ p ∈ pnChoreo (t :: Γ) (retight p (t :: Γ) b)
          · exact ⟨_, .lam_in _ t _ B' hc hB', RedStarAt.lam hWFFn hWFDn _ hr⟩
          · refine ⟨_, .lam_bot _ t _ B' hc hB', ?_⟩
            rw [not_or] at hc
            rw [(lem_proj_bot hB').mpr hc.2] at hr
            rw [projTy_bot_of_not_mem hc.1]
            exact RedStarAt.lamCollapse hWFFn hWFDn hr
      | lam_bot _ _ _ B hp hb =>
          obtain ⟨B', hB', -, -⟩ := proj_retight hWFFn hWFDn p b hB hΓ' hb
          have hc : ¬(p ∈ pnTy t ∨ p ∈ pnChoreo (t :: Γ) (retight p (t :: Γ) b)) := fun h =>
            hp (h.imp id (Choreo.retight_pn_self p _ b ·))
          exact ⟨_, .lam_bot _ t _ B' hc hB', RedStarAt.rfl' _⟩

theorem proj_retight (hWFFn : WFEffSigs FSig) (hWFDn : WFProcDefs FSig D) (p : PName) :
    ∀ (M : Choreo.Choreo) {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} {T : Choreo.Ty}
      {ē : List Effect} {P : Proc},
      Choreo.TypedC F Dc Θ Γ M T ē → (∀ t ∈ Γ, Choreo.TyEffNodup t) →
      ProjChoreo F Dc hWFF hWFD p Γ M P →
      ∃ P', ProjChoreo F Dc hWFF hWFD p Γ (retight p Γ M) P' ∧
        RedStarAt FSig D Θn P P' ∧ OfferSim FSig D Θn P P'
  | .val V, Θ, Γ, T, ē, P, hT, hΓ, hP => by
      cases hP with
      | val _ _ v hv =>
          obtain ⟨v', hv', hr⟩ := projV_retight hWFFn hWFDn p V hT hΓ hv
          exact ⟨_, .val _ _ _ hv', hr, OfferSim.none (by simp)⟩
  | .app V m, Θ, Γ, T, ē, P, hT, hΓ, hP => by
      obtain ⟨t, ps, hTV, hTm⟩ := Choreo.lem_inv_app hWFF hWFD hΓ hT
      cases hP with
      | app_in _ _ _ v P0 hpc h1 h2 =>
          obtain ⟨v', hv', rv⟩ := projV_retight hWFFn hWFDn p V hTV hΓ h1
          obtain ⟨Q0, hQ0, r0, -⟩ := proj_retight hWFFn hWFDn p m hTm hΓ h2
          by_cases hc : p ∈ pnVal Γ (retightV p Γ V) ∨ p ∈ pnChoreo Γ (retight p Γ m)
          · refine ⟨_, .app_in _ _ _ _ _ hc hv' hQ0, ?_, OfferSim.none (by simp)⟩
            exact RedStarAt.trans hWFFn hWFDn (RedStarAt.frame hWFFn hWFDn (.appL P0) rv)
              (RedStarAt.frame hWFFn hWFDn (.appR v') r0)
          · refine ⟨_, .app_bot _ _ _ _ _ hc hv' hQ0, ?_, OfferSim.none (by simp)⟩
            rw [not_or] at hc
            rw [(lem_proj_bot_val hv').mpr hc.1] at rv
            rw [(lem_proj_bot hQ0).mpr hc.2] at r0
            exact RedStarAt.appCollapse hWFFn hWFDn rv r0
      | app_bot _ _ _ v P0 hpc h1 h2 =>
          obtain ⟨v', hv', -⟩ := projV_retight hWFFn hWFDn p V hTV hΓ h1
          obtain ⟨Q0, hQ0, -, -⟩ := proj_retight hWFFn hWFDn p m hTm hΓ h2
          have hc : ¬(p ∈ pnVal Γ (retightV p Γ V) ∨ p ∈ pnChoreo Γ (retight p Γ m)) := by
            intro h; apply hpc
            rcases h with h | h
            · exact Or.inl (Choreo.retightV_pn p V (Choreo.CtxPnSub.refl Γ) h)
            · exact Or.inr (Choreo.retight_pn_self p Γ m h)
          exact ⟨_, .app_bot _ _ _ _ _ hc hv' hQ0, RedStarAt.rfl' _, OfferSim.none (by simp)⟩
  | .letIn t m1 m2, Θ, Γ, T, ē, P, hT, hΓ, hP => by
      obtain ⟨ht, hNd, hT1, hT2⟩ := Choreo.lem_inv_letIn hWFF hWFD hΓ hT
      have hΓt : ∀ x ∈ t :: Γ, Choreo.TyEffNodup x := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exacts [hNd, hΓ x hx]
      cases hP with
      | letIn_in _ _ _ _ P1 P2 hpc h1 h2 =>
          obtain ⟨P1', hP1', r1, -⟩ := proj_retight hWFFn hWFDn p m1 hT1 hΓ h1
          simp only [retight]
          split
          · rename_i hin
            obtain ⟨P2', hP2', r2, -⟩ := proj_retight hWFFn hWFDn p m2 hT2 hΓt h2
            refine ⟨_, .letIn_in _ t _ _ _ _ (Or.inr hin) hP1' hP2', ?_, OfferSim.none (by simp)⟩
            exact RedStarAt.trans hWFFn hWFDn
              (RedStarAt.frame hWFFn hWFDn (.appL P1) (RedStarAt.lam hWFFn hWFDn _ r2))
              (RedStarAt.frame hWFFn hWFDn (.appR (.lam _ P2')) r1)
          · rename_i hout
            have hT1r := (Choreo.retight_typed hWFF hWFD p hT1 hΓ (Choreo.CtxSub.refl Γ)).1
            have hA := Choreo.avoid_of_typed hWFF hWFD hT1r hout
            have hEq := Choreo.pnTy_eraseP hA
            have hpE : p ∉ pnTy (Choreo.eraseP p t) := by rw [hEq]; simp
            rw [(lem_proj_bot hP1').mpr hout] at r1
            -- narrowing `x : t` to `x : eraseP p t`, by substituting a fresh variable
            have hVty : Choreo.TypedC F Dc Θ (Choreo.eraseP p t :: Γ) (.val (.var 0)) t [] :=
              .sub _ _ _ _ t [] []
                (.var _ _ 0 _ rfl (by rw [hEq]; exact (Finset.erase_subset _ _).trans ht))
                (Choreo.eraseP_sub hA ht hNd)
                ⟨by simp [Choreo.pnEffRow], List.Subset.refl _, by simp [Choreo.EffRowNodup]⟩
            have hVp : ProjVal F Dc hWFF hWFD p (Choreo.eraseP p t :: Γ) (.var 0) .bot :=
              .var_bot _ 0 rfl hpE
            have h2s := ProjChoreo.shift (Γ := Γ) [Choreo.eraseP p t] [t] (M := m2)
              (by simpa using h2)
            simp only [List.length_singleton, List.singleton_append, List.cons_append] at h2s
            obtain ⟨X, hX, -⟩ := proj_choreo_subst_total F Dc hWFF hWFD Θ
              (Choreo.eraseP p t :: Γ) t (.var 0) p hVty .bot hVp [] _ _ (by simpa using h2s)
            have rX := (proj_choreo_subst_red (FSig := FSig) (D := D) (Θ := Θn) F Dc hWFF hWFD
              hWFFn hWFDn Θ (Choreo.eraseP p t :: Γ) t (.var 0) p hVty .bot hVp [] _ _
              (by simpa using h2s) X hX).1
            simp only [List.length_nil, List.nil_append] at hX rX
            rw [Choreo.substChoreo_var_shift 0 m2] at hX
            -- the body is typed under the narrowed context
            have hT2w := Choreo.lem_weakening_general F Dc Θ Γ [Choreo.eraseP p t] [t] m2 T ē
              (by simpa using hT2)
            simp only [List.length_singleton, List.singleton_append, List.cons_append] at hT2w
            have hT2E := Choreo.lem_varSub_choreo F Dc hWFF hWFD Θ Θ _ _ _ _ _ _ hT2w hVty
            rw [Choreo.substChoreo_var_shift 0 m2] at hT2E
            have hΓE : ∀ x ∈ Choreo.eraseP p t :: Γ, Choreo.TyEffNodup x := by
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              exacts [Choreo.eraseP_nodup hNd, hΓ x hx]
            obtain ⟨P2'', hP2'', r2, -⟩ := proj_retight hWFFn hWFDn p m2 hT2E hΓE hX
            obtain ⟨Y, rfl⟩ := lem_proj_shift_recover hP2'' hpE
            refine ⟨Y, .letIn_obs _ _ _ _ Y (by rw [not_or]; exact ⟨hpE, hout⟩) hP2'', ?_,
              OfferSim.none (by simp)⟩
            refine RedStarAt.trans hWFFn hWFDn
              (RedStarAt.frame hWFFn hWFDn (.appR (.lam _ P2)) r1)
              (RedStarAt.trans hWFFn hWFDn (RedStarAt.beta _ P2 .bot) ?_)
            refine RedStarAt.unshiftBot hWFDn ?_
            rw [← Network.substProc_bot_shift 0 P2]
            exact RedStarAt.trans hWFFn hWFDn rX r2
      | letIn_obs _ _ _ _ P2 hpc h2 =>
          have hout : p ∉ pnChoreo Γ (retight p Γ m1) := fun h =>
            hpc (Or.inr (Choreo.retight_pn_self p Γ m1 h))
          rw [not_or] at hpc
          simp only [retight]
          rw [if_neg hout, Choreo.eraseP_of_not_mem hpc.1]
          obtain ⟨P2', hP2', r2, o2⟩ := proj_retight hWFFn hWFDn p m2 hT2 hΓt h2
          obtain ⟨Y, rfl⟩ := lem_proj_shift_recover hP2' hpc.1
          refine ⟨Y, .letIn_obs _ _ _ _ Y (by rw [not_or]; exact ⟨hpc.1, hout⟩) hP2',
            RedStarAt.unshiftBot hWFDn r2, ?_⟩
          intro q bs hx
          subst hx
          obtain ⟨bs'', hQeq, hSim⟩ := o2 q (Network.shiftBrs 0 1 bs) (by simp [Network.shiftProc])
          obtain ⟨bs0, rfl, rfl⟩ := Network.shiftProc_eq_offer_iff.mp hQeq
          exact ⟨bs0, rfl, BranchSim.unshiftBot hWFDn hSim⟩
  | .ite q m m1 m2, Θ, Γ, T, ē, P, hT, hΓ, hP => by
      obtain ⟨-, hTm, hT1, hT2⟩ := Choreo.lem_inv_ite hT
      cases hP with
      | ite_owner _ _ _ _ PM PM1 PM2 h0 h1 h2 =>
          obtain ⟨Q0, hQ0, r0, -⟩ := proj_retight hWFFn hWFDn p m hTm hΓ h0
          obtain ⟨Q1, hQ1, r1, -⟩ := proj_retight hWFFn hWFDn p m1 hT1 hΓ h1
          obtain ⟨Q2, hQ2, r2, -⟩ := proj_retight hWFFn hWFDn p m2 hT2 hΓ h2
          refine ⟨_, .ite_owner _ _ _ _ _ _ _ hQ0 hQ1 hQ2, ?_, OfferSim.none (by simp)⟩
          exact RedStarAt.trans hWFFn hWFDn (RedStarAt.frame hWFFn hWFDn (.ite PM1 PM2) r0)
            (RedStarAt.trans hWFFn hWFDn (RedStarAt.iteThen hWFFn hWFDn Q0 PM2 r1)
              (RedStarAt.iteElse hWFFn hWFDn Q0 Q1 r2))
      | ite_obs_in _ _ _ _ PM PM1 PM2 merged hpM _ hpq h0 h1 h2 hMerge =>
          obtain ⟨Q0, hQ0, r0, -⟩ := proj_retight hWFFn hWFDn p m hTm hΓ h0
          obtain ⟨Q1, hQ1, -, o1⟩ := proj_retight hWFFn hWFDn p m1 hT1 hΓ h1
          obtain ⟨Q2, hQ2, -, o2⟩ := proj_retight hWFFn hWFDn p m2 hT2 hΓ h2
          obtain ⟨merged', hMerge', -, -⟩ := MergeProc.subst_lift hMerge
            (retight_bot h1 hQ1) (retight_bot h2 hQ2) o1.same o2.same
          obtain ⟨rM, -⟩ := merge_red hWFFn hWFDn hMerge hMerge'
            (retight_bot h1 hQ1) (retight_bot h2 hQ2) o1 o2
          by_cases hc : p ∈ pnChoreo Γ (retight p Γ m)
          · refine ⟨_, .ite_obs_in _ _ _ _ _ _ _ _ hc q hpq hQ0 hQ1 hQ2 hMerge', ?_,
              OfferSim.none (by simp)⟩
            exact RedStarAt.trans hWFFn hWFDn
              (RedStarAt.frame hWFFn hWFDn (.appL PM) (RedStarAt.lamBotShift hWFFn hWFDn rM))
              (RedStarAt.frame hWFFn hWFDn (.appR (.lam .bot (Network.shiftProc 0 1 merged'))) r0)
          · refine ⟨_, .ite_obs_out _ _ _ _ _ _ _ hc q hpq hQ1 hQ2 hMerge', ?_,
              OfferSim.none (by simp)⟩
            rw [(lem_proj_bot hQ0).mpr hc] at r0
            exact RedStarAt.lamappCollapseShift hWFFn hWFDn r0 rM
      | ite_obs_out _ _ _ _ PM1 PM2 merged hpM _ hpq h1 h2 hMerge =>
          obtain ⟨Q1, hQ1, -, o1⟩ := proj_retight hWFFn hWFDn p m1 hT1 hΓ h1
          obtain ⟨Q2, hQ2, -, o2⟩ := proj_retight hWFFn hWFDn p m2 hT2 hΓ h2
          obtain ⟨merged', hMerge', -, -⟩ := MergeProc.subst_lift hMerge
            (retight_bot h1 hQ1) (retight_bot h2 hQ2) o1.same o2.same
          obtain ⟨rM, oM⟩ := merge_red hWFFn hWFDn hMerge hMerge'
            (retight_bot h1 hQ1) (retight_bot h2 hQ2) o1 o2
          have hc : p ∉ pnChoreo Γ (retight p Γ m) := fun h => hpM (Choreo.retight_pn_self p Γ m h)
          exact ⟨_, .ite_obs_out _ _ _ _ _ _ _ hc q hpq hQ1 hQ2 hMerge', rM, oM⟩
  | .select q r l m, Θ, Γ, T, ē, P, hT, hΓ, hP => by
      obtain ⟨-, -, hTm⟩ := Choreo.lem_inv_sel hT
      cases hP with
      | select_sender _ _ _ _ PM hpq h0 =>
          obtain ⟨Q0, hQ0, r0, -⟩ := proj_retight hWFFn hWFDn p m hTm hΓ h0
          exact ⟨_, .select_sender _ _ _ _ _ hpq hQ0, RedStarAt.select hWFFn hWFDn _ _ r0,
            OfferSim.none (by simp)⟩
      | select_receiver _ _ _ _ PM hpq h0 =>
          obtain ⟨Q0, hQ0, r0, -⟩ := proj_retight hWFFn hWFDn p m hTm hΓ h0
          refine ⟨_, .select_receiver _ _ _ _ _ hpq hQ0,
            by simpa using RedStarAt.offerBranch hWFFn hWFDn q [] [] l r0, ?_⟩
          intro q' bs hx
          simp only [Network.Proc.offer.injEq] at hx
          obtain ⟨rfl, rfl⟩ := hx
          exact ⟨[(l, Q0)], rfl, List.Forall₂.cons ⟨rfl, r0⟩ List.Forall₂.nil⟩
      | select_obs _ _ _ _ _ PM hpq hpr h0 =>
          obtain ⟨Q0, hQ0, r0, o0⟩ := proj_retight hWFFn hWFDn p m hTm hΓ h0
          exact ⟨_, .select_obs _ _ _ _ _ _ hpq hpr hQ0, r0, o0⟩
  | .handle m hd, Θ, Γ, T, ē, P, hT, hΓ, hP => by
      obtain ⟨t0, ē0, qs, rs, sig, hSubT, hSubE, hNdTx, hNdTr, hNdTk, hSigMem, hSigName,
        hSigPs, hLen, hNodup, hTxEq, hTkEq, hInP, hTkPn, hEffB, hRetB, hBody⟩ :=
        Choreo.lem_inv_handle hWFF hWFD hΓ hT
      have hΓe : ∀ x ∈ hd.contVarTy :: hd.effVarTy :: Γ, Choreo.TyEffNodup x := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hNdTk
        rcases List.mem_cons.mp hx with rfl | hx
        exacts [hNdTx, hΓ x hx]
      have hΓr : ∀ x ∈ hd.retVarTy :: Γ, Choreo.TyEffNodup x := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        exacts [hNdTr, hΓ x hx]
      cases hP with
      | handle_in _ _ _ PM nh hps hM hh =>
          cases hh with
          | mk _ eff tx tk tr eb rb eff' bodyEff bodyRet hE hEb hRb =>
              obtain ⟨PM', hPM', rM, -⟩ := proj_retight hWFFn hWFDn p m hBody hΓ hM
              obtain ⟨bE', hbE', rE, -⟩ :=
                proj_retight hWFFn hWFDn p eb hEffB hΓe hEb
              obtain ⟨bR', hbR', rR, -⟩ :=
                proj_retight hWFFn hWFDn p rb hRetB hΓr hRb
              refine ⟨_, .handle_in _ _ _ _ _ hps hPM' (.mk _ eff tx tk tr _ _ eff' bE' bR'
                hE hbE' hbR'), ?_, OfferSim.none (by simp)⟩
              refine RedStarAt.trans hWFFn hWFDn
                (RedStarAt.frame hWFFn hWFDn (.handle _) rM) ?_
              exact RedStarAt.trans hWFFn hWFDn
                (RedStarAt.handleEff hWFFn hWFDn PM' eff' (projTy tx p) (projTy tk p)
                  (projTy tr p) bodyRet rE)
                (RedStarAt.handleRet hWFFn hWFDn PM' eff' (projTy tx p) (projTy tk p)
                  (projTy tr p) bE' rR)
      | handle_handler _ _ _ PM fixProc hps hpn hM hh =>
          cases hh with
          | mk _ eff tx tk tr eb rb bodyEff bodyRet merged hEb hRb hMerge =>
              obtain ⟨PM', hPM', rM, -⟩ := proj_retight hWFFn hWFDn p m hBody hΓ hM
              obtain ⟨bE', hbE', rE, oE⟩ := proj_retight hWFFn hWFDn p eb hEffB hΓe hEb
              obtain ⟨bR', hbR', rR, oR⟩ := proj_retight hWFFn hWFDn p rb hRetB hΓr hRb
              have hbotE : Network.shiftProc 2 1 bodyEff = .val .bot →
                  Network.shiftProc 2 1 bE' = .val .bot := by
                intro hx
                rw [shiftProc_bot_iff] at hx ⊢
                exact retight_bot hEb hbE' hx
              have hbotR : Network.shiftProc 0 1 (Network.shiftProc 1 1 bodyRet) = .val .bot →
                  Network.shiftProc 0 1 (Network.shiftProc 1 1 bR') = .val .bot := by
                intro hx
                rw [shiftProc_bot_iff, shiftProc_bot_iff] at hx ⊢
                exact retight_bot hRb hbR' hx
              have oE2 := OfferSim.shift hWFFn hWFDn 2 oE
              have oR2 := OfferSim.shift hWFFn hWFDn 0 (OfferSim.shift hWFFn hWFDn 1 oR)
              obtain ⟨merged', hMerge', hbotM, -⟩ :=
                MergeProc.subst_lift hMerge hbotE hbotR oE2.same oR2.same
              obtain ⟨rMg, -⟩ := merge_red hWFFn hWFDn hMerge hMerge' hbotE hbotR oE2 oR2
              -- the chain inside the `fix` value, then the two application frames
              have rFix := RedStarAt.fix hWFFn hWFDn (projTy tk p) (projTy tr p)
                (RedStarAt.frame hWFFn hWFDn
                  (.appL (.val (.lam (projTy tx p) ((Proc.val (.var 2)).app (Proc.val .bot)))))
                  (RedStarAt.lam hWFFn hWFDn (projTy tk p) rMg))
              have rTop := RedStarAt.trans hWFFn hWFDn
                (RedStarAt.frame hWFFn hWFDn (.appL PM) rFix)
                (RedStarAt.frame hWFFn hWFDn
                  (.appR (.fix (projTy tk p) (projTy tr p)
                    ((Proc.val (.lam (projTy tk p) merged')).app
                      (Proc.val (.lam (projTy tx p) ((Proc.val (.var 2)).app (Proc.val .bot)))))))
                  rM)
              by_cases hc : p ∈ pnChoreo Γ (retight p Γ m) ∪
                  Choreo.pnCHandler Γ (retightH p Γ (.mk eff tx tk eb tr rb))
              · exact ⟨_, .handle_handler _ _ _ _ _ hps hc hPM'
                  (.mk _ eff tx tk tr _ _ bE' bR' merged' hbE' hbR' hMerge'),
                  rTop, OfferSim.none (by simp)⟩
              · -- `p` leaves the term: everything collapses to `⊥`
                simp only [Finset.mem_union, not_or] at hc
                have hPMbot : PM' = .val .bot := (lem_proj_bot hPM').mpr hc.1
                have hEbot : bE' = .val .bot := by
                  refine (lem_proj_bot hbE').mpr (fun hx => hc.2 ?_)
                  simp only [retightH, Choreo.pnCHandler, Finset.mem_union]
                  exact Or.inl (Or.inl (Or.inr hx))
                have hRbot : bR' = .val .bot := by
                  refine (lem_proj_bot hbR').mpr (fun hx => hc.2 ?_)
                  simp only [retightH, Choreo.pnCHandler, Finset.mem_union]
                  exact Or.inr hx
                have hmbot : merged' = .val .bot := by
                  rw [hEbot, hRbot] at hMerge'
                  cases hMerge' with
                  | merge_bot => rfl
                have htk : projTy tk p = .bot := projTy_bot_of_not_mem (fun hx => hc.2 (by
                  simp only [retightH, Choreo.pnCHandler, Finset.mem_union]
                  exact Or.inl (Or.inl (Or.inl (Or.inr hx)))))
                have htx : projTy tx p = .bot := projTy_bot_of_not_mem (fun hx => hc.2 (by
                  simp only [retightH, Choreo.pnCHandler, Finset.mem_union]
                  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))))
                have htr : projTy tr p = .bot := projTy_bot_of_not_mem (fun hx => hc.2 (by
                  simp only [retightH, Choreo.pnCHandler, Finset.mem_union]
                  exact Or.inl (Or.inr hx)))
                refine ⟨_, .handle_bot _ _ _ hps (by
                  simp only [Finset.mem_union, not_or]; exact hc), ?_, OfferSim.none (by simp)⟩
                refine RedStarAt.trans hWFFn hWFDn rTop ?_
                rw [hPMbot, hmbot, htk, htx, htr]
                exact RedStarAt.fixBotCollapse hWFFn hWFDn
      | handle_bot _ _ _ hps hpn =>
          have hc : p ∉ pnChoreo Γ (retight p Γ m) ∪ Choreo.pnCHandler Γ (retightH p Γ hd) := by
            intro hx
            refine hpn ?_
            simp only [Finset.mem_union] at hx ⊢
            rcases hx with hx | hx
            · exact Or.inl (Choreo.retight_pn_self p Γ m hx)
            · exact Or.inr (retightH_pn_self p Γ hd hx)
          exact ⟨_, .handle_bot _ _ _ (by cases hd; exact hps) (by
            simp only [Finset.mem_union, not_or] at hc ⊢; exact hc),
            RedStarAt.rfl' _, OfferSim.none (by simp)⟩
  | .raise e V, Θ, Γ, T, ē, P, hT, hΓ, hP => by
      obtain ⟨sig, -, -, -, -, -, -, hV, -⟩ := Choreo.lem_inv_raise F Dc hWFF _ _ _ _ _ _ hT
      cases hP with
      | raise_in _ _ e' _ v hE hv =>
          obtain ⟨v', hv', rv⟩ := projV_retight hWFFn hWFDn p V hV hΓ hv
          exact ⟨_, .raise_in _ _ _ _ _ hE hv', RedStarAt.frame hWFFn hWFDn (.raise _) rv,
            OfferSim.none (by simp)⟩
      | raise_bot _ _ _ hE hpc =>
          have hc : p ∉ pnVal Γ (retightV p Γ V) := fun h =>
            hpc (Choreo.retightV_pn p V (Choreo.CtxPnSub.refl Γ) h)
          exact ⟨_, .raise_bot _ _ _ hE hc, RedStarAt.rfl' _, OfferSim.none (by simp)⟩
  | .call f ps, _, _, _, _, P, _, _, hP => ⟨P, hP, RedStarAt.rfl' _, fun q bs hx => by
      cases hP <;> simp at hx⟩

end

end Collapse

end Choreff

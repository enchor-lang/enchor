import Choreff.Choreo.NextStep
import Choreff.Projection.Completeness.Redex
import Choreff.Prophecy.Par.Internal

/-!
# Decomposition lemmas for the bisimulation

Shared decompositions (`decomp_shared`), redex labels (`redex_label`), offer partners and select positions.
-/

namespace Choreff

open Choreo (ChoreoRed pnCExp pnVal pnTy EvalCtx AnsCtx TypedC Steppable SpineTight)
open Choreo (CExp)
open Network (Exp Ty TypedN ProcDef)
open Prophecy (ProphecyProcRedStar)

namespace Choreo

-- Participants that occur *syntactically*, ignoring type annotations.
mutual
  def pnCoreV : Val → Finset PName
    | .var _      => ∅
    | .lam _ b    => pnCore b
    | .com p q    => {p, q}
    | .const _ p  => {p}

  def pnCore : CExp → Finset PName
    | .val v           => pnCoreV v
    | .app v m         => pnCoreV v ∪ pnCore m
    | .letIn _ M₁ M₂   => pnCore M₁ ∪ pnCore M₂
    | .ite p m M₁ M₂   => {p} ∪ pnCore m ∪ pnCore M₁ ∪ pnCore M₂
    | .select p q _ m  => {p, q} ∪ pnCore m
    | .handle m H      => pnCore m ∪ pnCoreH H
    | .raise eff v     => pnEff eff ∪ pnCoreV v
    | .call _ ps       => ps.toFinset

  def pnCoreH : CHandler → Finset PName
    | .mk eff _ _ be _ br => pnEff eff ∪ pnCore be ∪ pnCore br
end

mutual
  theorem pnCoreV_sub : ∀ (V : Val) (Γ : TyCtx), pnCoreV V ⊆ pnVal Γ V
    | .var _, _ => by simp [pnCoreV]
    | .lam t b, Γ => by
        simp only [pnCoreV, pnVal]
        exact fun x hx => Finset.mem_union_right _ (pnCore_sub b (t :: Γ) hx)
    | .com _ _, _ => by simp [pnCoreV, pnVal]
    | .const _ _, _ => by simp [pnCoreV, pnVal]

  theorem pnCore_sub : ∀ (M : CExp) (Γ : TyCtx), pnCore M ⊆ pnCExp Γ M
    | .val v, Γ => by simp only [pnCore, pnCExp]; exact pnCoreV_sub v Γ
    | .app v m, Γ => by
        intro x hx
        simp only [pnCore, Finset.mem_union] at hx
        simp only [pnCExp, Finset.mem_union]
        rcases hx with h | h
        exacts [Or.inl (pnCoreV_sub v Γ h), Or.inr (pnCore_sub m Γ h)]
    | .letIn t M₁ M₂, Γ => by
        intro x hx
        simp only [pnCore, Finset.mem_union] at hx
        simp only [pnCExp, Finset.mem_union]
        rcases hx with h | h
        exacts [Or.inl (Or.inr (pnCore_sub M₁ Γ h)), Or.inr (pnCore_sub M₂ (t :: Γ) h)]
    | .ite p m M₁ M₂, Γ => by
        intro x hx
        simp only [pnCore, Finset.mem_union] at hx
        simp only [pnCExp, Finset.mem_union]
        rcases hx with ((h | h) | h) | h
        exacts [Or.inl (Or.inl (Or.inl h)), Or.inl (Or.inl (Or.inr (pnCore_sub m Γ h))),
          Or.inl (Or.inr (pnCore_sub M₁ Γ h)), Or.inr (pnCore_sub M₂ Γ h)]
    | .select p q l m, Γ => by
        intro x hx
        simp only [pnCore, Finset.mem_union] at hx
        simp only [pnCExp, Finset.mem_union]
        rcases hx with h | h
        exacts [Or.inl h, Or.inr (pnCore_sub m Γ h)]
    | .handle m H, Γ => by
        intro x hx
        simp only [pnCore, Finset.mem_union] at hx
        simp only [pnCExp, Finset.mem_union]
        rcases hx with h' | h'
        exacts [Or.inl (pnCore_sub m Γ h'), Or.inr (pnCoreH_sub H Γ h')]
    | .raise eff v, Γ => by
        intro x hx
        simp only [pnCore, Finset.mem_union] at hx
        simp only [pnCExp, Finset.mem_union]
        rcases hx with h | h
        exacts [Or.inl h, Or.inr (pnCoreV_sub v Γ h)]
    | .call f ps, Γ => by simp [pnCore, pnCExp]

  theorem pnCoreH_sub : ∀ (H : CHandler) (Γ : TyCtx), pnCoreH H ⊆ pnCHandler Γ H
    | .mk eff tx tk be tr br, Γ => by
        intro x hx
        simp only [pnCoreH, Finset.mem_union] at hx
        simp only [pnCHandler, Finset.mem_union]
        rcases hx with (h | h) | h
        exacts [Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))),
          Or.inl (Or.inl (Or.inr (pnCore_sub be (tk :: tx :: Γ) h))),
          Or.inr (pnCore_sub br (tr :: Γ) h)]
end

end Choreo

section Core

variable {𝔽 : List Choreo.CEffSig} {𝔻 : List Choreo.CProcDef} {𝔻n : List ProcDef}

-- ─── successors, decompositions, what a redex's projection can do ───────────

/-- After a step, the successor has a projection. -/
theorem proj_succ_exists (hWFF : Choreo.WFEffSigs 𝔽) (hWFD : Choreo.WFProcDefs 𝔽 𝔻) (hDn : IsProjProcDefs 𝔽 𝔻 𝔻n)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : EffSet} {ℰ : Choreo.EvalCtx}
    {n n' : CExp} {a : Choreo.CAction} {r : PName} {P : Exp}
    (hT : Choreo.TypedC 𝔽 𝔻 Θ [] (ℰ.fill n) T ē)
    (hRed : ChoreoRed 𝔽 𝔻 (ℰ.boundVariables ++ []) n a n')
    (hP : ProjCExp 𝔽 𝔻 r [] (ℰ.fill n) P) :
    ∃ P', ProjCExp 𝔽 𝔻 r [] (ℰ.fill n') P' := by
  have hΓ : Choreo.WFTyCtx [] := by simp
  obtain ⟨Θ', T', ē', -, hTm, hbvNd⟩ := Choreo.TypedC.decompose_fill hWFF hWFD hΓ hT
  have hΓ' : Choreo.WFTyCtx (ℰ.boundVariables ++ []) :=
    Choreo.WFTyCtx.append hbvNd Choreo.WFTyCtx.nil
  obtain ⟨Qm, hQm⟩ := proj_evalCtx_hole hWFF hWFD ℰ hΓ hT hP
  obtain ⟨⟨Q', hQ'⟩, hpn⟩ := proj_red_preserves hWFF hWFD hΓ' hDn.2.1 hTm hRed hQm
  exact (proj_evalCtx_congr hWFF hWFD ℰ hΓ hT hP hQ' hpn).1

theorem isVal_of_shift {P : Exp} {c d : Nat} (h : Prophecy.IsVal (Network.shiftExp c d P)) :
    Prophecy.IsVal P := by
  cases P <;> simp [Network.shiftExp, Prophecy.IsVal] at h ⊢

/-- A stack of answering contexts that does not mention `r`, around a value,
projects to a network value: `r` is stuck there. -/
theorem proj_ansStack_isVal (r : PName) : ∀ (𝒜s : List AnsCtx) {Γ : Choreo.TyCtx}
    {V : Choreo.Val} {P : Exp}, AnsCtxsSteppable r Γ 𝒜s →
    ProjCExp 𝔽 𝔻 r Γ (𝒜s.foldr (fun 𝒜 acc => 𝒜.fill acc) (.val V)) P →
    Prophecy.IsVal P
  | [], Γ, V, P, _, hP => by
      cases hP with
      | val => simp [Prophecy.IsVal]
  | 𝒜 :: rest, Γ, V, P, hStp, hP => by
      cases 𝒜 with
      | letA t M =>
          simp only [AnsCtx.fill, List.foldr_cons] at hP
          simp only [AnsCtxsSteppable, AnsCtx.pn, AnsCtx.binders, List.singleton_append,
            Finset.mem_union, not_or] at hStp
          cases hP with
          | letIn_in _ _ _ _ _ _ hp _ _ => exact absurd hp (by simp [hStp.1.1, hStp.1.2])
          | letIn_obs _ _ _ _ _ _ h2 =>
              exact isVal_of_shift (proj_ansStack_isVal r rest hStp.2 h2)
      | selA q q' l =>
          simp only [AnsCtx.fill, List.foldr_cons] at hP
          simp only [AnsCtxsSteppable, AnsCtx.pn, AnsCtx.binders, List.nil_append,
            Finset.mem_insert, Finset.mem_singleton, not_or] at hStp
          cases hP with
          | select_sender _ _ _ _ _ _ h => exact absurd rfl hStp.1.1
          | select_receiver _ _ _ _ _ _ h => exact absurd rfl hStp.1.2
          | select_obs _ _ _ _ _ _ _ _ h => exact proj_ansStack_isVal r rest hStp.2 h

theorem Choreo.Frame.fill_inj {ℱ₁ ℱ₂ : Choreo.Frame} {X Y : CExp}
    (h : ℱ₁.fill X = ℱ₂.fill Y) : ℱ₁ = ℱ₂ ∧ X = Y := by
  cases ℱ₁ <;> cases ℱ₂ <;> simp_all [Choreo.Frame.fill]

theorem Choreo.AnsCtx.fill_inj {𝒜₁ 𝒜₂ : AnsCtx} {X Y : CExp}
    (h : 𝒜₁.fill X = 𝒜₂.fill Y) : 𝒜₁ = 𝒜₂ ∧ X = Y := by
  cases 𝒜₁ <;> cases 𝒜₂ <;> simp_all [AnsCtx.fill]

/-- A frame and an answering context can only meet at a `let`: the frame's hole is
the bound term, the answering context's hole is the body. -/
theorem Choreo.frame_ans_fill {ℱ : Choreo.Frame} {𝒜 : AnsCtx} {X Y : CExp}
    (h : ℱ.fill X = 𝒜.fill Y) : ∃ t, ℱ = .letL t Y ∧ 𝒜 = .letA t X := by
  cases ℱ <;> cases 𝒜 <;> simp only [Choreo.Frame.fill, AnsCtx.fill, reduceCtorEq,
    CExp.letIn.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨_, rfl, rfl⟩

/-- Two steppable decompositions of the same choreography, each of whose redexes
mentions the *other* decomposition's process, sit at the same position or one
inside the other.  The only way two evaluation positions diverge is a `let`
(bound term vs. body), and there the answering context blocks the process whose
redex lies in the bound term. -/
theorem decomp_shared : ∀ (ℰ₁ ℰ₂ : EvalCtx) {Γ : Choreo.TyCtx} {Δ1 Δ2 : CExp}
    {p q : PName}, ℰ₁.fill Δ1 = ℰ₂.fill Δ2 → Steppable p Γ ℰ₁ → Steppable q Γ ℰ₂ →
    q ∈ pnCExp (ℰ₁.boundVariables ++ Γ) Δ1 → p ∈ pnCExp (ℰ₂.boundVariables ++ Γ) Δ2 →
    (ℰ₁ = ℰ₂ ∧ Δ1 = Δ2) ∨ (∃ c : EvalCtx, c ≠ .nil ∧ Δ1 = c.fill Δ2 ∧ ℰ₂ = ℰ₁.comp c) ∨
      (∃ c : EvalCtx, c ≠ .nil ∧ Δ2 = c.fill Δ1 ∧ ℰ₁ = ℰ₂.comp c)
  | .nil, ℰ₂, _, _, _, _, _, hEq, _, _, _, _ => by
      cases ℰ₂ with
      | nil => exact Or.inl ⟨rfl, by simpa [EvalCtx.fill] using hEq⟩
      | frame ℱ rest =>
          exact Or.inr (Or.inl ⟨.frame ℱ rest, by simp, by simpa [EvalCtx.fill] using hEq, rfl⟩)
      | ans 𝒜 rest =>
          exact Or.inr (Or.inl ⟨.ans 𝒜 rest, by simp, by simpa [EvalCtx.fill] using hEq, rfl⟩)
  | .frame ℱ rest, .nil, _, _, _, _, _, hEq, _, _, _, _ =>
      Or.inr (Or.inr ⟨.frame ℱ rest, by simp, by simpa [EvalCtx.fill] using hEq.symm, rfl⟩)
  | .ans 𝒜 rest, .nil, _, _, _, _, _, hEq, _, _, _, _ =>
      Or.inr (Or.inr ⟨.ans 𝒜 rest, by simp, by simpa [EvalCtx.fill] using hEq.symm, rfl⟩)
  | .frame ℱ₁ rest1, .frame ℱ₂ rest2, Γ, Δ1, Δ2, p, q, hEq, hs1, hs2, hq1, hp2 => by
      obtain ⟨rfl, hEq'⟩ := Choreo.Frame.fill_inj (by simpa [EvalCtx.fill] using hEq)
      cases hs1 with | frame _ _ _ hs1 =>
      cases hs2 with | frame _ _ _ hs2 =>
      rcases decomp_shared rest1 rest2 hEq' hs1 hs2
          (by simpa [EvalCtx.boundVariables] using hq1)
          (by simpa [EvalCtx.boundVariables] using hp2) with
        ⟨rfl, rfl⟩ | ⟨c, hc, hf, hcomp⟩ | ⟨c, hc, hf, hcomp⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨c, hc, hf, by simp [EvalCtx.comp, hcomp]⟩)
      · exact Or.inr (Or.inr ⟨c, hc, hf, by simp [EvalCtx.comp, hcomp]⟩)
  | .ans 𝒜₁ rest1, .ans 𝒜₂ rest2, Γ, Δ1, Δ2, p, q, hEq, hs1, hs2, hq1, hp2 => by
      obtain ⟨rfl, hEq'⟩ := Choreo.AnsCtx.fill_inj (by simpa [EvalCtx.fill] using hEq)
      cases hs1 with | ans _ _ _ hb1 hs1 =>
      cases hs2 with | ans _ _ _ hb2 hs2 =>
      have hbv : ∀ (rest : EvalCtx) (Δ : CExp),
          pnCExp ((EvalCtx.ans 𝒜₁ rest).boundVariables ++ Γ) Δ
            = pnCExp (rest.boundVariables ++ (𝒜₁.binders ++ Γ)) Δ := by
        intro rest Δ
        cases 𝒜₁ <;> simp [EvalCtx.boundVariables, AnsCtx.binders]
      rw [hbv rest1 Δ1] at hq1
      rw [hbv rest2 Δ2] at hp2
      rcases decomp_shared rest1 rest2 hEq' hs1 hs2 hq1 hp2 with
        ⟨rfl, rfl⟩ | ⟨c, hc, hf, hcomp⟩ | ⟨c, hc, hf, hcomp⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨c, hc, hf, by simp [EvalCtx.comp, hcomp]⟩)
      · exact Or.inr (Or.inr ⟨c, hc, hf, by simp [EvalCtx.comp, hcomp]⟩)
  | .frame ℱ₁ rest1, .ans 𝒜₂ rest2, Γ, Δ1, Δ2, p, q, hEq, hs1, hs2, hq1, hp2 => by
      exfalso
      obtain ⟨t, rfl, rfl⟩ := Choreo.frame_ans_fill (by simpa [EvalCtx.fill] using hEq)
      cases hs2 with | ans _ _ _ hb2 _ =>
      refine hb2 ?_
      simp only [AnsCtx.pn]
      exact Finset.mem_union_right _ ((Choreo.evalCtx_fill_pn Γ rest1 Δ1).2.2
        (by simpa [EvalCtx.boundVariables] using hq1))
  | .ans 𝒜₁ rest1, .frame ℱ₂ rest2, Γ, Δ1, Δ2, p, q, hEq, hs1, hs2, hq1, hp2 => by
      exfalso
      obtain ⟨t, rfl, rfl⟩ := Choreo.frame_ans_fill (by simpa [EvalCtx.fill] using hEq.symm)
      cases hs1 with | ans _ _ _ hb1 _ =>
      refine hb1 ?_
      simp only [AnsCtx.pn]
      exact Finset.mem_union_right _ ((Choreo.evalCtx_fill_pn Γ rest2 Δ2).2.2
        (by simpa [EvalCtx.boundVariables] using hp2))

-- ─── the partner of an offer really occurs in the choreography ──────────────

/-- The partner of an `offer` in a projection is a participant of the choreography. -/
theorem proj_offer_partner {r : PName} : ∀ {Γ : Choreo.TyCtx} {M : CExp} {P : Exp}
    {q' : PName} {brs : List (BrLabel × Exp)},
    ProjCExp 𝔽 𝔻 r Γ M P → P = .offer q' brs → q' ∈ Choreff.Choreo.pnCore M
  | _, _, _, _, _, .val _ _ _ _, h => by cases h
  | _, _, _, _, _, .app_in _ _ _ _ _ _ _ _, h => by cases h
  | _, _, _, _, _, .app_bot _ _ _ _ _ _ _ _, h => by cases h
  | _, _, _, _, _, .letIn_in _ _ _ _ _ _ _ _ _, h => by cases h
  | _, _, _, q', brs, .letIn_obs _ _ _ _ _ _ h2, h => by
      subst h
      have := proj_offer_partner h2 (q' := q') (brs := Network.shiftBrs 0 1 brs) rfl
      simp only [Choreff.Choreo.pnCore, Finset.mem_union]
      exact Or.inr this
  | _, _, _, _, _, .ite_owner _ _ _ _ _ _ _ _ _ _, h => by cases h
  | _, _, _, _, _, .ite_obs_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, h => by cases h
  | _, _, _, q', _, .ite_obs_out _ _ _ _ _ _ _ _ _ _ h1 _ hMerge, h => by
      subst h
      cases hMerge with
      | merge_offer bs1 bs2 =>
          have := proj_offer_partner h1 (q' := q') (brs := bs1) rfl
          simp only [Choreff.Choreo.pnCore, Finset.mem_union]
          exact Or.inl (Or.inr this)
  | _, _, _, _, _, .select_sender _ _ _ _ _ _ _, h => by cases h
  | _, _, _, _, _, .select_receiver _ _ _ _ _ _ _, h => by
      cases h
      simp [Choreff.Choreo.pnCore]
  | _, _, _, _, _, .select_obs _ _ _ _ _ _ _ _ hM, h => by
      have := proj_offer_partner hM h
      simp only [Choreff.Choreo.pnCore, Finset.mem_union]
      exact Or.inr this
  | _, _, _, _, _, .handle_in _ _ _ _ _ _ _ _, h => by cases h
  | _, _, _, _, _, .handle_handler _ _ _ _ _ _ _ hh, h => by cases hh; cases h
  | _, _, _, _, _, .handle_bot _ _ _ _ _, h => by cases h
  | _, _, _, _, _, .raise_in _ _ _ _ _ _ _, h => by cases h
  | _, _, _, _, _, .raise_bot _ _ _ _ _, h => by cases h
  | _, _, _, _, _, .call_in _ _ _ _ _, h => by cases h
  | _, _, _, _, _, .call_bot _ _ _ _, h => by cases h

-- ─── what a redex's projection can do ───────────────────────────────────────

/-- `r` sees a handler it observes from outside (not a parameter) and has no part in the
handled body: its projection `(fix …) ⊥` may unroll at once, with no choreography step
to match — an *administrative* step. -/
def AdminAt (Γ : Choreo.TyCtx) (r : PName) (Δ : CExp) : Prop :=
  ∃ M H, Δ = .handle M H ∧ r ∉ H.eff.params ∧ r ∉ pnCExp Γ M

theorem ProcRed.handle_silent {A X : Exp} {H : Network.Handler} {a : Network.Action}
    (hR : Network.ProcRed (projCEffSigs 𝔽) 𝔻n (.handle A H) a X) : a = .ε := by
  cases hR <;> rfl

/-- The label of a network step of a projected redex determines the redex.  A silent step
is a `.parts` step at `r`, or an administrative step (`AdminAt`). -/
theorem redex_label {Γ : Choreo.TyCtx} {r : PName} {Δ : CExp} {Q Q₀ : Exp}
    {a : Network.Action}
    (hRedex : RedexAt 𝔽 𝔻 Γ r Δ) (hNotNorm : ¬∃ M, ChoreoRed 𝔽 𝔻 Γ Δ .ε M)
    (hQ : ProjCExp 𝔽 𝔻 r Γ Δ Q)
    (hRed : Network.ProcRed (projCEffSigs 𝔽) 𝔻n Q a Q₀) :
    (∀ q c, a = .send q c → Δ = .app (.com r q) (.val (.const c r))) ∧
    (∀ q c, a = .recv q c → ∃ M₂, Δ = .app (.com q r) M₂ ∧
      ((∃ c', M₂ = .val (.const c' q)) ∨ r ∉ pnCExp Γ M₂)) ∧
    (∀ q l₀, a = .select q l₀ → ∃ m, Δ = .select r q l₀ m) ∧
    (∀ q' l₀, a = .offer q' l₀ → (∃ m, Δ = .select q' r l₀ m) ∨
      (∃ p'' M₀ M₁ M₂, Δ = .ite p'' M₀ M₁ M₂ ∧ r ∉ pnCExp Γ M₀ ∧
        q' ∈ Choreff.Choreo.pnCore Δ) ∨
      (AdminAt Γ r Δ ∧ q' ∈ Choreff.Choreo.pnCore Δ)) ∧
    (a = .ε → (∃ ps Δ', ChoreoRed 𝔽 𝔻 Γ Δ (.parts ps) Δ' ∧ r ∈ ps) ∨ AdminAt Γ r Δ) := by
  -- a handler redex at a parameter: the projection is a `handle`, whose steps are silent
  have handleCase : ∀ {m : CExp} {h : Choreo.CHandler} {ps : Finset PName} {Δ' : CExp},
      Δ = .handle m h → r ∈ h.eff.params → ChoreoRed 𝔽 𝔻 Γ Δ (.parts ps) Δ' → r ∈ ps →
      (∀ q c, a = .send q c → Δ = .app (.com r q) (.val (.const c r))) ∧
      (∀ q c, a = .recv q c → ∃ M₂, Δ = .app (.com q r) M₂ ∧
        ((∃ c', M₂ = .val (.const c' q)) ∨ r ∉ pnCExp Γ M₂)) ∧
      (∀ q l₀, a = .select q l₀ → ∃ m, Δ = .select r q l₀ m) ∧
      (∀ q' l₀, a = .offer q' l₀ → (∃ m, Δ = .select q' r l₀ m) ∨
        (∃ p'' M₀ M₁ M₂, Δ = .ite p'' M₀ M₁ M₂ ∧ r ∉ pnCExp Γ M₀ ∧
          q' ∈ Choreff.Choreo.pnCore Δ) ∨
      (AdminAt Γ r Δ ∧ q' ∈ Choreff.Choreo.pnCore Δ)) ∧
      (a = .ε → (∃ ps Δ', ChoreoRed 𝔽 𝔻 Γ Δ (.parts ps) Δ' ∧ r ∈ ps) ∨ AdminAt Γ r Δ) := by
    intro m h ps Δ' hΔ hpar hR hps
    subst hΔ
    have hsil : a = .ε := by
      cases hQ with
      | handle_in _ _ _ _ _ _ _ _ => exact ProcRed.handle_silent hRed
      | handle_handler _ _ _ _ hn _ _ _ => exact absurd hpar hn
      | handle_bot _ _ _ hn _ => exact absurd hpar hn
    subst hsil
    exact ⟨(by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩),
      fun _ => Or.inl ⟨ps, Δ', hR, hps⟩⟩
  cases hRedex with
  | norm _ Δ' h => exact absurd ⟨Δ', h⟩ hNotNorm
  | step _ Δ' lbl hRedC hp =>
      have hOrig := hRedC
      cases hRedC with
      | com p q c =>
          simp only [pnLbl, Finset.mem_insert, Finset.mem_singleton] at hp
          cases hQ with
          | app_in _ _ _ _ _ _ h1 h2 =>
              cases h1 with
              | com_send _ _ hne =>
                  cases h2 with
                  | val _ _ _ hv =>
                      cases hv with
                      | const_in =>
                          cases hRed
                          exact ⟨(by rintro _ _ ⟨⟩; rfl), (by rintro _ _ ⟨⟩),
                            (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro ⟨⟩)⟩
                      | const_bot _ _ _ hne2 => exact absurd rfl hne2
              | com_recv _ _ hne =>
                  cases h2 with
                  | val _ _ _ hv =>
                      cases hv with
                      | const_in => exact absurd rfl hne
                      | const_bot _ _ _ _ =>
                          cases hRed
                          exact ⟨(by rintro _ _ ⟨⟩),
                            (by rintro _ _ ⟨⟩; exact ⟨_, rfl, Or.inl ⟨_, rfl⟩⟩),
                            (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro ⟨⟩)⟩
              | com_bot _ _ _ hq hr =>
                  rcases hp with rfl | rfl
                  exacts [absurd rfl hq, absurd rfl hr]
          | app_bot _ _ _ _ _ hpn _ _ =>
              exact absurd (by simp only [pnCExp, pnVal,
                Finset.mem_insert, Finset.mem_singleton]; tauto) hpn
      | select p q l₀ m =>
          simp only [pnLbl, Finset.mem_insert, Finset.mem_singleton] at hp
          cases hQ with
          | select_sender _ _ _ _ _ hne h =>
              cases hRed
              exact ⟨(by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩),
                (by rintro _ _ ⟨⟩; exact ⟨_, rfl⟩), (by rintro _ _ ⟨⟩), (by rintro ⟨⟩)⟩
          | select_receiver _ _ _ _ _ hne h =>
              cases hRed with
              | offer _ _ _ _ hmem =>
                  simp only [List.mem_singleton, Prod.mk.injEq] at hmem
                  obtain ⟨rfl, -⟩ := hmem
                  exact ⟨(by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩),
                    (by rintro _ _ ⟨⟩; exact Or.inl ⟨_, rfl⟩), (by rintro ⟨⟩)⟩
          | select_obs _ _ _ _ _ _ hq hr h =>
              rcases hp with rfl | rfl
              exacts [absurd rfl hq, absurd rfl hr]
      | app ty body M' => exact absurd ⟨_, .app ty body M'⟩ hNotNorm
      | commute ℱ 𝒜 m hCond => exact absurd ⟨_, .commute ℱ 𝒜 m hCond⟩ hNotNorm
      | letVal ty V m =>
          have hsil : a = .ε ∧ r ∈ pnVal Γ V := by
            simp only [pnLbl] at hp
            cases hQ with
            | letIn_in _ _ _ _ _ _ _ h1 h2 =>
                cases h1 with
                | val _ _ _ _ => cases hRed; exact ⟨rfl, hp⟩
            | letIn_obs _ _ _ _ _ hpn _ =>
                exact absurd (Or.inr (by simpa [pnCExp] using hp)) hpn
          obtain ⟨rfl, hv⟩ := hsil
          exact ⟨(by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩),
            fun _ => Or.inl ⟨_, _, hOrig, by simpa [pnLbl] using hp⟩⟩
      | ifTrue p mt me =>
          simp only [pnLbl, Finset.mem_singleton] at hp
          subst hp
          have : a = .ε := by
            cases hQ with
            | ite_owner _ _ _ _ _ _ _ h0 _ _ =>
                cases h0 with
                | val _ _ _ hv =>
                    cases hv with
                    | const_in => cases hRed; rfl
                    | const_bot _ _ _ hne => exact absurd rfl hne
            | ite_obs_in _ _ _ _ _ _ _ _ _ _ hne _ _ _ _ => exact absurd rfl hne
            | ite_obs_out _ _ _ _ _ _ _ _ _ hne _ _ _ => exact absurd rfl hne
          subst this
          exact ⟨(by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩),
            fun _ => Or.inl ⟨_, _, hOrig, by simp⟩⟩
      | ifFalse p mt me =>
          simp only [pnLbl, Finset.mem_singleton] at hp
          subst hp
          have : a = .ε := by
            cases hQ with
            | ite_owner _ _ _ _ _ _ _ h0 _ _ =>
                cases h0 with
                | val _ _ _ hv =>
                    cases hv with
                    | const_in => cases hRed; rfl
                    | const_bot _ _ _ hne => exact absurd rfl hne
            | ite_obs_in _ _ _ _ _ _ _ _ _ _ hne _ _ _ _ => exact absurd rfl hne
            | ite_obs_out _ _ _ _ _ _ _ _ _ hne _ _ _ => exact absurd rfl hne
          subst this
          exact ⟨(by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩),
            fun _ => Or.inl ⟨_, _, hOrig, by simp⟩⟩
      | def_ f ps qs t ē body hmem hlen hnd =>
          have : a = .ε := by
            cases hQ with
            | call_in _ _ _ _ _ => cases hRed; rfl
            | call_bot _ _ _ hfind =>
                exact absurd hRed (by intro h; cases h)
          subst this
          exact ⟨(by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩),
            fun _ => Or.inl ⟨_, _, hOrig, by simpa [pnLbl] using hp⟩⟩
      | handle sig ℰ h V _ _ _ =>
          exact handleCase rfl (by simpa [pnLbl] using hp) hOrig hp
      | return_ h V =>
          exact handleCase rfl (by simpa [pnLbl] using hp) hOrig hp
      | retEarly h m _ =>
          have hp' := hp
          simp only [pnLbl, Finset.mem_sdiff, List.mem_toFinset] at hp'
          exact handleCase rfl hp'.1 hOrig hp
  | ite p' m M₁ M₂ hp =>
      simp only [Finset.mem_sdiff, Finset.mem_union] at hp
      have : ∃ q l₀ brs, a = .offer q l₀ ∧ Q = .offer q brs := by
        cases hQ with
        | ite_owner _ _ _ _ _ _ _ h0 h1 h2 =>
            rw [(ProjCExp.eq_bot_iff h0).mpr hp.2] at hRed
            cases hRed
        | ite_obs_in _ _ _ _ _ _ _ _ hpM _ _ _ _ _ _ => exact absurd hpM hp.2
        | ite_obs_out _ _ _ _ _ _ _ _ _ _ _ _ hMerge =>
            cases hMerge with
            | merge_bot => exact absurd hRed (by intro h; cases h)
            | merge_offer _ _ _ _ _ _ => cases hRed; exact ⟨_, _, _, rfl, rfl⟩
      obtain ⟨q, l₀, brs, hoff, hQoff⟩ := this
      subst hoff
      refine ⟨(by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), ?_, (by rintro ⟨⟩)⟩
      rintro q'' l'' ⟨⟩
      exact Or.inr (Or.inl ⟨p', m, M₁, M₂, rfl, hp.2, proj_offer_partner hQ hQoff⟩)
  | handle m H hp =>
      simp only [Finset.mem_sdiff] at hp
      by_cases hpar : r ∈ H.eff.params
      · -- a parameter with no part in the body: `retEarly`
        have hCond : ¬ (H.eff.params.toFinset ⊆ pnCExp Γ m) :=
          fun hs => hp.2 (hs (List.mem_toFinset.mpr hpar))
        exact handleCase rfl hpar (.retEarly H m hCond)
          (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hpar, hp.2⟩)
      · -- an outside observer: its recursive offer moves only on an offer (`fixOffer`)
        -- from a partner in one of the clauses, not matched by this redex
        --
        cases hQ with
        | handle_in _ _ _ _ _ hps _ _ => exact absurd hps hpar
        | handle_bot _ _ _ _ hn =>
            exact absurd (Finset.mem_union.mpr (Or.inr hp.1)) hn
        | handle_handler _ _ _ _ _ _ _ hh =>
            cases hh with
            | mk _ eff tx tk tr eb rb bodyEff bodyRet q brs hEb hRb hMerge =>
            have hAd : AdminAt Γ r (.handle m (.mk eff tx tk eb tr rb)) :=
              ⟨m, _, rfl, hpar, hp.2⟩
            generalize hB : Network.shiftExp 0 1 bodyRet = B at hMerge
            cases hMerge with
            | merge_offer bs1 bs2 q' _ _ _ =>
            cases hRed with
            | fixOffer _ _ l₀ brs body _ =>
                have hq' : q ∈ Choreff.Choreo.pnCore (.handle m (.mk eff tx tk eb tr rb)) := by
                  have := proj_offer_partner hEb rfl
                  simp only [Choreff.Choreo.pnCore, Choreff.Choreo.pnCoreH, Finset.mem_union]
                  tauto
                refine ⟨(by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), ?_, (by rintro ⟨⟩)⟩
                rintro q'' l'' ⟨⟩
                exact Or.inr (Or.inr ⟨hAd, hq'⟩)
  | app_com_recv q M₂ hpm =>
      have : ∃ c, a = .recv q c := by
        cases hQ with
        | app_in _ _ _ _ _ _ h1 h2 =>
            cases h1 with
            | com_send _ _ hne => exact absurd rfl hne
            | com_recv _ _ hne =>
                rw [(ProjCExp.eq_bot_iff h2).mpr hpm] at hRed
                cases hRed; exact ⟨_, rfl⟩
            | com_bot _ _ _ _ hr => exact absurd rfl hr
        | app_bot _ _ _ _ _ hpn _ _ =>
            exact absurd (Or.inl (by simp [pnVal])) hpn
      obtain ⟨c, rfl⟩ := this
      exact ⟨(by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩; exact ⟨M₂, rfl, Or.inr hpm⟩),
        (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro ⟨⟩)⟩

theorem RedexAt.mem_pn {Γ : Choreo.TyCtx} {r : PName} {Δ : CExp}
    (h : RedexAt 𝔽 𝔻 Γ r Δ) (hNotNorm : ¬∃ M, ChoreoRed 𝔽 𝔻 Γ Δ .ε M) :
    r ∈ pnCExp Γ Δ := by
  cases h with
  | norm _ Δ' h => exact absurd ⟨Δ', h⟩ hNotNorm
  | step _ Δ' a hRed hp =>
      cases hRed with
      | com p q c =>
          simp only [pnLbl, Finset.mem_insert, Finset.mem_singleton] at hp
          simp only [pnCExp, pnVal, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton]
          tauto
      | select p q l m =>
          simp only [pnLbl, Finset.mem_insert, Finset.mem_singleton] at hp
          simp only [pnCExp, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          tauto
      | app ty body M' => exact absurd ⟨_, .app ty body M'⟩ hNotNorm
      | commute ℱ 𝒜 m hC => exact absurd ⟨_, .commute ℱ 𝒜 m hC⟩ hNotNorm
      | letVal ty V m => simp only [pnLbl] at hp; simp only [pnCExp, Finset.mem_union]; tauto
      | ifTrue p mt me => simp only [pnLbl, Finset.mem_singleton] at hp; simp [pnCExp, hp]
      | ifFalse p mt me => simp only [pnLbl, Finset.mem_singleton] at hp; simp [pnCExp, hp]
      | def_ f ps qs t ē body _ _ _ => simpa [pnLbl, pnCExp] using hp
      | handle =>
          simp only [pnLbl] at hp
          simp only [pnCExp, Finset.mem_union]
          exact Or.inr (Choreo.pnEff_sub_pnCHandler Γ _ (by simpa [Choreo.pnEff] using hp))
      | return_ =>
          simp only [pnLbl] at hp
          simp only [pnCExp, Finset.mem_union]
          exact Or.inr (Choreo.pnEff_sub_pnCHandler Γ _ (by simpa [Choreo.pnEff] using hp))
      | retEarly h m _ =>
          simp only [pnLbl, Finset.mem_sdiff] at hp
          simp only [pnCExp, Finset.mem_union]
          exact Or.inr (Choreo.pnEff_sub_pnCHandler Γ _ (by simpa [Choreo.pnEff] using hp.1))
  | ite p' m M₁ M₂ hp =>
      simp only [Finset.mem_sdiff, Finset.mem_union] at hp
      simp only [pnCExp, Finset.mem_union]
      tauto
  | handle m H hp =>
      simp only [Finset.mem_sdiff] at hp
      simp only [pnCExp, Finset.mem_union]
      exact Or.inr hp.1
  | app_com_recv q M₂ hp => simp [pnCExp, pnVal]

/-- A filled context that is a value is the empty context. -/
theorem EvalCtx.fill_val {ℰ : EvalCtx} {Δ : CExp} {V : Choreo.Val}
    (h : ℰ.fill Δ = .val V) : ℰ = .nil ∧ Δ = .val V := by
  cases ℰ with
  | nil => exact ⟨rfl, by simpa [EvalCtx.fill] using h⟩
  | frame ℱ rest => cases ℱ <;> simp [EvalCtx.fill, Choreo.Frame.fill] at h
  | ans 𝒜 rest => cases 𝒜 <;> simp [EvalCtx.fill, Choreo.AnsCtx.fill] at h

theorem Choreo.Steppable.comp_right {r : PName} : ∀ (c1 : EvalCtx) {Γ : Choreo.TyCtx}
    {c2 : EvalCtx}, Steppable r Γ (c1.comp c2) → Steppable r (c1.boundVariables ++ Γ) c2
  | .nil, _, _, h => by simpa [EvalCtx.comp, EvalCtx.boundVariables] using h
  | .frame ℱ rest, Γ, c2, h => by
      cases h with
      | frame _ _ _ hs => simpa [EvalCtx.boundVariables] using Choreo.Steppable.comp_right rest hs
  | .ans 𝒜 rest, Γ, c2, h => by
      cases h with
      | ans _ _ _ hb hs =>
          have := Choreo.Steppable.comp_right rest hs
          cases 𝒜 <;> simpa [EvalCtx.boundVariables, Choreo.AnsCtx.binders] using this

/-- The sender's and the receiver's positions for a selection agree: `q`'s redex is
the very `select` that `p` fires. -/
theorem sel_positions_agree {ℰP ℰQ : EvalCtx} {ΔQ M : CExp} {p q : PName} {l l₀ : BrLabel}
    (hEqM : ℰP.fill (.select p q l M) = ℰQ.fill ΔQ)
    (hStpP : Steppable p [] ℰP) (hStpQ : Steppable q [] ℰQ)
    (cs2 : (∃ M₂, ΔQ = .select p q l₀ M₂) ∨
      (∃ p'' M₀ M₁ M₂, ΔQ = .ite p'' M₀ M₁ M₂ ∧
        q ∉ pnCExp (ℰQ.boundVariables ++ []) M₀ ∧ p ∈ Choreff.Choreo.pnCore ΔQ)) :
    ℰP = ℰQ ∧ ΔQ = .select p q l M := by
  have hpinQ : p ∈ pnCExp (ℰQ.boundVariables ++ []) ΔQ := by
    rcases cs2 with ⟨M₂, rfl⟩ | ⟨p'', M₀, M₁, M₂, rfl, -, hcore⟩
    · simp [pnCExp]
    · exact Choreff.Choreo.pnCore_sub _ _ hcore
  rcases decomp_shared ℰP ℰQ hEqM hStpP hStpQ (by simp [pnCExp]) hpinQ with
    ⟨rfl, hΔ⟩ | ⟨cc, hcc, hfill, hcomp⟩ | ⟨cc, hcc, hfill, hcomp⟩
  · exact ⟨rfl, hΔ.symm⟩
  · -- `q`'s redex strictly inside `select p q l •`: `q` is blocked there
    exfalso
    cases cc with
    | nil => exact hcc rfl
    | frame ℱ rest =>
        cases ℱ <;> simp only [EvalCtx.fill, Choreo.Frame.fill, reduceCtorEq] at hfill
    | ans 𝒜 rest =>
        cases 𝒜 <;>
          simp only [EvalCtx.fill, Choreo.AnsCtx.fill, reduceCtorEq,
            CExp.select.injEq] at hfill
        obtain ⟨rfl, rfl, rfl, -⟩ := hfill
        subst hcomp
        cases Choreo.Steppable.comp_right ℰP hStpQ with
        | ans _ _ _ hb _ => exact hb (by simp [Choreo.AnsCtx.pn])
  · -- `p`'s redex strictly inside `q`'s
    exfalso
    rcases cs2 with ⟨M₂, rfl⟩ | ⟨p'', M₀, M₁, M₂, rfl, hnot, -⟩
    · cases cc with
      | nil => exact hcc rfl
      | frame ℱ rest =>
          cases ℱ <;> simp only [EvalCtx.fill, Choreo.Frame.fill, reduceCtorEq] at hfill
      | ans 𝒜 rest =>
          cases 𝒜 <;>
            simp only [EvalCtx.fill, Choreo.AnsCtx.fill, reduceCtorEq,
              CExp.select.injEq] at hfill
          obtain ⟨rfl, rfl, rfl, -⟩ := hfill
          subst hcomp
          cases Choreo.Steppable.comp_right ℰQ hStpP with
          | ans _ _ _ hb _ => exact hb (by simp [Choreo.AnsCtx.pn])
    · cases cc with
      | nil => exact hcc rfl
      | frame ℱ rest =>
          cases ℱ <;>
            simp only [EvalCtx.fill, Choreo.Frame.fill, reduceCtorEq,
              CExp.ite.injEq] at hfill
          obtain ⟨rfl, hm0, rfl, rfl⟩ := hfill
          subst hcomp
          refine hnot ?_
          have hsub := (Choreo.evalCtx_fill_pn (ℰQ.boundVariables ++ []) rest
            (.select p q l M)).2.2
          rw [hm0]
          exact hsub (by simp [pnCExp])
      | ans 𝒜 rest =>
          cases 𝒜 <;>
            simp only [EvalCtx.fill, Choreo.AnsCtx.fill, reduceCtorEq] at hfill

-- ─── the relation ───────────────────────────────────────────────────────────

end Core
end Choreff

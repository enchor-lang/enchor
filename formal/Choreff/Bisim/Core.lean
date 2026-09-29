import Choreff.PnTight
import Choreff.Steps
import Choreff.DF.Determinism
import Choreff.DF.Nodup
import Choreff.Bisim.OfferNe

/-!
# The bisimulation core (pn-tight)

What the weak bisimulation with handlers is built from, now that every typed choreography is
tight (`Choreo.lem_typed_spineTight`): no re-tightening, no official copy of the term, and a
step's successor is the step's own result.

* `GRel` (one term for every process: `N ⇝* ⟦M⟧` pointwise) and its closure lemmas;
* `global_simulation`: a choreography step is matched by `→τ* →μ` of a related network (or,
  for a `.norm` step, by nothing), related at the step's own successor;
* the soundness toolkit, formerly in the handler-free `Soundness.lean`/`GlobalSound.lean`:
  `decomp_shared`, `redex_label`, `proj_offer_partner`, `sel_positions_agree`,
  `g_active`/`g_passive`, …

`GOfficial` keeps its name and shape (typed, spine-tight) so that the soundness proofs read
as before; with pn-tight typing its second half is free (`GOfficial.of_typed`).
-/

namespace Choreff

open Choreo (ChoreoRed pnChoreo pnVal pnTy EvalCtx AnsCtx TypedC Steppable SpineTight)
open Choreo (Choreo)
open Network (Proc Ty TypedN ProcDef)
open Prophecy (ProphecyProcRedStar)

theorem Network.NetStep.lookup_none_iff {FSig : List Network.EffSig} {D : List ProcDef}
    {N N' : Network.Network} {lbl : Network.NLabel} (h : Network.NetStep FSig D N lbl N')
    (r : PName) : N'.lookup r = none ↔ N.lookup r = none := by
  cases h with
  | tau p _ _ _ _ hp _ =>
      by_cases hrp : r = p
      · subst hrp; simp [hp]
      · rw [Finmap.lookup_insert_of_ne _ hrp]
  | com p q _ _ _ _ _ _ _ _ hp hq _ _ =>
      by_cases hrq : r = q
      · subst hrq; simp [hq]
      · rw [Finmap.lookup_insert_of_ne _ hrq]
        by_cases hrp : r = p
        · subst hrp; simp [hp]
        · rw [Finmap.lookup_insert_of_ne _ hrp]
  | select p q _ _ _ _ _ _ _ _ hp hq _ _ =>
      by_cases hrq : r = q
      · subst hrq; simp [hq]
      · rw [Finmap.lookup_insert_of_ne _ hrq]
        by_cases hrp : r = p
        · subst hrp; simp [hp]
        · rw [Finmap.lookup_insert_of_ne _ hrp]

namespace Choreo

-- Participants that occur *syntactically*, ignoring type annotations.
mutual
  def pnCoreV : Val → Finset PName
    | .var _      => ∅
    | .lam _ b    => pnCore b
    | .com p q    => {p, q}
    | .const _ p  => {p}

  def pnCore : Choreo → Finset PName
    | .val v           => pnCoreV v
    | .app v m         => pnCoreV v ∪ pnCore m
    | .letIn _ m1 m2   => pnCore m1 ∪ pnCore m2
    | .ite p m m1 m2   => {p} ∪ pnCore m ∪ pnCore m1 ∪ pnCore m2
    | .select p q _ m  => {p, q} ∪ pnCore m
    | .handle m h      => pnCore m ∪ pnCoreH h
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

  theorem pnCore_sub : ∀ (M : Choreo) (Γ : TyCtx), pnCore M ⊆ pnChoreo Γ M
    | .val v, Γ => by simp only [pnCore, pnChoreo]; exact pnCoreV_sub v Γ
    | .app v m, Γ => by
        intro x hx
        simp only [pnCore, Finset.mem_union] at hx
        simp only [pnChoreo, Finset.mem_union]
        rcases hx with h | h
        exacts [Or.inl (pnCoreV_sub v Γ h), Or.inr (pnCore_sub m Γ h)]
    | .letIn t m1 m2, Γ => by
        intro x hx
        simp only [pnCore, Finset.mem_union] at hx
        simp only [pnChoreo, Finset.mem_union]
        rcases hx with h | h
        exacts [Or.inl (Or.inr (pnCore_sub m1 Γ h)), Or.inr (pnCore_sub m2 (t :: Γ) h)]
    | .ite p m m1 m2, Γ => by
        intro x hx
        simp only [pnCore, Finset.mem_union] at hx
        simp only [pnChoreo, Finset.mem_union]
        rcases hx with ((h | h) | h) | h
        exacts [Or.inl (Or.inl (Or.inl h)), Or.inl (Or.inl (Or.inr (pnCore_sub m Γ h))),
          Or.inl (Or.inr (pnCore_sub m1 Γ h)), Or.inr (pnCore_sub m2 Γ h)]
    | .select p q l m, Γ => by
        intro x hx
        simp only [pnCore, Finset.mem_union] at hx
        simp only [pnChoreo, Finset.mem_union]
        rcases hx with h | h
        exacts [Or.inl h, Or.inr (pnCore_sub m Γ h)]
    | .handle m h, Γ => by
        intro x hx
        simp only [pnCore, Finset.mem_union] at hx
        simp only [pnChoreo, Finset.mem_union]
        rcases hx with h' | h'
        exacts [Or.inl (pnCore_sub m Γ h'), Or.inr (pnCoreH_sub h Γ h')]
    | .raise eff v, Γ => by
        intro x hx
        simp only [pnCore, Finset.mem_union] at hx
        simp only [pnChoreo, Finset.mem_union]
        rcases hx with h | h
        exacts [Or.inl h, Or.inr (pnCoreV_sub v Γ h)]
    | .call f ps, Γ => by simp [pnCore, pnChoreo]

  theorem pnCoreH_sub : ∀ (h : CHandler) (Γ : TyCtx), pnCoreH h ⊆ pnCHandler Γ h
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

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D} {D_n : List ProcDef}

-- ─── successors, decompositions, what a redex's projection can do ───────────

/-- After a step, the successor has a projection. -/
theorem proj_succ_exists (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {ctx : Choreo.EvalCtx}
    {n n' : Choreo} {lbl : Choreo.CLabel} {r : PName} {P : Proc}
    (hT : Choreo.TypedC F D Θ [] (ctx.fill n) T ē)
    (hRed : ChoreoRed F D (ctx.boundVariables ++ []) n lbl n')
    (hP : ProjChoreo F D hWFF hWFD r [] (ctx.fill n) P) :
    ∃ P', ProjChoreo F D hWFF hWFD r [] (ctx.fill n') P' := by
  have hΓ : ∀ t ∈ ([] : Choreo.TyCtx), Choreo.TyEffNodup t := by simp
  obtain ⟨Θ', T', ē', -, hTm, hbvNd⟩ := Choreo.lem_effectsToContexts hWFF hWFD hΓ hT
  have hΓ' : ∀ t ∈ ctx.boundVariables ++ [], Choreo.TyEffNodup t := by
    intro t ht; simp only [List.append_nil] at ht; exact hbvNd t ht
  obtain ⟨Qm, hQm⟩ := proj_evalCtx_hole ctx hΓ hT hP
  obtain ⟨⟨Q', hQ'⟩, hpn⟩ := proj_red_preserves hΓ' hDn.2.1 hTm hRed hQm
  exact (proj_evalCtx_congr ctx hΓ hT hP hQ' hpn).1

theorem isVal_of_shift {P : Proc} {c d : Nat} (h : Prophecy.IsVal (Network.shiftProc c d P)) :
    Prophecy.IsVal P := by
  cases P <;> simp [Network.shiftProc, Prophecy.IsVal] at h ⊢

/-- A stack of answering contexts that does not mention `r`, around a value,
projects to a network value: `r` is stuck there. -/
theorem proj_ansStack_isVal (r : PName) : ∀ (as : List AnsCtx) {Γ : Choreo.TyCtx}
    {v : Choreo.Val} {P : Proc}, AnsCtxsOK r Γ as →
    ProjChoreo F D hWFF hWFD r Γ (as.foldr (fun a acc => a.fill acc) (.val v)) P →
    Prophecy.IsVal P
  | [], Γ, v, P, _, hP => by
      cases hP with
      | val => simp [Prophecy.IsVal]
  | a :: rest, Γ, v, P, hOK, hP => by
      cases a with
      | letA t m =>
          simp only [AnsCtx.fill, List.foldr_cons] at hP
          simp only [AnsCtxsOK, AnsCtx.pn, AnsCtx.binders, List.singleton_append,
            Finset.mem_union, not_or] at hOK
          cases hP with
          | letIn_in _ _ _ _ _ _ hp _ _ => exact absurd hp (by simp [hOK.1.1, hOK.1.2])
          | letIn_obs _ _ _ _ _ _ h2 =>
              exact isVal_of_shift (proj_ansStack_isVal r rest hOK.2 h2)
      | selA q q' l =>
          simp only [AnsCtx.fill, List.foldr_cons] at hP
          simp only [AnsCtxsOK, AnsCtx.pn, AnsCtx.binders, List.nil_append,
            Finset.mem_insert, Finset.mem_singleton, not_or] at hOK
          cases hP with
          | select_sender _ _ _ _ _ _ h => exact absurd rfl hOK.1.1
          | select_receiver _ _ _ _ _ _ h => exact absurd rfl hOK.1.2
          | select_obs _ _ _ _ _ _ _ _ h => exact proj_ansStack_isVal r rest hOK.2 h

theorem Choreo.Frame.fill_inj {f1 f2 : Choreo.Frame} {X Y : Choreo}
    (h : f1.fill X = f2.fill Y) : f1 = f2 ∧ X = Y := by
  cases f1 <;> cases f2 <;> simp_all [Choreo.Frame.fill]

theorem Choreo.AnsCtx.fill_inj {a1 a2 : AnsCtx} {X Y : Choreo}
    (h : a1.fill X = a2.fill Y) : a1 = a2 ∧ X = Y := by
  cases a1 <;> cases a2 <;> simp_all [AnsCtx.fill]

/-- A frame and an answering context can only meet at a `let`: the frame's hole is
the bound term, the answering context's hole is the body. -/
theorem Choreo.frame_ans_fill {f : Choreo.Frame} {a : AnsCtx} {X Y : Choreo}
    (h : f.fill X = a.fill Y) : ∃ t, f = .letL t Y ∧ a = .letA t X := by
  cases f <;> cases a <;> simp only [Choreo.Frame.fill, AnsCtx.fill, reduceCtorEq,
    Choreo.letIn.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨_, rfl, rfl⟩

/-- Two steppable decompositions of the same choreography, each of whose redexes
mentions the *other* decomposition's process, sit at the same position or one
inside the other.  The only way two evaluation positions diverge is a `let`
(bound term vs. body), and there the answering context blocks the process whose
redex lies in the bound term. -/
theorem decomp_shared : ∀ (ctx1 ctx2 : EvalCtx) {Γ : Choreo.TyCtx} {Δ1 Δ2 : Choreo}
    {p q : PName}, ctx1.fill Δ1 = ctx2.fill Δ2 → Steppable p Γ ctx1 → Steppable q Γ ctx2 →
    q ∈ pnChoreo (ctx1.boundVariables ++ Γ) Δ1 → p ∈ pnChoreo (ctx2.boundVariables ++ Γ) Δ2 →
    (ctx1 = ctx2 ∧ Δ1 = Δ2) ∨ (∃ c : EvalCtx, c ≠ .nil ∧ Δ1 = c.fill Δ2 ∧ ctx2 = ctx1.comp c) ∨
      (∃ c : EvalCtx, c ≠ .nil ∧ Δ2 = c.fill Δ1 ∧ ctx1 = ctx2.comp c)
  | .nil, ctx2, _, _, _, _, _, hEq, _, _, _, _ => by
      cases ctx2 with
      | nil => exact Or.inl ⟨rfl, by simpa [EvalCtx.fill] using hEq⟩
      | frame f rest =>
          exact Or.inr (Or.inl ⟨.frame f rest, by simp, by simpa [EvalCtx.fill] using hEq, rfl⟩)
      | ans a rest =>
          exact Or.inr (Or.inl ⟨.ans a rest, by simp, by simpa [EvalCtx.fill] using hEq, rfl⟩)
  | .frame f rest, .nil, _, _, _, _, _, hEq, _, _, _, _ =>
      Or.inr (Or.inr ⟨.frame f rest, by simp, by simpa [EvalCtx.fill] using hEq.symm, rfl⟩)
  | .ans a rest, .nil, _, _, _, _, _, hEq, _, _, _, _ =>
      Or.inr (Or.inr ⟨.ans a rest, by simp, by simpa [EvalCtx.fill] using hEq.symm, rfl⟩)
  | .frame f1 rest1, .frame f2 rest2, Γ, Δ1, Δ2, p, q, hEq, hs1, hs2, hq1, hp2 => by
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
  | .ans a1 rest1, .ans a2 rest2, Γ, Δ1, Δ2, p, q, hEq, hs1, hs2, hq1, hp2 => by
      obtain ⟨rfl, hEq'⟩ := Choreo.AnsCtx.fill_inj (by simpa [EvalCtx.fill] using hEq)
      cases hs1 with | ans _ _ _ hb1 hs1 =>
      cases hs2 with | ans _ _ _ hb2 hs2 =>
      have hbv : ∀ (rest : EvalCtx) (Δ : Choreo),
          pnChoreo ((EvalCtx.ans a1 rest).boundVariables ++ Γ) Δ
            = pnChoreo (rest.boundVariables ++ (a1.binders ++ Γ)) Δ := by
        intro rest Δ
        cases a1 <;> simp [EvalCtx.boundVariables, AnsCtx.binders]
      rw [hbv rest1 Δ1] at hq1
      rw [hbv rest2 Δ2] at hp2
      rcases decomp_shared rest1 rest2 hEq' hs1 hs2 hq1 hp2 with
        ⟨rfl, rfl⟩ | ⟨c, hc, hf, hcomp⟩ | ⟨c, hc, hf, hcomp⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨c, hc, hf, by simp [EvalCtx.comp, hcomp]⟩)
      · exact Or.inr (Or.inr ⟨c, hc, hf, by simp [EvalCtx.comp, hcomp]⟩)
  | .frame f1 rest1, .ans a2 rest2, Γ, Δ1, Δ2, p, q, hEq, hs1, hs2, hq1, hp2 => by
      exfalso
      obtain ⟨t, rfl, rfl⟩ := Choreo.frame_ans_fill (by simpa [EvalCtx.fill] using hEq)
      cases hs2 with | ans _ _ _ hb2 _ =>
      refine hb2 ?_
      simp only [AnsCtx.blk]
      exact (Choreo.evalCtx_fill_pn Γ rest1 Δ1).2.2
        (by simpa [EvalCtx.boundVariables] using hq1)
  | .ans a1 rest1, .frame f2 rest2, Γ, Δ1, Δ2, p, q, hEq, hs1, hs2, hq1, hp2 => by
      exfalso
      obtain ⟨t, rfl, rfl⟩ := Choreo.frame_ans_fill (by simpa [EvalCtx.fill] using hEq.symm)
      cases hs1 with | ans _ _ _ hb1 _ =>
      refine hb1 ?_
      simp only [AnsCtx.blk]
      exact (Choreo.evalCtx_fill_pn Γ rest2 Δ2).2.2
        (by simpa [EvalCtx.boundVariables] using hp2)

-- ─── the partner of an offer really occurs in the choreography ──────────────

/-- The partner of an `offer` in a projection is a participant of the choreography. -/
theorem proj_offer_partner {r : PName} : ∀ {Γ : Choreo.TyCtx} {M : Choreo} {P : Proc}
    {q' : PName} {brs : List (BrLabel × Proc)},
    ProjChoreo F D hWFF hWFD r Γ M P → P = .offer q' brs → q' ∈ Choreff.Choreo.pnCore M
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
to match — an *administrative* step (branch `handler-tight`). -/
def AdminAt (Γ : Choreo.TyCtx) (r : PName) (Δ : Choreo) : Prop :=
  ∃ m H, Δ = .handle m H ∧ r ∉ H.eff.params ∧ r ∉ pnChoreo Γ m

theorem ProcRed.handle_silent {A X : Proc} {h : Network.Handler} {l : Network.PLabel}
    (hR : Network.ProcRed (projCEffSigs F) D_n (.handle A h) l X) : l = .silent := by
  cases hR <;> rfl

/-- The label of a network step of a projected redex determines the redex.  A silent step
is a `.parts` step at `r`, or an administrative step (`AdminAt`). -/
theorem redex_label {Γ : Choreo.TyCtx} {r : PName} {Δ : Choreo} {Q Q₀ : Proc}
    {l : Network.PLabel}
    (hRedex : redexAt F D Γ r Δ) (hNotNorm : ¬∃ M, ChoreoRed F D Γ Δ .norm M)
    (hQ : ProjChoreo F D hWFF hWFD r Γ Δ Q)
    (hRed : Network.ProcRed (projCEffSigs F) D_n Q l Q₀) :
    (∀ q c, l = .sendL q c → Δ = .app (.com r q) (.val (.const c r))) ∧
    (∀ q c, l = .recvL q c → ∃ m2, Δ = .app (.com q r) m2 ∧
      ((∃ c', m2 = .val (.const c' q)) ∨ r ∉ pnChoreo Γ m2)) ∧
    (∀ q l₀, l = .selectL q l₀ → ∃ m, Δ = .select r q l₀ m) ∧
    (∀ q' l₀, l = .offerL q' l₀ → (∃ m, Δ = .select q' r l₀ m) ∨
      (∃ p'' m0 m1 m2, Δ = .ite p'' m0 m1 m2 ∧ r ∉ pnChoreo Γ m0 ∧
        q' ∈ Choreff.Choreo.pnCore Δ) ∨
      (AdminAt Γ r Δ ∧ q' ∈ Choreff.Choreo.pnCore Δ)) ∧
    (l = .silent → (∃ ps Δ', ChoreoRed F D Γ Δ (.parts ps) Δ' ∧ r ∈ ps) ∨ AdminAt Γ r Δ) := by
  -- a handler redex at a parameter: the projection is a `handle`, whose steps are silent
  have handleCase : ∀ {m : Choreo} {h : Choreo.CHandler} {ps : Finset PName} {Δ' : Choreo},
      Δ = .handle m h → r ∈ h.eff.params → ChoreoRed F D Γ Δ (.parts ps) Δ' → r ∈ ps →
      (∀ q c, l = .sendL q c → Δ = .app (.com r q) (.val (.const c r))) ∧
      (∀ q c, l = .recvL q c → ∃ m2, Δ = .app (.com q r) m2 ∧
        ((∃ c', m2 = .val (.const c' q)) ∨ r ∉ pnChoreo Γ m2)) ∧
      (∀ q l₀, l = .selectL q l₀ → ∃ m, Δ = .select r q l₀ m) ∧
      (∀ q' l₀, l = .offerL q' l₀ → (∃ m, Δ = .select q' r l₀ m) ∨
        (∃ p'' m0 m1 m2, Δ = .ite p'' m0 m1 m2 ∧ r ∉ pnChoreo Γ m0 ∧
          q' ∈ Choreff.Choreo.pnCore Δ) ∨
      (AdminAt Γ r Δ ∧ q' ∈ Choreff.Choreo.pnCore Δ)) ∧
      (l = .silent → (∃ ps Δ', ChoreoRed F D Γ Δ (.parts ps) Δ' ∧ r ∈ ps) ∨ AdminAt Γ r Δ) := by
    intro m h ps Δ' hΔ hpar hR hps
    subst hΔ
    have hsil : l = .silent := by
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
              exact absurd (by simp only [pnChoreo, pnVal, Finset.mem_union,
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
      | app ty body m' => exact absurd ⟨_, .app ty body m'⟩ hNotNorm
      | commute f a m hCond => exact absurd ⟨_, .commute f a m hCond⟩ hNotNorm
      | letVal ty v m =>
          have hsil : l = .silent ∧ r ∈ pnVal Γ v := by
            simp only [pnLbl] at hp
            cases hQ with
            | letIn_in _ _ _ _ _ _ _ h1 h2 =>
                cases h1 with
                | val _ _ _ _ => cases hRed; exact ⟨rfl, hp⟩
            | letIn_obs _ _ _ _ _ hpn _ =>
                exact absurd (Or.inr (by simpa [pnChoreo] using hp)) hpn
          obtain ⟨rfl, hv⟩ := hsil
          exact ⟨(by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩),
            fun _ => Or.inl ⟨_, _, hOrig, by simpa [pnLbl] using hp⟩⟩
      | ifTrue p mt me =>
          simp only [pnLbl, Finset.mem_singleton] at hp
          subst hp
          have : l = .silent := by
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
            fun _ => Or.inl ⟨_, _, hOrig, by simpa [pnLbl] using hp⟩⟩
      | ifFalse p mt me =>
          simp only [pnLbl, Finset.mem_singleton] at hp
          subst hp
          have : l = .silent := by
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
            fun _ => Or.inl ⟨_, _, hOrig, by simpa [pnLbl] using hp⟩⟩
      | def_ f ps qs t ē body hmem hlen hnd =>
          have : l = .silent := by
            cases hQ with
            | call_in _ _ _ _ _ => cases hRed; rfl
            | call_bot _ _ _ hfind =>
                exact absurd hRed (by intro h; cases h)
          subst this
          exact ⟨(by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩),
            fun _ => Or.inl ⟨_, _, hOrig, by simpa [pnLbl] using hp⟩⟩
      | handle sig ctx h v _ _ _ =>
          exact handleCase rfl (by simpa [pnLbl] using hp) hOrig hp
      | return_ h v =>
          exact handleCase rfl (by simpa [pnLbl] using hp) hOrig hp
      | retEarly h m _ =>
          have hp' := hp
          simp only [pnLbl, Finset.mem_sdiff, List.mem_toFinset] at hp'
          exact handleCase rfl hp'.1 hOrig hp
  | ite p' m m1 m2 hp =>
      simp only [Finset.mem_sdiff, Finset.mem_union] at hp
      have : ∃ q l₀ brs, l = .offerL q l₀ ∧ Q = .offer q brs := by
        cases hQ with
        | ite_owner _ _ _ _ _ _ _ h0 h1 h2 =>
            rw [(lem_proj_bot h0).mpr hp.2] at hRed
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
      exact Or.inr (Or.inl ⟨p', m, m1, m2, rfl, hp.2, proj_offer_partner hQ hQoff⟩)
  | handle m H hp =>
      simp only [Finset.mem_sdiff] at hp
      by_cases hpar : r ∈ H.eff.params
      · -- a parameter with no part in the body: `retEarly`
        have hCond : ¬ (H.eff.params.toFinset ⊆ pnChoreo Γ m) :=
          fun hs => hp.2 (hs (List.mem_toFinset.mpr hpar))
        exact handleCase rfl hpar (.retEarly H m hCond)
          (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hpar, hp.2⟩)
      · -- an outside observer: its recursive offer moves on its own (`muBot`) or on an
        -- offer (`muOffer`) from a partner in one of the clauses, neither matched by this
        -- redex (branch `handler-muoffer`)
        cases hQ with
        | handle_in _ _ _ _ _ hps _ _ => exact absurd hps hpar
        | handle_bot _ _ _ _ hn =>
            exact absurd (Finset.mem_union.mpr (Or.inr hp.1)) hn
        | handle_handler _ _ _ _ _ _ _ hh =>
            cases hh with
            | mk _ eff tx tk tr eb rb bodyEff bodyRet merged hEb hRb hMerge =>
            have hAd : AdminAt Γ r (.handle m (.mk eff tx tk eb tr rb)) :=
              ⟨m, _, rfl, hpar, hp.2⟩
            cases hRed with
            | muBot _ =>
                exact ⟨(by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩),
                  (by rintro _ _ ⟨⟩), fun _ => Or.inr hAd⟩
            | muOffer _ q' l₀ brs body _ =>
                have hq' : q' ∈ Choreff.Choreo.pnCore (.handle m (.mk eff tx tk eb tr rb)) := by
                  generalize hB : Network.shiftProc 0 1 bodyRet = B at hMerge
                  cases hMerge with
                  | merge_offer bs1 bs2 _ _ _ _ =>
                      have := proj_offer_partner hEb rfl
                      simp only [Choreff.Choreo.pnCore, Choreff.Choreo.pnCoreH, Finset.mem_union]
                      tauto
                refine ⟨(by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), ?_, (by rintro ⟨⟩)⟩
                rintro q'' l'' ⟨⟩
                exact Or.inr (Or.inr ⟨hAd, hq'⟩)
  | app_com_recv q m2 hpm =>
      have : ∃ c, l = .recvL q c := by
        cases hQ with
        | app_in _ _ _ _ _ _ h1 h2 =>
            cases h1 with
            | com_send _ _ hne => exact absurd rfl hne
            | com_recv _ _ hne =>
                rw [(lem_proj_bot h2).mpr hpm] at hRed
                cases hRed; exact ⟨_, rfl⟩
            | com_bot _ _ _ _ hr => exact absurd rfl hr
        | app_bot _ _ _ _ _ hpn _ _ =>
            exact absurd (Or.inl (by simp [pnVal])) hpn
      obtain ⟨c, rfl⟩ := this
      exact ⟨(by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩; exact ⟨m2, rfl, Or.inr hpm⟩),
        (by rintro _ _ ⟨⟩), (by rintro _ _ ⟨⟩), (by rintro ⟨⟩)⟩

theorem redexAt.mem_pn {Γ : Choreo.TyCtx} {r : PName} {Δ : Choreo}
    (h : redexAt F D Γ r Δ) (hNotNorm : ¬∃ M, ChoreoRed F D Γ Δ .norm M) :
    r ∈ pnChoreo Γ Δ := by
  cases h with
  | norm _ Δ' h => exact absurd ⟨Δ', h⟩ hNotNorm
  | step _ Δ' lbl hRed hp =>
      cases hRed with
      | com p q c =>
          simp only [pnLbl, Finset.mem_insert, Finset.mem_singleton] at hp
          simp only [pnChoreo, pnVal, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton]
          tauto
      | select p q l m =>
          simp only [pnLbl, Finset.mem_insert, Finset.mem_singleton] at hp
          simp only [pnChoreo, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          tauto
      | app ty body m' => exact absurd ⟨_, .app ty body m'⟩ hNotNorm
      | commute f a m hC => exact absurd ⟨_, .commute f a m hC⟩ hNotNorm
      | letVal ty v m => simp only [pnLbl] at hp; simp only [pnChoreo, Finset.mem_union]; tauto
      | ifTrue p mt me => simp only [pnLbl, Finset.mem_singleton] at hp; simp [pnChoreo, hp]
      | ifFalse p mt me => simp only [pnLbl, Finset.mem_singleton] at hp; simp [pnChoreo, hp]
      | def_ f ps qs t ē body _ _ _ => simpa [pnLbl, pnChoreo] using hp
      | handle =>
          simp only [pnLbl] at hp
          simp only [pnChoreo, Finset.mem_union]
          exact Or.inr (Choreo.pnEff_sub_pnCHandler Γ _ (by simpa [Choreo.pnEff] using hp))
      | return_ =>
          simp only [pnLbl] at hp
          simp only [pnChoreo, Finset.mem_union]
          exact Or.inr (Choreo.pnEff_sub_pnCHandler Γ _ (by simpa [Choreo.pnEff] using hp))
      | retEarly h m _ =>
          simp only [pnLbl, Finset.mem_sdiff] at hp
          simp only [pnChoreo, Finset.mem_union]
          exact Or.inr (Choreo.pnEff_sub_pnCHandler Γ _ (by simpa [Choreo.pnEff] using hp.1))
  | ite p' m m1 m2 hp =>
      simp only [Finset.mem_sdiff, Finset.mem_union] at hp
      simp only [pnChoreo, Finset.mem_union]
      tauto
  | handle m H hp =>
      simp only [Finset.mem_sdiff] at hp
      simp only [pnChoreo, Finset.mem_union]
      exact Or.inr hp.1
  | app_com_recv q m2 hp => simp [pnChoreo, pnVal]

/-- A filled context that is a value is the empty context. -/
theorem EvalCtx.fill_val {ctx : EvalCtx} {Δ : Choreo} {v : Choreo.Val}
    (h : ctx.fill Δ = .val v) : ctx = .nil ∧ Δ = .val v := by
  cases ctx with
  | nil => exact ⟨rfl, by simpa [EvalCtx.fill] using h⟩
  | frame f rest => cases f <;> simp [EvalCtx.fill, Choreo.Frame.fill] at h
  | ans a rest => cases a <;> simp [EvalCtx.fill, Choreo.AnsCtx.fill] at h

theorem Choreo.Steppable.comp_right {r : PName} : ∀ (c1 : EvalCtx) {Γ : Choreo.TyCtx}
    {c2 : EvalCtx}, Steppable r Γ (c1.comp c2) → Steppable r (c1.boundVariables ++ Γ) c2
  | .nil, _, _, h => by simpa [EvalCtx.comp, EvalCtx.boundVariables] using h
  | .frame f rest, Γ, c2, h => by
      cases h with
      | frame _ _ _ hs => simpa [EvalCtx.boundVariables] using Choreo.Steppable.comp_right rest hs
  | .ans a rest, Γ, c2, h => by
      cases h with
      | ans _ _ _ hb hs =>
          have := Choreo.Steppable.comp_right rest hs
          cases a <;> simpa [EvalCtx.boundVariables, Choreo.AnsCtx.binders] using this

/-- The sender's and the receiver's positions for a selection agree: `q`'s redex is
the very `select` that `p` fires. -/
theorem sel_positions_agree {ctxP ctxQ : EvalCtx} {ΔQ m : Choreo} {p q : PName} {l l₀ : BrLabel}
    (hEqM : ctxP.fill (.select p q l m) = ctxQ.fill ΔQ)
    (hStpP : Steppable p [] ctxP) (hStpQ : Steppable q [] ctxQ)
    (cs2 : (∃ m2, ΔQ = .select p q l₀ m2) ∨
      (∃ p'' m0 m1 m2, ΔQ = .ite p'' m0 m1 m2 ∧
        q ∉ pnChoreo (ctxQ.boundVariables ++ []) m0 ∧ p ∈ Choreff.Choreo.pnCore ΔQ)) :
    ctxP = ctxQ ∧ ΔQ = .select p q l m := by
  have hpinQ : p ∈ pnChoreo (ctxQ.boundVariables ++ []) ΔQ := by
    rcases cs2 with ⟨m2, rfl⟩ | ⟨p'', m0, m1, m2, rfl, -, hcore⟩
    · simp [pnChoreo]
    · exact Choreff.Choreo.pnCore_sub _ _ hcore
  rcases decomp_shared ctxP ctxQ hEqM hStpP hStpQ (by simp [pnChoreo]) hpinQ with
    ⟨rfl, hΔ⟩ | ⟨cc, hcc, hfill, hcomp⟩ | ⟨cc, hcc, hfill, hcomp⟩
  · exact ⟨rfl, hΔ.symm⟩
  · -- `q`'s redex strictly inside `select p q l •`: `q` is blocked there
    exfalso
    cases cc with
    | nil => exact hcc rfl
    | frame f rest =>
        cases f <;> simp only [EvalCtx.fill, Choreo.Frame.fill, reduceCtorEq] at hfill
    | ans a rest =>
        cases a <;>
          simp only [EvalCtx.fill, Choreo.AnsCtx.fill, reduceCtorEq,
            Choreo.select.injEq] at hfill
        obtain ⟨rfl, rfl, rfl, -⟩ := hfill
        subst hcomp
        cases Choreo.Steppable.comp_right ctxP hStpQ with
        | ans _ _ _ hb _ => exact hb (by simp [Choreo.AnsCtx.blk])
  · -- `p`'s redex strictly inside `q`'s
    exfalso
    rcases cs2 with ⟨m2, rfl⟩ | ⟨p'', m0, m1, m2, rfl, hnot, -⟩
    · cases cc with
      | nil => exact hcc rfl
      | frame f rest =>
          cases f <;> simp only [EvalCtx.fill, Choreo.Frame.fill, reduceCtorEq] at hfill
      | ans a rest =>
          cases a <;>
            simp only [EvalCtx.fill, Choreo.AnsCtx.fill, reduceCtorEq,
              Choreo.select.injEq] at hfill
          obtain ⟨rfl, rfl, rfl, -⟩ := hfill
          subst hcomp
          cases Choreo.Steppable.comp_right ctxQ hStpP with
          | ans _ _ _ hb _ => exact hb (by simp [Choreo.AnsCtx.blk])
    · cases cc with
      | nil => exact hcc rfl
      | frame f rest =>
          cases f <;>
            simp only [EvalCtx.fill, Choreo.Frame.fill, reduceCtorEq,
              Choreo.ite.injEq] at hfill
          obtain ⟨rfl, hm0, rfl, rfl⟩ := hfill
          subst hcomp
          refine hnot ?_
          have hsub := (Choreo.evalCtx_fill_pn (ctxQ.boundVariables ++ []) rest
            (.select p q l m)).2.2
          rw [hm0]
          exact hsub (by simp [pnChoreo])
      | ans a rest =>
          cases a <;>
            simp only [EvalCtx.fill, Choreo.AnsCtx.fill, reduceCtorEq] at hfill

-- ─── the relation ───────────────────────────────────────────────────────────

variable (F D) in
/-- The official state: typed, and tight on the evaluation spine at every process.
Handlers allowed. -/
def GOfficial (Θ : Choreo.PCtx) (T : Choreo.Ty) (ē : List Effect) (M : Choreo.Choreo) : Prop :=
  Choreo.TypedC F D Θ [] M T ē ∧ ∀ r, Choreo.SpineTight r [] M

variable (F D hWFF hWFD D_n) in
/-- **One** term for every process: each process `⇝*`-reaches its projection of `M`. -/
def GRel (Θ : Choreo.PCtx) (T : Choreo.Ty) (ē : List Effect) (M : Choreo.Choreo)
    (N : Network.Network) : Prop :=
  (∀ r, N.lookup r = none ↔ r ∉ Θ) ∧
  ∀ r P, N.lookup r = some P → ∃ Q, ProjChoreo F D hWFF hWFD r [] M Q ∧
    ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) [] (projTy T r) (projEffRow ē r) P Q

theorem GRel.pre {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M : Choreo.Choreo}
    {N N' : Network.Network}
    (hS : Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
      (fun r => (projTy T r, projEffRow ē r)) N N')
    (h : GRel F D hWFF hWFD D_n Θ T ē M N') : GRel F D hWFF hWFD D_n Θ T ē M N := by
  refine ⟨fun r => ?_, fun r P hP => ?_⟩
  · rw [← h.1 r]
    rcases hS r with ⟨hn, hn'⟩ | ⟨P, X, hP, hX, -⟩
    · rw [hn, hn']
    · rw [hP, hX]; simp
  · rcases hS r with ⟨hn, -⟩ | ⟨P₀, X, hP₀, hX, hc⟩
    · rw [hP] at hn; cases hn
    · rw [hP] at hP₀; cases hP₀
      obtain ⟨Q, hQ, hc'⟩ := h.2 r X hX
      exact ⟨Q, hQ, hc.append hc'⟩

/-- pn-tight: a typed choreography is official. -/
theorem GOfficial.of_typed (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M : Choreo}
    (hT : TypedC F D Θ [] M T ē) : GOfficial F D Θ T ē M :=
  ⟨hT, fun r => Choreo.lem_typed_spineTight hWFF hWFD hT r⟩

/-- The projection network is related to its choreography. -/
theorem GRel.ofProjection {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M : Choreo}
    {N₁ : Network.Network} (hV : Projection F D hWFF hWFD Θ M N₁) :
    GRel F D hWFF hWFD D_n Θ T ē M N₁ :=
  ⟨hV.lookup_none_iff, fun r P hP => ⟨P, (hV.lookup_some hP).2, .refl _⟩⟩

/-- A related network `⇝*`-reaches the projection network, pointwise. -/
theorem GRel.toStar {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M : Choreo}
    {N N₁ : Network.Network} (hR : GRel F D hWFF hWFD D_n Θ T ē M N)
    (hV : Projection F D hWFF hWFD Θ M N₁) :
    Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
      (fun r => (projTy T r, projEffRow ē r)) N N₁ := by
  intro r
  cases hN : N.lookup r with
  | none => exact Or.inl ⟨rfl, (hV.lookup_none_iff r).mpr ((hR.1 r).mp hN)⟩
  | some P =>
      obtain ⟨Q, hQ, hc⟩ := hR.2 r P hN
      have hr : r ∈ Θ := by
        by_contra h; rw [(hR.1 r).mpr h] at hN; cases hN
      obtain ⟨Q₁, hQ₁⟩ := hV.exists_lookup hr
      obtain rfl := ProjChoreo.inj_eq hQ (hV.lookup_some hQ₁).2
      exact Or.inr ⟨P, Q, rfl, hQ₁, hc⟩

/-- A related official term has a projection network. -/
theorem GRel.projection {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M : Choreo}
    {N : Network.Network} (hR : GRel F D hWFF hWFD D_n Θ T ē M N) :
    ∃ N₁, Projection F D hWFF hWFD Θ M N₁ :=
  Projection.exists Θ (fun r hr => by
    cases hN : N.lookup r with
    | none => exact absurd ((hR.1 r).mp hN) (not_not.mpr hr)
    | some P => obtain ⟨Q, hQ, -⟩ := hR.2 r P hN; exact ⟨Q, hQ⟩)

/-- **Start**: the projection of a typed choreography is related to it. -/
theorem GRel.init (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M : Choreo} {N : Network.Network}
    (hT : TypedC F D Θ [] M T ē) (hN : Projection F D hWFF hWFD Θ M N) :
    GOfficial F D Θ T ē M ∧ GRel F D hWFF hWFD D_n Θ T ē M N :=
  ⟨GOfficial.of_typed hWFF hWFD hT, GRel.ofProjection hN⟩

/-- A `.norm` step keeps the relation, with the network untouched: every process's
projection `⇝*`-reaches the successor's (`projection_normal`). -/
theorem GRel.norm (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ctx : Choreo.EvalCtx} {m m' : Choreo}
    {N : Network.Network}
    (hT : TypedC F D Θ [] (ctx.fill m) T [])
    (hR : GRel F D hWFF hWFD D_n Θ T [] (ctx.fill m) N)
    (hRed : ChoreoRed F D (ctx.boundVariables ++ []) m .norm m') :
    GRel F D hWFF hWFD D_n Θ T [] (ctx.fill m') N := by
  refine ⟨hR.1, fun r P hP => ?_⟩
  obtain ⟨Q, hQ, hc⟩ := hR.2 r P hP
  obtain ⟨Q', hQ'⟩ := proj_succ_exists hDn hT hRed hQ
  exact ⟨Q', hQ', hc.append (projection_normal (by simp) hT
    (.step [] ctx m m' _ hRed (.base _ _)) hQ hQ' hDn hWFFn)⟩

/-- A whole `.norm` reduction keeps the relation. -/
theorem GRel.normRed (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {N : Network.Network} :
    ∀ {M M₀ : Choreo}, Choreo.ChoreoNormRed F D [] M M₀ → TypedC F D Θ [] M T [] →
      GRel F D hWFF hWFD D_n Θ T [] M N → GRel F D hWFF hWFD D_n Θ T [] M₀ N := by
  intro M M₀ h
  induction h with
  | base m => exact fun _ hR => hR
  | step ctx m m' m'' hRed hRest ih =>
      intro hT hR
      exact ih (Choreo.thm_preservation_red hWFF hWFD (by simp) ctx hT hRed)
        (GRel.norm hDn hWFFn hT hR hRed)

/-- Finish a matched step: `net_completeness` pushes the prophecy chain past it. -/
theorem gfinish (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M' : Choreo.Choreo}
    {N N₁ Ñ : Network.Network} {lbl : Network.NLabel}
    (hT' : Choreo.TypedC F D Θ [] M' T ē)
    (hK₁ : ∀ r, N₁.lookup r = none ↔ r ∉ Θ)
    (hRel : Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
      (fun r => (projTy T r, projEffRow ē r)) N N₁)
    (hStep : Network.NetStep (projCEffSigs F) D_n N₁ lbl Ñ)
    (hPost : GRel F D hWFF hWFD D_n Θ T ē M' Ñ) :
    ∃ N₂ N', Network.NetStepSilent_Star (projCEffSigs F) D_n N N₂ ∧
      Network.NetStep (projCEffSigs F) D_n N₂ lbl N' ∧ GRel F D hWFF hWFD D_n Θ T ē M' N' := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  have hTy : ∀ r X, Ñ.lookup r = some X → Network.TypedN (projCEffSigs F) D_n (Θ \ {r}) [] X
      (projTy T r) (projEffRow ē r) := by
    intro r X hX
    obtain ⟨Q, hQ, hc⟩ := hPost.2 r X hX
    exact hc.source_typed hWFFn hWFDn (by
      simpa [projCtx] using proj_type_preservation F D hWFF hWFD (by simp) D_n hDn hT' r Q hQ)
  obtain ⟨N₂, N', h1, h2, h3⟩ := Prophecy.net_completeness hWFFn hWFDn hRel hStep hTy
  refine ⟨N₂, N', h1, h2, GRel.pre (N' := Ñ) ?_ hPost⟩
  intro r
  rcases h3 r with ⟨hn, hn'⟩ | ⟨P, X, hP, hX, hc⟩
  · exact Or.inl ⟨hn, hn'⟩
  · exact Or.inr ⟨P, X, hP, hX, hc⟩

/-- **Weak simulation with one official term, handlers included.**  A step of the
official choreography is matched by `→τ* →μ` of the network (or by nothing, for a
`.norm` step), and the relation is re-established with the spine-re-tightened
successor. -/
theorem global_simulation (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M M' : Choreo.Choreo}
    {μ : Choreo.EvalLabel} {N : Network.Network}
    (hM : GOfficial F D Θ T ē M) (hR : GRel F D hWFF hWFD D_n Θ T ē M N)
    (hStep : Choreo.ChoreoStep F D [] M μ M') :
    GOfficial F D Θ T ē M' ∧
    ((∃ N₂ N', Network.NetStepSilent_Star (projCEffSigs F) D_n N N₂ ∧
      Network.NetStep (projCEffSigs F) D_n N₂ μ.toNLabel N' ∧
      GRel F D hWFF hWFD D_n Θ T ē M' N') ∨
    (μ = .tau ∧ GRel F D hWFF hWFD D_n Θ T ē M' N)) := by
  have hT' := Choreo.thm_preservation hWFF hWFD (by simp) M M' μ hM.1 hStep
  have hO'' := GOfficial.of_typed hWFF hWFD hT'
  refine ⟨hO'', ?_⟩
  -- the projections of `M` and of `M'`
  have hProjM : ∀ r ∈ Θ, ∃ Q, ProjChoreo F D hWFF hWFD r [] M Q := by
    intro r hr
    cases hN : N.lookup r with
    | none => exact absurd ((hR.1 r).mp hN) (not_not.mpr hr)
    | some P => obtain ⟨Q, hQ, -⟩ := hR.2 r P hN; exact ⟨Q, hQ⟩
  obtain ⟨N₁, hN₁⟩ := Projection.exists Θ hProjM
  obtain ⟨N₂', hN₂'⟩ := Projection.exists (M := M') Θ (fun r hr => by
    obtain ⟨Q, hQ⟩ := hProjM r hr
    exact proj_step_preserves (by simp) hDn.2.1 hM.1 hStep hQ)
  have hps : pnChoreo [] M ⊆ Θ := (Choreo.lem_pn_in_pctx hWFF hWFD hM.1).1
  -- the network is related to `⟦M⟧`
  have hRel : Prophecy.NetProphecyStar (projCEffSigs F) D_n (fun r => Θ \ {r})
      (fun r => (projTy T r, projEffRow ē r)) N N₁ := by
    intro r
    cases hN : N.lookup r with
    | none =>
        exact Or.inl ⟨rfl, (hN₁.lookup_none_iff r).mpr ((hR.1 r).mp hN)⟩
    | some P =>
        obtain ⟨Q, hQ, hc⟩ := hR.2 r P hN
        have hr : r ∈ Θ := by
          by_contra h; rw [(hR.1 r).mpr h] at hN; cases hN
        obtain ⟨Q₁, hQ₁⟩ := hN₁.exists_lookup hr
        obtain rfl := ProjChoreo.inj_eq hQ (hN₁.lookup_some hQ₁).2
        exact Or.inr ⟨P, Q, rfl, hQ₁, hc⟩
  have hPost : GRel F D hWFF hWFD D_n Θ T ē M' N₂' := GRel.ofProjection hN₂'
  rcases projection_completeness_typed hDn hWFFn hM.1 hStep hN₁ hN₂' hps with
    ⟨Ñ, hNS, hStar⟩ | ⟨hτ, -, hStar⟩
  · exact Or.inl (gfinish hDn hWFFn hO''.1 hN₁.lookup_none_iff hRel hNS (GRel.pre hStar hPost))
  · exact Or.inr ⟨hτ, GRel.pre hRel (GRel.pre hStar hPost)⟩

/-- A process that does not act: its projection `⇝*`-reaches the projection of the
re-tightened successor. -/
theorem g_passive (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {ctx : Choreo.EvalCtx}
    {n n' : Choreo} {lbl : Choreo.CLabel} {r : PName} {Q : Proc}
    (hT : TypedC F D Θ [] (ctx.fill n) T ē)
    (hRed : ChoreoRed F D (ctx.boundVariables ++ []) n lbl n')
    (hHole : r ∈ pnChoreo (ctx.boundVariables ++ []) n →
      ∀ {Θ' : Choreo.PCtx} {T' : Choreo.Ty} {ē' : List Effect} {Q Q' : Proc},
        (∀ t ∈ ctx.boundVariables ++ [], Choreo.TyEffNodup t) →
        TypedC F D Θ' (ctx.boundVariables ++ []) n T' ē' →
        ProjChoreo F D hWFF hWFD r (ctx.boundVariables ++ []) n Q →
        ProjChoreo F D hWFF hWFD r (ctx.boundVariables ++ []) n' Q' →
        ProphecyProcRedStar (projCEffSigs F) D_n (Θ' \ {r})
          (projCtx (ctx.boundVariables ++ []) r) (projTy T' r) (projEffRow ē' r) Q Q')
    (hQ : ProjChoreo F D hWFF hWFD r [] (ctx.fill n) Q) :
    ∃ Q'', ProjChoreo F D hWFF hWFD r [] (ctx.fill n') Q'' ∧
      ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) [] (projTy T r) (projEffRow ē r) Q Q'' := by
  obtain ⟨Q', hQ'⟩ := proj_succ_exists hDn hT hRed hQ
  have h1 := proj_proc_passive hDn hWFFn (by simp) hT hRed trivial hHole hQ hQ'
  exact ⟨Q', hQ', by simpa [projCtx] using h1⟩

/-- A process that acts: one real step, then `⇝*` to the projection of the
re-tightened successor. -/
theorem g_active (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {ctx : Choreo.EvalCtx}
    {n n' : Choreo} {lbl : Choreo.CLabel} {r : PName} {Q : Proc} {μ : Network.PLabel}
    (hT : TypedC F D Θ [] (ctx.fill n) T ē)
    (hRed : ChoreoRed F D (ctx.boundVariables ++ []) n lbl n')
    (hStp : Choreo.SteppableA r [] ctx) (hrm : r ∈ pnChoreo (ctx.boundVariables ++ []) n)
    (hBase : ∀ {Θ' : Choreo.PCtx} {T' : Choreo.Ty} {ē' : List Effect} {Q Q' : Proc},
        (∀ t ∈ ctx.boundVariables ++ [], Choreo.TyEffNodup t) →
        TypedC F D Θ' (ctx.boundVariables ++ []) n T' ē' →
        ProjChoreo F D hWFF hWFD r (ctx.boundVariables ++ []) n Q →
        ProjChoreo F D hWFF hWFD r (ctx.boundVariables ++ []) n' Q' →
        ∃ X, Network.ProcStep (projCEffSigs F) D_n Q μ X ∧
          ProphecyProcRedStar (projCEffSigs F) D_n (Θ' \ {r})
            (projCtx (ctx.boundVariables ++ []) r) (projTy T' r) (projEffRow ē' r) X Q')
    (hQ : ProjChoreo F D hWFF hWFD r [] (ctx.fill n) Q) :
    ∃ Y Q'', Network.ProcStep (projCEffSigs F) D_n Q μ Y ∧
      ProjChoreo F D hWFF hWFD r [] (ctx.fill n') Q'' ∧
      ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) [] (projTy T r) (projEffRow ē r) Y Q'' := by
  obtain ⟨Q', hQ'⟩ := proj_succ_exists hDn hT hRed hQ
  obtain ⟨Y, hY, h1⟩ := proj_ctx_lift_step hDn hWFFn ctx (by simp) hT hRed trivial hStp hrm hBase hQ hQ'
  exact ⟨Y, Q', hY, hQ', by simpa [projCtx] using h1⟩

end Core

end Choreff

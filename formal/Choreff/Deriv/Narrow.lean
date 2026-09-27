import Choreff.Deriv.Combos
import Choreff.Prophecy.Par

/-!
# Allowing one more prophecy rule: narrowing a `let`'s annotation

**Superseded on branch `global-tight`** by `Prophecy.ProphecyRed.narrow`, which is
part of the prophecy relation and threaded through its metatheory (`GLOBAL_TIGHT.md`).
This file keeps the standalone root-level check (`NarrowRed`) that motivated it.

`DERIVATION_COMBOS.md` traces every single-derivation failure to two facts:

* **F1** — the network β-reduces `(λx:τ. P) ⊥` eagerly (a *real* step);
* **F2** — no real or prophecy step changes a λ annotation (`Annots.OkP_evolve`).

F2 is a property of the prophecy relation, so it can be changed without touching
the language.  This file adds one rule,

    (λx:τ. P) Q  ⇝  (λx:τ'. P) Q        if  τ' ≤ τ  and  Q : τ' | ē

and checks, at the network level, that it behaves:

* `narrowing` — typing survives narrowing a context pointwise (the lemma the rule
  needs; the network development had weakening but not narrowing);
* `NarrowRed.preservation` — the rule preserves typing at the ambient `τ | ē`;
* `lam_retype_step` — real steps cannot tell `(λx:τ.P) Q` from `(λx:τ'.P) Q`: each
  step of one is matched, with the same label, by a step of the other, landing
  either on the same process (the β) or on the same pair with `Q` stepped.  This is
  the root case of both Lemma R (postponement) and the strip lemma;
* `narrow_dissolves` — on `Combos`' program, once the derivation is re-chosen to the
  tight `dTight`, `q`'s network gets there with one narrowing step, and `p`'s
  already did (`Combos.halves`).  So `no_follow` is exactly F2.

The alternative that keeps the derivation (row 6 with the preservation image) would
need the *expansion* `P[⊥/x] ⇝ (λx:τ.P) ⊥` instead.  `expansion_breaks_strip` shows
that expansion already breaks the strip lemma behind `net_soundness`.
-/

namespace Choreff.Deriv.Narrow

open Network (Proc Ty TyCtx PCtx TypedN TySub EffSig ProcDef)
open Annot (Move)

variable {F : List EffSig} {D : List ProcDef}

-- ═══ 1. Narrowing ═════════════════════════════════════════════════════════════

/-- `Γ'` is `Γ` with some entries replaced by subtypes. -/
def NCtx (Θ : PCtx) (Γ' Γ : TyCtx) : Prop :=
  List.Forall₂ (fun a b => a = b ∨ (TySub Θ a b ∧ Network.pnTy a ⊆ Θ)) Γ' Γ

theorem NCtx.cons {Θ : PCtx} {Γ' Γ : TyCtx} (t : Ty) (h : NCtx Θ Γ' Γ) :
    NCtx Θ (t :: Γ') (t :: Γ) := List.Forall₂.cons (Or.inl rfl) h

theorem NCtx.lookup {Θ : PCtx} {Γ' Γ : TyCtx} (h : NCtx Θ Γ' Γ) :
    ∀ {x : Nat} {t : Ty}, Γ[x]? = some t →
      ∃ t', Γ'[x]? = some t' ∧ (t' = t ∨ (TySub Θ t' t ∧ Network.pnTy t' ⊆ Θ)) := by
  induction h with
  | nil => intro x t hx; simp at hx
  | cons hab _ ih =>
      intro x t hx
      cases x with
      | zero => simp at hx; subst hx; exact ⟨_, rfl, hab⟩
      | succ n => exact ih (by simpa using hx)

/-- **Narrowing**: a process typed in `Γ` is typed in any pointwise-narrower `Γ'`. -/
theorem narrowing {Θ : PCtx} {Γ : TyCtx} {P : Proc} {σ : Ty} {ē : List Effect}
    (h : TypedN F D Θ Γ P σ ē) : ∀ {Γ' : TyCtx}, NCtx Θ Γ' Γ → TypedN F D Θ Γ' P σ ē := by
  induction h with
  | bot => intro _ _; exact .bot _ _
  | var _ x τ hl hpn =>
      intro Γ' hN
      obtain ⟨t', hl', ht | ⟨hs, hp⟩⟩ := hN.lookup hl
      · subst ht; exact .var _ _ _ _ hl' hpn
      · exact .sub _ _ _ _ _ [] [] (.var _ _ _ _ hl' hp) hs ⟨by simp, by simp [Network.pnEffRow]⟩
  | const => intro _ _; exact .const _ _ _
  | send _ _ _ h1 h2 => intro _ _; exact .send _ _ _ _ h1 h2
  | recv _ _ _ h1 h2 => intro _ _; exact .recv _ _ _ _ h1 h2
  | abs _ τ _ _ _ _ hpn ih => intro _ hN; exact .abs _ _ _ _ _ _ (ih (hN.cons τ)) hpn
  | app _ _ _ _ _ _ _ _ ih1 ih2 => intro _ hN; exact .app _ _ _ _ _ _ _ (ih1 hN) (ih2 hN)
  | ite _ _ _ _ _ _ _ _ _ ih ih1 ih2 =>
      intro _ hN; exact .ite _ _ _ _ _ _ _ (ih hN) (ih1 hN) (ih2 hN)
  | choose _ _ _ _ _ _ hp _ ih => intro _ hN; exact .choose _ _ _ _ _ _ _ hp (ih hN)
  | offer _ _ _ _ _ hp hne _ ih =>
      intro _ hN; exact .offer _ _ _ _ _ _ hp hne (fun l P hm => ih l P hm hN)
  | fix _ τ τ' ē _ _ hpn ih =>
      intro _ hN; exact .fix _ _ _ _ _ _ (ih ((hN.cons _).cons τ)) hpn
  | mu _ τk τ ē _ hk hpn hMB _ ih =>
      intro _ hN; exact .mu _ _ _ _ _ _ hk hpn hMB (ih ((hN.cons _).cons τk))
  | call _ _ _ _ _ _ _ h1 h2 h3 h4 => intro _ _; exact .call _ _ _ _ _ _ _ _ h1 h2 h3 h4
  | handle _ _ _ hd _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 _ _ _ ihE ihR ihP =>
      intro _ hN
      exact .handle _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8
        (ihE ((hN.cons _).cons _)) (ihR (hN.cons _)) (ihP hN)
  | raise _ _ _ _ h1 h2 h3 h4 h5 _ ih =>
      intro _ hN; exact .raise _ _ _ _ _ h1 h2 h3 h4 h5 (ih hN)
  | sub _ _ _ _ _ _ _ hs he ih => intro _ hN; exact .sub _ _ _ _ _ _ _ (ih hN) hs he

-- ═══ 2. The rule ═════════════════════════════════════════════════════════════

/-- Narrow the domain of a `let`-shaped redex, at ambient `Θ; Γ ⊢ · | ē`
(the same indices `ProphecyRed` carries). -/
inductive NarrowRed (F : List EffSig) (D : List ProcDef) (Θ : PCtx) (Γ : TyCtx)
    (ē : List Effect) : Proc → Proc → Prop where
  | narrow (τ τ' : Ty) (P Q : Proc) :
      TySub Θ τ' τ → Network.pnTy τ' ⊆ Θ → TypedN F D Θ Γ Q τ' ē →
      NarrowRed F D Θ Γ ē (.app (.val (.lam τ P)) Q) (.app (.val (.lam τ' P)) Q)

/-- **The rule preserves typing.** -/
theorem NarrowRed.preservation (hWFF : Network.WFEffSigs F) (hWFD : Network.WFProcDefs F D)
    {Θ : PCtx} {Γ : TyCtx} {ē : List Effect} {X Y : Proc} {σ : Ty}
    (h : NarrowRed F D Θ Γ ē X Y) (hX : TypedN F D Θ Γ X σ ē) : TypedN F D Θ Γ Y σ ē := by
  cases h with
  | narrow τ τ' P Q hs hp hQ =>
      obtain ⟨t, hL, -⟩ := Network.lem_inv_app F D hWFF hWFD _ _ _ _ _ _ hX
      obtain ⟨e₀, b, hsub, hP⟩ := Network.lem_inv_lam F D _ _ _ _ _ _ hL
      obtain ⟨_, _, _, heq, -, hb, he⟩ := Network.lem_TySub_inv_arrow_left hsub
      cases heq
      have hP' : TypedN F D Θ (τ' :: Γ) P b e₀ :=
        narrowing hP (List.Forall₂.cons (Or.inr ⟨hs, hp⟩) (List.forall₂_same.mpr (fun _ _ => Or.inl rfl)))
      have hpb := (Network.lem_TySub_pn_both Θ hb).1
      have hpe : Network.pnEffRow e₀ ⊆ Θ := (Network.lem_pnEffRow_mono he.1).trans he.2
      have hL' : TypedN F D Θ Γ (.val (.lam τ' P)) (.arrow τ' ē σ) ē :=
        .sub _ _ _ _ _ [] ē
          (.abs _ _ _ _ _ _ hP' (by
            simp only [Network.pnTy]
            exact Finset.union_subset (Finset.union_subset hp hpb) hpe))
          (.arrow _ _ _ _ _ _ (TySub.refl Θ τ' hp) hb he)
          ⟨by simp, he.2⟩
      exact .app _ _ _ _ _ _ _ hL' hQ

-- ═══ 3. Real steps cannot tell the two annotations apart ══════════════════════

/-- Each real step of `(λx:τ.P) Q` is matched, with the same label, by a step of
`(λx:τ'.P) Q`: the β lands on the same process; a step of `Q` lands on the same pair
with `Q` stepped.  Symmetric in `τ, τ'`, so it gives both the root case of the strip
lemma (rule first, then a real step) and of Lemma R (the converse). -/
theorem lam_retype_step {τ τ' : Ty} {P Q R : Proc} {μ : Network.PLabel}
    (h : Network.ProcStep F D (.app (.val (.lam τ P)) Q) μ R) :
    ∃ R', Network.ProcStep F D (.app (.val (.lam τ' P)) Q) μ R' ∧
      (R' = R ∨ ∃ Q₁, Network.ProcStep F D Q μ Q₁ ∧
        R = .app (.val (.lam τ P)) Q₁ ∧ R' = .app (.val (.lam τ' P)) Q₁) := by
  by_cases hQ : Prophecy.IsVal Q
  · cases Q with
    | val v =>
        have hr := Prophecy.ProcStep.app_val_val h
        generalize hS : Proc.app (.val (.lam τ P)) (.val v) = S at hr
        cases hr with
        | pApp t b w =>
            simp only [Proc.app.injEq, Proc.val.injEq, Network.Val.lam.injEq] at hS
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hS
            exact ⟨_, .step _ _ [] _ (.pApp τ' P v), .inl rfl⟩
        | _ => simp at hS
    | _ => simp [Prophecy.IsVal] at hQ
  · obtain ⟨Q₁, rfl, hQ₁⟩ := Prophecy.ProcStep.app_val_nonval h hQ
    exact ⟨_, Network.ProcStep.under_frame (.appR (.lam τ' P)) hQ₁, .inr ⟨Q₁, hQ₁, rfl, rfl⟩⟩

-- ═══ 4. With narrowing, `Combos.no_follow` goes away ═════════════════════════════

open Combos
open Obstruction (p q E Bq Tf T₁)

@[local simp] theorem ne_qs : (q : PName) ≠ s := by decide
@[local simp] theorem ne_qr : (q : PName) ≠ r := by decide
@[local simp] theorem ne_pq : (p : PName) ≠ q := by decide

theorem projE_row : projEffRow [E] q = [Obstruction.Eq₁] := by decide

/-- A move, or a root narrowing step (at some typing indices). -/
def MoveN (X Y : Proc) : Prop :=
  Move X Y ∨ ∃ Θ Γ ē, NarrowRed [] [] Θ Γ ē X Y

theorem MoveN.of_star {X Y : Proc} (h : Relation.ReflTransGen Move X Y) :
    Relation.ReflTransGen MoveN X Y :=
  Relation.ReflTransGen.mono (fun _ _ h => Or.inl h) h

abbrev Θn : PCtx := {p, q, r, s}
abbrev Γq : TyCtx := [projTy Tf q]

theorem lamRq_typed : TypedN [] [] Θn Γq (.val lamRq) (projTy T₂ q) [] := by
  have : projTy T₂ q = .arrow (.base "Bool") [] (.base "Bool") := by
    simp [projTy, Choreo.pnTy, Choreo.pnEffRow, projEffRow]
  rw [this]
  exact .abs _ _ _ _ _ _ (.var _ _ 0 _ rfl (by simp [Network.pnTy]))
    (by simp [Network.pnTy, Network.pnEffRow])

theorem Qr_typed : TypedN [] [] Θn Γq Qr (projTy T₂ q) [] :=
  .ite _ _ _ _ _ _ _
    (.app _ _ _ _ .bot _ _ (.recv _ _ r _ (by simp) (by simp [Network.pnTy]))
      (.bot _ _))
    lamRq_typed lamRq_typed

theorem narrow_sub : TySub Θn (projTy T₂ q) (projTy T₁ q) := by
  have h2 : projTy T₂ q = .arrow (.base "Bool") [] (.base "Bool") := by
    simp [projTy, Choreo.pnTy, Choreo.pnEffRow, projEffRow]
  have h1 : projTy T₁ q = .arrow (.base "Bool") (projEffRow [E] q) (.base "Bool") := by
    simp [projTy, Choreo.pnTy, Choreo.pnEffRow, Choreo.pnEff]
  rw [h1, h2]
  rw [projE_row]
  refine .arrow _ _ _ _ _ _ (.base _) (.base _) ⟨by simp, ?_⟩
  intro x hx
  simp [Network.pnEffRow, Network.pnEff, Obstruction.Eq₁] at hx
  simp [hx]

theorem proj_dTight_q : dTight.projT q = some (.app (.val (.lam (projTy T₂ q) (.val .bot))) Qr) := by
  simp [Der.projT, Der.partT, dTight, dV₂T, dRqT, dcond, Choreo.pnTy, Choreo.pnEffRow, merge, projTy]

/-- **Narrowing dissolves `no_follow`.**  Re-choosing the tight derivation `dTight`
of `M'''`, `q`'s network reaches `⟦dTight⟧_q` (its `offer`, then one narrowing step),
and `p`'s network reaches `⟦dTight⟧_p` after its send — the same pair of hypotheses
that `Combos.no_follow` refutes for moves without narrowing. -/
theorem narrow_dissolves :
    (∃ X Y, dM.projT q = some X ∧ dTight.projT q = some Y ∧ Relation.ReflTransGen MoveN X Y) ∧
    (∃ X Z Y ls, dM.projT p = some X ∧ Run X ls Z ∧ (∃ l ∈ ls, IsSend l) ∧
      dTight.projT p = some Y ∧ Relation.ReflTransGen MoveN Z Y) := by
  obtain ⟨-, X, Z, Y, ls, h1, h2, h3, h4, h5⟩ := halves
  refine ⟨⟨_, _, proj_dM_q, proj_dTight_q, ?_⟩, ⟨X, Z, Y, ls, h1, h2, h3, h4, MoveN.of_star h5⟩⟩
  have m1 : MoveN (.app (.val (.lam (projTy T₁ q) (.val .bot))) (.offer p [("L", .val W₁q), ("R", Qr)]))
      (.app (.val (.lam (projTy T₁ q) (.val .bot))) Qr) :=
    Or.inl (Or.inl ⟨.offerL p "R", .step (.offer p [("L", .val W₁q), ("R", Qr)]) Qr
      [.appR (.lam (projTy T₁ q) (.val .bot))] _ (.offer p "R" _ _ (by simp))⟩)
  have m2 : MoveN (.app (.val (.lam (projTy T₁ q) (.val .bot))) Qr)
      (.app (.val (.lam (projTy T₂ q) (.val .bot))) Qr) :=
    Or.inr ⟨Θn, Γq, [], .narrow _ _ _ _ narrow_sub (Network.lem_TySub_pn_both _ narrow_sub).1
      Qr_typed⟩
  exact .tail (.single m1) m2

-- ═══ 5. The alternative, ⊥-expansion, breaks the strip lemma ═════════════════════

/-- Keeping the derivation (so `p`'s projection keeps the `let`'s λ) would need the
expansion `P[⊥/x] ⇝ (λx:τ.P) ⊥` to put the λ back.  It fails the one-step strip
lemma behind `net_soundness`: `send_s true` sends, and its expansion
`(λx:τ. send_s true) ⊥` cannot send in one step — only its β is enabled. -/
theorem expansion_breaks_strip (τ : Ty) :
    Network.ProcStep [] [] S (.sendL s (.bool true)) (.val .bot) ∧
    ¬ ∃ Y, Network.ProcStep [] [] (.app (.val (.lam τ S)) (.val .bot)) (.sendL s (.bool true)) Y := by
  refine ⟨e3, fun ⟨Y, hY⟩ => ?_⟩
  have hr := Prophecy.ProcStep.app_val_val hY
  cases hr

end Choreff.Deriv.Narrow

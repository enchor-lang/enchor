import Choreff.Projection.Substitution
import Choreff.Prophecy.Defs
import Choreff.Prophecy.Ctx
import Choreff.Prophecy.Preservation
import Choreff.Prophecy.Substitution

-- The `⇝*` half of "projection commutes with substitution".
--
-- `Projection/Substitution.lean` shows `M[x := V]` still projects, and that its
-- projection keeps any `offer` head.  Here we connect the two sides:
-- `⟦M⟧_p[x := ⟦V⟧_p]` reduces to `⟦M[x := V]⟧_p` by prophecy steps.  The gap is
-- always a `⊥`-skeleton being collapsed, and `ProphecyRed.botLam` is the rule
-- that closes the one shape no other rule could (`λ⊥. ⊥ ⇝ ⊥`).
--
-- This file's first half is the congruence toolkit: `RedStarAt`, a form of the
-- statement that quantifies over the typing indices so that it composes.

namespace Choreff.Network

-- ─── Strengthening ───────────────────────────────────────────────────────────
--
-- The converse of `lem_weakening_general`: a shifted term typed in a context
-- with a block `Δ` inserted is typed without it.  (Every index the shift
-- produces skips `Δ`, so the typing derivation never looks there.)

theorem getElem?_ctx_skip {α : Type} (Γ' Δ Γ : List α) (y : Nat) :
    (Γ' ++ Δ ++ Γ)[if y < Γ'.length then y else y + Δ.length]? = (Γ' ++ Γ)[y]? := by
  by_cases h : y < Γ'.length
  · rw [if_pos h, List.getElem?_append_left (by simp; omega), List.getElem?_append_left h,
      List.getElem?_append_left h]
  · rw [if_neg h]
    simp only [Nat.not_lt] at h
    rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by omega)]
    simp only [List.length_append]
    congr 1
    omega

private theorem mem_shiftBrs_of_mem {c d : Nat} {l : BrLabel} {P : Proc}
    {bs : List (BrLabel × Proc)} (h : (l, P) ∈ bs) :
    (l, shiftProc c d P) ∈ shiftBrs c d bs := by
  rw [shiftBrs_eq_map]
  exact List.mem_map.mpr ⟨(l, P), h, rfl⟩

theorem lem_strengthening_general
    (F : List EffSig) (D : List ProcDef) (Θ : PCtx) (Γ Δ Γ' : TyCtx)
    (Q : Proc) (τ : Ty) (ē : List Effect)
    (h : TypedN F D Θ (Γ' ++ Δ ++ Γ) Q τ ē) :
    ∀ P, Q = shiftProc Γ'.length Δ.length P → TypedN F D Θ (Γ' ++ Γ) P τ ē := by
  generalize hΓ : Γ' ++ Δ ++ Γ = G at h
  induction h generalizing Γ' with
  | bot G =>
      intro P hEq
      rcases P with ⟨w⟩ | _ | _ | _ | _ | _ | _ | _ <;> simp [shiftProc] at hEq
      cases w <;> simp [shiftVal] at hEq
      exact .bot _ _
  | var G x t hL hPn =>
      intro P hEq
      rcases P with ⟨w⟩ | _ | _ | _ | _ | _ | _ | _ <;> simp [shiftProc] at hEq
      cases w with
      | var y =>
          simp only [shiftVal, Val.var.injEq] at hEq
          subst hΓ hEq
          exact .var _ _ y t (by rw [← getElem?_ctx_skip Γ' Δ Γ y]; exact hL) hPn
      | _ => simp [shiftVal] at hEq
  | const G c =>
      intro P hEq
      rcases P with ⟨w⟩ | _ | _ | _ | _ | _ | _ | _ <;> simp [shiftProc] at hEq
      cases w <;> simp [shiftVal] at hEq
      subst hEq; exact .const _ _ _
  | send G q t hq hPn =>
      intro P hEq
      rcases P with ⟨w⟩ | _ | _ | _ | _ | _ | _ | _ <;> simp [shiftProc] at hEq
      cases w <;> simp [shiftVal] at hEq
      subst hEq; exact .send _ _ _ _ hq hPn
  | recv G q t hq hPn =>
      intro P hEq
      rcases P with ⟨w⟩ | _ | _ | _ | _ | _ | _ | _ <;> simp [shiftProc] at hEq
      cases w <;> simp [shiftVal] at hEq
      subst hEq; exact .recv _ _ _ _ hq hPn
  | abs G t t' e body hBody hPn ih =>
      intro P hEq
      rcases P with ⟨w⟩ | _ | _ | _ | _ | _ | _ | _ <;> simp [shiftProc] at hEq
      cases w <;> simp [shiftVal] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      exact .abs _ _ _ _ _ _ (ih (t :: Γ') (by rw [← hΓ]; simp) _ (by simp)) hPn
  | app G P1 P2 t t' e h1 h2 ih1 ih2 =>
      intro P hEq
      rcases P with _ | ⟨A, B⟩ | _ | _ | _ | _ | _ | _ <;> simp [shiftProc] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      exact .app _ _ _ _ _ _ _ (ih1 Γ' hΓ _ rfl) (ih2 Γ' hΓ _ rfl)
  | ite G P0 P1 P2 t e h0 h1 h2 ih0 ih1 ih2 =>
      intro P hEq
      rcases P with _ | _ | ⟨A, B, C⟩ | _ | _ | _ | _ | _ <;> simp [shiftProc] at hEq
      obtain ⟨rfl, rfl, rfl⟩ := hEq
      exact .ite _ _ _ _ _ _ _ (ih0 Γ' hΓ _ rfl) (ih1 Γ' hΓ _ rfl) (ih2 Γ' hΓ _ rfl)
  | choose G q l P0 t e hq h0 ih0 =>
      intro P hEq
      rcases P with _ | _ | _ | ⟨q', l', A⟩ | _ | _ | _ | _ <;> simp [shiftProc] at hEq
      obtain ⟨rfl, rfl, rfl⟩ := hEq
      exact .choose _ _ _ _ _ _ _ hq (ih0 Γ' hΓ _ rfl)
  | offer G q brs t e hq hNe hBrs ih =>
      intro P hEq
      rcases P with _ | _ | _ | _ | ⟨q', brs0⟩ | _ | _ | _ <;> simp [shiftProc] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      refine .offer _ _ _ _ _ _ hq ?_ ?_
      · rintro rfl; exact hNe (by simp [shiftBrs])
      · intro l P1 hmem
        exact ih l _ (mem_shiftBrs_of_mem hmem) Γ' hΓ P1 rfl
  | fix G t t' e body hBody hPn ih =>
      intro P hEq
      rcases P with ⟨w⟩ | _ | _ | _ | _ | _ | _ | _ <;> simp [shiftProc] at hEq
      cases w <;> simp [shiftVal] at hEq
      obtain ⟨rfl, rfl, rfl⟩ := hEq
      exact .fix _ _ _ _ _ _ (ih (t :: .arrow t e t' :: Γ') (by rw [← hΓ]; simp) _ (by simp)) hPn
  | call G f ps qs t e body hDef hLen hNodup hIn =>
      intro P hEq
      rcases P with _ | _ | _ | _ | _ | _ | _ | ⟨f', ps'⟩ <;> simp [shiftProc] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      exact .call _ _ _ _ _ _ _ _ hDef hLen hNodup hIn
  | handle G qs P0 hd t e sig hSig hName hSigPs hLen hNodup hEffTy hContTy hSub
      hEffBody hRetBody hP ihEff ihRet ihP =>
      intro P hEq
      rcases P with _ | _ | _ | _ | _ | ⟨A, hd0⟩ | _ | _ <;> simp [shiftProc] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      cases hd0 with
      | mk eff tx tk be tr br =>
        simp only [shiftHandler, Handler.eff, Handler.effVarTy, Handler.contVarTy,
          Handler.retVarTy, Handler.effBody, Handler.retBody] at *
        refine .handle _ _ qs _ (.mk eff tx tk be tr br) t e sig hSig hName hSigPs hLen hNodup
          hEffTy hContTy hSub ?_ ?_ (ihP Γ' hΓ _ rfl)
        · exact ihEff (tk :: tx :: Γ') (by rw [← hΓ]; rfl) _
            (by simp only [List.length_cons]; rfl)
        · exact ihRet (tr :: Γ') (by rw [← hΓ]; rfl) _ (by simp only [List.length_cons]; rfl)
  | raise G sig eff P0 hSig hName hLen hNodup hPs h0 ih0 =>
      intro P hEq
      rcases P with _ | _ | _ | _ | _ | _ | ⟨e', A⟩ | _ <;> simp [shiftProc] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      exact .raise _ _ _ _ _ hSig hName hLen hNodup hPs (ih0 Γ' hΓ _ rfl)
  | mu G tk t e P0 hk hPn hMB h0 ih0 =>
      intro P hEq
      rcases P with _ | _ | _ | _ | _ | _ | _ | _ | ⟨tk', A⟩ <;> simp [shiftProc] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      refine .mu _ _ _ _ _ _ hk hPn ?_
        (ih0 (tk :: .bot :: Γ') (by rw [← hΓ]; simp) _ (by simp))
      revert hMB
      rcases A with ⟨w⟩ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [shiftProc, MuBody]
      cases w <;> simp [shiftVal]
  | sub G P0 t1 t2 e1 e2 h0 hT hE ih0 =>
      intro P hEq
      exact .sub _ _ _ _ _ _ _ (ih0 Γ' hΓ P hEq) hT hE

end Choreff.Network

namespace Choreff

open Network (Proc Ty TypedN EffSig ProcDef WFProcDefs WFEffSigs)
open Choreo (pnTy pnChoreo pnCHandler pnVal)
open Prophecy (DegenerateCtx DegenerateFrame DegenerateHdlCtx TypedDegenerateCtx
  ProphecyRed ProphecyProcRed ProphecyProcRedStar)

variable {FSig : List EffSig} {D : List ProcDef} {Θ : Network.PCtx}

/-- "`X` reduces to `Y` by prophecy steps, at whatever indices `X` is typed at."
Quantifying over the indices is what makes this composable: each congruence step
re-derives the inner indices by inversion, and the induction hypotheses of the
main theorem come in exactly this shape. -/
def RedStarAt (FSig : List EffSig) (D : List ProcDef) (Θ : Network.PCtx)
    (X Y : Proc) : Prop :=
  ∀ (Γ : Network.TyCtx) (τ : Ty) (ē : List Effect),
    TypedN FSig D Θ Γ X τ ē → ProphecyProcRedStar FSig D Θ Γ τ ē X Y

theorem RedStarAt.rfl' (X : Proc) : RedStarAt FSig D Θ X X := fun _ _ _ _ => .refl _

theorem RedStarAt.trans (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {X Y Z : Proc} (h1 : RedStarAt FSig D Θ X Y) (h2 : RedStarAt FSig D Θ Y Z) :
    RedStarAt FSig D Θ X Z := fun Γ τ ē hT =>
  (h1 Γ τ ē hT).append (h2 Γ τ ē (preservation_prophecy_star hWFF hWFD (h1 Γ τ ē hT) hT))

/-- One notion of reduction at the top of the term. -/
theorem RedStarAt.ofRed {X Y : Proc}
    (h : ∀ (Γ : Network.TyCtx) (τ : Ty) (ē : List Effect),
      TypedN FSig D Θ Γ X τ ē → ProphecyRed FSig D Θ Γ ē X Y) :
    RedStarAt FSig D Θ X Y := fun Γ τ ē hT =>
  .single (.step X Y .hole τ ē (.hole _ _ _)
    (by simpa [DegenerateCtx.tyCtx] using hT)
    (by simpa [DegenerateCtx.tyCtx] using h Γ τ ē hT))

-- ─── Congruence, one layer at a time ────────────────────────────────────────

/-- Any evaluation frame: `• P`, `v •`, `if • then _ else _`, `handle • with _`,
`raise e •`.  `lem_effectsToContexts` does the inversion for all five at once. -/
theorem RedStarAt.frame (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    (Fr : Network.Frame) {X Y : Proc} (h : RedStarAt FSig D Θ X Y) :
    RedStarAt FSig D Θ (Fr.fill X) (Fr.fill Y) := by
  intro Γ τ ē hT
  obtain ⟨τ', ē', hEC, hX⟩ :=
    Network.lem_effectsToContexts FSig D hWFF hWFD Θ Γ [Fr] τ ē X
      (by simpa [Network.EvalCtx.fill] using hT)
  have hCtx : TypedDegenerateCtx FSig D Θ Γ (.frame Fr .hole) τ' ē' τ ē :=
    .frame Γ Fr .hole τ' τ' τ ē' ē' ē (.hole _ _ _) hEC
  have hU := ProphecyProcRedStar.under hWFF hWFD (.frame Fr .hole) hCtx
    (by simpa [DegenerateCtx.tyCtx] using h Γ τ' ē' hX)
  simpa [DegenerateCtx.fill] using hU

theorem RedStarAt.lam (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    (t : Ty) {X Y : Proc} (h : RedStarAt FSig D Θ X Y) :
    RedStarAt FSig D Θ (.val (.lam t X)) (.val (.lam t Y)) := by
  intro Γ τ ē hT
  obtain ⟨ē0, τ0, hSub, hX⟩ := Network.lem_inv_lam FSig D Θ Γ t X τ ē hT
  have hCtx : TypedDegenerateCtx FSig D Θ Γ (.lam t .hole) τ0 ē0 (.arrow t ē0 τ0) [] :=
    .lam Γ t τ0 ē0 .hole τ0 ē0 (.hole _ _ _) (Network.lem_TySub_pn_both Θ hSub).1
  have hU := ProphecyProcRedStar.under hWFF hWFD (.lam t .hole) hCtx
    (by simpa [DegenerateCtx.tyCtx] using h (t :: Γ) τ0 ē0 hX)
  refine ProphecyProcRedStar.sub hWFF hWFD hSub
    ⟨List.nil_subset _, (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ Γ _ τ ē hT).2⟩ ?_
  simpa [DegenerateCtx.fill] using hU

theorem RedStarAt.fix (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    (tf t : Ty) {X Y : Proc} (h : RedStarAt FSig D Θ X Y) :
    RedStarAt FSig D Θ (.val (.fix tf t X)) (.val (.fix tf t Y)) := by
  intro Γ τ ē hT
  obtain ⟨ē0, τ0, rfl, hSub, hX⟩ := Network.lem_inv_fix FSig D Θ Γ tf t X τ ē hT
  have hCtx : TypedDegenerateCtx FSig D Θ Γ (.fix (.arrow t ē0 τ0) t .hole) τ0 ē0
      (.arrow t ē0 τ0) [] :=
    .fix Γ t τ0 ē0 .hole τ0 ē0 (.hole _ _ _) (Network.lem_TySub_pn_both Θ hSub).1
  have hU := ProphecyProcRedStar.under hWFF hWFD (.fix (.arrow t ē0 τ0) t .hole) hCtx
    (by simpa [DegenerateCtx.tyCtx] using h (t :: .arrow t ē0 τ0 :: Γ) τ0 ē0 hX)
  refine ProphecyProcRedStar.sub hWFF hWFD hSub
    ⟨List.nil_subset _, (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ Γ _ τ ē hT).2⟩ ?_
  simpa [DegenerateCtx.fill] using hU

theorem RedStarAt.iteThen (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    (P' P2 : Proc) {X Y : Proc} (h : RedStarAt FSig D Θ X Y) :
    RedStarAt FSig D Θ (.ite P' X P2) (.ite P' Y P2) := by
  intro Γ τ ē hT
  obtain ⟨hP', hX, hP2⟩ := Network.lem_inv_ite FSig D Θ Γ P' X P2 τ ē hT
  have hCtx : TypedDegenerateCtx FSig D Θ Γ (.ifThen P' .hole P2) τ ē τ ē :=
    .ifThen Γ P' P2 .hole τ τ ē ē hP' hP2 (.hole _ _ _)
  have hU := ProphecyProcRedStar.under hWFF hWFD (.ifThen P' .hole P2) hCtx
    (by simpa [DegenerateCtx.tyCtx] using h Γ τ ē hX)
  simpa [DegenerateCtx.fill] using hU

theorem RedStarAt.iteElse (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    (P' P1 : Proc) {X Y : Proc} (h : RedStarAt FSig D Θ X Y) :
    RedStarAt FSig D Θ (.ite P' P1 X) (.ite P' P1 Y) := by
  intro Γ τ ē hT
  obtain ⟨hP', hP1, hX⟩ := Network.lem_inv_ite FSig D Θ Γ P' P1 X τ ē hT
  have hCtx : TypedDegenerateCtx FSig D Θ Γ (.ifElse P' P1 .hole) τ ē τ ē :=
    .ifElse Γ P' P1 .hole τ τ ē ē hP' hP1 (.hole _ _ _)
  have hU := ProphecyProcRedStar.under hWFF hWFD (.ifElse P' P1 .hole) hCtx
    (by simpa [DegenerateCtx.tyCtx] using h Γ τ ē hX)
  simpa [DegenerateCtx.fill] using hU

theorem RedStarAt.handleEff (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    (P' : Proc) (eff : Effect) (tx tk tr : Ty) (P_ret : Proc) {X Y : Proc}
    (h : RedStarAt FSig D Θ X Y) :
    RedStarAt FSig D Θ (.handle P' (.mk eff tx tk X tr P_ret))
      (.handle P' (.mk eff tx tk Y tr P_ret)) := by
  intro Γ τ ē hT
  obtain ⟨τ0, ē0, qs, sig, hSubT, hSubE, hSig, hName, hSigPs, hLen, hNodup, hEffTy, hContTy,
    hPs, hEffBody, hRetBody, hP⟩ := Network.lem_inv_handle FSig D hWFF hWFD Θ Γ _ _ τ ē hT
  have hCtx : TypedDegenerateCtx FSig D Θ Γ
      (.handle P' (.handler eff tx tk .hole tr P_ret)) τ0 ē0 τ0 ē0 :=
    .handleEff Γ P' eff tx tk tr .hole P_ret τ0 τ0 ē0 ē0 qs sig hSig hName hSigPs hLen hNodup
      hEffTy hContTy hPs (.hole _ _ _) hRetBody hP
  have hU := ProphecyProcRedStar.under hWFF hWFD _ hCtx
    (by simpa [DegenerateCtx.tyCtx] using h (tk :: tx :: Γ) τ0 ē0 hEffBody)
  refine ProphecyProcRedStar.sub hWFF hWFD hSubT hSubE ?_
  simpa [DegenerateCtx.fill, DegenerateHdlCtx.fill] using hU

theorem RedStarAt.handleRet (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    (P' : Proc) (eff : Effect) (tx tk tr : Ty) (P_eff : Proc) {X Y : Proc}
    (h : RedStarAt FSig D Θ X Y) :
    RedStarAt FSig D Θ (.handle P' (.mk eff tx tk P_eff tr X))
      (.handle P' (.mk eff tx tk P_eff tr Y)) := by
  intro Γ τ ē hT
  obtain ⟨τ0, ē0, qs, sig, hSubT, hSubE, hSig, hName, hSigPs, hLen, hNodup, hEffTy, hContTy,
    hPs, hEffBody, hRetBody, hP⟩ := Network.lem_inv_handle FSig D hWFF hWFD Θ Γ _ _ τ ē hT
  have hCtx : TypedDegenerateCtx FSig D Θ Γ
      (.handle P' (.return_ eff tx tk P_eff tr .hole)) τ0 ē0 τ0 ē0 :=
    .handleRet Γ P' eff tx tk tr P_eff .hole τ0 τ0 ē0 ē0 qs sig hSig hName hSigPs hLen hNodup
      hEffTy hContTy hPs hEffBody (.hole _ _ _) hP
  have hU := ProphecyProcRedStar.under hWFF hWFD _ hCtx
    (by simpa [DegenerateCtx.tyCtx] using h (tr :: Γ) τ0 ē0 hRetBody)
  refine ProphecyProcRedStar.sub hWFF hWFD hSubT hSubE ?_
  simpa [DegenerateCtx.fill, DegenerateHdlCtx.fill] using hU

-- ─── Offers, branch by branch ───────────────────────────────────────────────
--
-- A whole-offer `⇝*` cannot be split across a concatenation (a `prune` inside it
-- has no counterpart in the bigger offer), so the `ite`-observer merge needs the
-- branch-wise relation instead.

/-- Pairwise: same label, and the bodies related by `RedStarAt`. -/
def BranchSim (FSig : List EffSig) (D : List ProcDef) (Θ : Network.PCtx)
    (bs bs' : List (BrLabel × Proc)) : Prop :=
  List.Forall₂ (fun a b => a.1 = b.1 ∧ RedStarAt FSig D Θ a.2 b.2) bs bs'

theorem BranchSim.map_fst {bs bs' : List (BrLabel × Proc)} (h : BranchSim FSig D Θ bs bs') :
    bs.map Prod.fst = bs'.map Prod.fst := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp [hab.1, ih]

theorem BranchSim.append {bs1 bs1' bs2 bs2' : List (BrLabel × Proc)}
    (h1 : BranchSim FSig D Θ bs1 bs1') (h2 : BranchSim FSig D Θ bs2 bs2') :
    BranchSim FSig D Θ (bs1 ++ bs2) (bs1' ++ bs2') :=
  List.rel_append h1 h2

theorem RedStarAt.offerBranch (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    (q : PName) (before after : List (BrLabel × Proc)) (l : BrLabel) {X Y : Proc}
    (h : RedStarAt FSig D Θ X Y) :
    RedStarAt FSig D Θ (.offer q (before ++ (l, X) :: after))
      (.offer q (before ++ (l, Y) :: after)) := by
  intro Γ τ ē hT
  obtain ⟨hq, -, hBrs⟩ :=
    Network.lem_inv_offer FSig D Θ Γ q (before ++ (l, X) :: after) τ ē hT
  have hCtx : TypedDegenerateCtx FSig D Θ Γ (.offer q before l .hole after) τ ē τ ē := by
    refine .offer Γ q before after l .hole τ τ ē ē hq ?_ (.hole _ _ _)
    intro l' P' hmem
    refine hBrs l' P' ?_
    rcases List.mem_append.mp hmem with hm | hm
    · exact List.mem_append_left _ hm
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hm)
  have hX : TypedN FSig D Θ Γ X τ ē :=
    hBrs l X (List.mem_append_right _ List.mem_cons_self)
  have hU := ProphecyProcRedStar.under hWFF hWFD (.offer q before l .hole after) hCtx
    (by simpa [DegenerateCtx.tyCtx] using h Γ τ ē hX)
  simpa [DegenerateCtx.fill] using hU

theorem RedStarAt.select (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    (q : PName) (l : BrLabel) {X Y : Proc} (h : RedStarAt FSig D Θ X Y) :
    RedStarAt FSig D Θ (.select q l X) (.select q l Y) := by
  intro Γ τ ē hT
  obtain ⟨hq, hX⟩ := Network.lem_inv_choose Θ Γ q l X τ ē hT
  have hCtx : TypedDegenerateCtx FSig D Θ Γ (.degFrame (.select q l) .hole) τ ē τ ē :=
    .dfSelect Γ q l .hole τ τ ē ē hq (.hole _ _ _)
  have hU := ProphecyProcRedStar.under hWFF hWFD _ hCtx
    (by simpa [DegenerateCtx.tyCtx] using h Γ τ ē hX)
  simpa [DegenerateCtx.fill, DegenerateFrame.fill] using hU

private theorem RedStarAt.offer_aux (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    (q : PName) {bs bs' : List (BrLabel × Proc)} (h : BranchSim FSig D Θ bs bs') :
    ∀ before : List (BrLabel × Proc),
      RedStarAt FSig D Θ (.offer q (before ++ bs)) (.offer q (before ++ bs')) := by
  induction h with
  | nil => intro before; simpa using RedStarAt.rfl' _
  | @cons a b as bs hab hrest ih =>
      intro before
      have hStep : RedStarAt FSig D Θ (.offer q (before ++ a :: as))
          (.offer q (before ++ b :: as)) := by
        have := RedStarAt.offerBranch hWFF hWFD q before as a.1 hab.2
        rw [show (a.1, a.2) = a from rfl, hab.1] at this
        simpa using this
      have hRest := ih (before ++ [b])
      simp only [List.append_assoc, List.singleton_append] at hRest
      exact RedStarAt.trans hWFF hWFD hStep hRest

theorem RedStarAt.offer (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    (q : PName) {bs bs' : List (BrLabel × Proc)} (h : BranchSim FSig D Θ bs bs') :
    RedStarAt FSig D Θ (.offer q bs) (.offer q bs') := by
  simpa using RedStarAt.offer_aux hWFF hWFD q h []

/-- A branch of a recursive offer `μk:t. &_q{…}` (branch `handler-muoffer`); the branch
sits under the `μ`'s two binders. -/
theorem RedStarAt.muBranch (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    (t : Ty) (q : PName) (before after : List (BrLabel × Proc)) (l : BrLabel) {X Y : Proc}
    (h : RedStarAt FSig D Θ X Y) :
    RedStarAt FSig D Θ (.mu t (.offer q (before ++ (l, X) :: after)))
      (.mu t (.offer q (before ++ (l, Y) :: after))) := by
  intro Γ τ ē hT
  obtain ⟨ē0, τ0, hk, hPnk, hτ, hē, -, hBody⟩ := Network.lem_inv_mu FSig D hWFF hWFD hT
  obtain ⟨hq, -, hBrs⟩ :=
    Network.lem_inv_offer FSig D Θ _ q (before ++ (l, X) :: after) τ0 ē0 hBody
  have hCtx : TypedDegenerateCtx FSig D Θ Γ (.mu t q before l .hole after) τ0 ē0 τ0 ē0 := by
    refine .mu Γ t q before after l .hole τ0 τ0 ē0 ē0 hk hPnk hq ?_ (.hole _ _ _)
    intro l' P' hmem
    refine hBrs l' P' ?_
    rcases List.mem_append.mp hmem with hm | hm
    · exact List.mem_append_left _ hm
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hm)
  have hX : TypedN FSig D Θ (t :: .bot :: Γ) X τ0 ē0 :=
    hBrs l X (List.mem_append_right _ List.mem_cons_self)
  have hU := ProphecyProcRedStar.under hWFF hWFD (.mu t q before l .hole after) hCtx
    (by simpa [DegenerateCtx.tyCtx] using h (t :: .bot :: Γ) τ0 ē0 hX)
  exact ProphecyProcRedStar.sub hWFF hWFD hτ hē (by simpa [DegenerateCtx.fill] using hU)

private theorem RedStarAt.muOffer_aux (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    (t : Ty) (q : PName) {bs bs' : List (BrLabel × Proc)} (h : BranchSim FSig D Θ bs bs') :
    ∀ before : List (BrLabel × Proc),
      RedStarAt FSig D Θ (.mu t (.offer q (before ++ bs))) (.mu t (.offer q (before ++ bs'))) := by
  induction h with
  | nil => intro before; simpa using RedStarAt.rfl' _
  | @cons a b as bs hab hrest ih =>
      intro before
      have hStep : RedStarAt FSig D Θ (.mu t (.offer q (before ++ a :: as)))
          (.mu t (.offer q (before ++ b :: as))) := by
        have := RedStarAt.muBranch hWFF hWFD t q before as a.1 hab.2
        rw [show (a.1, a.2) = a from rfl, hab.1] at this
        simpa using this
      have hRest := ih (before ++ [b])
      simp only [List.append_assoc, List.singleton_append] at hRest
      exact RedStarAt.trans hWFF hWFD hStep hRest

theorem RedStarAt.muOffer (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    (t : Ty) (q : PName) {bs bs' : List (BrLabel × Proc)} (h : BranchSim FSig D Θ bs bs') :
    RedStarAt FSig D Θ (.mu t (.offer q bs)) (.mu t (.offer q bs')) := by
  simpa using RedStarAt.muOffer_aux hWFF hWFD t q h []

-- ─── The collapses ──────────────────────────────────────────────────────────
--
-- Each shape where projection and substitution disagree, and the steps that
-- close it.  Only the first needs `botLam`; the rest are ordinary `compute`s.

theorem RedStarAt.botLam : RedStarAt FSig D Θ (.val (.lam .bot (.val .bot))) (.val .bot) :=
  RedStarAt.ofRed (fun _ _ _ _ => .botLam)

theorem RedStarAt.appBot : RedStarAt FSig D Θ (.app (.val .bot) (.val .bot)) (.val .bot) :=
  RedStarAt.ofRed (fun _ _ _ _ => .compute _ _ (.pBot))

theorem RedStarAt.beta (t : Ty) (X : Proc) (w : Network.Val) :
    RedStarAt FSig D Θ (.app (.val (.lam t X)) (.val w)) (Network.substProc 0 w X) :=
  RedStarAt.ofRed (fun _ _ _ _ => .compute _ _ (.pApp t X w))

/-- `lam_in` becoming `lam_bot`: the λ's body collapses, then the λ itself. -/
theorem RedStarAt.lamCollapse (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {X : Proc} (h : RedStarAt FSig D Θ X (.val .bot)) :
    RedStarAt FSig D Θ (.val (.lam .bot X)) (.val .bot) :=
  RedStarAt.trans hWFF hWFD (RedStarAt.lam hWFF hWFD .bot h) RedStarAt.botLam

/-- `app_in` becoming `app_bot`: both sides collapse, then `pBot`. -/
theorem RedStarAt.appCollapse (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {a : Network.Val} {B : Proc}
    (ha : RedStarAt FSig D Θ (.val a) (.val .bot)) (hb : RedStarAt FSig D Θ B (.val .bot)) :
    RedStarAt FSig D Θ (.app (.val a) B) (.val .bot) := by
  refine RedStarAt.trans hWFF hWFD
    (RedStarAt.frame hWFF hWFD (.appL B) ha) (RedStarAt.trans hWFF hWFD ?_ RedStarAt.appBot)
  exact RedStarAt.frame hWFF hWFD (.appR .bot) hb

/-- `letIn_in` becoming `letIn_obs`, and `ite_obs_in` becoming `ite_obs_out`:
the argument collapses, leaving a degenerate `(λ x:⊥. •) ⊥` that β-reduces. -/
theorem RedStarAt.lamappCollapse (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {P1 P2 Q2 : Proc}
    (h1 : RedStarAt FSig D Θ P1 (.val .bot))
    (h2 : RedStarAt FSig D Θ P2 (Network.shiftProc 0 1 Q2)) :
    RedStarAt FSig D Θ (.app (.val (.lam .bot P2)) P1) Q2 := by
  refine RedStarAt.trans hWFF hWFD (RedStarAt.frame hWFF hWFD (.appR (.lam .bot P2)) h1) ?_
  refine RedStarAt.trans hWFF hWFD
    (RedStarAt.frame hWFF hWFD (.appL (.val .bot)) (RedStarAt.lam hWFF hWFD .bot h2)) ?_
  have hb := RedStarAt.beta (FSig := FSig) (D := D) (Θ := Θ) .bot
    (Network.shiftProc 0 1 Q2) .bot
  rwa [Network.lem_subst_shift_cancel] at hb

-- ─── Crossing a `⊥` binder ──────────────────────────────────────────────────
--
-- `letIn_obs` and `ite_obs_in` put the interesting term under a binder of type
-- `⊥` (that is exactly when those constructors apply).  Substituting `⊥` for
-- that binder is the inverse of the shift, so both directions are available
-- without a general strengthening lemma: `TypedN.bot` types `⊥` at `⊥`.

theorem prophecy_sub_star (hWFD : WFProcDefs FSig D)
    {Γ₁ Γ : Network.TyCtx} {w : Network.Val} {τ₂ : Ty} {ē₂ : List Effect}
    (hv : TypedN FSig D Θ Γ (.val w) τ₂ ē₂)
    {τ : Ty} {ē : List Effect} {P P' : Proc}
    (h : ProphecyProcRedStar FSig D Θ (Γ₁ ++ τ₂ :: Γ) τ ē P P') :
    ProphecyProcRedStar FSig D Θ (Γ₁ ++ Γ) τ ē
      (Network.substProc Γ₁.length w P) (Network.substProc Γ₁.length w P') := by
  induction h with
  | refl A => exact .refl _
  | trans A B C hStep _ ih =>
      rcases prophecy_sub hWFD hv hStep with h | h
      · exact .trans _ _ _ h ih
      · rw [h]; exact ih

theorem prophecyProcRedStar_shift (hWFD : WFProcDefs FSig D)
    {Γ₁ Δ Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P P' : Proc}
    (h : ProphecyProcRedStar FSig D Θ (Γ₁ ++ Γ) τ ē P P') :
    ProphecyProcRedStar FSig D Θ (Γ₁ ++ Δ ++ Γ) τ ē
      (Network.shiftProc Γ₁.length Δ.length P)
      (Network.shiftProc Γ₁.length Δ.length P') := by
  induction h with
  | refl A => exact .refl _
  | trans A B C hStep _ ih => exact .trans _ _ _ (prophecyProcRed_shift hWFD hStep) ih

/-- Pushing a relation across a shift at any cutoff.  When the context is long
enough to hold the inserted binder, strengthening recovers the unshifted typing;
when it is not, typing forces the shift to be the identity on both sides. -/
theorem RedStarAt.shift (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    (n : Nat) {A B : Proc} (h : RedStarAt FSig D Θ A B) :
    RedStarAt FSig D Θ (Network.shiftProc n 1 A) (Network.shiftProc n 1 B) := by
  intro Γ τ ē hT
  by_cases hlen : n < Γ.length
  · have hsplit : Γ = Γ.take n ++ [Γ[n]] ++ Γ.drop (n + 1) := by
      rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hlen,
        List.take_append_drop]
    have htake : (Γ.take n).length = n := by simp; omega
    have hA : TypedN FSig D Θ (Γ.take n ++ Γ.drop (n + 1)) A τ ē :=
      Network.lem_strengthening_general FSig D Θ (Γ.drop (n + 1)) [Γ[n]] (Γ.take n)
        _ τ ē (hsplit ▸ hT) A (by rw [htake]; rfl)
    have hS := prophecyProcRedStar_shift (Γ₁ := Γ.take n) (Δ := [Γ[n]]) hWFD (h _ τ ē hA)
    rw [htake] at hS
    rw [hsplit]
    simpa using hS
  · simp only [Nat.not_lt] at hlen
    -- pad the context so the inserted binder has somewhere to live
    have hpad : TypedN FSig D Θ (Γ ++ List.replicate (n + 1 - Γ.length) Ty.bot)
        (Network.shiftProc n 1 A) τ ē := by
      have hw := Network.lem_weakening_general FSig D Θ [] (List.replicate (n + 1 - Γ.length) Ty.bot)
        Γ _ τ ē (by simpa using hT)
      simp only [List.append_nil] at hw
      rwa [Network.lem_typed_shiftfree_proc hT _ _ (le_refl _)] at hw
    set Γp := Γ ++ List.replicate (n + 1 - Γ.length) Ty.bot with hΓp
    have hplen : n < Γp.length := by simp [hΓp]; omega
    have hsplit : Γp = Γp.take n ++ [Γp[n]] ++ Γp.drop (n + 1) := by
      rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hplen,
        List.take_append_drop]
    have htake : (Γp.take n).length = n := by simp; omega
    have hA' : TypedN FSig D Θ (Γp.take n ++ Γp.drop (n + 1)) A τ ē :=
      Network.lem_strengthening_general FSig D Θ (Γp.drop (n + 1)) [Γp[n]] (Γp.take n)
        _ τ ē (hsplit ▸ hpad) A (by rw [htake]; rfl)
    have hdrop : Γp.drop (n + 1) = [] := by simp [hΓp]; omega
    rw [hdrop, List.append_nil] at hA'
    have hAid : Network.shiftProc n 1 A = A :=
      Network.lem_typed_shiftfree_proc hA' n 1 (by rw [htake])
    rw [hAid] at hT ⊢
    have hS := h Γ τ ē hT
    have hB := preservation_prophecy_star hWFF hWFD hS hT
    rw [Network.lem_typed_shiftfree_proc hB n 1 hlen]
    exact hS

theorem BranchSim.shift (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D) (n : Nat) :
    ∀ {bs bs' : List (BrLabel × Proc)}, BranchSim FSig D Θ bs bs' →
      BranchSim FSig D Θ (Network.shiftBrs n 1 bs) (Network.shiftBrs n 1 bs')
  | [], [], _ => List.Forall₂.nil
  | (la, Pa) :: bs, (lb, Pb) :: bs', h => by
      cases h with
      | cons hab hrest =>
          simp only [Network.shiftBrs]
          exact List.Forall₂.cons ⟨hab.1, RedStarAt.shift hWFF hWFD n hab.2⟩
            (BranchSim.shift hWFF hWFD n hrest)

/-- Reading a relation back from under a `⊥` binder. -/
theorem RedStarAt.unshiftBot (hWFD : WFProcDefs FSig D) {A B : Proc}
    (h : RedStarAt FSig D Θ (Network.shiftProc 0 1 A) (Network.shiftProc 0 1 B)) :
    RedStarAt FSig D Θ A B := by
  intro Γ τ ē hT
  have hTs : TypedN FSig D Θ ([] ++ [Ty.bot] ++ Γ) (Network.shiftProc 0 1 A) τ ē := by
    simpa using Network.lem_weakening_general FSig D Θ Γ [Ty.bot] [] A τ ē (by simpa using hT)
  have hstar := h _ τ ē hTs
  have := prophecy_sub_star (Γ₁ := []) (w := .bot) (τ₂ := .bot) hWFD (.bot Θ Γ)
    (by simpa using hstar)
  simpa [Network.lem_subst_shift_cancel] using this

/-- …and pushing one in, under the `λ x:⊥.` that always wraps it. -/
theorem RedStarAt.lamBotShift (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {A B : Proc} (h : RedStarAt FSig D Θ A B) :
    RedStarAt FSig D Θ (.val (.lam .bot (Network.shiftProc 0 1 A)))
      (.val (.lam .bot (Network.shiftProc 0 1 B))) := by
  intro Γ τ ē hT
  obtain ⟨ē0, τ0, hSub, hX⟩ :=
    Network.lem_inv_lam FSig D Θ Γ .bot (Network.shiftProc 0 1 A) τ ē hT
  have hA : TypedN FSig D Θ Γ A τ0 ē0 := by
    have := Network.lem_varSub_proc_generalized FSig D Θ [] Γ (Network.shiftProc 0 1 A)
      .bot τ0 .bot ē0 [] (by simpa using hX) (.bot Θ Γ)
    simpa [Network.lem_subst_shift_cancel] using this
  have hstar : ProphecyProcRedStar FSig D Θ (.bot :: Γ) τ0 ē0
      (Network.shiftProc 0 1 A) (Network.shiftProc 0 1 B) := by
    simpa using prophecyProcRedStar_shift (Γ₁ := []) (Δ := [Ty.bot]) hWFD (h Γ τ0 ē0 hA)
  have hCtx : TypedDegenerateCtx FSig D Θ Γ (.lam .bot .hole) τ0 ē0 (.arrow .bot ē0 τ0) [] :=
    .lam Γ .bot τ0 ē0 .hole τ0 ē0 (.hole _ _ _) (Network.lem_TySub_pn_both Θ hSub).1
  have hU := ProphecyProcRedStar.under hWFF hWFD (.lam .bot .hole) hCtx
    (by simpa [DegenerateCtx.tyCtx] using hstar)
  refine ProphecyProcRedStar.sub hWFF hWFD hSub
    ⟨List.nil_subset _, (Network.lem_pn_in_pctx FSig D hWFF hWFD Θ Γ _ τ ē hT).2⟩ ?_
  simpa [DegenerateCtx.fill] using hU

theorem Network.substBrs_shiftBrs_comm (d : Nat) (w : Network.Val)
    (bs : List (BrLabel × Proc)) :
    Network.substBrs (d + 1) w (Network.shiftBrs 0 1 bs)
      = Network.shiftBrs 0 1 (Network.substBrs d w bs) := by
  simp only [Network.substBrs_eq_map, Network.shiftBrs_eq_map, List.map_map]
  refine List.map_congr_left ?_
  intro x _
  simp [Function.comp, Network.lem_subst_shift_comm_zero d w x.2 1]

theorem BranchSim.unshiftBot (hWFD : WFProcDefs FSig D) :
    ∀ {bs bs' : List (BrLabel × Proc)},
      BranchSim FSig D Θ (Network.shiftBrs 0 1 bs) (Network.shiftBrs 0 1 bs') →
      BranchSim FSig D Θ bs bs'
  | [], [], _ => List.Forall₂.nil
  | [], _ :: _, h => by simp [Network.shiftBrs, BranchSim] at h
  | _ :: _, [], h => by simp [Network.shiftBrs, BranchSim] at h
  | (la, Pa) :: bs, (lb, Pb) :: bs', h => by
      simp only [Network.shiftBrs, BranchSim] at h
      cases h with
      | cons hab hrest =>
          exact List.Forall₂.cons ⟨hab.1, RedStarAt.unshiftBot hWFD hab.2⟩
            (BranchSim.unshiftBot hWFD hrest)

/-- The `ite_obs_in → ite_obs_out` collapse: the condition vanishes and the
degenerate `(λ x:⊥. •) ⊥` β-reduces, undoing the shift. -/
theorem RedStarAt.lamappCollapseShift (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {P1 A B : Proc} (h1 : RedStarAt FSig D Θ P1 (.val .bot)) (h2 : RedStarAt FSig D Θ A B) :
    RedStarAt FSig D Θ (.app (.val (.lam .bot (Network.shiftProc 0 1 A))) P1) B := by
  refine RedStarAt.trans hWFF hWFD
    (RedStarAt.frame hWFF hWFD (.appR (.lam .bot (Network.shiftProc 0 1 A))) h1) ?_
  refine RedStarAt.trans hWFF hWFD
    (RedStarAt.frame hWFF hWFD (.appL (.val .bot)) (RedStarAt.lamBotShift hWFF hWFD h2)) ?_
  have hb := RedStarAt.beta (FSig := FSig) (D := D) (Θ := Θ) .bot
    (Network.shiftProc 0 1 B) .bot
  rwa [Network.lem_subst_shift_cancel] at hb

theorem Network.substBrs_shiftBrs_comm_gen (n d : Nat) (hnd : n ≤ d) (w : Network.Val)
    (bs : List (BrLabel × Proc)) :
    Network.substBrs (d + 1) w (Network.shiftBrs n 1 bs)
      = Network.shiftBrs n 1 (Network.substBrs d w bs) := by
  simp only [Network.substBrs_eq_map, Network.shiftBrs_eq_map, List.map_map]
  refine List.map_congr_left ?_
  intro x _
  simp [Function.comp, Network.lem_subst_shift_comm n d hnd w x.2]

/-- The canonical projection of a handler nobody at `p` participates in,
applied to `⊥`: one `pFix` unfolding and one β. -/
theorem RedStarAt.fixBotCollapse (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D) :
    RedStarAt FSig D Θ
      (.app (.val (.fix .bot .bot ((Proc.val (.lam .bot (Proc.val .bot))).app
        (Proc.val (.lam .bot ((Proc.val (.var 2)).app (Proc.val .bot))))))) (.val .bot))
      (.val .bot) := by
  refine RedStarAt.trans hWFF hWFD (RedStarAt.ofRed (fun _ _ _ _ => .compute _ _ (.pFix _ _ _ _)))
    ?_
  simp only [Network.substProc, Network.substVal]
  have hb := RedStarAt.beta (FSig := FSig) (D := D) (Θ := Θ) .bot (.val .bot) (.lam .bot
    (Network.substProc (0 + 1) Network.Val.bot
      (Network.substProc (1 + 1) (Network.Val.fix .bot .bot ((Proc.val (.lam .bot (Proc.val .bot))).app
        (Proc.val (.lam .bot ((Proc.val (.var 2)).app (Proc.val .bot)))))) ((Proc.val (.var 2)).app (Proc.val .bot)))))
  simp only [Network.substProc, Network.substVal] at hb ⊢
  exact hb

-- ─── de Bruijn bookkeeping for the variable case ────────────────────────────

private theorem choreo_substVal_var_eq (c : Nat) (W : Choreo.Val) :
    Choreo.substVal c W (.var c) = Choreo.shiftVal 0 c W := by
  simp [Choreo.substVal]

private theorem network_substVal_var_eq (c : Nat) (w : Network.Val) :
    Network.substVal c w (.var c) = Network.shiftVal 0 c w := by
  simp [Network.substVal]

private theorem choreo_substVal_var_ne {i c : Nat} (W : Choreo.Val) (h : i ≠ c) :
    Choreo.substVal c W (.var i) = .var (if i < c then i else i - 1) := by
  simp only [Choreo.substVal, beq_iff_eq, if_neg h]
  split_ifs <;> rfl

private theorem network_substVal_var_ne {i c : Nat} (w : Network.Val) (h : i ≠ c) :
    Network.substVal c w (.var i) = .var (if i < c then i else i - 1) := by
  simp only [Network.substVal, beq_iff_eq, if_neg h]
  split_ifs <;> rfl

/-- Rebuilding an `ite`-observer merge, with the reductions.  `MergeProc` only
looks at "both `⊥`" or "both `offer`s at the same peer", and the branch-wise
relation is exactly what survives the concatenation. -/
theorem merge_redStar (hWFF : WFEffSigs FSig) (hWFD : WFProcDefs FSig D)
    {i : Nat} {w : Network.Val} {A B C A' B' C' : Proc}
    (hM : MergeProc A B C) (hM' : MergeProc A' B' C')
    (hbotA : A = .val .bot → A' = .val .bot) (hbotB : B = .val .bot → B' = .val .bot)
    (hoA : ∀ q bs, A = .offer q bs → ∃ bs', A' = .offer q bs' ∧
      BranchSim FSig D Θ (Network.substBrs i w bs) bs')
    (hoB : ∀ q bs, B = .offer q bs → ∃ bs', B' = .offer q bs' ∧
      BranchSim FSig D Θ (Network.substBrs i w bs) bs') :
    RedStarAt FSig D Θ (Network.substProc i w C) C' ∧
      (∀ q bs, C = .offer q bs → ∃ bs', C' = .offer q bs' ∧
        BranchSim FSig D Θ (Network.substBrs i w bs) bs') := by
  cases hM with
  | merge_bot =>
      rw [hbotA rfl, hbotB rfl] at hM'
      cases hM' with
      | merge_bot =>
          exact ⟨by simpa [Network.substProc, Network.substVal] using RedStarAt.rfl' _,
            by intro q bs hx; simp at hx⟩
  | merge_offer bs1 bs2 q hne1 hne2 hdisj =>
      obtain ⟨bs1', hA', hS1⟩ := hoA q bs1 rfl
      obtain ⟨bs2', hB', hS2⟩ := hoB q bs2 rfl
      subst hA'; subst hB'
      cases hM' with
      | merge_offer _ _ _ hne1' hne2' hdisj' =>
          refine ⟨?_, ?_⟩
          · simp only [Network.substProc, Network.substBrs_append]
            exact RedStarAt.offer hWFF hWFD q (BranchSim.append hS1 hS2)
          · intro q'' bs hx
            simp only [Network.Proc.offer.injEq] at hx
            obtain ⟨rfl, rfl⟩ := hx
            exact ⟨bs1' ++ bs2', rfl, by
              rw [Network.substBrs_append]; exact BranchSim.append hS1 hS2⟩

-- ─── The main induction ─────────────────────────────────────────────────────
--
-- Both projections are given (`Projection/Substitution.lean` supplies the
-- second); the recursion is on the *source* projection derivation, and the
-- target one is inverted at each node.  Which constructor the target used is
-- exactly the case distinction that matters: `pn` can only shrink, so an `_in`
-- can become a `_bot`/`_obs` but never the reverse, and each of those four
-- shapes is one of the collapses above.

mutual

theorem proj_val_subst_red
    (F : List Choreo.CEffSig) (Dc : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F Dc)
    (hWFFn : WFEffSigs FSig) (hWFDn : WFProcDefs FSig D)
    (Θc : Choreo.PCtx) (Γ : List Choreo.Ty) (T : Choreo.Ty) (V : Choreo.Val) (p : PName)
    (hTV : Choreo.TypedC F Dc Θc Γ (.val V) T [])
    (v : Network.Val) (hPV : ProjVal F Dc hWFF hWFD p Γ V v)
    (Δ : List Choreo.Ty) (U : Choreo.Val) (u : Network.Val)
    (hU : ProjVal F Dc hWFF hWFD p (Δ ++ T :: Γ) U u)
    (u' : Network.Val)
    (hU' : ProjVal F Dc hWFF hWFD p (Δ ++ Γ) (Choreo.substVal Δ.length V U) u') :
    RedStarAt FSig D Θ (.val (Network.substVal Δ.length v u)) (.val u') :=
  match hU with
  | .var_in _ i hLookup hp => by
      by_cases hEq : i = Δ.length
      · subst hEq
        have hsh := ProjVal.shift (F := F) (D := Dc) (hWFF := hWFF) (hWFD := hWFD)
          (p := p) (Γ := Γ) Δ [] hPV
        simp only [List.nil_append, List.length_nil] at hsh
        rw [choreo_substVal_var_eq] at hU'
        rw [ProjVal.inj_eq hU' hsh, network_substVal_var_eq]
        exact RedStarAt.rfl' _
      · have hL := Choreo.getElem?_ctx_erase Δ Γ T i hEq
        rw [hLookup] at hL
        rw [choreo_substVal_var_ne V hEq] at hU'
        rw [ProjVal.inj_eq hU' (.var_in _ _ hL hp), network_substVal_var_ne v hEq]
        exact RedStarAt.rfl' _
  | .var_bot _ i hLookup hp => by
      by_cases hEq : i = Δ.length
      · subst hEq
        have hT : p ∉ pnTy T := by
          have hTT : (Δ ++ T :: Γ)[Δ.length]? = some T := by
            rw [List.getElem?_append_right (Nat.le_refl _)]; simp
          rw [hTT] at hLookup
          rw [Option.some.inj hLookup]; exact hp
        have hvbot : v = .bot :=
          (lem_proj_bot_val hPV).mpr
            (fun hx => hT (Choreo.lem_pn_subset_val F Dc hWFF hWFD Θc Γ V T [] hTV hx))
        subst hvbot
        have hsh := ProjVal.shift (F := F) (D := Dc) (hWFF := hWFF) (hWFD := hWFD)
          (p := p) (Γ := Γ) Δ [] hPV
        simp only [List.nil_append, List.length_nil] at hsh
        rw [choreo_substVal_var_eq] at hU'
        rw [ProjVal.inj_eq hU' hsh]
        simp only [Network.shiftVal, Network.substVal]
        exact RedStarAt.rfl' _
      · have hL := Choreo.getElem?_ctx_erase Δ Γ T i hEq
        rw [hLookup] at hL
        rw [choreo_substVal_var_ne V hEq] at hU'
        rw [ProjVal.inj_eq hU' (.var_bot _ _ hL hp)]
        simp only [Network.substVal]
        exact RedStarAt.rfl' _
  | .lam_in _ T' body bodyP hpc hb => by
      simp only [Choreo.substVal] at hU'
      cases hU' with
      | lam_in =>
          rename_i bodyQ hpc' hb'
          have hbody := (proj_choreo_subst_red F Dc hWFF hWFD hWFFn hWFDn Θc Γ T V p hTV v hPV
            (T' :: Δ) body bodyP hb bodyQ (by simpa using hb')).1
          simp only [Network.substVal]
          exact RedStarAt.lam hWFFn hWFDn (projTy T' p) (by simpa using hbody)
      | lam_bot =>
          rename_i bodyQ hpc' hb'
          rw [not_or] at hpc'
          have hbody := (proj_choreo_subst_red F Dc hWFF hWFD hWFFn hWFDn Θc Γ T V p hTV v hPV
            (T' :: Δ) body bodyP hb bodyQ (by simpa using hb')).1
          have hQbot : bodyQ = .val .bot := (lem_proj_bot hb').mpr hpc'.2
          rw [hQbot] at hbody
          simp only [Network.substVal, projTy_bot_of_not_mem hpc'.1]
          exact RedStarAt.lamCollapse hWFFn hWFDn (by simpa using hbody)
  | .lam_bot _ T' body bodyP hpc hb => by
      simp only [Choreo.substVal] at hU'
      cases hU' with
      | lam_in =>
          rename_i bodyQ hpc' hb'
          exact absurd hpc (by
            rcases hpc' with h | h
            · exact fun hx => hx (Or.inl h)
            · refine fun hx => hx (Or.inr ?_)
              have := Choreo.lem_varSub_pn_choreo F Dc hWFF hWFD Θc (T' :: Δ) Γ body V T hTV
              simp only [List.cons_append, List.length_cons] at this
              exact this h)
      | lam_bot =>
          rename_i bodyQ hpc' hb'
          simp only [Network.substVal]
          exact RedStarAt.rfl' _
  | .com_send _ q hpq => by
      rw [ProjVal.inj_eq hU' (.com_send (Δ ++ Γ) q hpq)]
      exact RedStarAt.rfl' _
  | .com_recv _ q hpq => by
      rw [ProjVal.inj_eq hU' (.com_recv (Δ ++ Γ) q hpq)]
      exact RedStarAt.rfl' _
  | .com_bot _ q r hq hr => by
      rw [ProjVal.inj_eq hU' (.com_bot (Δ ++ Γ) q r hq hr)]
      exact RedStarAt.rfl' _
  | .const_in _ c => by
      rw [ProjVal.inj_eq hU' (.const_in (Δ ++ Γ) c)]
      exact RedStarAt.rfl' _
  | .const_bot _ q c hne => by
      rw [ProjVal.inj_eq hU' (.const_bot (Δ ++ Γ) q c hne)]
      exact RedStarAt.rfl' _

theorem proj_choreo_subst_red
    (F : List Choreo.CEffSig) (Dc : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F Dc)
    (hWFFn : WFEffSigs FSig) (hWFDn : WFProcDefs FSig D)
    (Θc : Choreo.PCtx) (Γ : List Choreo.Ty) (T : Choreo.Ty) (V : Choreo.Val) (p : PName)
    (hTV : Choreo.TypedC F Dc Θc Γ (.val V) T [])
    (v : Network.Val) (hPV : ProjVal F Dc hWFF hWFD p Γ V v)
    (Δ : List Choreo.Ty) (M : Choreo.Choreo) (PM : Network.Proc)
    (hPM : ProjChoreo F Dc hWFF hWFD p (Δ ++ T :: Γ) M PM)
    (Q : Network.Proc)
    (hQ : ProjChoreo F Dc hWFF hWFD p (Δ ++ Γ) (Choreo.substChoreo Δ.length V M) Q) :
    RedStarAt FSig D Θ (Network.substProc Δ.length v PM) Q ∧
      (∀ q bs, PM = .offer q bs → ∃ bs', Q = .offer q bs' ∧
        BranchSim FSig D Θ (Network.substBrs Δ.length v bs) bs') :=
  match hPM with
  | .val _ w wP hw => by
      simp only [Choreo.substChoreo] at hQ
      cases hQ with
      | val _ _ wQ hwQ =>
          refine ⟨?_, by intro q bs hx; simp at hx⟩
          simpa [Network.substProc] using
            proj_val_subst_red F Dc hWFF hWFD hWFFn hWFDn Θc Γ T V p hTV v hPV Δ w wP hw _ hwQ
  | .app_in _ W M0 w P0 hpc h1 h2 => by
      obtain ⟨wQ, hwQ⟩ :=
        proj_val_subst_total F Dc hWFF hWFD Θc Γ T V p hTV v hPV Δ W w h1
      obtain ⟨Q0, hQ0, -⟩ :=
        proj_choreo_subst_total F Dc hWFF hWFD Θc Γ T V p hTV v hPV Δ M0 P0 h2
      have hval := proj_val_subst_red F Dc hWFF hWFD hWFFn hWFDn Θc Γ T V p hTV v hPV
        Δ W w h1 wQ hwQ
      have harg := (proj_choreo_subst_red F Dc hWFF hWFD hWFFn hWFDn Θc Γ T V p hTV v hPV
        Δ M0 P0 h2 Q0 hQ0).1
      by_cases hc : p ∈ pnVal (Δ ++ Γ) (Choreo.substVal Δ.length V W) ∨
          p ∈ pnChoreo (Δ ++ Γ) (Choreo.substChoreo Δ.length V M0)
      · rw [ProjChoreo.inj_eq hQ (.app_in _ _ _ _ _ hc hwQ hQ0)]
        refine ⟨?_, by intro q bs hx; simp at hx⟩
        simp only [Network.substProc]
        exact RedStarAt.trans hWFFn hWFDn
          (RedStarAt.frame hWFFn hWFDn (.appL (Network.substProc Δ.length v P0)) hval)
          (RedStarAt.frame hWFFn hWFDn (.appR wQ) harg)
      · rw [ProjChoreo.inj_eq hQ (.app_bot _ _ _ _ _ hc hwQ hQ0)]
        rw [not_or] at hc
        rw [(lem_proj_bot_val hwQ).mpr hc.1] at hval
        rw [(lem_proj_bot hQ0).mpr hc.2] at harg
        refine ⟨?_, by intro q bs hx; simp at hx⟩
        simp only [Network.substProc]
        exact RedStarAt.appCollapse hWFFn hWFDn hval harg
  | .app_bot _ W M0 w P0 hpc h1 h2 => by
      obtain ⟨wQ, hwQ⟩ :=
        proj_val_subst_total F Dc hWFF hWFD Θc Γ T V p hTV v hPV Δ W w h1
      obtain ⟨Q0, hQ0, -⟩ :=
        proj_choreo_subst_total F Dc hWFF hWFD Θc Γ T V p hTV v hPV Δ M0 P0 h2
      have hPnV := Choreo.lem_varSub_pn_choreo_val F Dc hWFF hWFD Θc Δ Γ W V T hTV
      have hPnM := Choreo.lem_varSub_pn_choreo F Dc hWFF hWFD Θc Δ Γ M0 V T hTV
      have hc : ¬(p ∈ pnVal (Δ ++ Γ) (Choreo.substVal Δ.length V W) ∨
          p ∈ pnChoreo (Δ ++ Γ) (Choreo.substChoreo Δ.length V M0)) := by
        rw [not_or] at hpc ⊢
        exact ⟨fun h => hpc.1 (hPnV h), fun h => hpc.2 (hPnM h)⟩
      rw [ProjChoreo.inj_eq hQ (.app_bot _ _ _ _ _ hc hwQ hQ0)]
      exact ⟨by simpa [Network.substProc, Network.substVal] using RedStarAt.rfl' _,
        by intro q bs hx; simp at hx⟩
  | .letIn_in _ T' M1 M2 P1 P2 hpc h1 h2 => by
      obtain ⟨Q1, hQ1, -⟩ :=
        proj_choreo_subst_total F Dc hWFF hWFD Θc Γ T V p hTV v hPV Δ M1 P1 h1
      obtain ⟨Q2, hQ2, -⟩ :=
        proj_choreo_subst_total F Dc hWFF hWFD Θc Γ T V p hTV v hPV (T' :: Δ) M2 P2 h2
      have harg := (proj_choreo_subst_red F Dc hWFF hWFD hWFFn hWFDn Θc Γ T V p hTV v hPV
        Δ M1 P1 h1 Q1 hQ1).1
      have hbody := (proj_choreo_subst_red F Dc hWFF hWFD hWFFn hWFDn Θc Γ T V p hTV v hPV
        (T' :: Δ) M2 P2 h2 Q2 hQ2).1
      simp only [List.cons_append, List.length_cons] at hQ2 hbody
      by_cases hc : p ∈ pnTy T' ∨ p ∈ pnChoreo (Δ ++ Γ) (Choreo.substChoreo Δ.length V M1)
      · rw [ProjChoreo.inj_eq hQ (.letIn_in _ T' _ _ _ _ hc hQ1 hQ2)]
        refine ⟨?_, by intro q bs hx; simp at hx⟩
        simp only [Network.substProc, Network.substVal]
        exact RedStarAt.trans hWFFn hWFDn
          (RedStarAt.frame hWFFn hWFDn (.appL (Network.substProc Δ.length v P1))
            (RedStarAt.lam hWFFn hWFDn (projTy T' p) hbody))
          (RedStarAt.frame hWFFn hWFDn (.appR (.lam (projTy T' p) Q2)) harg)
      · obtain ⟨Q2', rfl⟩ := lem_proj_shift_recover hQ2 (fun h => hc (Or.inl h))
        rw [ProjChoreo.inj_eq hQ (.letIn_obs _ T' _ _ _ hc hQ2)]
        rw [not_or] at hc
        rw [(lem_proj_bot hQ1).mpr hc.2] at harg
        refine ⟨?_, by intro q bs hx; simp at hx⟩
        simp only [Network.substProc, Network.substVal, projTy_bot_of_not_mem hc.1]
        exact RedStarAt.lamappCollapse hWFFn hWFDn harg hbody
  | .letIn_obs _ T' M1 M2 P2 hpc h2 => by
      have hPnM := Choreo.lem_varSub_pn_choreo F Dc hWFF hWFD Θc Δ Γ M1 V T hTV
      have hc : ¬(p ∈ pnTy T' ∨
          p ∈ pnChoreo (Δ ++ Γ) (Choreo.substChoreo Δ.length V M1)) := by
        rw [not_or] at hpc ⊢
        exact ⟨hpc.1, fun h => hpc.2 (hPnM h)⟩
      obtain ⟨Q2, hQ2, hS2⟩ := proj_choreo_subst_total F Dc hWFF hWFD Θc Γ T V p hTV v hPV
        (T' :: Δ) M2 _ h2
      have hbody := (proj_choreo_subst_red F Dc hWFF hWFD hWFFn hWFDn Θc Γ T V p hTV v hPV
        (T' :: Δ) M2 _ h2 Q2 hQ2).2
      have hbody1 := (proj_choreo_subst_red F Dc hWFF hWFD hWFFn hWFDn Θc Γ T V p hTV v hPV
        (T' :: Δ) M2 _ h2 Q2 hQ2).1
      simp only [List.cons_append, List.length_cons] at hQ2 hbody hbody1
      obtain ⟨Q2', rfl⟩ := lem_proj_shift_recover hQ2 (fun h => hc (Or.inl h))
      rw [ProjChoreo.inj_eq hQ (.letIn_obs _ T' _ _ _ hc hQ2)]
      refine ⟨?_, ?_⟩
      · refine RedStarAt.unshiftBot hWFDn ?_
        rw [← Network.lem_subst_shift_comm_zero Δ.length v P2 1]
        exact hbody1
      · intro q bs hx
        subst hx
        obtain ⟨bs'', hQeq, hSim⟩ := hbody q (Network.shiftBrs 0 1 bs) (by
          simp [Network.shiftProc])
        obtain ⟨bs0, rfl, rfl⟩ := Network.shiftProc_eq_offer_iff.mp hQeq
        refine ⟨bs0, rfl, ?_⟩
        refine BranchSim.unshiftBot hWFDn ?_
        rwa [Network.substBrs_shiftBrs_comm] at hSim
  | .ite_owner _ M0 M1 M2 PM0 PM1 PM2 h0 h1 h2 => by
      obtain ⟨Q0, hQ0, -⟩ :=
        proj_choreo_subst_total F Dc hWFF hWFD Θc Γ T V p hTV v hPV Δ M0 PM0 h0
      obtain ⟨Q1, hQ1, -⟩ :=
        proj_choreo_subst_total F Dc hWFF hWFD Θc Γ T V p hTV v hPV Δ M1 PM1 h1
      obtain ⟨Q2, hQ2, -⟩ :=
        proj_choreo_subst_total F Dc hWFF hWFD Θc Γ T V p hTV v hPV Δ M2 PM2 h2
      have r0 := (proj_choreo_subst_red F Dc hWFF hWFD hWFFn hWFDn Θc Γ T V p hTV v hPV
        Δ M0 PM0 h0 Q0 hQ0).1
      have r1 := (proj_choreo_subst_red F Dc hWFF hWFD hWFFn hWFDn Θc Γ T V p hTV v hPV
        Δ M1 PM1 h1 Q1 hQ1).1
      have r2 := (proj_choreo_subst_red F Dc hWFF hWFD hWFFn hWFDn Θc Γ T V p hTV v hPV
        Δ M2 PM2 h2 Q2 hQ2).1
      rw [ProjChoreo.inj_eq hQ (.ite_owner _ _ _ _ _ _ _ hQ0 hQ1 hQ2)]
      refine ⟨?_, by intro q bs hx; simp at hx⟩
      simp only [Network.substProc]
      refine RedStarAt.trans hWFFn hWFDn
        (RedStarAt.frame hWFFn hWFDn
          (.ite (Network.substProc Δ.length v PM1) (Network.substProc Δ.length v PM2)) r0)
        (RedStarAt.trans hWFFn hWFDn
          (RedStarAt.iteThen hWFFn hWFDn Q0 (Network.substProc Δ.length v PM2) r1)
          (RedStarAt.iteElse hWFFn hWFDn Q0 Q1 r2))
  | .ite_obs_in _ M0 M1 M2 PM0 PM1 PM2 merged hpM q hpq h0 h1 h2 hMerge => by
      obtain ⟨Q0, hQ0, -⟩ :=
        proj_choreo_subst_total F Dc hWFF hWFD Θc Γ T V p hTV v hPV Δ M0 PM0 h0
      obtain ⟨Q1, hQ1, hS1⟩ :=
        proj_choreo_subst_total F Dc hWFF hWFD Θc Γ T V p hTV v hPV Δ M1 PM1 h1
      obtain ⟨Q2, hQ2, hS2⟩ :=
        proj_choreo_subst_total F Dc hWFF hWFD Θc Γ T V p hTV v hPV Δ M2 PM2 h2
      obtain ⟨merged', hMerge', -, -⟩ := MergeProc.subst_lift hMerge
        (proj_subst_bot_clause hTV h1 hQ1) (proj_subst_bot_clause hTV h2 hQ2) hS1 hS2
      have r0 := (proj_choreo_subst_red F Dc hWFF hWFD hWFFn hWFDn Θc Γ T V p hTV v hPV
        Δ M0 PM0 h0 Q0 hQ0).1
      have o1 := (proj_choreo_subst_red F Dc hWFF hWFD hWFFn hWFDn Θc Γ T V p hTV v hPV
        Δ M1 PM1 h1 Q1 hQ1).2
      have o2 := (proj_choreo_subst_red F Dc hWFF hWFD hWFFn hWFDn Θc Γ T V p hTV v hPV
        Δ M2 PM2 h2 Q2 hQ2).2
      obtain ⟨rM, -⟩ := merge_redStar hWFFn hWFDn hMerge hMerge'
        (proj_subst_bot_clause hTV h1 hQ1) (proj_subst_bot_clause hTV h2 hQ2) o1 o2
      have hcomm := Network.lem_subst_shift_comm_zero Δ.length v merged 1
      by_cases hc : p ∈ pnChoreo (Δ ++ Γ) (Choreo.substChoreo Δ.length V M0)
      · rw [ProjChoreo.inj_eq hQ
          (.ite_obs_in _ _ _ _ _ _ _ _ hc q hpq hQ0 hQ1 hQ2 hMerge')]
        refine ⟨?_, by intro q' bs hx; simp at hx⟩
        simp only [Network.substProc, Network.substVal]
        rw [hcomm]
        exact RedStarAt.trans hWFFn hWFDn
          (RedStarAt.frame hWFFn hWFDn (.appL (Network.substProc Δ.length v PM0))
            (RedStarAt.lamBotShift hWFFn hWFDn rM))
          (RedStarAt.frame hWFFn hWFDn (.appR (.lam .bot (Network.shiftProc 0 1 merged'))) r0)
      · rw [ProjChoreo.inj_eq hQ (.ite_obs_out _ _ _ _ _ _ _ hc q hpq hQ1 hQ2 hMerge')]
        rw [(lem_proj_bot hQ0).mpr hc] at r0
        refine ⟨?_, by intro q' bs hx; simp at hx⟩
        simp only [Network.substProc, Network.substVal]
        rw [hcomm]
        exact RedStarAt.lamappCollapseShift hWFFn hWFDn r0 rM
  | .ite_obs_out _ M0 M1 M2 PM1 PM2 merged hpM q hpq h1 h2 hMerge => by
      obtain ⟨Q1, hQ1, hS1⟩ :=
        proj_choreo_subst_total F Dc hWFF hWFD Θc Γ T V p hTV v hPV Δ M1 PM1 h1
      obtain ⟨Q2, hQ2, hS2⟩ :=
        proj_choreo_subst_total F Dc hWFF hWFD Θc Γ T V p hTV v hPV Δ M2 PM2 h2
      obtain ⟨merged', hMerge', -, -⟩ := MergeProc.subst_lift hMerge
        (proj_subst_bot_clause hTV h1 hQ1) (proj_subst_bot_clause hTV h2 hQ2) hS1 hS2
      have o1 := (proj_choreo_subst_red F Dc hWFF hWFD hWFFn hWFDn Θc Γ T V p hTV v hPV
        Δ M1 PM1 h1 Q1 hQ1).2
      have o2 := (proj_choreo_subst_red F Dc hWFF hWFD hWFFn hWFDn Θc Γ T V p hTV v hPV
        Δ M2 PM2 h2 Q2 hQ2).2
      obtain ⟨rM, oM⟩ := merge_redStar hWFFn hWFDn hMerge hMerge'
        (proj_subst_bot_clause hTV h1 hQ1) (proj_subst_bot_clause hTV h2 hQ2) o1 o2
      have hc : p ∉ pnChoreo (Δ ++ Γ) (Choreo.substChoreo Δ.length V M0) := fun h =>
        hpM (Choreo.lem_varSub_pn_choreo F Dc hWFF hWFD Θc Δ Γ M0 V T hTV h)
      rw [ProjChoreo.inj_eq hQ (.ite_obs_out _ _ _ _ _ _ _ hc q hpq hQ1 hQ2 hMerge')]
      exact ⟨rM, oM⟩
  | .select_sender _ q l M0 PM0 hpq h0 => by
      simp only [Choreo.substChoreo] at hQ
      cases hQ with
      | select_sender _ _ _ _ Q0 hpq' h0' =>
          refine ⟨?_, by intro q' bs hx; simp at hx⟩
          simpa [Network.substProc] using
            RedStarAt.select hWFFn hWFDn q l
              (proj_choreo_subst_red F Dc hWFF hWFD hWFFn hWFDn Θc Γ T V p hTV v hPV
                Δ M0 PM0 h0 Q0 h0').1
      | select_receiver _ _ _ _ _ hpq' _ => exact absurd rfl hpq'
      | select_obs _ _ _ _ _ _ hpq' _ _ => exact absurd rfl hpq'
  | .select_receiver _ q l M0 PM0 hpq h0 => by
      simp only [Choreo.substChoreo] at hQ
      cases hQ with
      | select_sender _ _ _ _ _ hpq' _ => exact absurd rfl hpq'
      | select_receiver _ _ _ _ Q0 hpq' h0' =>
          have hb := (proj_choreo_subst_red F Dc hWFF hWFD hWFFn hWFDn Θc Γ T V p hTV v hPV
            Δ M0 PM0 h0 Q0 h0').1
          refine ⟨?_, ?_⟩
          · simpa [Network.substProc, Network.substBrs] using
              RedStarAt.offerBranch hWFFn hWFDn q [] [] l hb
          · intro q' bs hx
            simp only [Network.Proc.offer.injEq] at hx
            obtain ⟨rfl, rfl⟩ := hx
            exact ⟨[(l, Q0)], rfl, by
              simp only [Network.substBrs, BranchSim]
              exact List.Forall₂.cons ⟨rfl, hb⟩ List.Forall₂.nil⟩
      | select_obs _ _ _ _ _ _ _ hpr' _ => exact absurd rfl hpr'
  | .select_obs _ q r l M0 PM0 hpq hpr h0 => by
      simp only [Choreo.substChoreo] at hQ
      cases hQ with
      | select_sender _ _ _ _ _ hpq' _ => exact absurd rfl hpq
      | select_receiver _ _ _ _ _ hpq' _ => exact absurd rfl hpr
      | select_obs =>
          rename_i hpq' hpr' h0'
          exact proj_choreo_subst_red F Dc hWFF hWFD hWFFn hWFDn Θc Γ T V p hTV v hPV
            Δ M0 PM0 h0 _ h0'
  | .handle_in _ M0 h PM0 nh hps h0 hh => by
      cases hh with
      | mk _ eff tx tk tr effBody retBody eff' bodyEff bodyRet hEff' hEffBody hRetBody =>
      obtain ⟨Q0, hQ0, -⟩ :=
        proj_choreo_subst_total F Dc hWFF hWFD Θc Γ T V p hTV v hPV Δ M0 PM0 h0
      obtain ⟨QE, hQE, -⟩ := proj_choreo_subst_total F Dc hWFF hWFD Θc Γ T V p hTV v hPV
        (tk :: tx :: Δ) effBody bodyEff hEffBody
      obtain ⟨QR, hQR, -⟩ := proj_choreo_subst_total F Dc hWFF hWFD Θc Γ T V p hTV v hPV
        (tr :: Δ) retBody bodyRet hRetBody
      have r0 := (proj_choreo_subst_red F Dc hWFF hWFD hWFFn hWFDn Θc Γ T V p hTV v hPV
        Δ M0 PM0 h0 Q0 hQ0).1
      have rE := (proj_choreo_subst_red F Dc hWFF hWFD hWFFn hWFDn Θc Γ T V p hTV v hPV
        (tk :: tx :: Δ) effBody bodyEff hEffBody QE hQE).1
      have rR := (proj_choreo_subst_red F Dc hWFF hWFD hWFFn hWFDn Θc Γ T V p hTV v hPV
        (tr :: Δ) retBody bodyRet hRetBody QR hQR).1
      simp only [List.cons_append, List.length_cons] at hQE hQR rE rR
      have hnh' : ProjHandlerInScope F Dc hWFF hWFD p (Δ ++ Γ)
          (Choreo.substCHandler Δ.length V (.mk eff tx tk effBody tr retBody)) _ :=
        .mk (Δ ++ Γ) eff tx tk tr _ _ eff' QE QR hEff' hQE hQR
      rw [ProjChoreo.inj_eq hQ (.handle_in _ _ _ _ _ hps hQ0 hnh')]
      refine ⟨?_, by intro q bs hx; simp at hx⟩
      simp only [Network.substProc, Network.substHandler]
      refine RedStarAt.trans hWFFn hWFDn
        (RedStarAt.handleEff hWFFn hWFDn _ eff' (projTy tx p) (projTy tk p) (projTy tr p) _ rE)
        (RedStarAt.trans hWFFn hWFDn
          (RedStarAt.handleRet hWFFn hWFDn _ eff' (projTy tx p) (projTy tk p) (projTy tr p) _ rR)
          (RedStarAt.frame hWFFn hWFDn (.handle (.mk eff' (projTy tx p) (projTy tk p) QE
            (projTy tr p) QR)) r0))
  | .handle_handler _ M0 h muProc hps hpm hpn hh => by
      cases hh with
      | mk _ eff tx tk tr effBody retBody bodyEff bodyRet merged hEffBody hRetBody hMerge =>
      obtain ⟨QE, hQE, hSE⟩ := proj_choreo_subst_total F Dc hWFF hWFD Θc Γ T V p hTV v hPV
        (tk :: tx :: Δ) effBody bodyEff hEffBody
      obtain ⟨QR, hQR, hSR⟩ := proj_choreo_subst_total F Dc hWFF hWFD Θc Γ T V p hTV v hPV
        (tr :: Δ) retBody bodyRet hRetBody
      have hbE := proj_subst_bot_clause hTV hEffBody hQE
      have hbR := proj_subst_bot_clause hTV hRetBody hQR
      have oE := (proj_choreo_subst_red F Dc hWFF hWFD hWFFn hWFDn Θc Γ T V p hTV v hPV
        (tk :: tx :: Δ) effBody bodyEff hEffBody QE hQE).2
      have oR := (proj_choreo_subst_red F Dc hWFF hWFD hWFFn hWFDn Θc Γ T V p hTV v hPV
        (tr :: Δ) retBody bodyRet hRetBody QR hQR).2
      simp only [List.cons_append, List.length_cons] at hQE hQR oE oR
      have hbotB : Network.shiftProc 0 1 bodyRet = .val .bot →
          Network.shiftProc 0 1 QR = .val .bot := fun hx =>
        Network.shiftProc_eq_bot_iff.mpr (hbR (Network.shiftProc_eq_bot_iff.mp hx))
      obtain ⟨merged', hMerge', -, -⟩ := MergeProc.subst_lift hMerge hbE hbotB
        hSE (SameOffer.shift 0 1 hSR)
      have hoA : ∀ q bs, bodyEff = .offer q bs → ∃ bs', QE = .offer q bs' ∧
          BranchSim FSig D Θ (Network.substBrs (Δ.length + 2) v bs) bs' := by
        intro q bs hx
        simpa using oE q bs hx
      have hoB : ∀ q bs, Network.shiftProc 0 1 bodyRet = .offer q bs →
          ∃ bs', Network.shiftProc 0 1 QR = .offer q bs' ∧
            BranchSim FSig D Θ (Network.substBrs (Δ.length + 2) v bs) bs' := by
        intro q bs hx
        obtain ⟨bs0, rfl, rfl⟩ := Network.shiftProc_eq_offer_iff.mp hx
        obtain ⟨bs0', rfl, hsim⟩ := oR q bs0 rfl
        refine ⟨Network.shiftBrs 0 1 bs0', by simp [Network.shiftProc], ?_⟩
        rw [Network.substBrs_shiftBrs_comm_gen 0 (Δ.length + 1) (by omega)]
        exact BranchSim.shift hWFFn hWFDn 0 hsim
      obtain ⟨-, hoC⟩ := merge_redStar hWFFn hWFDn hMerge hMerge' hbE hbotB hoA hoB
      -- the `μ`: only `merged` changes inside it
      have hmu : RedStarAt FSig D Θ
          (Network.substProc Δ.length v (.mu (projTy tk p) merged))
          (.mu (projTy tk p) merged') := by
        simp only [Network.substProc]
        generalize hA : bodyEff = A at hMerge hbE
        generalize hB : Network.shiftProc 0 1 bodyRet = B at hMerge hbotB
        cases hMerge with
        | merge_bot =>
            rw [hbE rfl, hbotB rfl] at hMerge'
            cases hMerge'
            simpa [Network.substProc, Network.substVal] using RedStarAt.rfl' _
        | merge_offer bs1 bs2 q _ _ _ =>
            obtain ⟨bs', rfl, hsim⟩ := hoC q _ rfl
            simp only [Network.substProc]
            exact RedStarAt.muOffer hWFFn hWFDn _ q hsim
      have hfp' : ProjHandlerOutOfScope F Dc hWFF hWFD p (Δ ++ Γ)
          (Choreo.substCHandler Δ.length V (.mk eff tx tk effBody tr retBody)) _ :=
        .mk (Δ ++ Γ) eff tx tk tr _ _ QE QR merged' hQE hQR hMerge'
      have hps' : p ∉ (Choreo.substCHandler Δ.length V (.mk eff tx tk effBody tr retBody)).eff.params := by
        rw [Choreo.substCHandler_eff]; exact hps
      have hpm' : p ∉ pnChoreo (Δ ++ Γ) (Choreo.substChoreo Δ.length V M0) := fun hx =>
        hpm (Choreo.lem_varSub_pn_choreo F Dc hWFF hWFD Θc Δ Γ M0 V T hTV hx)
      by_cases hc : p ∈ pnChoreo (Δ ++ Γ) (Choreo.substChoreo Δ.length V M0) ∪
          pnCHandler (Δ ++ Γ) (Choreo.substCHandler Δ.length V (.mk eff tx tk effBody tr retBody))
      · rw [ProjChoreo.inj_eq hQ (.handle_handler _ _ _ _ hps' hpm' hc hfp')]
        exact ⟨hmu, by intro q bs hx; simp at hx⟩
      · rw [ProjChoreo.inj_eq hQ (.handle_bot _ _ _ hps' hc)]
        simp only [Finset.mem_union, not_or] at hc
        rw [projHandlerOutOfScope_bot hfp' hc.2] at hmu
        -- the all-`⊥` recursive offer steps to `⊥` (`muBot`)
        exact ⟨RedStarAt.trans hWFFn hWFDn hmu
          (RedStarAt.ofRed (fun _ _ _ _ => .compute _ _ (.muBot _))),
          by intro q bs hx; simp at hx⟩
  | .handle_bot _ M0 h hps hpn => by
      have hPn := Choreo.lem_varSub_pn_choreo F Dc hWFF hWFD Θc Δ Γ (.handle M0 h) V T hTV
      simp only [Choreo.substChoreo, pnChoreo] at hPn
      have hc : p ∉ pnChoreo (Δ ++ Γ) (Choreo.substChoreo Δ.length V M0) ∪
          pnCHandler (Δ ++ Γ) (Choreo.substCHandler Δ.length V h) := fun hx => hpn (hPn hx)
      rw [ProjChoreo.inj_eq hQ
        (.handle_bot _ _ _ (by rw [Choreo.substCHandler_eff]; exact hps) hc)]
      exact ⟨by simpa [Network.substProc, Network.substVal] using RedStarAt.rfl' _,
        by intro q bs hx; simp at hx⟩
  | .raise_in _ eff e W w hE hw => by
      simp only [Choreo.substChoreo] at hQ
      cases hQ with
      | raise_in _ _ e' _ wQ hE' hwQ =>
          obtain rfl : e' = e := Option.some.inj (hE' ▸ hE)
          refine ⟨?_, by intro q bs hx; simp at hx⟩
          simpa [Network.substProc] using
            RedStarAt.frame hWFFn hWFDn (.raise _)
              (proj_val_subst_red F Dc hWFF hWFD hWFFn hWFDn Θc Γ T V p hTV v hPV Δ W w hw _ hwQ)
      | raise_bot _ _ _ hE' hpc => rw [hE] at hE'; simp at hE'
  | .raise_bot _ eff W hE hpc => by
      simp only [Choreo.substChoreo] at hQ
      cases hQ with
      | raise_in _ _ e' _ wQ hE' hwQ => rw [hE] at hE'; simp at hE'
      | raise_bot _ _ _ hE' hpc' =>
          exact ⟨by simpa [Network.substProc] using RedStarAt.rfl' _,
            by intro q bs hx; simp at hx⟩
  | .call_in _ f ps i hidx => by
      rw [ProjChoreo.inj_eq hQ (.call_in (Δ ++ Γ) f ps i hidx)]
      exact ⟨by simpa [Network.substProc] using RedStarAt.rfl' _,
        by intro q bs hx; simp at hx⟩
  | .call_bot _ f ps hidx => by
      rw [ProjChoreo.inj_eq hQ (.call_bot (Δ ++ Γ) f ps hidx)]
      exact ⟨by simpa [Network.substProc] using RedStarAt.rfl' _,
        by intro q bs hx; simp at hx⟩

end

end Choreff

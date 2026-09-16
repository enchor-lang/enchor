import Choreff.Projection.Substitution
import Choreff.Prophecy.Defs
import Choreff.Prophecy.Ctx
import Choreff.Prophecy.Preservation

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

namespace Choreff

open Network (Proc Ty TypedN EffSig ProcDef WFProcDefs WFEffSigs)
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

end Choreff

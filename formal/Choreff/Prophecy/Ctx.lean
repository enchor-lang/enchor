import Choreff.Network.Properties
import Choreff.Prophecy.Defs

-- Structural algebra for prophecy contexts.
--
-- `DegenerateCtx`/`DegenerateHdlCtx` (Prophecy/Defs.lean) are one-hole contexts
-- over `Proc`.  This file gives them the three operations every prophecy proof
-- in the appendix needs:
--
--   * composition (`comp`), so a `ProphecyProcRed` step can be re-plugged under
--     an outer context — the congruence rule the handwritten proofs use
--     silently whenever they say "by taking 𝒞 = …";
--   * `depth`, the number of binders on the path to the hole, together with
--     `subst`/`shift`, which push a de Bruijn substitution through a context.
--     In the appendix these are the "if x = x₁ … otherwise" splits at every
--     binder case; under de Bruijn they collapse into `depth` bookkeeping.
--
-- Also collects the missing closure properties of `ProphecyProcRedStar`.

namespace Choreff.Network

-- ─── Substitution for `Frame`/`EvalCtx` ──────────────────────────────────────
-- The `substProc` counterparts of `shiftFrame`/`shiftEvalCtx`
-- (Network/Semantics.lean).  An `EvalCtx` never binds around its hole, so the
-- index is unchanged as substitution descends into it.

def Frame.subst (i : Nat) (v : Val) : Frame → Frame
  | .appL P2   => .appL (substProc i v P2)
  | .appR w    => .appR (substVal i v w)
  | .ite pt pe => .ite (substProc i v pt) (substProc i v pe)
  | .handle h  => .handle (substHandler i v h)
  | .raise e   => .raise e

def substEvalCtx (i : Nat) (v : Val) (ctx : EvalCtx) : EvalCtx :=
  ctx.map (Frame.subst i v)

-- `Frame.subst` past `shiftFrame 0 1` — the frame-level `lem_subst_shift_comm`.
-- This is what makes `ProphecyRed.commute` survive substitution: the rule shifts
-- the frame by `B.binderCount`, and substitution has to slide past that shift.
theorem Frame.subst_shift_comm (i : Nat) (v : Val) (f : Frame) :
    Frame.subst (i + 1) v (shiftFrame 0 1 f) = shiftFrame 0 1 (Frame.subst i v f) := by
  cases f <;>
    simp [shiftFrame, Frame.subst,
      lem_subst_shift_comm 0 i (Nat.zero_le i),
      lem_subst_shift_comm_val 0 i (Nat.zero_le i),
      lem_subst_shift_comm_handler 0 i (Nat.zero_le i)]

theorem shiftFrame_zero (c : Nat) (f : Frame) : shiftFrame c 0 f = f := by
  cases f <;> simp [shiftFrame, shiftProc_zero, shiftVal_zero, shiftHandler_zero]

theorem substProc_frame_fill (i : Nat) (v : Val) (f : Frame) (P : Proc) :
    substProc i v (f.fill P) = (f.subst i v).fill (substProc i v P) := by
  cases f <;> simp [Frame.fill, Frame.subst, substProc]

theorem substProc_evalCtx_fill (i : Nat) (v : Val) (ctx : EvalCtx) (P : Proc) :
    substProc i v (ctx.fill P) = (substEvalCtx i v ctx).fill (substProc i v P) := by
  induction ctx generalizing P with
  | nil => rfl
  | cons f rest ih =>
      simp only [EvalCtx.fill, substEvalCtx, List.map_cons, List.foldl_cons]
      rw [← substProc_frame_fill]
      exact ih (f.fill P)

theorem substBrs_append (i : Nat) (v : Val) :
    ∀ bs as : List (BrLabel × Proc),
      substBrs i v (bs ++ as) = substBrs i v bs ++ substBrs i v as
  | [], _ => rfl
  | (l, b) :: rest, as => by simp [substBrs, substBrs_append i v rest as]

theorem shiftBrs_append (c d : Nat) :
    ∀ bs as : List (BrLabel × Proc),
      shiftBrs c d (bs ++ as) = shiftBrs c d bs ++ shiftBrs c d as
  | [], _ => rfl
  | (l, b) :: rest, as => by simp [shiftBrs, shiftBrs_append c d rest as]

-- List lift of `Frame.subst_shift_comm`, for the continuation built by (p-handle).
theorem substEvalCtx_shift_comm (i : Nat) (v : Val) (ctx : EvalCtx) :
    substEvalCtx (i + 1) v (shiftEvalCtx 0 1 ctx) = shiftEvalCtx 0 1 (substEvalCtx i v ctx) := by
  induction ctx with
  | nil => rfl
  | cons f rest ih =>
      simp only [substEvalCtx, shiftEvalCtx, List.map_cons, List.cons.injEq]
      exact ⟨Frame.subst_shift_comm i v f, by
        simpa [substEvalCtx, shiftEvalCtx] using ih⟩

theorem EvalCtx.boundHandlers_substEvalCtx (i : Nat) (v : Val) (ctx : EvalCtx) :
    (substEvalCtx i v ctx).boundHandlers = ctx.boundHandlers := by
  induction ctx with
  | nil => rfl
  | cons f rest ih =>
      cases f <;>
        simp [substEvalCtx, EvalCtx.boundHandlers, Frame.subst, Handler.eff] at ih ⊢ <;>
        first
          | exact ih
          | (cases ‹Handler›; simp [substHandler]; exact ih)

-- ─── The de Bruijn substitution lemma ────────────────────────────────────────
--
-- Composing two substitutions.  Needed by `ProcRed_subst` (the `substProc`
-- counterpart of `ProcRed_shift`), whose β/fix/handle cases all contract to a
-- substitution that then has to absorb the outer one.
--
-- Both auxiliaries below reduce to lemmas already in Network/Properties.lean.

-- `lem_subst_shift_comm` at cutoff 0, generalised from shift-by-1 to shift-by-k.
theorem lem_subst_shift_comm_zero (d : Nat) (v' : Val) (P : Proc) :
    ∀ k : Nat, substProc (d + k) v' (shiftProc 0 k P) = shiftProc 0 k (substProc d v' P)
  | 0 => by simp [shiftProc_zero]
  | k + 1 => by
      have hsplit : shiftProc 0 (k + 1) P = shiftProc 0 1 (shiftProc 0 k P) := by
        rw [shiftProc_add, Nat.add_comm]
      rw [hsplit, show d + (k + 1) = (d + k) + 1 from by omega,
          lem_subst_shift_comm 0 (d + k) (Nat.zero_le _),
          lem_subst_shift_comm_zero d v' P k, shiftProc_add]
      congr 1
      omega

theorem lem_subst_shift_comm_zero_val (d : Nat) (v' : Val) (u : Val) :
    ∀ k : Nat, substVal (d + k) v' (shiftVal 0 k u) = shiftVal 0 k (substVal d v' u)
  | 0 => by simp [shiftVal_zero]
  | k + 1 => by
      have hsplit : shiftVal 0 (k + 1) u = shiftVal 0 1 (shiftVal 0 k u) := by
        rw [shiftVal_add, Nat.add_comm]
      rw [hsplit, show d + (k + 1) = (d + k) + 1 from by omega,
          lem_subst_shift_comm_val 0 (d + k) (Nat.zero_le _),
          lem_subst_shift_comm_zero_val d v' u k, shiftVal_add]
      congr 1
      omega

-- Substituting *below* a shift just lowers the shift: index `j` was never
-- produced by `shiftVal 0 (m+1)` when `j ≤ m`.
theorem lem_subst_shift_drop {j m : Nat} (hjm : j ≤ m) (x : Val) (u : Val) :
    substVal j x (shiftVal 0 (m + 1) u) = shiftVal 0 m u := by
  have hsplit : shiftVal 0 (m + 1) u = shiftVal j 1 (shiftVal 0 m u) := by
    have := shift_shift_val 0 j m hjm u
    simpa using this.symm
  rw [hsplit, lem_subst_shift_cancel_val]

-- `substVal` on a variable, with the `==` turned into `=`.
theorem substVal_var (i : Nat) (v : Val) (k : Nat) :
    substVal i v (.var k)
      = if k = i then shiftVal 0 i v else if k < i then .var k else .var (k - 1) := by
  simp only [substVal, beq_iff_eq]

mutual

theorem substVal_comp (j n : Nat) (v w : Val) : ∀ u : Val,
    substVal (j + n) v (substVal j w u)
      = substVal j (substVal n v w) (substVal (j + n + 1) v u)
  | .var k => by
      rcases Nat.lt_trichotomy k j with hk | hk | hk
      · -- k < j: untouched by every substitution
        rw [substVal_var, if_neg (by omega), if_pos hk, substVal_var,
            if_neg (by omega), if_pos (by omega), substVal_var,
            if_neg (by omega), if_pos (by omega), substVal_var,
            if_neg (by omega), if_pos hk]
      · -- k = j: both sides land on `w`, shifted by j
        subst hk
        rw [substVal_var, if_pos rfl, substVal_var, if_neg (by omega),
            if_pos (by omega), substVal_var, if_pos rfl]
        rw [Nat.add_comm k n]
        exact lem_subst_shift_comm_zero_val n v w k
      · -- k > j
        rcases Nat.lt_trichotomy k (j + n + 1) with hk2 | hk2 | hk2
        · rw [substVal_var, if_neg (by omega), if_neg (by omega), substVal_var,
              if_neg (by omega), if_pos (by omega), substVal_var,
              if_neg (by omega), if_pos (by omega), substVal_var,
              if_neg (by omega), if_neg (by omega)]
        · -- k = j+n+1: both sides expose `v`, shifted by j+n
          subst hk2
          rw [substVal_var, if_neg (by omega), if_neg (by omega), substVal_var,
              show j + n + 1 - 1 = j + n from by omega, if_pos rfl,
              substVal_var, if_pos rfl]
          exact (lem_subst_shift_drop (by omega) (substVal n v w) v).symm
        · rw [substVal_var, if_neg (by omega), if_neg (by omega), substVal_var,
              if_neg (by omega), if_neg (by omega), substVal_var,
              if_neg (by omega), if_neg (by omega), substVal_var,
              if_neg (by omega), if_neg (by omega)]
  | .lam ty body => by
      show Val.lam ty (substProc (j + n + 1) v (substProc (j + 1) w body))
         = Val.lam ty (substProc (j + 1) (substVal n v w) (substProc (j + n + 1 + 1) v body))
      have := substProc_comp (j + 1) n v w body
      rw [show j + 1 + n = j + n + 1 from by omega] at this
      exact congrArg (Val.lam ty) this
  | .fix t1 t2 body => by
      show Val.fix t1 t2 (substProc (j + n + 2) v (substProc (j + 2) w body))
         = Val.fix t1 t2 (substProc (j + 2) (substVal n v w) (substProc (j + n + 1 + 2) v body))
      have := substProc_comp (j + 2) n v w body
      rw [show j + 2 + n = j + n + 2 from by omega,
          show j + n + 2 + 1 = j + n + 1 + 2 from by omega] at this
      exact congrArg (Val.fix t1 t2) this
  | .send _  => rfl
  | .recv _  => rfl
  | .const _ => rfl
  | .bot     => rfl

theorem substProc_comp (j n : Nat) (v w : Val) : ∀ P : Proc,
    substProc (j + n) v (substProc j w P)
      = substProc j (substVal n v w) (substProc (j + n + 1) v P)
  | .val u => congrArg Proc.val (substVal_comp j n v w u)
  | .raise e P0 => congrArg (Proc.raise e) (substProc_comp j n v w P0)
  | .app P1 P2 => by
      simp [substProc, substProc_comp j n v w P1, substProc_comp j n v w P2]
  | .ite P1 P2 P3 => by
      simp [substProc, substProc_comp j n v w P1, substProc_comp j n v w P2,
        substProc_comp j n v w P3]
  | .select p l body => by simp [substProc, substProc_comp j n v w body]
  | .offer p brs => by simp [substProc, substBrs_comp j n v w brs]
  | .handle body h => by
      simp [substProc, substProc_comp j n v w body, substHandler_comp j n v w h]
  | .call _ _ => rfl
  | .mu t body => by
      show Proc.mu t (substProc (j + n + 2) v (substProc (j + 2) w body))
         = Proc.mu t (substProc (j + 2) (substVal n v w) (substProc (j + n + 1 + 2) v body))
      have := substProc_comp (j + 2) n v w body
      rw [show j + 2 + n = j + n + 2 from by omega,
          show j + n + 2 + 1 = j + n + 1 + 2 from by omega] at this
      exact congrArg (Proc.mu t) this

theorem substHandler_comp (j n : Nat) (v w : Val) : ∀ h : Handler,
    substHandler (j + n) v (substHandler j w h)
      = substHandler j (substVal n v w) (substHandler (j + n + 1) v h)
  | .mk eff tx tk be tr br => by
      have he := substProc_comp (j + 2) n v w be
      have hr := substProc_comp (j + 1) n v w br
      rw [show j + 2 + n = j + n + 2 from by omega,
          show j + n + 2 + 1 = j + n + 1 + 2 from by omega] at he
      rw [show j + 1 + n = j + n + 1 from by omega] at hr
      simp [substHandler, he, hr]

theorem substBrs_comp (j n : Nat) (v w : Val) : ∀ brs : List (BrLabel × Proc),
    substBrs (j + n) v (substBrs j w brs)
      = substBrs j (substVal n v w) (substBrs (j + n + 1) v brs)
  | [] => rfl
  | (l, b) :: rest => by
      simp [substBrs, substProc_comp j n v w b, substBrs_comp j n v w rest]

end

-- Inversion for `⊕_p l P` (the `lem_inv_offer` of `select`).
theorem lem_inv_choose {F : List EffSig} {D : List ProcDef}
    (Θ : PCtx) (Γ : TyCtx) (p : PName) (l : BrLabel) (P : Proc) (τ : Ty) (ē : List Effect)
    (hM : TypedN F D Θ Γ (.select p l P) τ ē) :
    p ∈ Θ ∧ TypedN F D Θ Γ P τ ē := by
  generalize h : (Proc.select p l P) = M at hM
  induction hM generalizing P with
  | choose Γ p' l' P' τ' ē' hp hP =>
      simp only [Proc.select.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨hp, hP⟩
  | sub Γ Q τ1 τ2 ē1 ē2 hInner hTySub hEffSub ih =>
      obtain ⟨hp, hP⟩ := ih P h
      exact ⟨hp, .sub Θ Γ P τ1 τ2 ē1 ē2 hP hTySub hEffSub⟩
  | _ => simp at h

-- An evaluation context can only add effects at its `handle` frames, so the
-- hole's row is contained in the result's row together with the bound handlers.
-- Used both by `prophecyRed_preservation`'s `commute` case and (for the
-- unhandled-raise argument) by `raise_prophecy_converse`.
theorem lem_TypedEC_effRow {F : List EffSig} {D : List ProcDef} {Θ : PCtx} {Γ : TyCtx}
    {ctx : EvalCtx} {τ₁ τ₂ : Ty} {ē₁ ē₂ : List Effect}
    (h : TypedEC F D Θ Γ ctx τ₁ τ₂ ē₁ ē₂) :
    ∀ e ∈ ē₁, e ∈ ē₂ ∨ e ∈ ctx.boundHandlers := by
  induction h with
  | empty τ ē _ _ => intro e he; exact Or.inl he
  | appL rest P2 _ _ _ _ _ _ _ ih =>
      intro e he
      rcases ih e he with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by simpa [EvalCtx.boundHandlers] using h2)
  | appR rest w _ _ _ _ _ _ _ ih =>
      intro e he
      rcases ih e he with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by simpa [EvalCtx.boundHandlers] using h2)
  | ite rest Pt Pe _ _ _ _ _ _ _ ih =>
      intro e he
      rcases ih e he with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by simpa [EvalCtx.boundHandlers] using h2)
  | handle rest hd _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact Or.inr (by simp [EvalCtx.boundHandlers])
      · rcases ih e he' with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (by simp [EvalCtx.boundHandlers]; exact Or.inr h2)
  | raise rest _ _ _ eff _ _ _ _ _ _ ih =>
      -- the hole's row is empty, so there is nothing to place
      intro e he
      exact absurd he (by simp)
  | sub ctx' _ _ _ _ _ _ _ _ hT1 hT2 hE1 hE2 _ ih =>
      intro e he
      rcases ih e (hE1.1 he) with h1 | h2
      · exact Or.inl (hE2.1 h1)
      · exact Or.inr h2

-- Weakening for `TypedEC` in the general position `Γ₁ ++ Δ ++ Γ`
-- (`lem_weakening_TypedEC` only covers the outermost prefix, but a
-- `DegenerateCtx` grows the context under its binders).
theorem lem_weakening_TypedEC_general {F : List EffSig} {D : List ProcDef} {Θ : PCtx}
    (Γ₁ Δ Γ : TyCtx) {ctx : EvalCtx} {τ1 τ2 : Ty} {ē1 ē2 : List Effect}
    (h : TypedEC F D Θ (Γ₁ ++ Γ) ctx τ1 τ2 ē1 ē2) :
    TypedEC F D Θ (Γ₁ ++ Δ ++ Γ) (shiftEvalCtx Γ₁.length Δ.length ctx) τ1 τ2 ē1 ē2 := by
  generalize hΓ : Γ₁ ++ Γ = Γ' at h
  induction h generalizing Γ₁ with
  | empty τ ē hPnτ hPnē => exact .empty τ ē hPnτ hPnē
  | appL rest P2 τ2' τ3 τr ē ēr hP2 hRest ih =>
      subst hΓ
      exact .appL _ _ τ2' τ3 τr ē ēr
        (lem_weakening_general F D Θ Γ Δ Γ₁ P2 τ2' ē hP2) (ih Γ₁ rfl)
  | raise rest τr ēr sig eff hSig hName hLen hNodup hPs hRest ih =>
      subst hΓ
      exact .raise _ τr ēr sig eff hSig hName hLen hNodup hPs (ih Γ₁ rfl)
  | appR rest w τ2' τ3 τr ē ēr hV hRest ih =>
      subst hΓ
      refine .appR _ _ τ2' τ3 τr ē ēr ?_ (ih Γ₁ rfl)
      have := lem_weakening_general F D Θ Γ Δ Γ₁ (.val w) (.arrow τ2' ē τ3) [] hV
      simpa [shiftProc] using this
  | ite rest Pt Pe τ2' τr ē ēr hPt hPe hRest ih =>
      subst hΓ
      exact .ite _ _ _ τ2' τr ē ēr
        (lem_weakening_general F D Θ Γ Δ Γ₁ Pt τ2' ē hPt)
        (lem_weakening_general F D Θ Γ Δ Γ₁ Pe τ2' ē hPe) (ih Γ₁ rfl)
  | handle rest hd τ2' τr ē ēr qs sig hSig hName hSigPs hLen hNodup hEffTy hContTy
      hSubΘ hPnRet hEffBody hRetBody hRest ih =>
      subst hΓ
      cases hd with
      | mk eff tx tk be tr br =>
        simp only [Handler.eff, Handler.effVarTy, Handler.contVarTy, Handler.retVarTy,
          Handler.effBody, Handler.retBody] at *
        refine .handle _ (Handler.mk eff tx tk (shiftProc (Γ₁.length + 2) Δ.length be) tr
            (shiftProc (Γ₁.length + 1) Δ.length br)) τ2' τr ē ēr qs sig
          hSig hName hSigPs hLen hNodup ?_ ?_ hSubΘ (by simpa [Handler.retVarTy] using hPnRet) ?_ ?_ (ih Γ₁ rfl)
        · simpa [Handler.effVarTy] using hEffTy
        · simpa [Handler.contVarTy] using hContTy
        · simp only [Handler.contVarTy, Handler.effVarTy, Handler.effBody]
          have := lem_weakening_general F D Θ Γ Δ (tk :: tx :: Γ₁) be τ2' ē
            (by simpa using hEffBody)
          simpa using this
        · simp only [Handler.retVarTy, Handler.retBody]
          have := lem_weakening_general F D Θ Γ Δ (tr :: Γ₁) br τ2' ē
            (by simpa using hRetBody)
          simpa using this
  | sub ctx' τ1' τ2' τ1'' τ2'' ē1' ē2' ē1'' ē2'' hT1 hT2 hE1 hE2 hInner ih =>
      exact .sub _ _ _ _ _ _ _ _ _ hT1 hT2 hE1 hE2 (ih Γ₁ hΓ)

private theorem pnEffRow_foldl (acc : Finset PName) :
    ∀ ē : List Effect, ē.foldl (fun a e => a ∪ pnEff e) acc
      = acc ∪ ē.foldl (fun a e => a ∪ pnEff e) ∅
  | [] => by simp
  | e :: rest => by
      simp only [List.foldl_cons, Finset.empty_union]
      rw [pnEffRow_foldl (acc ∪ pnEff e) rest, pnEffRow_foldl (pnEff e) rest,
        Finset.union_assoc]

theorem pnEffRow_cons (e : Effect) (ē : List Effect) :
    pnEffRow (e :: ē) = pnEff e ∪ pnEffRow ē := by
  simp only [pnEffRow, List.foldl_cons, Finset.empty_union]
  exact pnEffRow_foldl (pnEff e) ē

-- With `TypedEC.empty`/`TypedEC.handle` carrying their pn side conditions, a
-- context typing pins down that all four of its indices are well scoped.  This
-- is what makes `TySub.refl` available when inverting a `TypedDegenerateCtx`
-- through its `sub` wrappers.
theorem lem_TypedEC_pn {F : List EffSig} {D : List ProcDef} {Θ : PCtx} {Γ : TyCtx}
    {ctx : EvalCtx} {τ₁ τ₂ : Ty} {ē₁ ē₂ : List Effect}
    (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D)
    (h : TypedEC F D Θ Γ ctx τ₁ τ₂ ē₁ ē₂) :
    pnTy τ₁ ⊆ Θ ∧ pnEffRow ē₁ ⊆ Θ ∧ pnTy τ₂ ⊆ Θ ∧ pnEffRow ē₂ ⊆ Θ := by
  induction h with
  | empty τ ē hPnτ hPnē => exact ⟨hPnτ, hPnē, hPnτ, hPnē⟩
  | appL rest P2 τ2 τ3 τr ē ēr hP2 hRest ih =>
      have hP := lem_pn_in_pctx F D hWFF hWFD Θ Γ P2 τ2 ē hP2
      refine ⟨?_, hP.2, ih.2.2.1, ih.2.2.2⟩
      simp only [pnTy]
      exact Finset.union_subset (Finset.union_subset hP.1 ih.1) hP.2
  | appR rest w τ2 τ3 τr ē ēr hV hRest ih =>
      have hP := lem_pn_in_pctx F D hWFF hWFD Θ Γ (.val w) (.arrow τ2 ē τ3) [] hV
      have hArr := hP.1
      simp only [pnTy, Finset.union_subset_iff] at hArr
      exact ⟨hArr.1.1, hArr.2, ih.2.2.1, ih.2.2.2⟩
  | ite rest Pt Pe τ2 τr ē ēr hPt hPe hRest ih =>
      have hP := lem_pn_in_pctx F D hWFF hWFD Θ Γ Pt τ2 ē hPt
      exact ⟨by simp [pnTy], hP.2, ih.2.2.1, ih.2.2.2⟩
  | handle rest hd τ2 τr ē ēr qs sig hSig hName hSigPs hLen hNodup hEffTy hContTy
      hSubΘ hPnRet hEffBody hRetBody hRest ih =>
      have hRet := lem_pn_in_pctx F D hWFF hWFD Θ _ _ _ _ hRetBody
      refine ⟨hPnRet, ?_, ih.2.2.1, ih.2.2.2⟩
      -- pn(F(p̄) :: ē) = pn(F(p̄)) ∪ pn(ē), and both are in Θ
      rw [pnEffRow_cons]
      exact Finset.union_subset hSubΘ hRet.2
  | raise rest τr ēr sig eff hSig hName hLen hNodup hPs hRest ih =>
      refine ⟨?_, by simp [pnEffRow], ih.2.2.1, ih.2.2.2⟩
      have hWFsig := hWFF.2 sig hSig
      exact (lem_procsub_in_ty sig.params eff.params sig.argType hLen.symm hWFsig.2.1).trans hPs
  | sub ctx' τ1 τ2 τ1' τ2' ē1 ē2 ē1' ē2' hT1 hT2 hE1 hE2 hInner ih =>
      exact ⟨(lem_TySub_pn_both Θ hT1).1,
        subset_trans (lem_pnEffRow_mono hE1.1) hE1.2,
        (lem_TySub_pn_both Θ hT2).2, hE2.2⟩

-- Replacing the argument of a singleton `appL` context.  Stated as a swap
-- rather than an inversion because a `sub` wrapper can make the hole type
-- something other than a syntactic arrow (`.bot`, say), so there is no usable
-- equation to invert to — but the *argument's* typing can still be transported.
theorem lem_TypedEC_appL_swap {F : List EffSig} {D : List ProcDef} {Θ : PCtx}
    {Γ Δ : TyCtx} {P2 Q2 : Proc} {τ₁ τ₂ : Ty} {ē₁ ē₂ : List Effect}
    (h : TypedEC F D Θ Γ [.appL P2] τ₁ τ₂ ē₁ ē₂)
    (hSwap : ∀ (t : Ty) (e : List Effect),
      TypedN F D Θ Γ P2 t e → TypedN F D Θ (Δ ++ Γ) Q2 t e) :
    TypedEC F D Θ (Δ ++ Γ) [.appL Q2] τ₁ τ₂ ē₁ ē₂ := by
  generalize hC : ([Frame.appL P2] : EvalCtx) = c at h
  induction h generalizing P2 with
  | appL rest P2' τ2 τ3 τr ē ēr hP2 hRest _ =>
      simp only [List.cons.injEq, Frame.appL.injEq] at hC
      obtain ⟨rfl, rfl⟩ := hC
      refine .appL [] Q2 τ2 τ3 τr ē ēr (hSwap _ _ hP2) ?_
      have := lem_weakening_TypedEC F D Θ Γ Δ [] τ3 τr ē ēr hRest
      simpa using this
  | sub ctx' σ₁ σ₂ σ₁' σ₂' ρ₁ ρ₂ ρ₁' ρ₂' hT1 hT2 hE1 hE2 _ ih =>
      exact .sub _ σ₁ σ₂ σ₁' σ₂' ρ₁ ρ₂ ρ₁' ρ₂' hT1 hT2 hE1 hE2 (ih hSwap hC)
  | _ => simp at hC

-- ─── Looking at an `EvalCtx` from the outside ────────────────────────────────
--
-- `EvalCtx.fill` folds from the left, so the *last* frame is the outermost one.
-- The `raise_prophecy` case analysis is outside-in (it has to match a
-- `DegenerateCtx`, whose `frame` constructor puts its frame outermost), so it
-- needs the snoc view.

theorem EvalCtx.fill_snoc (ctx : EvalCtx) (f : Frame) (P : Proc) :
    (ctx ++ [f]).fill P = f.fill (ctx.fill P) := by
  simp [EvalCtx.fill, List.foldl_append]

theorem EvalCtx.eq_nil_or_snoc (ctx : EvalCtx) :
    ctx = [] ∨ ∃ (ctx₀ : EvalCtx) (f : Frame), ctx = ctx₀ ++ [f] := by
  rcases ctx.eq_nil_or_concat with h | ⟨ctx₀, f, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨ctx₀, f, by simpa [List.concat_eq_append] using h⟩

theorem EvalCtx.mem_boundHandlers_snoc (ctx : EvalCtx) (f : Frame) (e : Effect) :
    e ∈ (ctx ++ [f]).boundHandlers ↔
      e ∈ ctx.boundHandlers ∨ e ∈ EvalCtx.boundHandlers [f] := by
  induction ctx with
  | nil => simp [EvalCtx.boundHandlers]
  | cons g rest ih =>
      cases g <;> simp [EvalCtx.boundHandlers, ih, or_assoc]

theorem shiftEvalCtx_snoc (c d : Nat) (ctx : EvalCtx) (f : Frame) :
    shiftEvalCtx c d (ctx ++ [f]) = shiftEvalCtx c d ctx ++ [shiftFrame c d f] := by
  simp [shiftEvalCtx]

theorem EvalCtx.fill_nil (P : Proc) : EvalCtx.fill [] P = P := rfl

-- An evaluation context around an *application* never yields a value.
-- Ordinary silent steps compose with a frame.  Needed by
-- `raise_prophecy_converse`, whose left disjunct has to be rebuilt as the
-- recursion returns through each layer.
theorem ProcStep.under_frame {F : List EffSig} {D : List ProcDef} (f : Frame)
    {X Y : Proc} {l : PLabel} (h : ProcStep F D X l Y) :
    ProcStep F D (f.fill X) l (f.fill Y) := by
  cases h with
  | step P P' ectx l hRed =>
      have hs := ProcStep.step P P' (ectx ++ [f]) l hRed
      rwa [EvalCtx.fill_snoc, EvalCtx.fill_snoc] at hs

theorem EvalCtx.fill_app_ne_val (ctx : EvalCtx) (P1 P2 : Proc) (w : Val) :
    ctx.fill (.app P1 P2) ≠ .val w := by
  rcases EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
  · simp [EvalCtx.fill_nil]
  · rw [EvalCtx.fill_snoc]; cases g <;> simp [Frame.fill]

-- Frames are injective on non-value holes.  `appL`/`appR` is the only genuine
-- ambiguity (`v P` can be read either way), and it needs the function position
-- to be a value — which is exactly what the hypotheses exclude.
theorem Frame.fill_inj_of_ne_val {g g' : Frame} {X Y : Proc}
    (hX : ∀ w, X ≠ .val w) (hY : ∀ w, Y ≠ .val w)
    (hEq : g.fill X = g'.fill Y) : g = g' ∧ X = Y := by
  cases g <;> cases g' <;>
    simp only [Frame.fill, Proc.app.injEq, Proc.ite.injEq, Proc.handle.injEq,
      Proc.raise.injEq, Proc.val.injEq, Frame.appL.injEq, Frame.appR.injEq, Frame.ite.injEq,
      Frame.handle.injEq, Frame.raise.injEq, reduceCtorEq] at hEq ⊢
  · exact ⟨hEq.2, hEq.1⟩                 -- appL / appL
  · exact absurd hEq.1 (hX _)            -- appL / appR
  · exact absurd hEq.1.symm (hY _)       -- appR / appL
  · exact ⟨hEq.1, hEq.2⟩                 -- appR / appR
  · exact ⟨⟨hEq.2.1, hEq.2.2⟩, hEq.1⟩    -- ite  / ite
  · exact ⟨hEq.2, hEq.1⟩                 -- handle / handle
  · exact ⟨hEq.1, hEq.2⟩                 -- raise / raise

-- An evaluation context around a `raise` never yields a value.
theorem EvalCtx.fill_raise_ne_val (ctx : EvalCtx) (e : Effect) (P : Proc) (w : Val) :
    ctx.fill (.raise e P) ≠ .val w := by
  rcases EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
  · simp [EvalCtx.fill_nil]
  · rw [EvalCtx.fill_snoc]; cases g <;> simp [Frame.fill]

-- Decomposing a term as "evaluation context around a raise" is unique.
-- This is what rules out a `p-handle` step catching a *different* effect than
-- the one sitting in the evaluation position.
theorem EvalCtx.raise_decomp_unique :
    ∀ (ctx₁ ctx₂ : EvalCtx) (e₁ e₂ : Effect) (u₁ u₂ : Val),
      ctx₁.fill (.raise e₁ (.val u₁)) = ctx₂.fill (.raise e₂ (.val u₂)) →
      ctx₁ = ctx₂ ∧ e₁ = e₂ ∧ u₁ = u₂ := by
  intro ctx₁
  induction ctx₁ using List.reverseRecOn with
  | nil =>
      intro ctx₂ e₁ e₂ u₁ u₂ hEq
      rw [EvalCtx.fill_nil] at hEq
      rcases EvalCtx.eq_nil_or_snoc ctx₂ with rfl | ⟨ctx₀, g, rfl⟩
      · rw [EvalCtx.fill_nil] at hEq
        simp only [Proc.raise.injEq, Proc.val.injEq] at hEq
        exact ⟨rfl, hEq.1, hEq.2⟩
      · exfalso
        rw [EvalCtx.fill_snoc] at hEq
        cases g <;> simp only [Frame.fill, Proc.raise.injEq, reduceCtorEq] at hEq
        exact absurd hEq.2.symm (EvalCtx.fill_raise_ne_val ctx₀ _ _ _)
  | append_singleton ctx₀ g ih =>
      intro ctx₂ e₁ e₂ u₁ u₂ hEq
      rw [EvalCtx.fill_snoc] at hEq
      rcases EvalCtx.eq_nil_or_snoc ctx₂ with rfl | ⟨ctx₀', g', rfl⟩
      · exfalso
        rw [EvalCtx.fill_nil] at hEq
        cases g <;> simp only [Frame.fill, Proc.raise.injEq, reduceCtorEq] at hEq
        exact absurd hEq.2 (EvalCtx.fill_raise_ne_val ctx₀ _ _ _)
      · rw [EvalCtx.fill_snoc] at hEq
        obtain ⟨rfl, hInner⟩ := Frame.fill_inj_of_ne_val
          (fun w => EvalCtx.fill_raise_ne_val ctx₀ _ _ w)
          (fun w => EvalCtx.fill_raise_ne_val ctx₀' _ _ w) hEq
        obtain ⟨rfl, rfl, rfl⟩ := ih ctx₀' e₁ e₂ u₁ u₂ hInner
        exact ⟨rfl, rfl, rfl⟩

-- Shape facts about `ctx.fill` of a raise, used to show it is stuck.
-- A raise-in-context is never a fully applied redex: with an empty context it is
-- a `raise`, and otherwise the hole sits in a non-value argument position.
theorem EvalCtx.fill_raise_ne_app_val {ctx : EvalCtx} {eff : Effect} {v w u : Val} :
    ctx.fill (.raise eff (.val v)) ≠ .app (.val w) (.val u) := by
  intro hEq
  rcases EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
  · rw [EvalCtx.fill_nil] at hEq; simp at hEq
  · rw [EvalCtx.fill_snoc] at hEq
    cases g <;> simp only [Frame.fill, Proc.app.injEq, Proc.val.injEq, reduceCtorEq] at hEq
    · exact absurd hEq.1 (EvalCtx.fill_raise_ne_val ctx₀ _ _ _)
    · exact absurd hEq.2 (EvalCtx.fill_raise_ne_val ctx₀ _ _ _)

theorem EvalCtx.fill_raise_ne_ite {ctx : EvalCtx} {eff : Effect} {v w : Val} {pt pe : Proc} :
    ctx.fill (.raise eff (.val v)) ≠ .ite (.val w) pt pe := by
  intro hEq
  rcases EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
  · rw [EvalCtx.fill_nil] at hEq; simp at hEq
  · rw [EvalCtx.fill_snoc] at hEq
    cases g <;> simp only [Frame.fill, Proc.ite.injEq, reduceCtorEq] at hEq
    exact absurd hEq.1 (EvalCtx.fill_raise_ne_val ctx₀ _ _ _)

theorem EvalCtx.fill_raise_ne_call {ctx : EvalCtx} {eff : Effect} {v : Val}
    {f : ProcName} {ps : List PName} :
    ctx.fill (.raise eff (.val v)) ≠ .call f ps := by
  intro hEq
  rcases EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
  · rw [EvalCtx.fill_nil] at hEq; simp at hEq
  · rw [EvalCtx.fill_snoc] at hEq
    cases g <;> simp [Frame.fill] at hEq

theorem EvalCtx.fill_raise_ne_mu {ctx : EvalCtx} {eff : Effect} {v : Val}
    {t : Ty} {B : Proc} :
    ctx.fill (.raise eff (.val v)) ≠ .mu t B := by
  intro hEq
  rcases EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
  · rw [EvalCtx.fill_nil] at hEq; simp at hEq
  · rw [EvalCtx.fill_snoc] at hEq
    cases g <;> simp [Frame.fill] at hEq

theorem EvalCtx.fill_raise_ne_offer {ctx : EvalCtx} {eff : Effect} {v : Val}
    {p : PName} {brs : List (BrLabel × Proc)} :
    ctx.fill (.raise eff (.val v)) ≠ .offer p brs := by
  intro hEq
  rcases EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
  · rw [EvalCtx.fill_nil] at hEq; simp at hEq
  · rw [EvalCtx.fill_snoc] at hEq
    cases g <;> simp [Frame.fill] at hEq

theorem EvalCtx.fill_raise_ne_select {ctx : EvalCtx} {eff : Effect} {v : Val}
    {p : PName} {l : BrLabel} {P : Proc} :
    ctx.fill (.raise eff (.val v)) ≠ .select p l P := by
  intro hEq
  rcases EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
  · rw [EvalCtx.fill_nil] at hEq; simp at hEq
  · rw [EvalCtx.fill_snoc] at hEq
    cases g <;> simp [Frame.fill] at hEq

-- The general frame-shape fact: if the term is `Fr[X]` with `X` not a value,
-- then `Fr` *is* the outermost frame of `ctx`.  Subsumes the individual shape
-- lemmas above for the `raise_prophecy` case analysis.
theorem EvalCtx.fill_raise_frame_shape {ctx : EvalCtx} {eff : Effect} {v : Val}
    {Fr : Frame} {X : Proc} (hX : ∀ w, X ≠ .val w)
    (hEq : ctx.fill (.raise eff (.val v)) = Fr.fill X) :
    ∃ ctx₀ : EvalCtx, ctx = ctx₀ ++ [Fr] ∧
      X = ctx₀.fill (.raise eff (.val v)) := by
  rcases EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
  · exfalso
    rw [EvalCtx.fill_nil] at hEq
    cases Fr <;> simp only [Frame.fill, Proc.raise.injEq, reduceCtorEq] at hEq
    exact absurd hEq.2.symm (hX _)
  · rw [EvalCtx.fill_snoc] at hEq
    obtain ⟨rfl, hInner⟩ := Frame.fill_inj_of_ne_val
      (fun w => EvalCtx.fill_raise_ne_val ctx₀ _ _ w) hX hEq
    exact ⟨ctx₀, rfl, hInner.symm⟩

-- `v X` at the root: the raise necessarily sits in `X` under an `appR` frame.
-- (Unlike the old applied-raise form, the empty-context reading is impossible:
-- `raise e v` is not an application.  The `appL` reading would need
-- `ctx₀.fill …` to be a value.)
theorem EvalCtx.fill_raise_appR_shape {ctx : EvalCtx} {eff : Effect} {v w : Val} {X : Proc}
    (hEq : ctx.fill (.raise eff (.val v)) = .app (.val w) X) :
    ∃ ctx₀ : EvalCtx, ctx = ctx₀ ++ [.appR w] ∧
      X = ctx₀.fill (.raise eff (.val v)) := by
  rcases EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
  · rw [EvalCtx.fill_nil] at hEq; simp at hEq
  · rw [EvalCtx.fill_snoc] at hEq
    cases g <;> simp only [Frame.fill, Proc.app.injEq, Proc.val.injEq, reduceCtorEq] at hEq
    · exact absurd hEq.1 (EvalCtx.fill_raise_ne_val ctx₀ _ _ _)
    · exact ⟨ctx₀, by rw [hEq.1], hEq.2.symm⟩

-- A `raise` at the root: either the whole term *is* the raise redex (empty
-- context), or the raise sits inside `X` under a `raise` frame.  This is the
-- decomposition that exposes the "step inside the raise's argument" case.
theorem EvalCtx.fill_raise_raise_shape {ctx : EvalCtx} {eff e : Effect} {v : Val} {X : Proc}
    (hEq : ctx.fill (.raise eff (.val v)) = .raise e X) :
    (ctx = [] ∧ e = eff ∧ X = .val v) ∨
    (∃ ctx₀ : EvalCtx, ctx = ctx₀ ++ [.raise e] ∧
      X = ctx₀.fill (.raise eff (.val v))) := by
  rcases EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
  · rw [EvalCtx.fill_nil] at hEq
    simp only [Proc.raise.injEq] at hEq
    exact Or.inl ⟨rfl, hEq.1.symm, hEq.2.symm⟩
  · rw [EvalCtx.fill_snoc] at hEq
    cases g <;> simp only [Frame.fill, Proc.raise.injEq, reduceCtorEq] at hEq
    exact Or.inr ⟨ctx₀, by rw [hEq.1], hEq.2.symm⟩

-- A `handle` at the root can only come from a `handle` frame at the outside.
theorem EvalCtx.fill_raise_handle_shape {ctx : EvalCtx} {eff : Effect} {v : Val}
    {X : Proc} {h : Handler}
    (hEq : ctx.fill (.raise eff (.val v)) = .handle X h) :
    ∃ ctx₀ : EvalCtx, ctx = ctx₀ ++ [.handle h] ∧
      X = ctx₀.fill (.raise eff (.val v)) := by
  rcases EvalCtx.eq_nil_or_snoc ctx with rfl | ⟨ctx₀, g, rfl⟩
  · rw [EvalCtx.fill_nil] at hEq; simp at hEq
  · rw [EvalCtx.fill_snoc] at hEq
    cases g <;> simp only [Frame.fill, Proc.handle.injEq, reduceCtorEq] at hEq
    exact ⟨ctx₀, by rw [hEq.2], hEq.1.symm⟩

-- `ℰ[raise_eff v]` is stuck, provided `eff` is not caught inside `ℰ`.  The only
-- rule that could fire is `pHandle`, and `raise_decomp_unique` forces it to
-- catch `eff` itself — which `hNB` forbids.
theorem raise_not_redex {F : List EffSig} {D : List ProcDef}
    {ctx : EvalCtx} {eff : Effect} {v : Val} {Q : Proc}
    (hNB : eff ∉ ctx.boundHandlers) :
    ¬ ProcRed F D (ctx.fill (.raise eff (.val v))) .silent Q := by
  intro h
  generalize hS : ctx.fill (.raise eff (.val v)) = S at h
  cases h with
  | pApp ty body v0 => exact EvalCtx.fill_raise_ne_app_val hS
  | pBot => exact EvalCtx.fill_raise_ne_app_val hS
  | muBot t => exact EvalCtx.fill_raise_ne_mu hS
  | pFix tf ty body v0 => exact EvalCtx.fill_raise_ne_app_val hS
  | pIfTrue pt pe => exact EvalCtx.fill_raise_ne_ite hS
  | pIfFalse pt pe => exact EvalCtx.fill_raise_ne_ite hS
  | pDef f ps qs ty ē body _ _ => exact EvalCtx.fill_raise_ne_call hS
  | pReturn hd v0 =>
      obtain ⟨ctx₀, rfl, hX⟩ := EvalCtx.fill_raise_handle_shape hS
      exact absurd hX.symm (EvalCtx.fill_raise_ne_val ctx₀ _ _ _)
  | pHandle ctx'' hd v0 sig hbh hsig hname =>
      obtain ⟨ctx₀, rfl, hX⟩ := EvalCtx.fill_raise_handle_shape hS
      obtain ⟨rfl, rfl, -⟩ := EvalCtx.raise_decomp_unique ctx₀ ctx'' eff hd.eff v v0 hX.symm
      exact hNB ((EvalCtx.mem_boundHandlers_snoc _ _ _).mpr
        (Or.inr (by simp [EvalCtx.boundHandlers])))

-- Domain analogue of `lem_TySub_bot_codomain`: if `⊥ ≤ t → t'` then `t ≤ ⊥`.
-- Same shape trick — keep the domain fact inside the existential so the `trans`
-- case gets a usable induction hypothesis.
private theorem lem_TySub_bot_domain_shape {Θ : PCtx} {Z Y : Ty} (h : TySub Θ Z Y)
    (hZ : Z = .bot) :
    Y = .bot ∨ ∃ t e t', Y = .arrow t e t' ∧ TySub Θ t .bot := by
  induction h with
  | base α => cases hZ
  | bot => exact Or.inl rfl
  | bot_unfold => exact Or.inr ⟨.bot, [], .bot, rfl, TySub.bot⟩
  | arrow t2 t1 t1' t2' e1 e2 hCont hCo hEffSub ihCont ihCo => cases hZ
  | trans u1 u2 u3 h12 h23 ih12 ih23 =>
      rcases ih12 hZ with hu2 | ⟨t2, e2, t2', hu2, hDom2⟩
      · exact ih23 hu2
      · subst hu2
        obtain ⟨t3, e3, t3', hEq3, hDom3, -, -⟩ := lem_TySub_inv_arrow_left h23
        exact Or.inr ⟨t3, e3, t3', hEq3, TySub.trans _ _ _ hDom3 hDom2⟩

theorem lem_TySub_bot_domain {Θ : PCtx} {Z : Ty} (t t' : Ty) (e : List Effect)
    (h : TySub Θ Z (.arrow t e t')) (hZ : Z = .bot) : TySub Θ t .bot := by
  rcases lem_TySub_bot_domain_shape h hZ with hEq | ⟨t2, e2, t2', hEq, hDom⟩
  · cases hEq
  · simp only [Ty.arrow.injEq] at hEq
    obtain ⟨rfl, -, -⟩ := hEq
    exact hDom

-- Substitution for `TypedEC` — the `lem_varSub_proc_generalized` of evaluation
-- contexts.  (Lives here rather than in Network/Properties.lean only to keep
-- rebuilds cheap; it belongs next to `lem_weakening_TypedEC`.)
theorem lem_varSub_TypedEC {F : List EffSig} {D : List ProcDef} {Θ : PCtx}
    {Γ₁ Γ : TyCtx} {v : Val} {τ₂ : Ty} {ē₂ : List Effect}
    (hv : TypedN F D Θ Γ (.val v) τ₂ ē₂)
    {ctx : EvalCtx} {τ1 τ2 : Ty} {ē1 ē2 : List Effect}
    (h : TypedEC F D Θ (Γ₁ ++ τ₂ :: Γ) ctx τ1 τ2 ē1 ē2) :
    TypedEC F D Θ (Γ₁ ++ Γ) (substEvalCtx Γ₁.length v ctx) τ1 τ2 ē1 ē2 := by
  generalize hΓ : Γ₁ ++ τ₂ :: Γ = Γ' at h
  induction h generalizing Γ₁ with
  | empty τ ē hPnτ hPnē => exact .empty τ ē hPnτ hPnē
  | appL rest P2 τ2' τ3 τr ē ēr hP2 hRest ih =>
      subst hΓ
      exact .appL _ _ τ2' τ3 τr ē ēr
        (lem_varSub_proc_generalized F D Θ Γ₁ Γ P2 v τ2' τ₂ ē ē₂ hP2 hv) (ih rfl)
  | raise rest τr ēr sig eff hSig hName hLen hNodup hPs hRest ih =>
      subst hΓ
      exact .raise _ τr ēr sig eff hSig hName hLen hNodup hPs (ih rfl)
  | appR rest w τ2' τ3 τr ē ēr hV hRest ih =>
      subst hΓ
      refine .appR _ _ τ2' τ3 τr ē ēr ?_ (ih rfl)
      have := lem_varSub_proc_generalized F D Θ Γ₁ Γ (.val w) v (.arrow τ2' ē τ3) τ₂ [] ē₂ hV hv
      simpa [substProc] using this
  | ite rest Pt Pe τ2' τr ē ēr hPt hPe hRest ih =>
      subst hΓ
      exact .ite _ _ _ τ2' τr ē ēr
        (lem_varSub_proc_generalized F D Θ Γ₁ Γ Pt v τ2' τ₂ ē ē₂ hPt hv)
        (lem_varSub_proc_generalized F D Θ Γ₁ Γ Pe v τ2' τ₂ ē ē₂ hPe hv) (ih rfl)
  | handle rest hd τ2' τr ē ēr qs sig hSig hName hSigPs hLen hNodup hEffTy hContTy
      hSubΘ hPnRet hEffBody hRetBody hRest ih =>
      subst hΓ
      cases hd with
      | mk eff tx tk be tr br =>
        simp only [Handler.eff, Handler.effVarTy, Handler.contVarTy, Handler.retVarTy,
          Handler.effBody, Handler.retBody] at *
        refine .handle _ (Handler.mk eff tx tk (substProc (Γ₁.length + 2) v be) tr
            (substProc (Γ₁.length + 1) v br)) τ2' τr ē ēr qs sig
          hSig hName hSigPs hLen hNodup ?_ ?_ hSubΘ (by simpa [Handler.retVarTy] using hPnRet) ?_ ?_ (ih rfl)
        · simpa [Handler.effVarTy] using hEffTy
        · simpa [Handler.contVarTy] using hContTy
        · simp only [Handler.contVarTy, Handler.effVarTy, Handler.effBody]
          have := lem_varSub_proc_generalized F D Θ (tk :: tx :: Γ₁) Γ be v τ2' τ₂ ē ē₂
            (by simpa using hEffBody) hv
          simpa using this
        · simp only [Handler.retVarTy, Handler.retBody]
          have := lem_varSub_proc_generalized F D Θ (tr :: Γ₁) Γ br v τ2' τ₂ ē ē₂
            (by simpa using hRetBody) hv
          simpa using this
  | sub ctx' τ1' τ2' τ1'' τ2'' ē1' ē2' ē1'' ē2'' hT1 hT2 hE1 hE2 hInner ih =>
      exact .sub _ _ _ _ _ _ _ _ _ hT1 hT2 hE1 hE2 (ih hΓ)

-- ─── Narrowing ──────────────────────────────────────────────────────────────
-- Typing survives replacing entries of the context by subtypes.  Needed by the
-- `narrow` prophecy rule (`Prophecy/Defs.lean`), which narrows a `let`-λ's domain.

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
theorem narrowing {F : List EffSig} {D : List ProcDef} {Θ : PCtx} {Γ : TyCtx} {P : Proc} {σ : Ty} {ē : List Effect}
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
  | mu _ τk τ ē _ hk hpn hB _ ih =>
      intro _ hN; exact .mu _ _ _ _ _ _ hk hpn hB (ih ((hN.cons _).cons τk))
  | call _ _ _ _ _ _ _ h1 h2 h3 h4 => intro _ _; exact .call _ _ _ _ _ _ _ _ h1 h2 h3 h4
  | handle _ _ _ hd _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 _ _ _ ihE ihR ihP =>
      intro _ hN
      exact .handle _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8
        (ihE ((hN.cons _).cons _)) (ihR (hN.cons _)) (ihP hN)
  | raise _ _ _ _ h1 h2 h3 h4 h5 _ ih =>
      intro _ hN; exact .raise _ _ _ _ _ h1 h2 h3 h4 h5 (ih hN)
  | sub _ _ _ _ _ _ _ hs he ih => intro _ hN; exact .sub _ _ _ _ _ _ _ (ih hN) hs he

end Choreff.Network

namespace Choreff.Prophecy

open Network (Proc Val Ty Frame Handler substProc substVal substHandler substBrs
  shiftProc shiftVal shiftHandler shiftBrs)

-- ─── Composition ─────────────────────────────────────────────────────────────

mutual

def DegenerateCtx.comp : DegenerateCtx → DegenerateCtx → DegenerateCtx
  | .hole,             C2 => C2
  | .frame F C,        C2 => .frame F (C.comp C2)
  | .degFrame df C,    C2 => .degFrame df (C.comp C2)
  | .offer p bs l C as, C2 => .offer p bs l (C.comp C2) as
  | .lam t C,          C2 => .lam t (C.comp C2)
  | .appR P' C,        C2 => .appR P' (C.comp C2)
  | .ifThen P' C P2,   C2 => .ifThen P' (C.comp C2) P2
  | .ifElse P' P1 C,   C2 => .ifElse P' P1 (C.comp C2)
  | .handle P' hc,     C2 => .handle P' (hc.comp C2)
  | .fix tf t C,       C2 => .fix tf t (C.comp C2)
  | .mu t p bs l C as, C2 => .mu t p bs l (C.comp C2) as

def DegenerateHdlCtx.comp : DegenerateHdlCtx → DegenerateCtx → DegenerateHdlCtx
  | .handler e tx tk C tr Pr, C2 => .handler e tx tk (C.comp C2) tr Pr
  | .return_ e tx tk Pe tr C, C2 => .return_ e tx tk Pe tr (C.comp C2)

end

mutual

theorem DegenerateCtx.fill_comp : ∀ (C1 C2 : DegenerateCtx) (P : Proc),
    (C1.comp C2).fill P = C1.fill (C2.fill P)
  | .hole,            C2, P => rfl
  | .frame F C,       C2, P => by
      simp [DegenerateCtx.comp, DegenerateCtx.fill, DegenerateCtx.fill_comp C C2 P]
  | .degFrame df C,   C2, P => by
      simp [DegenerateCtx.comp, DegenerateCtx.fill, DegenerateCtx.fill_comp C C2 P]
  | .offer p bs l C as, C2, P => by
      simp [DegenerateCtx.comp, DegenerateCtx.fill, DegenerateCtx.fill_comp C C2 P]
  | .lam t C,         C2, P => by
      simp [DegenerateCtx.comp, DegenerateCtx.fill, DegenerateCtx.fill_comp C C2 P]
  | .appR P' C,       C2, P => by
      simp [DegenerateCtx.comp, DegenerateCtx.fill, DegenerateCtx.fill_comp C C2 P]
  | .ifThen P' C P2,  C2, P => by
      simp [DegenerateCtx.comp, DegenerateCtx.fill, DegenerateCtx.fill_comp C C2 P]
  | .ifElse P' P1 C,  C2, P => by
      simp [DegenerateCtx.comp, DegenerateCtx.fill, DegenerateCtx.fill_comp C C2 P]
  | .handle P' hc,    C2, P => by
      simp [DegenerateCtx.comp, DegenerateCtx.fill, DegenerateHdlCtx.fill_comp hc C2 P]
  | .fix tf t C,      C2, P => by
      simp [DegenerateCtx.comp, DegenerateCtx.fill, DegenerateCtx.fill_comp C C2 P]
  | .mu t p bs l C as, C2, P => by
      simp [DegenerateCtx.comp, DegenerateCtx.fill, DegenerateCtx.fill_comp C C2 P]

theorem DegenerateHdlCtx.fill_comp : ∀ (H1 : DegenerateHdlCtx) (C2 : DegenerateCtx) (P : Proc),
    (H1.comp C2).fill P = H1.fill (C2.fill P)
  | .handler e tx tk C tr Pr, C2, P => by
      simp [DegenerateHdlCtx.comp, DegenerateHdlCtx.fill, DegenerateCtx.fill_comp C C2 P]
  | .return_ e tx tk Pe tr C, C2, P => by
      simp [DegenerateHdlCtx.comp, DegenerateHdlCtx.fill, DegenerateCtx.fill_comp C C2 P]

end

-- ─── Composition and `tyCtx` ─────────────────────────────────────────────────

mutual

theorem DegenerateCtx.tyCtx_comp : ∀ (C1 C2 : DegenerateCtx),
    (C1.comp C2).tyCtx = C2.tyCtx ++ C1.tyCtx
  | .hole,            C2 => by simp [DegenerateCtx.comp, DegenerateCtx.tyCtx]
  | .frame F C,       C2 => by
      simp [DegenerateCtx.comp, DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_comp C C2]
  | .degFrame df C,   C2 => by
      simp [DegenerateCtx.comp, DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_comp C C2]
  | .offer p bs l C as, C2 => by
      simp [DegenerateCtx.comp, DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_comp C C2]
  | .lam t C,         C2 => by
      simp [DegenerateCtx.comp, DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_comp C C2]
  | .appR P' C,       C2 => by
      simp [DegenerateCtx.comp, DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_comp C C2]
  | .ifThen P' C P2,  C2 => by
      simp [DegenerateCtx.comp, DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_comp C C2]
  | .ifElse P' P1 C,  C2 => by
      simp [DegenerateCtx.comp, DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_comp C C2]
  | .handle P' hc,    C2 => by
      simp [DegenerateCtx.comp, DegenerateCtx.tyCtx, DegenerateHdlCtx.tyCtx_comp hc C2]
  | .fix tf t C,      C2 => by
      simp [DegenerateCtx.comp, DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_comp C C2]
  | .mu t p bs l C as, C2 => by
      simp [DegenerateCtx.comp, DegenerateCtx.tyCtx, DegenerateCtx.tyCtx_comp C C2]

theorem DegenerateHdlCtx.tyCtx_comp : ∀ (H1 : DegenerateHdlCtx) (C2 : DegenerateCtx),
    (H1.comp C2).tyCtx = C2.tyCtx ++ H1.tyCtx
  | .handler e tx tk C tr Pr, C2 => by
      simp [DegenerateHdlCtx.comp, DegenerateHdlCtx.tyCtx, DegenerateCtx.tyCtx_comp C C2]
  | .return_ e tx tk Pe tr C, C2 => by
      simp [DegenerateHdlCtx.comp, DegenerateHdlCtx.tyCtx, DegenerateCtx.tyCtx_comp C C2]

end

-- ─── Congruence and closure properties ───────────────────────────────────────

variable {FSig : List Network.EffSig} {D : List Network.ProcDef} {Θ : Network.PCtx}

-- Composing typed contexts.  The `pn` hypotheses are what the `sub` case needs
-- to reflexively re-type the inner hole; at every call site they come from
-- `Network.lem_pn_in_pctx` applied to the redex's own typing.
theorem TypedDegenerateCtx.comp
    {C2 : DegenerateCtx} {τ₁ : Ty} {ē₁ : List Effect}
    (hPnτ : Network.pnTy τ₁ ⊆ Θ) (hPnē : Network.pnEffRow ē₁ ⊆ Θ)
    {Γ : Network.TyCtx} {C1 : DegenerateCtx} {τm τ₂ : Ty} {ēm ē₂ : List Effect}
    (h1 : TypedDegenerateCtx FSig D Θ Γ C1 τm ēm τ₂ ē₂) :
    TypedDegenerateCtx FSig D Θ (C1.tyCtx ++ Γ) C2 τ₁ ē₁ τm ēm →
    TypedDegenerateCtx FSig D Θ Γ (C1.comp C2) τ₁ ē₁ τ₂ ē₂ := by
  induction h1 with
  | hole Γ τ ē => intro h2; simpa [DegenerateCtx.comp, DegenerateCtx.tyCtx] using h2
  | frame Γ Fr C _ _ _ _ _ _ _ hFr ih =>
      intro h2
      exact .frame Γ Fr _ _ _ _ _ _ _ (ih (by simpa [DegenerateCtx.tyCtx] using h2)) hFr
  | dfSelect Γ p l C _ _ _ _ hp _ ih =>
      intro h2
      exact .dfSelect Γ p l _ _ _ _ _ hp
        (ih (by simpa [DegenerateCtx.tyCtx, DegenerateFrame.tyCtx] using h2))
  | dfOffer Γ p l C _ _ _ _ hp _ ih =>
      intro h2
      exact .dfOffer Γ p l _ _ _ _ _ hp
        (ih (by simpa [DegenerateCtx.tyCtx, DegenerateFrame.tyCtx] using h2))
  | dfLamapp Γ t Q C _ _ _ _ _ hQ hPn ih =>
      intro h2
      exact .dfLamapp Γ t Q _ _ _ _ _
        (ih (by simpa [DegenerateCtx.tyCtx, DegenerateFrame.tyCtx] using h2)) hQ hPn
  | offer Γ p bs as l C _ _ _ _ hp hBrs _ ih =>
      intro h2
      exact .offer Γ p bs as l _ _ _ _ _ hp hBrs
        (ih (by simpa [DegenerateCtx.tyCtx] using h2))
  | lam Γ t τ' ē' C _ _ _ hPn ih =>
      intro h2
      exact .lam Γ t τ' ē' _ _ _ (ih (by simpa [DegenerateCtx.tyCtx] using h2)) hPn
  | appR Γ P' C _ _ _ _ _ hP' _ ih =>
      intro h2
      exact .appR Γ P' _ _ _ _ _ _ hP' (ih (by simpa [DegenerateCtx.tyCtx] using h2))
  | ifThen Γ P' P2 C _ _ _ _ hP' hP2 _ ih =>
      intro h2
      exact .ifThen Γ P' P2 _ _ _ _ _ hP' hP2 (ih (by simpa [DegenerateCtx.tyCtx] using h2))
  | ifElse Γ P' P1 C _ _ _ _ hP' hP1 _ ih =>
      intro h2
      exact .ifElse Γ P' P1 _ _ _ _ _ hP' hP1 (ih (by simpa [DegenerateCtx.tyCtx] using h2))
  | handleEff Γ P' eff tx tk tr C P_ret _ _ _ _ qs sig
      hSig hName hSigPs hLen hNodup hTx hTk hΘ _ hRet hP'T ih =>
      intro h2
      exact .handleEff Γ P' eff tx tk tr _ P_ret _ _ _ _ qs sig
        hSig hName hSigPs hLen hNodup hTx hTk hΘ
        (ih (by simpa [DegenerateCtx.tyCtx, DegenerateHdlCtx.tyCtx] using h2)) hRet hP'T
  | handleRet Γ P' eff tx tk tr P_eff C _ _ _ _ qs sig
      hSig hName hSigPs hLen hNodup hTx hTk hΘ hEff _ hP'T ih =>
      intro h2
      exact .handleRet Γ P' eff tx tk tr P_eff _ _ _ _ _ qs sig
        hSig hName hSigPs hLen hNodup hTx hTk hΘ hEff
        (ih (by simpa [DegenerateCtx.tyCtx, DegenerateHdlCtx.tyCtx] using h2)) hP'T
  | fix Γ t τ' ē' C _ _ _ hPn ih =>
      intro h2
      exact .fix Γ t τ' ē' _ _ _ (ih (by simpa [DegenerateCtx.tyCtx] using h2)) hPn
  | mu Γ t p bs as l C _ _ _ _ ht hPn hp hBrs _ ih =>
      intro h2
      exact .mu Γ t p bs as l _ _ _ _ _ ht hPn hp hBrs
        (ih (by simpa [DegenerateCtx.tyCtx] using h2))
  | sub Γ C τa τb τa' τb' ēa ēb ēa' ēb' hT1 hT2 hE1 hE2 _ ih =>
      -- Re-type the inner context's *output* from (τa', ēa') back down to
      -- (τa, ēa) so the induction hypothesis applies.
      intro h2
      -- The outer `sub` only moves the *result* (τb, ēb) ↦ (τb', ēb'); the hole
      -- stays at (τ₁, ē₁), which is why reflexivity is needed there.
      refine .sub Γ _ τ₁ _ τ₁ _ ē₁ _ ē₁ _
        (Network.TySub.refl Θ τ₁ hPnτ) hT2 ⟨List.Subset.refl _, hPnē⟩ hE2 (ih ?_)
      -- …and `h2` is re-typed from output (τa', ēa') back down to (τa, ēa).
      exact .sub _ _ τ₁ _ τ₁ _ ē₁ _ ē₁ _
        (Network.TySub.refl Θ τ₁ hPnτ) hT1 ⟨List.Subset.refl _, hPnē⟩ hE1 h2

-- Widening the type/effect index of a step, via `TypedDegenerateCtx.sub`.
theorem ProphecyProcRed.sub
    (hWFF : Network.WFEffSigs FSig) (hWFD : Network.WFProcDefs FSig D)
    {Γ : Network.TyCtx} {τ τ' : Ty} {ē ē' : List Effect} {P P' : Proc}
    (hT : Network.TySub Θ τ τ') (hE : Network.EffRow.sub Θ ē ē')
    (h : ProphecyProcRed FSig D Θ Γ τ ē P P') :
    ProphecyProcRed FSig D Θ Γ τ' ē' P P' := by
  cases h with
  | step R R' O τ₁ ē₁ hCtx hR hStep =>
      have hPn := Network.lem_pn_in_pctx FSig D hWFF hWFD Θ _ R τ₁ ē₁ hR
      refine .step R R' O τ₁ ē₁ ?_ hR hStep
      exact .sub _ O τ₁ τ τ₁ τ' ē₁ ē ē₁ ē'
        (Network.TySub.refl Θ τ₁ hPn.1) hT ⟨List.Subset.refl _, hPn.2⟩ hE hCtx
  | retype _ _ hP hP' hEr =>
      exact .retype _ _ (.sub _ _ _ _ _ _ _ hP hT hE) (.sub _ _ _ _ _ _ _ hP' hT hE) hEr

theorem ProphecyProcRedStar.sub
    (hWFF : Network.WFEffSigs FSig) (hWFD : Network.WFProcDefs FSig D)
    {Γ : Network.TyCtx} {τ τ' : Ty} {ē ē' : List Effect} {P P' : Proc}
    (hT : Network.TySub Θ τ τ') (hE : Network.EffRow.sub Θ ē ē')
    (h : ProphecyProcRedStar FSig D Θ Γ τ ē P P') :
    ProphecyProcRedStar FSig D Θ Γ τ' ē' P P' := by
  induction h with
  | refl A => exact .refl _
  | trans A B C hStep _ ih => exact .trans _ _ _ (hStep.sub hWFF hWFD hT hE) ih

-- A `hole` context can only widen its effect row (the `sub` rule), so the row at
-- the hole is contained in the outer one.  Needed to move a `commute` side
-- condition stated at the hole's row up to the ambient row.
theorem TypedDegenerateCtx.hole_effRow_sub {Γ : Network.TyCtx} {τ₁ τ₂ : Ty}
    {ē₁ ē₂ : List Effect}
    (h : TypedDegenerateCtx FSig D Θ Γ .hole τ₁ ē₁ τ₂ ē₂) : ē₁ ⊆ ē₂ := by
  generalize hO : (DegenerateCtx.hole) = O at h
  induction h with
  | hole Γ τ ē => exact List.Subset.refl _
  | sub Γ C _ _ _ _ _ _ _ _ hT1 hT2 hE1 hE2 _ ih =>
      exact fun x hx => hE2.1 (ih hO (hE1.1 hx))
  | _ => exact absurd hO (by simp)

-- ─── Inverting a context typing one layer ────────────────────────────────────
--
-- Each of these chases the `sub` wrappers (as `Network.lem_inv_*` do for
-- `TypedN`) and returns the constructor's own premises at the *same* outer
-- indices.  Holding the ends fixed while the middle floats is what needs
-- `TySub.refl` on the middle, hence `lem_TypedEC_pn` / `lem_pn_in_pctx`.

theorem TypedDegenerateCtx.inv_frame
    (hWFF : Network.WFEffSigs FSig) (hWFD : Network.WFProcDefs FSig D)
    {Γ : Network.TyCtx} {Fr : Frame} {C : DegenerateCtx} {τ₁ τ₂ : Ty} {ē₁ ē₂ : List Effect}
    (h : TypedDegenerateCtx FSig D Θ Γ (.frame Fr C) τ₁ ē₁ τ₂ ē₂) :
    ∃ (τm : Ty) (ēm : List Effect),
      TypedDegenerateCtx FSig D Θ Γ C τ₁ ē₁ τm ēm ∧
      Network.TypedEC FSig D Θ Γ [Fr] τm τ₂ ēm ē₂ := by
  generalize hO : (DegenerateCtx.frame Fr C) = O at h
  induction h generalizing Fr C with
  | frame Γ' Fr' C' τa τm τb ēa ēm ēb hC hFr _ =>
      simp only [DegenerateCtx.frame.injEq] at hO
      obtain ⟨rfl, rfl⟩ := hO
      exact ⟨τm, ēm, hC, hFr⟩
  | sub Γ' C' τa τb τa' τb' ēa ēb ēa' ēb' hT1 hT2 hE1 hE2 _ ih =>
      obtain ⟨τm, ēm, hC, hFr⟩ := ih hO
      have hPn := Network.lem_TypedEC_pn hWFF hWFD hFr
      refine ⟨τm, ēm, ?_, ?_⟩
      · exact .sub Γ' C τa τm τa' τm ēa ēm ēa' ēm hT1
          (Network.TySub.refl Θ τm hPn.1) hE1 ⟨List.Subset.refl _, hPn.2.1⟩ hC
      · exact .sub [Fr] τm τb τm τb' ēm ēb ēm ēb'
          (Network.TySub.refl Θ τm hPn.1) hT2 ⟨List.Subset.refl _, hPn.2.1⟩ hE2 hFr
  | _ => simp at hO

theorem TypedDegenerateCtx.inv_appR
    (hWFF : Network.WFEffSigs FSig) (hWFD : Network.WFProcDefs FSig D)
    {Γ : Network.TyCtx} {P' : Proc} {C : DegenerateCtx} {τ₁ τ₂ : Ty} {ē₁ ē₂ : List Effect}
    (h : TypedDegenerateCtx FSig D Θ Γ (.appR P' C) τ₁ ē₁ τ₂ ē₂) :
    ∃ (τm : Ty),
      Network.TypedN FSig D Θ Γ P' (.arrow τm ē₂ τ₂) ē₂ ∧
      TypedDegenerateCtx FSig D Θ Γ C τ₁ ē₁ τm ē₂ := by
  generalize hO : (DegenerateCtx.appR P' C) = O at h
  induction h generalizing P' C with
  | appR Γ' Q C' τa τm τb ēa ē hQ hC _ =>
      simp only [DegenerateCtx.appR.injEq] at hO
      obtain ⟨rfl, rfl⟩ := hO
      exact ⟨τm, hQ, hC⟩
  | sub Γ' C' τa τb τa' τb' ēa ēb ēa' ēb' hT1 hT2 hE1 hE2 _ ih =>
      obtain ⟨τm, hQ, hC⟩ := ih hO
      have hPnQ := Network.lem_pn_in_pctx FSig D hWFF hWFD Θ Γ' P' _ _ hQ
      have hPnArr := hPnQ.1
      simp only [Network.pnTy, Finset.union_subset_iff] at hPnArr
      refine ⟨τm, ?_, ?_⟩
      · -- widen the function's type/row alongside the whole application
        exact .sub Θ Γ' P' _ (.arrow τm ēb' τb') ēb ēb' hQ
          (.arrow τm τm τb τb' ēb ēb'
            (Network.TySub.refl Θ τm hPnArr.1.1) hT2 hE2) hE2
      · exact .sub Γ' C τa τm τa' τm ēa ēb ēa' ēb' hT1
          (Network.TySub.refl Θ τm hPnArr.1.1) hE1 hE2 hC
  | _ => simp at hO

theorem TypedDegenerateCtx.inv_ifThen
    (hWFF : Network.WFEffSigs FSig) (hWFD : Network.WFProcDefs FSig D)
    {Γ : Network.TyCtx} {P' P2 : Proc} {C : DegenerateCtx} {τ₁ τ₂ : Ty} {ē₁ ē₂ : List Effect}
    (h : TypedDegenerateCtx FSig D Θ Γ (.ifThen P' C P2) τ₁ ē₁ τ₂ ē₂) :
      Network.TypedN FSig D Θ Γ P' (.base "Bool") ē₂ ∧
      Network.TypedN FSig D Θ Γ P2 τ₂ ē₂ ∧
      TypedDegenerateCtx FSig D Θ Γ C τ₁ ē₁ τ₂ ē₂ := by
  generalize hO : (DegenerateCtx.ifThen P' C P2) = O at h
  induction h generalizing P' C P2 with
  | ifThen Γ' Q Q2 C' τa τb ēa ēb hQ hQ2 hC _ =>
      simp only [DegenerateCtx.ifThen.injEq] at hO
      obtain ⟨rfl, rfl, rfl⟩ := hO
      exact ⟨hQ, hQ2, hC⟩
  | sub Γ' C' τa τb τa' τb' ēa ēb ēa' ēb' hT1 hT2 hE1 hE2 _ ih =>
      obtain ⟨hQ, hQ2, hC⟩ := ih hO
      have hPnB := Network.lem_pn_in_pctx FSig D hWFF hWFD Θ Γ' P' _ _ hQ
      refine ⟨.sub Θ Γ' P' _ _ ēb ēb' hQ (Network.TySub.refl Θ _ hPnB.1) hE2,
        .sub Θ Γ' P2 τb τb' ēb ēb' hQ2 hT2 hE2,
        .sub Γ' C τa τb τa' τb' ēa ēb ēa' ēb' hT1 hT2 hE1 hE2 hC⟩
  | _ => simp at hO

theorem TypedDegenerateCtx.inv_ifElse
    (hWFF : Network.WFEffSigs FSig) (hWFD : Network.WFProcDefs FSig D)
    {Γ : Network.TyCtx} {P' P1 : Proc} {C : DegenerateCtx} {τ₁ τ₂ : Ty} {ē₁ ē₂ : List Effect}
    (h : TypedDegenerateCtx FSig D Θ Γ (.ifElse P' P1 C) τ₁ ē₁ τ₂ ē₂) :
      Network.TypedN FSig D Θ Γ P' (.base "Bool") ē₂ ∧
      Network.TypedN FSig D Θ Γ P1 τ₂ ē₂ ∧
      TypedDegenerateCtx FSig D Θ Γ C τ₁ ē₁ τ₂ ē₂ := by
  generalize hO : (DegenerateCtx.ifElse P' P1 C) = O at h
  induction h generalizing P' C P1 with
  | ifElse Γ' Q Q1 C' τa τb ēa ēb hQ hQ1 hC _ =>
      simp only [DegenerateCtx.ifElse.injEq] at hO
      obtain ⟨rfl, rfl, rfl⟩ := hO
      exact ⟨hQ, hQ1, hC⟩
  | sub Γ' C' τa τb τa' τb' ēa ēb ēa' ēb' hT1 hT2 hE1 hE2 _ ih =>
      obtain ⟨hQ, hQ1, hC⟩ := ih hO
      have hPnB := Network.lem_pn_in_pctx FSig D hWFF hWFD Θ Γ' P' _ _ hQ
      refine ⟨.sub Θ Γ' P' _ _ ēb ēb' hQ (Network.TySub.refl Θ _ hPnB.1) hE2,
        .sub Θ Γ' P1 τb τb' ēb ēb' hQ1 hT2 hE2,
        .sub Γ' C τa τb τa' τb' ēa ēb ēa' ēb' hT1 hT2 hE1 hE2 hC⟩
  | _ => simp at hO

theorem TypedDegenerateCtx.inv_dfLamapp
    (hWFF : Network.WFEffSigs FSig) (hWFD : Network.WFProcDefs FSig D)
    {Γ : Network.TyCtx} {t : Ty} {Q : Proc} {C : DegenerateCtx} {τ₁ τ₂ : Ty}
    {ē₁ ē₂ : List Effect}
    (h : TypedDegenerateCtx FSig D Θ Γ (.degFrame (.lamapp t Q) C) τ₁ ē₁ τ₂ ē₂) :
      TypedDegenerateCtx FSig D Θ (t :: Γ) C τ₁ ē₁ τ₂ ē₂ ∧
      Network.TypedN FSig D Θ Γ Q t ē₂ ∧
      Network.pnTy (.arrow t ē₂ τ₂) ⊆ Θ := by
  generalize hO : (DegenerateCtx.degFrame (.lamapp t Q) C) = O at h
  induction h generalizing t Q C with
  | dfLamapp Γ' t' Q' C' τa τb ēa ē hC hQ hPn _ =>
      simp only [DegenerateCtx.degFrame.injEq, DegenerateFrame.lamapp.injEq] at hO
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hO
      exact ⟨hC, hQ, hPn⟩
  | sub Γ' C' τa τb τa' τb' ēa ēb ēa' ēb' hT1 hT2 hE1 hE2 _ ih =>
      obtain ⟨hC, hQ, hPn⟩ := ih hO
      have hPnQ := Network.lem_pn_in_pctx FSig D hWFF hWFD Θ Γ' Q t ēb hQ
      have hPnτb' := (Network.lem_TySub_pn_both Θ hT2).2
      refine ⟨.sub (t :: Γ') C τa τb τa' τb' ēa ēb ēa' ēb' hT1 hT2 hE1 hE2 hC,
        .sub Θ Γ' Q t t ēb ēb' hQ (Network.TySub.refl Θ t hPnQ.1) hE2, ?_⟩
      simp only [Network.pnTy]
      exact Finset.union_subset (Finset.union_subset hPnQ.1 hPnτb') hE2.2
  | _ => simp at hO

-- `lam`/`fix` contexts produce a *value*, so their core derivation sits at the
-- empty effect row; a `sub` wrapper can only widen it.  Re-deriving at row `[]`
-- is what lets `raise_prophecy` state its `v ⇝* v'` clause there, which is what
-- `sub_prophecy` consumes.
theorem TypedDegenerateCtx.inv_lam
    {Γ : Network.TyCtx} {t : Ty} {C : DegenerateCtx} {τ₁ τ₂ : Ty} {ē₁ ē₂ : List Effect}
    (h : TypedDegenerateCtx FSig D Θ Γ (.lam t C) τ₁ ē₁ τ₂ ē₂) :
    ∃ (τ' : Ty) (ē' : List Effect),
      Network.pnTy (.arrow t ē' τ') ⊆ Θ ∧
      TypedDegenerateCtx FSig D Θ Γ (.lam t C) τ₁ ē₁ (.arrow t ē' τ') [] := by
  generalize hO : (DegenerateCtx.lam t C) = O at h
  induction h generalizing t C with
  | lam Γ' t' τ' ē' C' τa ēa hC hPn _ =>
      simp only [DegenerateCtx.lam.injEq] at hO
      obtain ⟨rfl, rfl⟩ := hO
      exact ⟨τ', ē', hPn, .lam Γ' t τ' ē' C τa ēa hC hPn⟩
  | sub Γ' C' σ₁ σ₂ σ₁' σ₂' ρ₁ ρ₂ ρ₁' ρ₂' hT1 hT2 hE1 hE2 _ ih =>
      obtain ⟨τ', ē', hPn, hCore⟩ := ih hO
      exact ⟨τ', ē', hPn, .sub Γ' _ σ₁ (.arrow t ē' τ') σ₁' (.arrow t ē' τ') ρ₁ [] ρ₁' []
        hT1 (Network.TySub.refl Θ _ hPn) hE1
        ⟨List.Subset.refl _, by simp [Network.pnEffRow]⟩ hCore⟩
  | _ => simp at hO

theorem TypedDegenerateCtx.inv_fix
    {Γ : Network.TyCtx} {tf t : Ty} {C : DegenerateCtx} {τ₁ τ₂ : Ty} {ē₁ ē₂ : List Effect}
    (h : TypedDegenerateCtx FSig D Θ Γ (.fix tf t C) τ₁ ē₁ τ₂ ē₂) :
    ∃ (τ' : Ty) (ē' : List Effect),
      tf = .arrow t ē' τ' ∧ Network.pnTy (.arrow t ē' τ') ⊆ Θ ∧
      TypedDegenerateCtx FSig D Θ Γ (.fix tf t C) τ₁ ē₁ (.arrow t ē' τ') [] := by
  generalize hO : (DegenerateCtx.fix tf t C) = O at h
  induction h generalizing tf t C with
  | fix Γ' t' τ' ē' C' τa ēa hC hPn _ =>
      simp only [DegenerateCtx.fix.injEq] at hO
      obtain ⟨rfl, rfl, rfl⟩ := hO
      exact ⟨τ', ē', rfl, hPn, .fix Γ' t τ' ē' C τa ēa hC hPn⟩
  | sub Γ' C' σ₁ σ₂ σ₁' σ₂' ρ₁ ρ₂ ρ₁' ρ₂' hT1 hT2 hE1 hE2 _ ih =>
      obtain ⟨τ', ē', hTf, hPn, hCore⟩ := ih hO
      exact ⟨τ', ē', hTf, hPn, .sub Γ' _ σ₁ (.arrow t ē' τ') σ₁' (.arrow t ē' τ') ρ₁ [] ρ₁' []
        hT1 (Network.TySub.refl Θ _ hPn) hE1
        ⟨List.Subset.refl _, by simp [Network.pnEffRow]⟩ hCore⟩
  | _ => simp at hO

-- `botLam` and `botVar` are the only prophecy rules with a value on the left:
-- `compute` needs a `ProcRed` (and no silent rule reduces a value), `prune` an
-- `offer`, `commute` a frame fill, and `bottom` an application.  Both land on `⊥`.
theorem ProphecyRed.from_val {Γ : Network.TyCtx} {ē : List Effect}
    {w : Network.Val} {X : Proc} (h : ProphecyRed FSig D Θ Γ ē (.val w) X) :
    (w = .lam .bot (.val .bot) ∨ ∃ i, w = .var i ∧ Γ[i]? = some .bot) ∧ X = .val .bot := by
  generalize hS : (Proc.val w) = S at h
  cases h with
  | compute R R' hRed => subst hS; cases hRed
  | prune q brs brs' _ _ => simp at hS
  | commute Fr B P _ => cases Fr <;> simp [Network.Frame.fill] at hS
  | bottom _ => simp at hS
  | handleRet _ _ _ => simp at hS
  | narrow _ _ _ _ _ _ _ => simp at hS
  | muUnfold _ _ _ => simp at hS
  | botLam => simp only [Proc.val.injEq] at hS; exact ⟨.inl hS, rfl⟩
  | botVar i hΓ => simp only [Proc.val.injEq] at hS; exact ⟨.inr ⟨i, hS, hΓ⟩, rfl⟩

/-- A value that is neither a `⊥`-folding λ nor a variable has no root prophecy step. -/
theorem ProphecyRed.from_val_lam {Γ : Network.TyCtx} {ē : List Effect}
    {t : Ty} {B : Proc} {X : Proc} (h : ProphecyRed FSig D Θ Γ ē (.val (.lam t B)) X) :
    t = .bot ∧ B = .val .bot ∧ X = .val .bot := by
  obtain ⟨hw | ⟨i, hi, -⟩, rfl⟩ := ProphecyRed.from_val h
  · cases hw; exact ⟨rfl, rfl, rfl⟩
  · cases hi

-- If a context's fill is a value then the context is `lam`/`fix`, or the redex
-- is the `botLam` value itself; either way filling with the contractum is again
-- a value.
theorem DegenerateCtx.fill_val_of_fill_val {Γ : Network.TyCtx} {ē : List Effect}
    {C : DegenerateCtx} {R R' : Proc} {w : Network.Val}
    (hStep : ProphecyRed FSig D Θ Γ ē R R') (hw : C.fill R = .val w) :
    ∃ w' : Network.Val, C.fill R' = .val w' := by
  cases C with
  | hole =>
      simp only [DegenerateCtx.fill] at hw
      subst hw
      exact ⟨.bot, by simp [DegenerateCtx.fill, (ProphecyRed.from_val hStep).2]⟩
  | lam t C' => exact ⟨.lam t (C'.fill R'), rfl⟩
  | fix tf t C' => exact ⟨.fix tf t (C'.fill R'), rfl⟩
  | frame Fr' C'' => cases Fr' <;> simp [DegenerateCtx.fill, Network.Frame.fill] at hw
  | degFrame df' C'' => cases df' <;> simp [DegenerateCtx.fill, DegenerateFrame.fill] at hw
  | _ => simp [DegenerateCtx.fill] at hw

-- The `handle` case splits on which clause holds the hole, so its inversion
-- returns a disjunction.  Unlike the others it cannot hold the *outer* indices
-- fixed: the handler's `contVarTy` is pinned to them by `hTk`, and a `sub`
-- wrapper changes the indices without touching the handler.  So the inner
-- (τb, ēb) are exposed with their subtyping, and the caller widens afterwards
-- with `ProphecyProcRedStar.sub`.
theorem TypedDegenerateCtx.inv_handle
    (hWFF : Network.WFEffSigs FSig) (hWFD : Network.WFProcDefs FSig D)
    {Γ : Network.TyCtx} {P' : Proc} {hc : DegenerateHdlCtx} {τ₁ τ₂ : Ty}
    {ē₁ ē₂ : List Effect}
    (h : TypedDegenerateCtx FSig D Θ Γ (.handle P' hc) τ₁ ē₁ τ₂ ē₂) :
    ∃ (τb : Ty) (ēb : List Effect) (eff : Effect) (tx tk tr : Ty)
      (qs : List PName) (sig : Network.EffSig),
      Network.TySub Θ τb τ₂ ∧ Network.EffRow.sub Θ ēb ē₂ ∧
      sig ∈ FSig ∧ sig.name = eff.name ∧ sig.params = qs ∧
      eff.params.length = qs.length ∧ eff.params.Nodup ∧
      tx = Network.substPNamesTy qs eff.params sig.argType ∧
      tk = .arrow (Network.substPNamesTy qs eff.params sig.retType) ēb τb ∧
      eff.params.toFinset ⊆ Θ ∧
      Network.TypedN FSig D Θ Γ P' tr (eff :: ēb) ∧
      ((∃ (C : DegenerateCtx) (P_ret : Proc),
          hc = .handler eff tx tk C tr P_ret ∧
          TypedDegenerateCtx FSig D Θ (tk :: tx :: Γ) C τ₁ ē₁ τb ēb ∧
          Network.TypedN FSig D Θ (tr :: Γ) P_ret τb ēb) ∨
       (∃ (P_eff : Proc) (C : DegenerateCtx),
          hc = .return_ eff tx tk P_eff tr C ∧
          Network.TypedN FSig D Θ (tk :: tx :: Γ) P_eff τb ēb ∧
          TypedDegenerateCtx FSig D Θ (tr :: Γ) C τ₁ ē₁ τb ēb)) := by
  generalize hO : (DegenerateCtx.handle P' hc) = O at h
  induction h generalizing P' hc with
  | handleEff Γ' Q eff tx tk tr C P_ret τa τb ēa ēb qs sig
      hSig hName hSigPs hLen hNodup hTx hTk hΘ hC hRet hQT _ =>
      simp only [DegenerateCtx.handle.injEq] at hO
      obtain ⟨rfl, rfl⟩ := hO
      have hPn := Network.lem_pn_in_pctx FSig D hWFF hWFD Θ _ _ _ _ hRet
      exact ⟨τb, ēb, eff, tx, tk, tr, qs, sig, Network.TySub.refl Θ τb hPn.1,
        ⟨List.Subset.refl _, hPn.2⟩, hSig, hName, hSigPs, hLen, hNodup, hTx, hTk, hΘ, hQT,
        Or.inl ⟨C, P_ret, rfl, hC, hRet⟩⟩
  | handleRet Γ' Q eff tx tk tr P_eff C τa τb ēa ēb qs sig
      hSig hName hSigPs hLen hNodup hTx hTk hΘ hEff hC hQT _ =>
      simp only [DegenerateCtx.handle.injEq] at hO
      obtain ⟨rfl, rfl⟩ := hO
      have hPn := Network.lem_pn_in_pctx FSig D hWFF hWFD Θ _ _ _ _ hEff
      exact ⟨τb, ēb, eff, tx, tk, tr, qs, sig, Network.TySub.refl Θ τb hPn.1,
        ⟨List.Subset.refl _, hPn.2⟩, hSig, hName, hSigPs, hLen, hNodup, hTx, hTk, hΘ, hQT,
        Or.inr ⟨P_eff, C, rfl, hEff, hC⟩⟩
  | sub Γ' C' σ₁ σ₂ σ₁' σ₂' ρ₁ ρ₂ ρ₁' ρ₂' hT1 hT2 hE1 hE2 _ ih =>
      obtain ⟨τb, ēb, eff, tx, tk, tr, qs, sig, hSubτ, hSubē, hSig, hName, hSigPs, hLen,
        hNodup, hTx, hTk, hΘ, hQT, hAlt⟩ := ih hO
      -- pn of the inner indices, from whichever clause is not the hole
      have hPn : Network.pnTy τb ⊆ Θ ∧ Network.pnEffRow ēb ⊆ Θ := by
        rcases hAlt with ⟨_, P_ret, -, -, hRet⟩ | ⟨P_eff, _, -, hEff, -⟩
        · exact Network.lem_pn_in_pctx FSig D hWFF hWFD Θ _ _ _ _ hRet
        · exact Network.lem_pn_in_pctx FSig D hWFF hWFD Θ _ _ _ _ hEff
      refine ⟨τb, ēb, eff, tx, tk, tr, qs, sig,
        Network.TySub.trans _ _ _ hSubτ hT2,
        ⟨fun x hx => hE2.1 (hSubē.1 hx), hE2.2⟩,
        hSig, hName, hSigPs, hLen, hNodup, hTx, hTk, hΘ, hQT, ?_⟩
      -- the inner context moves from (σ₁, ρ₁) to (σ₁', ρ₁'); the middle is fixed
      rcases hAlt with ⟨C, P_ret, rfl, hC, hRet⟩ | ⟨P_eff, C, rfl, hEff, hC⟩
      · exact Or.inl ⟨C, P_ret, rfl,
          .sub _ C σ₁ τb σ₁' τb ρ₁ ēb ρ₁' ēb hT1 (Network.TySub.refl Θ τb hPn.1)
            hE1 ⟨List.Subset.refl _, hPn.2⟩ hC, hRet⟩
      · exact Or.inr ⟨P_eff, C, rfl, hEff,
          .sub _ C σ₁ τb σ₁' τb ρ₁ ēb ρ₁' ēb hT1 (Network.TySub.refl Θ τb hPn.1)
            hE1 ⟨List.Subset.refl _, hPn.2⟩ hC⟩
  | _ => simp at hO

theorem ProphecyProcRedStar.single {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect} {P P' : Proc}
    (h : ProphecyProcRed FSig D Θ Γ τ ē P P') :
    ProphecyProcRedStar FSig D Θ Γ τ ē P P' :=
  .trans P P' P' h (.refl P')

theorem ProphecyProcRedStar.append {Γ : Network.TyCtx} {τ : Ty} {ē : List Effect}
    {P P' P'' : Proc}
    (h1 : ProphecyProcRedStar FSig D Θ Γ τ ē P P')
    (h2 : ProphecyProcRedStar FSig D Θ Γ τ ē P' P'') :
    ProphecyProcRedStar FSig D Θ Γ τ ē P P'' := by
  induction h1 with
  | refl _ => exact h2
  | trans A B C hStep _ ih => exact .trans A B P'' hStep (ih h2)

-- Plugging a well-typed term into a well-typed context gives a well-typed
-- whole: the `DegenerateCtx` analogue of `Network.lem_contextSub`.
theorem TypedDegenerateCtx.fill_typed
    (hWFF : Network.WFEffSigs FSig) (hWFD : Network.WFProcDefs FSig D)
    {Γ : Network.TyCtx} {O : DegenerateCtx} {τ₁ τ₂ : Ty} {ē₁ ē₂ : List Effect}
    (hCtx : TypedDegenerateCtx FSig D Θ Γ O τ₁ ē₁ τ₂ ē₂) :
    ∀ X : Proc, Network.TypedN FSig D Θ (O.tyCtx ++ Γ) X τ₁ ē₁ →
      Network.TypedN FSig D Θ Γ (O.fill X) τ₂ ē₂ := by
  induction hCtx with
  | hole Γ τ ē => intro X hX; simpa [DegenerateCtx.fill, DegenerateCtx.tyCtx] using hX
  | frame Γ Fr C _ _ _ _ _ _ _ hFr ih =>
      intro X hX
      simp only [DegenerateCtx.fill]
      have := Network.lem_contextSub FSig D hWFF hWFD Θ Γ [Fr] _ _ _ _ hFr
        (C.fill X) (ih X (by simpa [DegenerateCtx.tyCtx] using hX))
      simpa [Network.EvalCtx.fill] using this
  | dfSelect Γ p l C _ _ _ _ hp _ ih =>
      intro X hX
      exact .choose Θ Γ p l _ _ _ hp (ih X (by simpa [DegenerateCtx.tyCtx] using hX))
  | dfOffer Γ p l C _ _ _ _ hp _ ih =>
      intro X hX
      refine .offer Θ Γ p _ _ _ hp (by simp) ?_
      intro l' P' hmem
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨_, rfl⟩ := hmem
      exact ih X (by simpa [DegenerateCtx.tyCtx] using hX)
  | dfLamapp Γ t Q C _ τ₂' _ e _ hQ hPn ih =>
      intro X hX
      refine .app Θ Γ _ Q t τ₂' e ?_ hQ
      -- `NTAbs` gives the λ at row `[]`; `NTApp` wants it at the ambient row.
      have hAbs := Network.TypedN.abs (F := FSig) (D := D) Θ Γ t τ₂' e (C.fill X)
        (ih X (by simpa [DegenerateCtx.tyCtx, DegenerateFrame.tyCtx] using hX)) hPn
      have hPnE : Network.pnEffRow e ⊆ Θ := by
        refine subset_trans ?_ hPn
        simp only [Network.pnTy]
        exact Finset.subset_union_right
      exact .sub Θ Γ _ _ _ [] e hAbs (Network.TySub.refl Θ _ hPn)
        ⟨List.nil_subset _, hPnE⟩
  | offer Γ p bs as l C _ _ _ _ hp hBrs _ ih =>
      intro X hX
      refine .offer Θ Γ p _ _ _ hp (by simp) ?_
      intro l' P' hmem
      rw [List.append_assoc, List.mem_append] at hmem
      rcases hmem with hb | hrest
      · exact hBrs l' P' (List.mem_append_left _ hb)
      · rw [List.singleton_append, List.mem_cons] at hrest
        rcases hrest with hh | ha
        · simp only [Prod.mk.injEq] at hh
          obtain ⟨_, rfl⟩ := hh
          exact ih X (by simpa [DegenerateCtx.tyCtx] using hX)
        · exact hBrs l' P' (List.mem_append_right _ ha)
  | lam Γ t τ' ē' C _ _ _ hPn ih =>
      intro X hX
      exact .abs Θ Γ t τ' ē' _ (ih X (by simpa [DegenerateCtx.tyCtx] using hX)) hPn
  | appR Γ P' C _ τm _ _ e hP' _ ih =>
      intro X hX
      exact .app Θ Γ P' _ τm _ e hP' (ih X (by simpa [DegenerateCtx.tyCtx] using hX))
  | ifThen Γ P' P2 C _ _ _ _ hP' hP2 _ ih =>
      intro X hX
      exact .ite Θ Γ P' _ P2 _ _ hP' (ih X (by simpa [DegenerateCtx.tyCtx] using hX)) hP2
  | ifElse Γ P' P1 C _ _ _ _ hP' hP1 _ ih =>
      intro X hX
      exact .ite Θ Γ P' P1 _ _ _ hP' hP1 (ih X (by simpa [DegenerateCtx.tyCtx] using hX))
  | handleEff Γ P' eff tx tk tr C P_ret _ _ _ _ qs sig
      hSig hName hSigPs hLen hNodup hTx hTk hΘ _ hRet hP'T ih =>
      intro X hX
      refine .handle Θ Γ qs P' (Network.Handler.mk eff tx tk (C.fill X) tr P_ret) _ _ sig
        hSig ?_ hSigPs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [Network.Handler.eff, Network.Handler.effVarTy, Network.Handler.contVarTy,
          Network.Handler.retVarTy, Network.Handler.effBody, Network.Handler.retBody]
      · exact hName
      · exact hLen
      · exact hNodup
      · exact hTx
      · exact hTk
      · exact hΘ
      · exact ih X (by simpa [DegenerateCtx.tyCtx, DegenerateHdlCtx.tyCtx] using hX)
      · exact hRet
      · exact hP'T
  | handleRet Γ P' eff tx tk tr P_eff C _ _ _ _ qs sig
      hSig hName hSigPs hLen hNodup hTx hTk hΘ hEff _ hP'T ih =>
      intro X hX
      refine .handle Θ Γ qs P' (Network.Handler.mk eff tx tk P_eff tr (C.fill X)) _ _ sig
        hSig ?_ hSigPs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [Network.Handler.eff, Network.Handler.effVarTy, Network.Handler.contVarTy,
          Network.Handler.retVarTy, Network.Handler.effBody, Network.Handler.retBody]
      · exact hName
      · exact hLen
      · exact hNodup
      · exact hTx
      · exact hTk
      · exact hΘ
      · exact hEff
      · exact ih X (by simpa [DegenerateCtx.tyCtx, DegenerateHdlCtx.tyCtx] using hX)
      · exact hP'T
  | fix Γ t τ' ē' C _ _ _ hPn ih =>
      intro X hX
      exact .fix Θ Γ t τ' ē' _ (ih X (by simpa [DegenerateCtx.tyCtx] using hX)) hPn
  | mu Γ t p bs as l C _ _ _ _ ht hPn hp hBrs _ ih =>
      intro X hX
      refine .mu Θ Γ t _ _ _ ht hPn (by simp [Network.MuBody])
        (.offer Θ _ p _ _ _ hp (by simp) ?_)
      intro l' P' hmem
      rw [List.append_assoc, List.mem_append] at hmem
      rcases hmem with hb | hrest
      · exact hBrs l' P' (List.mem_append_left _ hb)
      · rw [List.singleton_append, List.mem_cons] at hrest
        rcases hrest with hh | ha
        · simp only [Prod.mk.injEq] at hh
          obtain ⟨_, rfl⟩ := hh
          exact ih X (by simpa [DegenerateCtx.tyCtx] using hX)
        · exact hBrs l' P' (List.mem_append_right _ ha)
  | sub Γ C _ _ _ _ _ _ _ _ hT1 hT2 hE1 hE2 _ ih =>
      intro X hX
      exact .sub Θ Γ _ _ _ _ _ (ih X (.sub Θ _ X _ _ _ _ hX hT1 hE1)) hT2 hE2

-- ─── Erasure through a degenerate context ────────────────────────────────────

mutual
theorem DegenerateCtx.erase_fill_congr : ∀ (O : DegenerateCtx) {P P' : Proc},
    Network.eraseProc P = Network.eraseProc P' →
      Network.eraseProc (O.fill P) = Network.eraseProc (O.fill P')
  | .hole, _, _, h => h
  | .frame F C, _, _, h => by
      simp only [DegenerateCtx.fill, Network.eraseProc_frame_fill, C.erase_fill_congr h]
  | .degFrame df C, _, _, h => by
      cases df <;> simp [DegenerateCtx.fill, DegenerateFrame.fill, Network.eraseProc,
        Network.eraseVal, Network.eraseBrs, C.erase_fill_congr h]
  | .offer p before l C after, _, _, h => by
      simp [DegenerateCtx.fill, Network.eraseProc, Network.eraseBrs_eq_map,
        C.erase_fill_congr h]
  | .mu t p before l C after, _, _, h => by
      simp [DegenerateCtx.fill, Network.eraseProc, Network.eraseBrs_eq_map,
        C.erase_fill_congr h]
  | .lam t C, _, _, h => by
      simp [DegenerateCtx.fill, Network.eraseProc, Network.eraseVal, C.erase_fill_congr h]
  | .appR Q C, _, _, h => by
      simp [DegenerateCtx.fill, Network.eraseProc, C.erase_fill_congr h]
  | .ifThen Q C R, _, _, h => by
      simp [DegenerateCtx.fill, Network.eraseProc, C.erase_fill_congr h]
  | .ifElse Q R C, _, _, h => by
      simp [DegenerateCtx.fill, Network.eraseProc, C.erase_fill_congr h]
  | .handle Q hc, _, _, h => by
      simp [DegenerateCtx.fill, Network.eraseProc, hc.erase_fill_congr h]
  | .fix tf t C, _, _, h => by
      simp [DegenerateCtx.fill, Network.eraseProc, Network.eraseVal, C.erase_fill_congr h]

theorem DegenerateHdlCtx.erase_fill_congr : ∀ (hc : DegenerateHdlCtx) {P P' : Proc},
    Network.eraseProc P = Network.eraseProc P' →
      Network.eraseHandler (hc.fill P) = Network.eraseHandler (hc.fill P')
  | .handler e tx tk C tr Pr, _, _, h => by
      simp [DegenerateHdlCtx.fill, Network.eraseHandler, C.erase_fill_congr h]
  | .return_ e tx tk Pe tr C, _, _, h => by
      simp [DegenerateHdlCtx.fill, Network.eraseHandler, C.erase_fill_congr h]
end

-- A prophecy step stays a prophecy step under any surrounding *well-typed*
-- degenerate context: the appendix's ubiquitous "by taking 𝒞 = …" move.
theorem ProphecyProcRed.under
    (hWFF : Network.WFEffSigs FSig) (hWFD : Network.WFProcDefs FSig D)
    {Γ : Network.TyCtx} (O : DegenerateCtx) {τ τ' : Ty} {ē ē' : List Effect} {P P' : Proc}
    (hCtx : TypedDegenerateCtx FSig D Θ Γ O τ ē τ' ē')
    (h : ProphecyProcRed FSig D Θ (O.tyCtx ++ Γ) τ ē P P') :
    ProphecyProcRed FSig D Θ Γ τ' ē' (O.fill P) (O.fill P') := by
  cases h with
  | step R R' O₂ τ₁ ē₁ hCtx₂ hR hStep =>
      have hPn := Network.lem_pn_in_pctx FSig D hWFF hWFD Θ _ R τ₁ ē₁ hR
      have hAssoc : (O.comp O₂).tyCtx ++ Γ = O₂.tyCtx ++ (O.tyCtx ++ Γ) := by
        rw [DegenerateCtx.tyCtx_comp, List.append_assoc]
      have hstep := ProphecyProcRed.step (FSig := FSig) (D := D) (Θ := Θ) (Γ := Γ)
        (τ := τ') (ē := ē') R R' (O.comp O₂) τ₁ ē₁
        (TypedDegenerateCtx.comp hPn.1 hPn.2 hCtx hCtx₂)
        (by rw [hAssoc]; exact hR)
        (by rw [hAssoc]; exact hStep)
      rwa [DegenerateCtx.fill_comp, DegenerateCtx.fill_comp] at hstep
  | retype _ _ hP hP' hE =>
      exact .retype _ _ (hCtx.fill_typed hWFF hWFD _ hP) (hCtx.fill_typed hWFF hWFD _ hP')
        (DegenerateCtx.erase_fill_congr O hE)

theorem ProphecyProcRedStar.under
    (hWFF : Network.WFEffSigs FSig) (hWFD : Network.WFProcDefs FSig D)
    {Γ : Network.TyCtx} (O : DegenerateCtx) {τ τ' : Ty} {ē ē' : List Effect} {P P' : Proc}
    (hCtx : TypedDegenerateCtx FSig D Θ Γ O τ ē τ' ē')
    (h : ProphecyProcRedStar FSig D Θ (O.tyCtx ++ Γ) τ ē P P') :
    ProphecyProcRedStar FSig D Θ Γ τ' ē' (O.fill P) (O.fill P') := by
  induction h with
  | refl A => exact .refl _
  | trans A B C hStep _ ih => exact .trans _ _ _ (hStep.under hWFF hWFD O hCtx) ih


-- ─── Binder depth ────────────────────────────────────────────────────────────
--
-- `depth C` = how many binders sit between the root of `C` and its hole.  This
-- is what replaces the appendix's per-binder "x = x₁ / x = k / neither" case
-- splits: a substitution reaching the hole has simply had its index raised by
-- `depth C`.

mutual

def DegenerateCtx.depth : DegenerateCtx → Nat
  | .hole            => 0
  | .frame _ C       => C.depth                       -- no `Frame` binds at its hole
  | .degFrame df C   => df.binderCount + C.depth
  | .offer _ _ _ C _ => C.depth
  | .lam _ C         => 1 + C.depth
  | .appR _ C        => C.depth
  | .ifThen _ C _    => C.depth
  | .ifElse _ _ C    => C.depth
  | .handle _ hc     => hc.depth
  | .fix _ _ C       => 2 + C.depth                   -- μ f. λ x. •
  | .mu _ _ _ _ C _  => 2 + C.depth                   -- μk. (k, x) &{…}

def DegenerateHdlCtx.depth : DegenerateHdlCtx → Nat
  | .handler _ _ _ C _ _ => 2 + C.depth               -- effect clause binds x, k
  | .return_ _ _ _ _ _ C => 1 + C.depth               -- return clause binds x

end

mutual

theorem DegenerateCtx.depth_eq_tyCtx_length : ∀ C : DegenerateCtx, C.depth = C.tyCtx.length
  | .hole            => rfl
  | .frame _ C       => by simp [DegenerateCtx.depth, DegenerateCtx.tyCtx,
                                 DegenerateCtx.depth_eq_tyCtx_length C]
  | .degFrame df C   => by
      cases df <;>
        simp [DegenerateCtx.depth, DegenerateCtx.tyCtx, DegenerateFrame.binderCount,
              DegenerateFrame.tyCtx, DegenerateCtx.depth_eq_tyCtx_length C, Nat.add_comm]
  | .offer _ _ _ C _ => by simp [DegenerateCtx.depth, DegenerateCtx.tyCtx,
                                 DegenerateCtx.depth_eq_tyCtx_length C]
  | .lam _ C         => by simp [DegenerateCtx.depth, DegenerateCtx.tyCtx,
                                 DegenerateCtx.depth_eq_tyCtx_length C, Nat.add_comm]
  | .appR _ C        => by simp [DegenerateCtx.depth, DegenerateCtx.tyCtx,
                                 DegenerateCtx.depth_eq_tyCtx_length C]
  | .ifThen _ C _    => by simp [DegenerateCtx.depth, DegenerateCtx.tyCtx,
                                 DegenerateCtx.depth_eq_tyCtx_length C]
  | .ifElse _ _ C    => by simp [DegenerateCtx.depth, DegenerateCtx.tyCtx,
                                 DegenerateCtx.depth_eq_tyCtx_length C]
  | .handle _ hc     => by simp [DegenerateCtx.depth, DegenerateCtx.tyCtx,
                                 DegenerateHdlCtx.depth_eq_tyCtx_length hc]
  | .fix _ _ C       => by simp [DegenerateCtx.depth, DegenerateCtx.tyCtx,
                                 DegenerateCtx.depth_eq_tyCtx_length C, Nat.add_comm]
  | .mu _ _ _ _ C _  => by simp [DegenerateCtx.depth, DegenerateCtx.tyCtx,
                                 DegenerateCtx.depth_eq_tyCtx_length C, Nat.add_comm]

theorem DegenerateHdlCtx.depth_eq_tyCtx_length : ∀ H : DegenerateHdlCtx, H.depth = H.tyCtx.length
  | .handler _ _ _ C _ _ => by
      simp [DegenerateHdlCtx.depth, DegenerateHdlCtx.tyCtx,
            DegenerateCtx.depth_eq_tyCtx_length C, Nat.add_comm]
  | .return_ _ _ _ _ _ C => by
      simp [DegenerateHdlCtx.depth, DegenerateHdlCtx.tyCtx,
            DegenerateCtx.depth_eq_tyCtx_length C, Nat.add_comm]

end

-- ─── Pushing a substitution through a context ────────────────────────────────

def DegenerateFrame.subst (i : Nat) (v : Val) : DegenerateFrame → DegenerateFrame
  | .select p l  => .select p l
  | .offer p l   => .offer p l
  | .lamapp t P' => .lamapp t (substProc i v P')

mutual

def DegenerateCtx.subst (i : Nat) (v : Val) : DegenerateCtx → DegenerateCtx
  | .hole            => .hole
  | .frame F C       => .frame (F.subst i v) (C.subst i v)
  | .degFrame df C   => .degFrame (df.subst i v) (C.subst (i + df.binderCount) v)
  | .offer p bs l C as => .offer p (substBrs i v bs) l (C.subst i v) (substBrs i v as)
  | .lam t C         => .lam t (C.subst (i + 1) v)
  | .appR P' C       => .appR (substProc i v P') (C.subst i v)
  | .ifThen P' C P2  => .ifThen (substProc i v P') (C.subst i v) (substProc i v P2)
  | .ifElse P' P1 C  => .ifElse (substProc i v P') (substProc i v P1) (C.subst i v)
  | .handle P' hc    => .handle (substProc i v P') (hc.subst i v)
  | .fix tf t C      => .fix tf t (C.subst (i + 2) v)
  | .mu t p bs l C as =>
      .mu t p (substBrs (i + 2) v bs) l (C.subst (i + 2) v) (substBrs (i + 2) v as)

def DegenerateHdlCtx.subst (i : Nat) (v : Val) : DegenerateHdlCtx → DegenerateHdlCtx
  | .handler e tx tk C tr Pr => .handler e tx tk (C.subst (i + 2) v) tr (substProc (i + 1) v Pr)
  | .return_ e tx tk Pe tr C => .return_ e tx tk (substProc (i + 2) v Pe) tr (C.subst (i + 1) v)

end

theorem DegenerateFrame.subst_fill (i : Nat) (v : Val) (df : DegenerateFrame) (P : Proc) :
    substProc i v (df.fill P)
      = (df.subst i v).fill (substProc (i + df.binderCount) v P) := by
  cases df <;>
    simp [DegenerateFrame.fill, DegenerateFrame.subst, DegenerateFrame.binderCount,
          substProc, substVal, substBrs]

mutual

theorem DegenerateCtx.subst_fill : ∀ (i : Nat) (v : Val) (C : DegenerateCtx) (P : Proc),
    substProc i v (C.fill P) = (C.subst i v).fill (substProc (i + C.depth) v P)
  | i, v, .hole, P => by simp [DegenerateCtx.fill, DegenerateCtx.subst, DegenerateCtx.depth]
  | i, v, .frame F C, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.subst, DegenerateCtx.depth]
      rw [Network.substProc_frame_fill, DegenerateCtx.subst_fill i v C P]
  | i, v, .degFrame df C, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.subst, DegenerateCtx.depth, ← Nat.add_assoc]
      rw [DegenerateFrame.subst_fill, DegenerateCtx.subst_fill (i + df.binderCount) v C P]
  | i, v, .offer p bs l C as, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.subst, DegenerateCtx.depth,
        substProc, Network.substBrs_append, substBrs]
      rw [DegenerateCtx.subst_fill i v C P]
  | i, v, .lam t C, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.subst, DegenerateCtx.depth,
        substProc, substVal, ← Nat.add_assoc]
      rw [DegenerateCtx.subst_fill (i + 1) v C P]
  | i, v, .appR P' C, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.subst, DegenerateCtx.depth, substProc]
      rw [DegenerateCtx.subst_fill i v C P]
  | i, v, .ifThen P' C P2, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.subst, DegenerateCtx.depth, substProc]
      rw [DegenerateCtx.subst_fill i v C P]
  | i, v, .ifElse P' P1 C, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.subst, DegenerateCtx.depth, substProc]
      rw [DegenerateCtx.subst_fill i v C P]
  | i, v, .handle P' hc, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.subst, DegenerateCtx.depth, substProc]
      rw [DegenerateHdlCtx.subst_fill i v hc P]
  | i, v, .fix tf t C, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.subst, DegenerateCtx.depth,
        substProc, substVal, ← Nat.add_assoc]
      rw [DegenerateCtx.subst_fill (i + 2) v C P]
  | i, v, .mu t p bs l C as, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.subst, DegenerateCtx.depth,
        substProc, Network.substBrs_append, substBrs, ← Nat.add_assoc]
      rw [DegenerateCtx.subst_fill (i + 2) v C P]

theorem DegenerateHdlCtx.subst_fill : ∀ (i : Nat) (v : Val) (H : DegenerateHdlCtx) (P : Proc),
    Network.substHandler i v (H.fill P) = (H.subst i v).fill (substProc (i + H.depth) v P)
  | i, v, .handler e tx tk C tr Pr, P => by
      simp only [DegenerateHdlCtx.fill, DegenerateHdlCtx.subst, DegenerateHdlCtx.depth,
        substHandler, ← Nat.add_assoc]
      rw [DegenerateCtx.subst_fill (i + 2) v C P]
  | i, v, .return_ e tx tk Pe tr C, P => by
      simp only [DegenerateHdlCtx.fill, DegenerateHdlCtx.subst, DegenerateHdlCtx.depth,
        substHandler, ← Nat.add_assoc]
      rw [DegenerateCtx.subst_fill (i + 1) v C P]

end

-- ─── Pushing a shift through a context ───────────────────────────────────────
--
-- Same shape as `subst`, with `shiftProc`/`shiftFrame` in place of `substProc`.
-- Needed for `sub_prophecy`: `substProc i v P` inserts `shiftVal 0 i v` under
-- the binders it crosses, so a prophecy step on `v` must survive shifting.

def DegenerateFrame.shift (c d : Nat) : DegenerateFrame → DegenerateFrame
  | .select p l  => .select p l
  | .offer p l   => .offer p l
  | .lamapp t P' => .lamapp t (shiftProc c d P')

mutual

def DegenerateCtx.shift (c d : Nat) : DegenerateCtx → DegenerateCtx
  | .hole            => .hole
  | .frame F C       => .frame (Network.shiftFrame c d F) (C.shift c d)
  | .degFrame df C   => .degFrame (df.shift c d) (C.shift (c + df.binderCount) d)
  | .offer p bs l C as => .offer p (shiftBrs c d bs) l (C.shift c d) (shiftBrs c d as)
  | .lam t C         => .lam t (C.shift (c + 1) d)
  | .appR P' C       => .appR (shiftProc c d P') (C.shift c d)
  | .ifThen P' C P2  => .ifThen (shiftProc c d P') (C.shift c d) (shiftProc c d P2)
  | .ifElse P' P1 C  => .ifElse (shiftProc c d P') (shiftProc c d P1) (C.shift c d)
  | .handle P' hc    => .handle (shiftProc c d P') (hc.shift c d)
  | .fix tf t C      => .fix tf t (C.shift (c + 2) d)
  | .mu t p bs l C as =>
      .mu t p (shiftBrs (c + 2) d bs) l (C.shift (c + 2) d) (shiftBrs (c + 2) d as)

def DegenerateHdlCtx.shift (c d : Nat) : DegenerateHdlCtx → DegenerateHdlCtx
  | .handler e tx tk C tr Pr => .handler e tx tk (C.shift (c + 2) d) tr (shiftProc (c + 1) d Pr)
  | .return_ e tx tk Pe tr C => .return_ e tx tk (shiftProc (c + 2) d Pe) tr (C.shift (c + 1) d)

end

theorem DegenerateFrame.shift_fill (c d : Nat) (df : DegenerateFrame) (P : Proc) :
    shiftProc c d (df.fill P)
      = (df.shift c d).fill (shiftProc (c + df.binderCount) d P) := by
  cases df <;>
    simp [DegenerateFrame.fill, DegenerateFrame.shift, DegenerateFrame.binderCount,
          shiftProc, shiftVal, shiftBrs]

mutual

theorem DegenerateCtx.shift_fill : ∀ (c d : Nat) (C : DegenerateCtx) (P : Proc),
    shiftProc c d (C.fill P) = (C.shift c d).fill (shiftProc (c + C.depth) d P)
  | c, d, .hole, P => by simp [DegenerateCtx.fill, DegenerateCtx.shift, DegenerateCtx.depth]
  | c, d, .frame F C, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.shift, DegenerateCtx.depth]
      rw [Network.shiftProc_frame_fill, DegenerateCtx.shift_fill c d C P]
  | c, d, .degFrame df C, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.shift, DegenerateCtx.depth, ← Nat.add_assoc]
      rw [DegenerateFrame.shift_fill, DegenerateCtx.shift_fill (c + df.binderCount) d C P]
  | c, d, .offer p bs l C as, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.shift, DegenerateCtx.depth,
        shiftProc, Network.shiftBrs_append, shiftBrs]
      rw [DegenerateCtx.shift_fill c d C P]
  | c, d, .lam t C, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.shift, DegenerateCtx.depth,
        shiftProc, shiftVal, ← Nat.add_assoc]
      rw [DegenerateCtx.shift_fill (c + 1) d C P]
  | c, d, .appR P' C, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.shift, DegenerateCtx.depth, shiftProc]
      rw [DegenerateCtx.shift_fill c d C P]
  | c, d, .ifThen P' C P2, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.shift, DegenerateCtx.depth, shiftProc]
      rw [DegenerateCtx.shift_fill c d C P]
  | c, d, .ifElse P' P1 C, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.shift, DegenerateCtx.depth, shiftProc]
      rw [DegenerateCtx.shift_fill c d C P]
  | c, d, .handle P' hc, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.shift, DegenerateCtx.depth, shiftProc]
      rw [DegenerateHdlCtx.shift_fill c d hc P]
  | c, d, .fix tf t C, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.shift, DegenerateCtx.depth,
        shiftProc, shiftVal, ← Nat.add_assoc]
      rw [DegenerateCtx.shift_fill (c + 2) d C P]
  | c, d, .mu t p bs l C as, P => by
      simp only [DegenerateCtx.fill, DegenerateCtx.shift, DegenerateCtx.depth,
        shiftProc, Network.shiftBrs_append, shiftBrs, ← Nat.add_assoc]
      rw [DegenerateCtx.shift_fill (c + 2) d C P]

theorem DegenerateHdlCtx.shift_fill : ∀ (c d : Nat) (H : DegenerateHdlCtx) (P : Proc),
    shiftHandler c d (H.fill P) = (H.shift c d).fill (shiftProc (c + H.depth) d P)
  | c, d, .handler e tx tk C tr Pr, P => by
      simp only [DegenerateHdlCtx.fill, DegenerateHdlCtx.shift, DegenerateHdlCtx.depth,
        shiftHandler, ← Nat.add_assoc]
      rw [DegenerateCtx.shift_fill (c + 2) d C P]
  | c, d, .return_ e tx tk Pe tr C, P => by
      simp only [DegenerateHdlCtx.fill, DegenerateHdlCtx.shift, DegenerateHdlCtx.depth,
        shiftHandler, ← Nat.add_assoc]
      rw [DegenerateCtx.shift_fill (c + 1) d C P]

end

-- Neither substitution nor shifting touches the types a context binds.
mutual

theorem DegenerateCtx.tyCtx_subst (i : Nat) (v : Val) :
    ∀ C : DegenerateCtx, (C.subst i v).tyCtx = C.tyCtx
  | .hole            => rfl
  | .frame _ C       => by simp [DegenerateCtx.subst, DegenerateCtx.tyCtx,
                                 DegenerateCtx.tyCtx_subst i v C]
  | .degFrame df C   => by
      cases df <;>
        simp [DegenerateCtx.subst, DegenerateCtx.tyCtx, DegenerateFrame.subst,
              DegenerateFrame.tyCtx, DegenerateCtx.tyCtx_subst]
  | .offer _ _ _ C _ => by simp [DegenerateCtx.subst, DegenerateCtx.tyCtx,
                                 DegenerateCtx.tyCtx_subst i v C]
  | .lam _ C         => by simp [DegenerateCtx.subst, DegenerateCtx.tyCtx,
                                 DegenerateCtx.tyCtx_subst (i + 1) v C]
  | .appR _ C        => by simp [DegenerateCtx.subst, DegenerateCtx.tyCtx,
                                 DegenerateCtx.tyCtx_subst i v C]
  | .ifThen _ C _    => by simp [DegenerateCtx.subst, DegenerateCtx.tyCtx,
                                 DegenerateCtx.tyCtx_subst i v C]
  | .ifElse _ _ C    => by simp [DegenerateCtx.subst, DegenerateCtx.tyCtx,
                                 DegenerateCtx.tyCtx_subst i v C]
  | .handle _ hc     => by simp [DegenerateCtx.subst, DegenerateCtx.tyCtx,
                                 DegenerateHdlCtx.tyCtx_subst i v hc]
  | .fix _ _ C       => by simp [DegenerateCtx.subst, DegenerateCtx.tyCtx,
                                 DegenerateCtx.tyCtx_subst (i + 2) v C]
  | .mu _ _ _ _ C _  => by simp [DegenerateCtx.subst, DegenerateCtx.tyCtx,
                                 DegenerateCtx.tyCtx_subst (i + 2) v C]

theorem DegenerateHdlCtx.tyCtx_subst (i : Nat) (v : Val) :
    ∀ H : DegenerateHdlCtx, (H.subst i v).tyCtx = H.tyCtx
  | .handler _ _ _ C _ _ => by
      simp [DegenerateHdlCtx.subst, DegenerateHdlCtx.tyCtx, DegenerateCtx.tyCtx_subst (i + 2) v C]
  | .return_ _ _ _ _ _ C => by
      simp [DegenerateHdlCtx.subst, DegenerateHdlCtx.tyCtx, DegenerateCtx.tyCtx_subst (i + 1) v C]

end

mutual

theorem DegenerateCtx.tyCtx_shift (c d : Nat) :
    ∀ C : DegenerateCtx, (C.shift c d).tyCtx = C.tyCtx
  | .hole            => rfl
  | .frame _ C       => by simp [DegenerateCtx.shift, DegenerateCtx.tyCtx,
                                 DegenerateCtx.tyCtx_shift c d C]
  | .degFrame df C   => by
      cases df <;>
        simp [DegenerateCtx.shift, DegenerateCtx.tyCtx, DegenerateFrame.shift,
              DegenerateFrame.tyCtx, DegenerateCtx.tyCtx_shift]
  | .offer _ _ _ C _ => by simp [DegenerateCtx.shift, DegenerateCtx.tyCtx,
                                 DegenerateCtx.tyCtx_shift c d C]
  | .lam _ C         => by simp [DegenerateCtx.shift, DegenerateCtx.tyCtx,
                                 DegenerateCtx.tyCtx_shift (c + 1) d C]
  | .appR _ C        => by simp [DegenerateCtx.shift, DegenerateCtx.tyCtx,
                                 DegenerateCtx.tyCtx_shift c d C]
  | .ifThen _ C _    => by simp [DegenerateCtx.shift, DegenerateCtx.tyCtx,
                                 DegenerateCtx.tyCtx_shift c d C]
  | .ifElse _ _ C    => by simp [DegenerateCtx.shift, DegenerateCtx.tyCtx,
                                 DegenerateCtx.tyCtx_shift c d C]
  | .handle _ hc     => by simp [DegenerateCtx.shift, DegenerateCtx.tyCtx,
                                 DegenerateHdlCtx.tyCtx_shift c d hc]
  | .fix _ _ C       => by simp [DegenerateCtx.shift, DegenerateCtx.tyCtx,
                                 DegenerateCtx.tyCtx_shift (c + 2) d C]
  | .mu _ _ _ _ C _  => by simp [DegenerateCtx.shift, DegenerateCtx.tyCtx,
                                 DegenerateCtx.tyCtx_shift (c + 2) d C]

theorem DegenerateHdlCtx.tyCtx_shift (c d : Nat) :
    ∀ H : DegenerateHdlCtx, (H.shift c d).tyCtx = H.tyCtx
  | .handler _ _ _ C _ _ => by
      simp [DegenerateHdlCtx.shift, DegenerateHdlCtx.tyCtx, DegenerateCtx.tyCtx_shift (c + 2) d C]
  | .return_ _ _ _ _ _ C => by
      simp [DegenerateHdlCtx.shift, DegenerateHdlCtx.tyCtx, DegenerateCtx.tyCtx_shift (c + 1) d C]

end

theorem DegenerateFrame.binderCount_shift (c d : Nat) (df : DegenerateFrame) :
    (df.shift c d).binderCount = df.binderCount := by
  cases df <;> rfl

theorem DegenerateFrame.binderCount_subst (i : Nat) (v : Val) (df : DegenerateFrame) :
    (df.subst i v).binderCount = df.binderCount := by
  cases df <;> rfl

-- Shifting touches only de Bruijn indices, never process names, so the
-- `Commute2` side condition is invariant under it.
theorem DegenerateFrame.pn_shift (Γ : Network.TyCtx) (c d : Nat) (df : DegenerateFrame) :
    (df.shift c d).pn Γ = df.pn Γ := by
  cases df <;> simp [DegenerateFrame.shift, DegenerateFrame.pn, Network.pnProc_shift]

end Choreff.Prophecy

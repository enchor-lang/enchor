import Choreff.Network.Semantics

-- Annotation erasure (branch `handler-tight`).
--
-- `eraseProc P` collapses every *arrow* type annotation in `P` (λ, `fix`, handler) to a
-- fixed arrow; base and `⊥` annotations are kept.  Evaluation never inspects an
-- annotation, so two terms with the same erasure take the same real steps, landing on
-- terms with the same erasure (`ProcStep.erase_lockstep`).  This is what makes the
-- retyping prophecy rule (`ProphecyProcRed.retype`) commute with real steps, even though
-- (p-handle) and (p-fix) copy annotations.
--
-- Why only arrows.  A received constant is typed at the annotation of the frame it lands
-- in (a λ's or `fix`'s domain, a handler's return-clause binder).  Erasing those freely
-- breaks prophecy completeness: `(λx:Int. B) (recv q ⊥)` and `(λx:Bool. B) (recv q ⊥)`
-- erase alike and type alike (`recv` types at anything), yet after receiving `true` only
-- the second is typed.  A constant never types at an arrow, so arrow annotations are safe
-- to change, and they are the only ones re-tightening a handler's `tk` touches.

namespace Choreff.Network

/-- Annotation erasure on types: arrows collapse, base types and `⊥` are kept. -/
def eraseTy : Ty → Ty
  | .arrow _ _ _ => .arrow .bot [] .bot
  | t => t

theorem eraseTy_eq_base {t : Ty} {α : BaseTy} (h : eraseTy t = .base α) : t = .base α := by
  cases t <;> simp [eraseTy] at h ⊢; exact h

theorem eraseTy_eq_bot {t : Ty} (h : eraseTy t = .bot) : t = .bot := by
  cases t <;> simp [eraseTy] at h ⊢

mutual
  def eraseVal : Val → Val
    | .var i       => .var i
    | .lam t body  => .lam (eraseTy t) (eraseProc body)
    | .fix t1 t2 body => .fix (eraseTy t1) (eraseTy t2) (eraseProc body)
    | .send p      => .send p
    | .recv p      => .recv p
    | .const k     => .const k
    | .bot         => .bot

  def eraseProc : Proc → Proc
    | .val v             => .val (eraseVal v)
    | .app p1 p2         => .app (eraseProc p1) (eraseProc p2)
    | .ite p1 p2 p3      => .ite (eraseProc p1) (eraseProc p2) (eraseProc p3)
    | .select p l body   => .select p l (eraseProc body)
    | .offer p brs       => .offer p (eraseBrs brs)
    | .handle body h     => .handle (eraseProc body) (eraseHandler h)
    | .raise e P         => .raise e (eraseProc P)
    | .call f ps         => .call f ps
    | .mu t P            => .mu (eraseTy t) (eraseProc P)

  def eraseHandler : Handler → Handler
    | .mk eff tx tk be tr br =>
        .mk eff (eraseTy tx) (eraseTy tk) (eraseProc be) (eraseTy tr) (eraseProc br)

  def eraseBrs : List (BrLabel × Proc) → List (BrLabel × Proc)
    | []             => []
    | (l, b) :: rest => (l, eraseProc b) :: eraseBrs rest
end

theorem eraseBrs_eq_map (brs : List (BrLabel × Proc)) :
    eraseBrs brs = brs.map (fun lb => (lb.1, eraseProc lb.2)) := by
  induction brs with
  | nil => rfl
  | cons lb rest ih => obtain ⟨l, b⟩ := lb; simp [eraseBrs, ih]

@[simp] theorem eraseHandler_eff (h : Handler) : (eraseHandler h).eff = h.eff := by
  cases h; rfl

@[simp] theorem eraseHandler_effBody (h : Handler) :
    (eraseHandler h).effBody = eraseProc h.effBody := by cases h; rfl

@[simp] theorem eraseHandler_retBody (h : Handler) :
    (eraseHandler h).retBody = eraseProc h.retBody := by cases h; rfl

@[simp] theorem eraseHandler_retVarTy (h : Handler) :
    (eraseHandler h).retVarTy = eraseTy h.retVarTy := by cases h; rfl

-- ─── Erasure commutes with shifting and substitution ─────────────────────────

mutual
theorem eraseVal_shift : ∀ (c d : Nat) (v : Val),
    eraseVal (shiftVal c d v) = shiftVal c d (eraseVal v)
  | c, d, .var i => by simp [eraseVal, shiftVal]
  | c, d, .lam t b => by simp [eraseVal, shiftVal, eraseProc_shift (c + 1) d b]
  | c, d, .fix t1 t2 b => by simp [eraseVal, shiftVal, eraseProc_shift (c + 2) d b]
  | _, _, .send _ => rfl
  | _, _, .recv _ => rfl
  | _, _, .const _ => rfl
  | _, _, .bot => rfl

theorem eraseProc_shift : ∀ (c d : Nat) (P : Proc),
    eraseProc (shiftProc c d P) = shiftProc c d (eraseProc P)
  | c, d, .val v => by simp [eraseProc, shiftProc, eraseVal_shift c d v]
  | c, d, .app p1 p2 => by
      simp [eraseProc, shiftProc, eraseProc_shift c d p1, eraseProc_shift c d p2]
  | c, d, .ite p1 p2 p3 => by
      simp [eraseProc, shiftProc, eraseProc_shift c d p1, eraseProc_shift c d p2,
        eraseProc_shift c d p3]
  | c, d, .select _ _ b => by simp [eraseProc, shiftProc, eraseProc_shift c d b]
  | c, d, .offer _ brs => by simp [eraseProc, shiftProc, eraseBrs_shift c d brs]
  | c, d, .handle b h => by
      simp [eraseProc, shiftProc, eraseProc_shift c d b, eraseHandler_shift c d h]
  | c, d, .raise _ P => by simp [eraseProc, shiftProc, eraseProc_shift c d P]
  | _, _, .call _ _ => rfl
  | c, d, .mu t P => by simp [eraseProc, shiftProc, eraseProc_shift (c + 2) d P]

theorem eraseHandler_shift : ∀ (c d : Nat) (h : Handler),
    eraseHandler (shiftHandler c d h) = shiftHandler c d (eraseHandler h)
  | c, d, .mk _ _ _ be _ br => by
      simp [eraseHandler, shiftHandler, eraseProc_shift (c + 2) d be,
        eraseProc_shift (c + 1) d br]

theorem eraseBrs_shift : ∀ (c d : Nat) (brs : List (BrLabel × Proc)),
    eraseBrs (shiftBrs c d brs) = shiftBrs c d (eraseBrs brs)
  | _, _, [] => rfl
  | c, d, (l, b) :: rest => by
      simp [eraseBrs, shiftBrs, eraseProc_shift c d b, eraseBrs_shift c d rest]
end

mutual
theorem eraseVal_subst : ∀ (i : Nat) (w v : Val),
    eraseVal (substVal i w v) = substVal i (eraseVal w) (eraseVal v)
  | i, w, .var j => by
      simp only [eraseVal, substVal]
      split_ifs <;> simp [eraseVal, eraseVal_shift]
  | i, w, .lam t b => by simp [eraseVal, substVal, eraseProc_subst (i + 1) w b]
  | i, w, .fix t1 t2 b => by simp [eraseVal, substVal, eraseProc_subst (i + 2) w b]
  | _, _, .send _ => rfl
  | _, _, .recv _ => rfl
  | _, _, .const _ => rfl
  | _, _, .bot => rfl

theorem eraseProc_subst : ∀ (i : Nat) (w : Val) (P : Proc),
    eraseProc (substProc i w P) = substProc i (eraseVal w) (eraseProc P)
  | i, w, .val v => by simp [eraseProc, substProc, eraseVal_subst i w v]
  | i, w, .app p1 p2 => by
      simp [eraseProc, substProc, eraseProc_subst i w p1, eraseProc_subst i w p2]
  | i, w, .ite p1 p2 p3 => by
      simp [eraseProc, substProc, eraseProc_subst i w p1, eraseProc_subst i w p2,
        eraseProc_subst i w p3]
  | i, w, .select _ _ b => by simp [eraseProc, substProc, eraseProc_subst i w b]
  | i, w, .offer _ brs => by simp [eraseProc, substProc, eraseBrs_subst i w brs]
  | i, w, .handle b h => by
      simp [eraseProc, substProc, eraseProc_subst i w b, eraseHandler_subst i w h]
  | i, w, .raise _ P => by simp [eraseProc, substProc, eraseProc_subst i w P]
  | _, _, .call _ _ => rfl
  | i, w, .mu t P => by simp [eraseProc, substProc, eraseProc_subst (i + 2) w P]

theorem eraseHandler_subst : ∀ (i : Nat) (w : Val) (h : Handler),
    eraseHandler (substHandler i w h) = substHandler i (eraseVal w) (eraseHandler h)
  | i, w, .mk _ _ _ be _ br => by
      simp [eraseHandler, substHandler, eraseProc_subst (i + 2) w be,
        eraseProc_subst (i + 1) w br]

theorem eraseBrs_subst : ∀ (i : Nat) (w : Val) (brs : List (BrLabel × Proc)),
    eraseBrs (substBrs i w brs) = substBrs i (eraseVal w) (eraseBrs brs)
  | _, _, [] => rfl
  | i, w, (l, b) :: rest => by
      simp [eraseBrs, substBrs, eraseProc_subst i w b, eraseBrs_subst i w rest]
end

/-- Equal erasures survive a substitution of values with equal erasures. -/
theorem eraseProc_subst_congr {i : Nat} {w w' : Val} {P P' : Proc}
    (hw : eraseVal w = eraseVal w') (hP : eraseProc P = eraseProc P') :
    eraseProc (substProc i w P) = eraseProc (substProc i w' P') := by
  rw [eraseProc_subst, eraseProc_subst, hw, hP]

theorem eraseProc_shift_congr {c d : Nat} {P P' : Proc} (hP : eraseProc P = eraseProc P') :
    eraseProc (shiftProc c d P) = eraseProc (shiftProc c d P') := by
  rw [eraseProc_shift, eraseProc_shift, hP]

-- ─── Inversion: the shape of a term is determined by its erasure ─────────────

theorem eraseVal_inj_var {u : Val} {i : Nat} (h : eraseVal u = .var i) : u = .var i := by
  cases u <;> simp [eraseVal] at h ⊢; exact h

theorem eraseVal_eq_lam {u : Val} {t : Ty} {B : Proc} (h : eraseVal u = .lam t B) :
    ∃ t' B', u = .lam t' B' ∧ eraseTy t' = t ∧ eraseProc B' = B := by
  cases u <;> simp [eraseVal] at h ⊢; exact h

theorem eraseVal_eq_fix {u : Val} {t1 t2 : Ty} {B : Proc} (h : eraseVal u = .fix t1 t2 B) :
    ∃ t1' t2' B', u = .fix t1' t2' B' ∧ eraseTy t1' = t1 ∧ eraseTy t2' = t2 ∧ eraseProc B' = B := by
  cases u <;> simp [eraseVal] at h ⊢; exact h

theorem eraseVal_eq_send {u : Val} {p : PName} (h : eraseVal u = .send p) : u = .send p := by
  cases u <;> simp [eraseVal] at h ⊢; exact h

theorem eraseVal_eq_recv {u : Val} {p : PName} (h : eraseVal u = .recv p) : u = .recv p := by
  cases u <;> simp [eraseVal] at h ⊢; exact h

theorem eraseVal_eq_const {u : Val} {c : Const} (h : eraseVal u = .const c) :
    u = .const c := by
  cases u <;> simp [eraseVal] at h ⊢; exact h

theorem eraseVal_eq_bot {u : Val} (h : eraseVal u = .bot) : u = .bot := by
  cases u <;> simp [eraseVal] at h ⊢

theorem eraseProc_eq_val {P : Proc} {w : Val} (h : eraseProc P = .val w) :
    ∃ u, P = .val u ∧ eraseVal u = w := by
  cases P <;> simp [eraseProc] at h ⊢; exact h

theorem eraseProc_eq_app {P A B : Proc} (h : eraseProc P = .app A B) :
    ∃ A' B', P = .app A' B' ∧ eraseProc A' = A ∧ eraseProc B' = B := by
  cases P <;> simp [eraseProc] at h ⊢; exact h

theorem eraseProc_eq_ite {P C A B : Proc} (h : eraseProc P = .ite C A B) :
    ∃ C' A' B', P = .ite C' A' B' ∧ eraseProc C' = C ∧ eraseProc A' = A ∧ eraseProc B' = B := by
  cases P <;> simp [eraseProc] at h ⊢; exact h

theorem eraseProc_eq_select {P B : Proc} {p : PName} {l : BrLabel}
    (h : eraseProc P = .select p l B) :
    ∃ B', P = .select p l B' ∧ eraseProc B' = B := by
  cases P <;> simp [eraseProc] at h
  obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨_, rfl, rfl⟩

theorem eraseProc_eq_offer {P : Proc} {p : PName} {brs : List (BrLabel × Proc)}
    (h : eraseProc P = .offer p brs) :
    ∃ brs', P = .offer p brs' ∧ eraseBrs brs' = brs := by
  cases P <;> simp [eraseProc] at h ⊢; exact h

theorem eraseProc_eq_handle {P B : Proc} {hd : Handler} (h : eraseProc P = .handle B hd) :
    ∃ B' hd', P = .handle B' hd' ∧ eraseProc B' = B ∧ eraseHandler hd' = hd := by
  cases P <;> simp [eraseProc] at h ⊢; exact h

theorem eraseProc_eq_raise {P B : Proc} {e : Effect} (h : eraseProc P = .raise e B) :
    ∃ B', P = .raise e B' ∧ eraseProc B' = B := by
  cases P <;> simp [eraseProc] at h ⊢; exact ⟨h.1, h.2⟩

theorem eraseProc_eq_call {P : Proc} {f : ProcName} {ps : List PName}
    (h : eraseProc P = .call f ps) : P = .call f ps := by
  cases P <;> simp [eraseProc] at h ⊢; exact h

theorem eraseProc_eq_mu {P B : Proc} {t : Ty} (h : eraseProc P = .mu t B) :
    ∃ t' B', P = .mu t' B' ∧ eraseTy t' = t ∧ eraseProc B' = B := by
  cases P <;> simp [eraseProc] at h ⊢; exact h

theorem eraseProc_isVal_iff {P Q : Proc} (h : eraseProc P = eraseProc Q) :
    (∃ u, P = .val u) ↔ (∃ u, Q = .val u) := by
  cases P <;> cases Q <;> simp [eraseProc] at h ⊢

-- ─── Evaluation contexts ─────────────────────────────────────────────────────

def eraseFrame : Frame → Frame
  | .appL p     => .appL (eraseProc p)
  | .appR v     => .appR (eraseVal v)
  | .ite pt pe  => .ite (eraseProc pt) (eraseProc pe)
  | .handle h   => .handle (eraseHandler h)
  | .raise e    => .raise e

def eraseCtx (ctx : EvalCtx) : EvalCtx := ctx.map eraseFrame

theorem eraseProc_frame_fill (f : Frame) (P : Proc) :
    eraseProc (f.fill P) = (eraseFrame f).fill (eraseProc P) := by
  cases f <;> rfl

theorem eraseProc_ctx_fill (ctx : EvalCtx) (P : Proc) :
    eraseProc (ctx.fill P) = (eraseCtx ctx).fill (eraseProc P) := by
  induction ctx generalizing P with
  | nil => rfl
  | cons f rest ih =>
      simp only [EvalCtx.fill, List.foldl_cons, eraseCtx, List.map_cons] at ih ⊢
      rw [ih, eraseProc_frame_fill]

theorem eraseCtx_shift (c d : Nat) (ctx : EvalCtx) :
    eraseCtx (shiftEvalCtx c d ctx) = shiftEvalCtx c d (eraseCtx ctx) := by
  induction ctx with
  | nil => rfl
  | cons f rest ih =>
      simp only [eraseCtx, shiftEvalCtx, List.map_cons, List.cons.injEq] at ih ⊢
      refine ⟨?_, ih⟩
      cases f <;> simp [eraseFrame, shiftFrame, eraseProc_shift, eraseVal_shift,
        eraseHandler_shift]

theorem boundHandlers_eraseCtx (ctx : EvalCtx) :
    (eraseCtx ctx).boundHandlers = ctx.boundHandlers := by
  induction ctx with
  | nil => rfl
  | cons f rest ih =>
      cases f <;> simp [eraseCtx, eraseFrame, EvalCtx.boundHandlers] at ih ⊢ <;> exact ih

/-- A frame is determined, up to erasure, by the erasure of what it builds. -/
theorem eraseProc_eq_frame_fill {Q R : Proc} {f : Frame}
    (h : eraseProc Q = (eraseFrame f).fill (eraseProc R)) :
    ∃ f' R', Q = f'.fill R' ∧ eraseFrame f' = eraseFrame f ∧ eraseProc R' = eraseProc R := by
  cases f with
  | appL p =>
      obtain ⟨A, B, rfl, hA, hB⟩ := eraseProc_eq_app h
      exact ⟨.appL B, A, rfl, by simp [eraseFrame, hB], hA⟩
  | appR v =>
      obtain ⟨A, B, rfl, hA, hB⟩ := eraseProc_eq_app h
      obtain ⟨u, rfl, hu⟩ := eraseProc_eq_val hA
      exact ⟨.appR u, B, rfl, by simp [eraseFrame, hu], hB⟩
  | ite pt pe =>
      obtain ⟨C, A, B, rfl, hC, hA, hB⟩ := eraseProc_eq_ite h
      exact ⟨.ite A B, C, rfl, by simp [eraseFrame, hA, hB], hC⟩
  | handle hd =>
      obtain ⟨B, hd', rfl, hB, hh⟩ := eraseProc_eq_handle h
      exact ⟨.handle hd', B, rfl, by simp [eraseFrame, hh], hB⟩
  | raise e =>
      obtain ⟨B, rfl, hB⟩ := eraseProc_eq_raise h
      exact ⟨.raise e, B, rfl, rfl, hB⟩

/-- An evaluation context is determined, up to erasure, by the erasure of what it builds. -/
theorem eraseProc_eq_ctx_fill {Q R : Proc} (ctx : EvalCtx)
    (h : eraseProc Q = (eraseCtx ctx).fill (eraseProc R)) :
    ∃ ctx' R', Q = ctx'.fill R' ∧ eraseCtx ctx' = eraseCtx ctx ∧ eraseProc R' = eraseProc R := by
  induction ctx generalizing Q R with
  | nil => exact ⟨[], Q, rfl, rfl, h⟩
  | cons f rest ih =>
      simp only [eraseCtx, List.map_cons, EvalCtx.fill, List.foldl_cons] at h
      have h' : eraseProc Q = (eraseCtx rest).fill (eraseProc (f.fill R)) := by
        rw [eraseProc_frame_fill]; exact h
      obtain ⟨ctx'', R'', rfl, hctx, hR''⟩ := ih h'
      rw [eraseProc_frame_fill] at hR''
      obtain ⟨f', R', rfl, hf, hR'⟩ := eraseProc_eq_frame_fill hR''
      refine ⟨f' :: ctx'', R', rfl, ?_, hR'⟩
      simp only [eraseCtx, List.map_cons] at hctx ⊢
      rw [hf, hctx]

theorem boundHandlers_of_eraseCtx {ctx ctx' : EvalCtx} (h : eraseCtx ctx' = eraseCtx ctx) :
    ctx'.boundHandlers = ctx.boundHandlers := by
  rw [← boundHandlers_eraseCtx ctx', h, boundHandlers_eraseCtx]

theorem eraseBrs_labels {brs brs' : List (BrLabel × Proc)} (h : eraseBrs brs = eraseBrs brs') :
    brs.map Prod.fst = brs'.map Prod.fst := by
  have := congrArg (List.map Prod.fst) h
  simpa [eraseBrs_eq_map, List.map_map, Function.comp_def] using this

/-- An offer in evaluation position is recognised through erasure, with the same labels. -/
theorem eraseProc_eq_offer_fill {P : Proc} {ctx : EvalCtx} {q : PName}
    {brs : List (BrLabel × Proc)} (h : eraseProc P = eraseProc (ctx.fill (.offer q brs))) :
    ∃ ctx' brs', P = ctx'.fill (.offer q brs') ∧ eraseCtx ctx' = eraseCtx ctx ∧
      brs'.map Prod.fst = brs.map Prod.fst := by
  rw [eraseProc_ctx_fill] at h
  obtain ⟨ctx', R, rfl, hctx, hR⟩ := eraseProc_eq_ctx_fill ctx h
  obtain ⟨brs', rfl, hb⟩ := eraseProc_eq_offer hR
  exact ⟨ctx', brs', rfl, hctx, eraseBrs_labels hb⟩

theorem eraseProc_eq_mu_offer_fill {P : Proc} {ctx : EvalCtx} {t : Ty} {q : PName}
    {brs : List (BrLabel × Proc)}
    (h : eraseProc P = eraseProc (ctx.fill (.mu t (.offer q brs)))) :
    ∃ ctx' t' brs', P = ctx'.fill (.mu t' (.offer q brs')) ∧ eraseCtx ctx' = eraseCtx ctx ∧
      brs'.map Prod.fst = brs.map Prod.fst := by
  rw [eraseProc_ctx_fill] at h
  obtain ⟨ctx', R, rfl, hctx, hR⟩ := eraseProc_eq_ctx_fill ctx h
  obtain ⟨t', B, rfl, -, hB⟩ := eraseProc_eq_mu hR
  obtain ⟨brs', rfl, hb⟩ := eraseProc_eq_offer hB
  exact ⟨ctx', t', brs', rfl, hctx, eraseBrs_labels hb⟩

-- ─── Lockstep: equal erasures take the same real steps ───────────────────────

theorem ProcRed.erase_lockstep {F : List EffSig} {D : List ProcDef} {P P₁ X : Proc}
    {l : PLabel} (hE : eraseProc P = eraseProc P₁) (hRed : ProcRed F D P₁ l X) :
    ∃ Y, ProcRed F D P l Y ∧ eraseProc Y = eraseProc X := by
  cases hRed with
  | send p c =>
      obtain ⟨A, B, rfl, hA, hB⟩ := eraseProc_eq_app hE
      obtain ⟨u, rfl, hu⟩ := eraseProc_eq_val hA
      obtain ⟨w, rfl, hw⟩ := eraseProc_eq_val hB
      rw [eraseVal_eq_send hu, eraseVal_eq_const hw]
      exact ⟨_, .send p c, rfl⟩
  | recv p c =>
      obtain ⟨A, B, rfl, hA, hB⟩ := eraseProc_eq_app hE
      obtain ⟨u, rfl, hu⟩ := eraseProc_eq_val hA
      obtain ⟨w, rfl, hw⟩ := eraseProc_eq_val hB
      rw [eraseVal_eq_recv hu, eraseVal_eq_bot hw]
      exact ⟨_, .recv p c, rfl⟩
  | choice p l body =>
      obtain ⟨B, rfl, hB⟩ := eraseProc_eq_select hE
      exact ⟨B, .choice p l B, hB⟩
  | offer p l brs body hMem =>
      obtain ⟨brs', rfl, hbrs⟩ := eraseProc_eq_offer hE
      have hMem' : (l, eraseProc X) ∈ eraseBrs brs' := by
        rw [hbrs, eraseBrs_eq_map]; exact List.mem_map.mpr ⟨_, hMem, rfl⟩
      rw [eraseBrs_eq_map] at hMem'
      obtain ⟨⟨l', b'⟩, hb', hEq⟩ := List.mem_map.mp hMem'
      simp only [Prod.mk.injEq] at hEq
      obtain ⟨rfl, hb⟩ := hEq
      exact ⟨b', .offer p l' brs' b' hb', hb⟩
  | pApp ty body v =>
      obtain ⟨A, B, rfl, hA, hB⟩ := eraseProc_eq_app hE
      obtain ⟨u, rfl, hu⟩ := eraseProc_eq_val hA
      obtain ⟨w, rfl, hw⟩ := eraseProc_eq_val hB
      obtain ⟨t', B', rfl, -, hB'⟩ := eraseVal_eq_lam hu
      exact ⟨_, .pApp t' B' w, eraseProc_subst_congr hw hB'⟩
  | pIfTrue pt pe =>
      obtain ⟨C, A, B, rfl, hC, hA, hB⟩ := eraseProc_eq_ite hE
      obtain ⟨u, rfl, hu⟩ := eraseProc_eq_val hC
      rw [eraseVal_eq_const hu]
      exact ⟨A, .pIfTrue A B, hA⟩
  | pIfFalse pt pe =>
      obtain ⟨C, A, B, rfl, hC, hA, hB⟩ := eraseProc_eq_ite hE
      obtain ⟨u, rfl, hu⟩ := eraseProc_eq_val hC
      rw [eraseVal_eq_const hu]
      exact ⟨B, .pIfFalse A B, hB⟩
  | pBot =>
      obtain ⟨A, B, rfl, hA, hB⟩ := eraseProc_eq_app hE
      obtain ⟨u, rfl, hu⟩ := eraseProc_eq_val hA
      obtain ⟨w, rfl, hw⟩ := eraseProc_eq_val hB
      rw [eraseVal_eq_bot hu, eraseVal_eq_bot hw]
      exact ⟨_, .pBot, rfl⟩
  | pFix tf ty body v =>
      obtain ⟨A, B, rfl, hA, hB⟩ := eraseProc_eq_app hE
      obtain ⟨u, rfl, hu⟩ := eraseProc_eq_val hA
      obtain ⟨w, rfl, hw⟩ := eraseProc_eq_val hB
      obtain ⟨t1', t2', B', rfl, h1, h2, hB'⟩ := eraseVal_eq_fix hu
      refine ⟨_, .pFix t1' t2' B' w, eraseProc_subst_congr hw (eraseProc_subst_congr ?_ hB')⟩
      simp [eraseVal, hB', h1, h2]
  | muOffer t p l brs body hMem =>
      obtain ⟨t', B, rfl, ht, hB⟩ := eraseProc_eq_mu hE
      obtain ⟨brs', rfl, hbrs⟩ := eraseProc_eq_offer hB
      have hMem' : (l, eraseProc body) ∈ eraseBrs brs' := by
        rw [hbrs, eraseBrs_eq_map]; exact List.mem_map.mpr ⟨_, hMem, rfl⟩
      rw [eraseBrs_eq_map] at hMem'
      obtain ⟨⟨l', b'⟩, hb', hEq⟩ := List.mem_map.mp hMem'
      simp only [Prod.mk.injEq] at hEq
      obtain ⟨rfl, hb⟩ := hEq
      refine ⟨_, .muOffer t' p l' brs' b' hb', eraseProc_subst_congr ?_
        (eraseProc_subst_congr rfl hb)⟩
      simp only [eraseVal, eraseProc_shift, eraseProc, ht, hbrs]
  | muBot t =>
      obtain ⟨t', B, rfl, _, hB⟩ := eraseProc_eq_mu hE
      obtain ⟨u, rfl, hu⟩ := eraseProc_eq_val hB
      rw [eraseVal_eq_bot hu]
      exact ⟨_, .muBot t', rfl⟩
  | pDef f ps qs ty ē body hMem hLen =>
      rw [eraseProc_eq_call hE]
      exact ⟨_, .pDef f ps qs ty ē body hMem hLen, rfl⟩
  | pHandle ctx hd v sig hNB hSig hName =>
      obtain ⟨B, hd', rfl, hB, hh⟩ := eraseProc_eq_handle hE
      have hB2 : eraseProc B = (eraseCtx ctx).fill (eraseProc (.raise hd.eff (.val v))) := by
        rw [hB, eraseProc_ctx_fill]
      obtain ⟨ctx', R, rfl, hctx, hR⟩ := eraseProc_eq_ctx_fill ctx hB2
      obtain ⟨R', rfl, hR'⟩ := eraseProc_eq_raise hR
      obtain ⟨w, rfl, hw⟩ := eraseProc_eq_val hR'
      have hEff : hd'.eff = hd.eff := by rw [← eraseHandler_eff hd', hh, eraseHandler_eff]
      have hStep := ProcRed.pHandle (F := F) (D := D) ctx' hd' w sig
        (by rw [hEff, boundHandlers_of_eraseCtx hctx]; exact hNB) hSig (hEff ▸ hName)
      rw [hEff] at hStep
      refine ⟨_, hStep, ?_⟩
      have hbody : eraseProc hd'.effBody = eraseProc hd.effBody := by
        rw [← eraseHandler_effBody, hh, eraseHandler_effBody]
      apply eraseProc_subst_congr _ (eraseProc_subst_congr hw hbody)
      simp only [eraseVal, eraseProc, eraseProc_ctx_fill, eraseCtx_shift, hctx,
        eraseHandler_shift, hh]
  | pReturn hd v =>
      obtain ⟨B, hd', rfl, hB, hh⟩ := eraseProc_eq_handle hE
      obtain ⟨w, rfl, hw⟩ := eraseProc_eq_val hB
      refine ⟨_, .pReturn hd' w, eraseProc_subst_congr hw ?_⟩
      rw [← eraseHandler_retBody, hh, eraseHandler_retBody]

theorem ProcStep.erase_lockstep {F : List EffSig} {D : List ProcDef} {P P₁ X : Proc}
    {l : PLabel} (hE : eraseProc P = eraseProc P₁) (hStep : ProcStep F D P₁ l X) :
    ∃ Y, ProcStep F D P l Y ∧ eraseProc Y = eraseProc X := by
  cases hStep with
  | step R₁ X₁ ctx l hRed =>
      rw [eraseProc_ctx_fill] at hE
      obtain ⟨ctx', R, rfl, hctx, hR⟩ := eraseProc_eq_ctx_fill ctx hE
      obtain ⟨Y₀, hRed', hY₀⟩ := ProcRed.erase_lockstep hR hRed
      exact ⟨ctx'.fill Y₀, .step _ _ ctx' l hRed',
        by rw [eraseProc_ctx_fill, eraseProc_ctx_fill, hctx, hY₀]⟩

end Choreff.Network

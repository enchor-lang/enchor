import Choreff.Bisim.Collapse

/-!
# Transporting a step between views

Two re-annotations of the same choreography that are both tight at `r` agree on
everything `r` can observe: whether `r` participates in a subterm (`tight_pn_iff`),
so whether `r` is steppable, and whether `r` is in a step's label.  Redexes are
shape-invariant (handler-free), so a step of the official choreography is a step of
every view.
-/

namespace Choreff.Choreo

/-- Two contexts agree on whether each variable's type mentions `r`. -/
def CtxAgree (r : PName) (Γ Γ' : TyCtx) : Prop :=
  List.Forall₂ (fun a b => (r ∈ pnTy a ↔ r ∈ pnTy b)) Γ Γ'

theorem CtxAgree.lookup {r : PName} : ∀ {Γ Γ' : TyCtx}, CtxAgree r Γ Γ' → ∀ (x : Nat),
    (r ∈ (Γ[x]?).elim ∅ pnTy ↔ r ∈ (Γ'[x]?).elim ∅ pnTy)
  | _, _, .nil, _ => by simp
  | _ :: _, _ :: _, .cons h _, 0 => by simpa using h
  | _ :: _, _ :: _, .cons _ hr, x + 1 => by simpa using CtxAgree.lookup hr x

theorem CtxAgree.refl (r : PName) : ∀ (Γ : TyCtx), CtxAgree r Γ Γ
  | [] => .nil
  | _ :: Γ => .cons Iff.rfl (CtxAgree.refl r Γ)

mutual
  theorem tightV_pn_iff (r : PName) : ∀ (V V' : Val) {Γ Γ' : TyCtx}, eraseAnnV V = eraseAnnV V' →
      TightV r Γ V → TightV r Γ' V' → CtxAgree r Γ Γ' → (r ∈ pnVal Γ V ↔ r ∈ pnVal Γ' V')
    | .var x, V', Γ, Γ', h, _, _, a => by
        cases V' <;> simp [eraseAnnV] at h
        subst h; rw [pnVal_var_eq, pnVal_var_eq]; exact a.lookup x
    | .lam t b, V', Γ, Γ', h, ht, ht', a => by
        cases V' with
        | lam t' b' =>
            simp only [eraseAnnV, Val.lam.injEq] at h
            obtain ⟨rfl, h⟩ := h
            simp only [pnVal, Finset.mem_union, TightV] at ht ht' ⊢
            rw [tight_pn_iff r b b' h ht ht' (.cons Iff.rfl a)]
        | _ => simp [eraseAnnV] at h
    | .com p q, V', _, _, h, _, _, _ => by cases V' <;> simp [eraseAnnV] at h; obtain ⟨rfl, rfl⟩ := h; rfl
    | .const c q, V', _, _, h, _, _, _ => by
        cases V' <;> simp [eraseAnnV] at h; obtain ⟨rfl, rfl⟩ := h; rfl

  theorem tight_pn_iff (r : PName) : ∀ (M M' : Choreo) {Γ Γ' : TyCtx}, Same M M' →
      TightC r Γ M → TightC r Γ' M' → CtxAgree r Γ Γ' → (r ∈ pnChoreo Γ M ↔ r ∈ pnChoreo Γ' M')
    | .val v, M', _, _, h, ht, ht', a => by
        cases M' with
        | val v' =>
            simp only [Same, eraseAnn, Choreo.val.injEq] at h
            exact tightV_pn_iff r v v' h ht ht' a
        | _ => simp [Same, eraseAnn] at h
    | .app v m, M', _, _, h, ht, ht', a => by
        cases M' with
        | app v' m' =>
            simp only [Same, eraseAnn, Choreo.app.injEq] at h
            simp only [TightC] at ht ht'
            simp only [pnChoreo, Finset.mem_union]
            rw [tightV_pn_iff r v v' h.1 ht.1 ht'.1 a, tight_pn_iff r m m' h.2 ht.2 ht'.2 a]
        | _ => simp [Same, eraseAnn] at h
    | .letIn t m1 m2, M', Γ, Γ', h, ht, ht', a => by
        cases M' with
        | letIn t' m1' m2' =>
            simp only [Same, eraseAnn, Choreo.letIn.injEq, true_and] at h
            simp only [TightC] at ht ht'
            have h1 := tight_pn_iff r m1 m1' h.1 ht.2.1 ht'.2.1 a
            simp only [pnChoreo, Finset.mem_union]
            by_cases hm : r ∈ pnChoreo Γ m1
            · have hm' := h1.mp hm; simp [hm, hm']
            · have hm' : r ∉ pnChoreo Γ' m1' := fun x => hm (h1.mpr x)
              have htt := ht.1 hm
              have htt' := ht'.1 hm'
              rw [tight_pn_iff r m2 m2' h.2 ht.2.2 ht'.2.2 (.cons ⟨fun x => absurd x htt,
                fun x => absurd x htt'⟩ a)]
              simp [hm, hm', htt, htt']
        | _ => simp [Same, eraseAnn] at h
    | .ite q m m1 m2, M', _, _, h, ht, ht', a => by
        cases M' with
        | ite q' n n1 n2 =>
            simp only [Same, eraseAnn, Choreo.ite.injEq] at h
            obtain ⟨rfl, h0, h1, h2⟩ := h
            simp only [TightC] at ht ht'
            simp only [pnChoreo, Finset.mem_union]
            rw [tight_pn_iff r m n h0 ht.1 ht'.1 a, tight_pn_iff r m1 n1 h1 ht.2.1 ht'.2.1 a,
              tight_pn_iff r m2 n2 h2 ht.2.2 ht'.2.2 a]
        | _ => simp [Same, eraseAnn] at h
    | .select p q l m, M', _, _, h, ht, ht', a => by
        cases M' with
        | select p' q' l' n =>
            simp only [Same, eraseAnn, Choreo.select.injEq] at h
            obtain ⟨rfl, rfl, rfl, h0⟩ := h
            simp only [TightC] at ht ht'
            simp only [pnChoreo, Finset.mem_union]
            rw [tight_pn_iff r m n h0 ht ht' a]
        | _ => simp [Same, eraseAnn] at h
    | .handle m hd, M', Γ, Γ', h, ht, ht', a => by
        cases M' with
        | handle n hd' =>
            simp only [Same, eraseAnn, Choreo.handle.injEq] at h
            simp only [TightC] at ht ht'
            simp only [pnChoreo, Finset.mem_union]
            rw [tight_pn_iff r m n h.1 ht.1 ht'.1 a, tightH_pn_iff r hd hd' h.2 ht.2 ht'.2 a]
        | _ => simp [Same, eraseAnn] at h
    | .raise e v, M', _, _, h, ht, ht', a => by
        cases M' with
        | raise e' v' =>
            simp only [Same, eraseAnn, Choreo.raise.injEq] at h
            obtain ⟨rfl, h0⟩ := h
            simp only [TightC] at ht ht'
            simp only [pnChoreo, Finset.mem_union]
            rw [tightV_pn_iff r v v' h0 ht ht' a]
        | _ => simp [Same, eraseAnn] at h
    | .call f ps, M', _, _, h, _, _, _ => by
        cases M' <;> simp [Same, eraseAnn] at h
        obtain ⟨rfl, rfl⟩ := h; rfl

  theorem tightH_pn_iff (r : PName) : ∀ (hd hd' : CHandler) {Γ Γ' : TyCtx},
      eraseAnnH hd = eraseAnnH hd' → TightH r Γ hd → TightH r Γ' hd' → CtxAgree r Γ Γ' →
      (r ∈ pnCHandler Γ hd ↔ r ∈ pnCHandler Γ' hd')
    | .mk e tx tk be tr br, .mk e' tx' tk' be' tr' br', _, _, h, ht, ht', a => by
        simp only [eraseAnnH, CHandler.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, hbe, rfl, hbr⟩ := h
        simp only [TightH] at ht ht'
        simp only [pnCHandler, Finset.mem_union]
        rw [tight_pn_iff r be be' hbe ht.1 ht'.1 (.cons Iff.rfl (.cons Iff.rfl a)),
          tight_pn_iff r br br' hbr ht.2 ht'.2 (.cons Iff.rfl a)]
end

end Choreff.Choreo

namespace Choreff.Choreo

-- ─── erasure commutes with shifting and substitution ───────────────────────

mutual
  theorem eraseAnnV_shift (c d : Nat) : ∀ (v : Val),
      eraseAnnV (shiftVal c d v) = shiftVal c d (eraseAnnV v)
    | .var _ => rfl
    | .lam t b => by simp only [shiftVal, eraseAnnV]; rw [eraseAnn_shift (c + 1) d b]
    | .com _ _ => rfl
    | .const _ _ => rfl

  theorem eraseAnn_shift (c d : Nat) : ∀ (M : Choreo),
      eraseAnn (shiftChoreo c d M) = shiftChoreo c d (eraseAnn M)
    | .val v => by simp only [shiftChoreo, eraseAnn]; rw [eraseAnnV_shift]
    | .app v m => by simp only [shiftChoreo, eraseAnn]; rw [eraseAnnV_shift, eraseAnn_shift c d m]
    | .letIn t m1 m2 => by
        simp only [shiftChoreo, eraseAnn]; rw [eraseAnn_shift c d m1, eraseAnn_shift (c + 1) d m2]
    | .ite q m m1 m2 => by
        simp only [shiftChoreo, eraseAnn]
        rw [eraseAnn_shift c d m, eraseAnn_shift c d m1, eraseAnn_shift c d m2]
    | .select q r l m => by simp only [shiftChoreo, eraseAnn]; rw [eraseAnn_shift c d m]
    | .handle m h => by
        simp only [shiftChoreo, eraseAnn]; rw [eraseAnn_shift c d m, eraseAnnH_shift c d h]
    | .raise e v => by simp only [shiftChoreo, eraseAnn]; rw [eraseAnnV_shift]
    | .call _ _ => rfl

  theorem eraseAnnH_shift (c d : Nat) : ∀ (h : CHandler),
      eraseAnnH (shiftCHandler c d h) = shiftCHandler c d (eraseAnnH h)
    | .mk e tx tk be tr br => by
        simp only [shiftCHandler, eraseAnnH]
        rw [eraseAnn_shift (c + 2) d be, eraseAnn_shift (c + 1) d br]
end

mutual
  theorem eraseAnnV_subst (i : Nat) (w : Val) : ∀ (v : Val),
      eraseAnnV (substVal i w v) = substVal i (eraseAnnV w) (eraseAnnV v)
    | .var j => by
        simp only [substVal, eraseAnnV]
        split
        · rw [eraseAnnV_shift]
        · split <;> rfl
    | .lam t b => by simp only [substVal, eraseAnnV]; rw [eraseAnn_subst (i + 1) w b]
    | .com _ _ => rfl
    | .const _ _ => rfl

  theorem eraseAnn_subst (i : Nat) (w : Val) : ∀ (M : Choreo),
      eraseAnn (substChoreo i w M) = substChoreo i (eraseAnnV w) (eraseAnn M)
    | .val v => by simp only [substChoreo, eraseAnn]; rw [eraseAnnV_subst]
    | .app v m => by
        simp only [substChoreo, eraseAnn]; rw [eraseAnnV_subst, eraseAnn_subst i w m]
    | .letIn t m1 m2 => by
        simp only [substChoreo, eraseAnn]; rw [eraseAnn_subst i w m1, eraseAnn_subst (i + 1) w m2]
    | .ite q m m1 m2 => by
        simp only [substChoreo, eraseAnn]
        rw [eraseAnn_subst i w m, eraseAnn_subst i w m1, eraseAnn_subst i w m2]
    | .select q r l m => by simp only [substChoreo, eraseAnn]; rw [eraseAnn_subst i w m]
    | .handle m h => by
        simp only [substChoreo, eraseAnn]; rw [eraseAnn_subst i w m, eraseAnnH_subst i w h]
    | .raise e v => by simp only [substChoreo, eraseAnn]; rw [eraseAnnV_subst]
    | .call _ _ => rfl

  theorem eraseAnnH_subst (i : Nat) (w : Val) : ∀ (h : CHandler),
      eraseAnnH (substCHandler i w h) = substCHandler i (eraseAnnV w) (eraseAnnH h)
    | .mk e tx tk be tr br => by
        simp only [substCHandler, eraseAnnH]
        rw [eraseAnn_subst (i + 2) w be, eraseAnn_subst (i + 1) w br]
end

-- ─── contexts up to annotations ─────────────────────────────────────────────

def eraseFrame : Frame → Frame
  | .appR v    => .appR (eraseAnnV v)
  | .ite p a b => .ite p (eraseAnn a) (eraseAnn b)
  | .letL _ m  => .letL dummyTy (eraseAnn m)
  | .handle h  => .handle (eraseAnnH h)

def eraseAns : AnsCtx → AnsCtx
  | .letA _ m   => .letA dummyTy (eraseAnn m)
  | .selA p q l => .selA p q l

def eraseCtx : EvalCtx → EvalCtx
  | .nil          => .nil
  | .frame f rest => .frame (eraseFrame f) (eraseCtx rest)
  | .ans a rest   => .ans (eraseAns a) (eraseCtx rest)

theorem eraseAnn_frame_fill (f : Frame) (m : Choreo) :
    eraseAnn (f.fill m) = (eraseFrame f).fill (eraseAnn m) := by
  cases f <;> rfl

theorem eraseAnn_ans_fill (a : AnsCtx) (m : Choreo) :
    eraseAnn (a.fill m) = (eraseAns a).fill (eraseAnn m) := by
  cases a <;> rfl

theorem eraseAnn_fill : ∀ (ctx : EvalCtx) (m : Choreo),
    eraseAnn (ctx.fill m) = (eraseCtx ctx).fill (eraseAnn m)
  | .nil, _ => rfl
  | .frame f rest, m => by
      simp only [EvalCtx.fill, eraseCtx]; rw [eraseAnn_frame_fill, eraseAnn_fill rest m]
  | .ans a rest, m => by
      simp only [EvalCtx.fill, eraseCtx]; rw [eraseAnn_ans_fill, eraseAnn_fill rest m]

/-- **Decomposition transport**: a same-shape term decomposes the same way. -/
theorem Same.decomp : ∀ (ctx : EvalCtx) {m V : Choreo}, Same (ctx.fill m) V →
    ∃ ctx' m', V = ctx'.fill m' ∧ eraseCtx ctx' = eraseCtx ctx ∧ Same m m'
  | .nil, m, V, h => ⟨.nil, V, rfl, rfl, h⟩
  | .frame f rest, m, V, h => by
      simp only [EvalCtx.fill] at h
      cases f with
      | appR v =>
          cases V <;> simp [Same, Frame.fill, eraseAnn] at h
          rename_i v' X
          obtain ⟨ctx', m', rfl, he, hm⟩ := Same.decomp rest (m := m) (V := X) h.2
          exact ⟨.frame (.appR v') ctx', m', rfl, by simp [eraseCtx, eraseFrame, he, h.1], hm⟩
      | ite p a b =>
          cases V <;> simp [Same, Frame.fill, eraseAnn] at h
          rename_i p' X a' b'
          obtain ⟨rfl, hX, ha, hb⟩ := h
          obtain ⟨ctx', m', rfl, he, hm⟩ := Same.decomp rest (m := m) (V := X) hX
          exact ⟨.frame (.ite p a' b') ctx', m', rfl, by simp [eraseCtx, eraseFrame, he, ha, hb], hm⟩
      | letL t m2 =>
          cases V <;> simp [Same, Frame.fill, eraseAnn] at h
          rename_i t' X m2'
          obtain ⟨ctx', m', rfl, he, hm⟩ := Same.decomp rest (m := m) (V := X) h.1
          exact ⟨.frame (.letL t' m2') ctx', m', rfl, by simp [eraseCtx, eraseFrame, he, h.2], hm⟩
      | handle hd =>
          cases V <;> simp [Same, Frame.fill, eraseAnn] at h
          rename_i X hd'
          obtain ⟨ctx', m', rfl, he, hm⟩ := Same.decomp rest (m := m) (V := X) h.1
          exact ⟨.frame (.handle hd') ctx', m', rfl, by simp [eraseCtx, eraseFrame, he, h.2], hm⟩
  | .ans a rest, m, V, h => by
      simp only [EvalCtx.fill] at h
      cases a with
      | letA t m1 =>
          cases V <;> simp [Same, AnsCtx.fill, eraseAnn] at h
          rename_i t' m1' X
          obtain ⟨ctx', m', rfl, he, hm⟩ := Same.decomp rest (m := m) (V := X) h.2
          exact ⟨.ans (.letA t' m1') ctx', m', rfl, by simp [eraseCtx, eraseAns, he, h.1], hm⟩
      | selA p q l =>
          cases V <;> simp [Same, AnsCtx.fill, eraseAnn] at h
          rename_i p' q' l' X
          obtain ⟨rfl, rfl, rfl, hX⟩ := h
          obtain ⟨ctx', m', rfl, he, hm⟩ := Same.decomp rest (m := m) (V := X) hX
          exact ⟨.ans (.selA p q l) ctx', m', rfl, by simp [eraseCtx, eraseAns, he], hm⟩

end Choreff.Choreo

namespace Choreff.Choreo

theorem TightC.of_frame {r : PName} {Γ : TyCtx} {f : Frame} {X : Choreo}
    (h : TightC r Γ (f.fill X)) : TightC r Γ X := by
  simpa [EvalCtx.boundVariables, EvalCtx.fill] using (TightC.fill r (.frame f .nil) Γ X h).2

/-- **Steppability transport**: views tight at `r` agree on whether `r` can step. -/
theorem steppable_transport (r : PName) : ∀ (ctx ctx' : EvalCtx) {Γ Γ' : TyCtx} {m m' : Choreo},
    eraseCtx ctx' = eraseCtx ctx → TightC r Γ (ctx.fill m) → TightC r Γ' (ctx'.fill m') →
    CtxAgree r Γ Γ' → Steppable r Γ ctx →
    Steppable r Γ' ctx' ∧ CtxAgree r (ctx.boundVariables ++ Γ) (ctx'.boundVariables ++ Γ')
  | .nil, ctx', _, _, _, _, he, _, _, a, _ => by
      cases ctx' with
      | nil => exact ⟨.hole _ _, by simpa [EvalCtx.boundVariables] using a⟩
      | frame _ _ => simp [eraseCtx] at he
      | ans _ _ => simp [eraseCtx] at he
  | .frame f rest, ctx', Γ, Γ', m, m', he, ht, ht', a, hs => by
      cases ctx' with
      | frame f' rest' =>
          simp only [eraseCtx, EvalCtx.frame.injEq] at he
          cases hs with
          | frame _ _ _ hs =>
              obtain ⟨h1, h2⟩ := steppable_transport r rest rest' he.2
                (TightC.of_frame (by simpa [EvalCtx.fill] using ht))
                (TightC.of_frame (by simpa [EvalCtx.fill] using ht')) a hs
              exact ⟨.frame _ _ _ _ h1, by simpa [EvalCtx.boundVariables] using h2⟩
      | nil => simp [eraseCtx] at he
      | ans _ _ => simp [eraseCtx] at he
  | .ans (.letA t m1) rest, ctx', Γ, Γ', m, m', he, ht, ht', a, hs => by
      cases ctx' with
      | ans a' rest' =>
          cases a' with
          | letA t' m1' =>
              simp only [eraseCtx, eraseAns, EvalCtx.ans.injEq, AnsCtx.letA.injEq, true_and] at he
              simp only [EvalCtx.fill, AnsCtx.fill, TightC] at ht ht'
              cases hs with
              | ans _ _ _ hb hs =>
                  simp only [AnsCtx.blk] at hb
                  have hb' : r ∉ pnChoreo Γ' m1' := fun x =>
                    hb ((tight_pn_iff r m1 m1' he.1.symm ht.2.1 ht'.2.1 a).mpr x)
                  have ha : CtxAgree r (t :: Γ) (t' :: Γ') :=
                    .cons ⟨fun x => absurd x (ht.1 hb), fun x => absurd x (ht'.1 hb')⟩ a
                  obtain ⟨h1, h2⟩ := steppable_transport r rest rest' he.2 ht.2.2 ht'.2.2 ha
                    (by simpa [AnsCtx.binders] using hs)
                  refine ⟨.ans _ _ _ _ (by simpa [AnsCtx.blk] using hb')
                    (by simpa [AnsCtx.binders] using h1), ?_⟩
                  simpa [EvalCtx.boundVariables] using h2
          | selA _ _ _ => simp [eraseCtx, eraseAns] at he
      | nil => simp [eraseCtx] at he
      | frame _ _ => simp [eraseCtx] at he
  | .ans (.selA p q l) rest, ctx', Γ, Γ', m, m', he, ht, ht', a, hs => by
      cases ctx' with
      | ans a' rest' =>
          cases a' with
          | selA p' q' l' =>
              simp only [eraseCtx, eraseAns, EvalCtx.ans.injEq, AnsCtx.selA.injEq] at he
              obtain ⟨⟨rfl, rfl, rfl⟩, he⟩ := he
              simp only [EvalCtx.fill, AnsCtx.fill, TightC] at ht ht'
              cases hs with
              | ans _ _ _ hb hs =>
                  obtain ⟨h1, h2⟩ := steppable_transport r rest rest' he ht ht' a
                    (by simpa [AnsCtx.binders] using hs)
                  exact ⟨.ans _ _ _ _ hb (by simpa [AnsCtx.binders] using h1),
                    by simpa [EvalCtx.boundVariables] using h2⟩
          | letA _ _ => simp [eraseCtx, eraseAns] at he
      | nil => simp [eraseCtx] at he
      | frame _ _ => simp [eraseCtx] at he

theorem eraseFrame_shift (c d : Nat) (f : Frame) :
    eraseFrame (shiftFrame c d f) = shiftFrame c d (eraseFrame f) := by
  cases f <;> simp [shiftFrame, eraseFrame, eraseAnnV_shift, eraseAnn_shift, eraseAnnH_shift]

/-- **Redex transport** (handler-free): a notion of reduction on a term is one on any
same-shape term, with the same label except that `letVal`'s label is read in the
other term's context. -/
theorem red_transport {F : List CEffSig} {D : List CProcDef} {Γ Γ' : TyCtx}
    {m m₂ n : Choreo} {lbl : CLabel}
    (hRed : ChoreoRed F D Γ m lbl m₂) (hnh : NoHandle m) (hs : Same m n) :
    ∃ lbl' n₂, ChoreoRed F D Γ' n lbl' n₂ ∧ Same m₂ n₂ ∧
      (lbl' = lbl ∨ ∃ t v m₀ t' v' m₀', m = .letIn t (.val v) m₀ ∧ n = .letIn t' (.val v') m₀' ∧
        lbl = .parts (pnVal Γ v) ∧ lbl' = .parts (pnVal Γ' v') ∧ eraseAnnV v = eraseAnnV v') := by
  cases hRed with
  | com p q c =>
      rcases n with ⟨v'⟩ | ⟨v', n'⟩ | ⟨t', a', b'⟩ | ⟨p', a', b', c'⟩ | ⟨p', q', l', a'⟩ |
        ⟨a', h'⟩ | ⟨e', v'⟩ | ⟨f', ps'⟩ <;> simp [Same, eraseAnn] at hs
      obtain ⟨hv, hn⟩ := hs
      cases v' <;> simp [eraseAnnV] at hv
      obtain ⟨rfl, rfl⟩ := hv
      rcases n' with ⟨w⟩ | _ | _ | _ | _ | _ | _ | _ <;> simp [eraseAnn] at hn
      cases w <;> simp [eraseAnnV] at hn
      obtain ⟨rfl, rfl⟩ := hn
      exact ⟨_, _, .com _ _ _, rfl, Or.inl rfl⟩
  | select p q l m0 =>
      rcases n with _ | _ | _ | _ | ⟨p', q', l', n0⟩ | _ | _ | _ <;> simp [Same, eraseAnn] at hs
      obtain ⟨rfl, rfl, rfl, hs⟩ := hs
      exact ⟨_, _, .select p q l n0, hs, Or.inl rfl⟩
  | app t body m' =>
      rcases n with _ | ⟨v', n'⟩ | _ | _ | _ | _ | _ | _ <;> simp [Same, eraseAnn] at hs
      rcases v' with _ | ⟨t', body'⟩ | _ | _ <;> simp [eraseAnnV] at hs
      obtain ⟨⟨rfl, hb⟩, hm⟩ := hs
      exact ⟨_, _, .app t body' n', by simp [Same, eraseAnn, hb, hm], Or.inl rfl⟩
  | letVal t v m0 =>
      rcases n with _ | _ | ⟨t', n1, n0⟩ | _ | _ | _ | _ | _ <;> simp [Same, eraseAnn] at hs
      rcases n1 with ⟨v'⟩ | _ | _ | _ | _ | _ | _ | _ <;> simp [eraseAnn] at hs
      refine ⟨_, _, .letVal t' v' n0, ?_, Or.inr ⟨t, v, m0, t', v', n0, rfl, rfl, rfl, rfl, hs.1⟩⟩
      simp only [Same, eraseAnn_subst, hs.1, hs.2]
  | ifTrue p a b =>
      rcases n with _ | _ | _ | ⟨p', c, a', b'⟩ | _ | _ | _ | _ <;> simp [Same, eraseAnn] at hs
      obtain ⟨rfl, hc, ha, hb⟩ := hs
      rcases c with ⟨_ | _ | _ | ⟨c', r'⟩⟩ | _ | _ | _ | _ | _ | _ | _ <;>
        simp [eraseAnn, eraseAnnV] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨_, _, .ifTrue p a' b', ha, Or.inl rfl⟩
  | ifFalse p a b =>
      rcases n with _ | _ | _ | ⟨p', c, a', b'⟩ | _ | _ | _ | _ <;> simp [Same, eraseAnn] at hs
      obtain ⟨rfl, hc, ha, hb⟩ := hs
      rcases c with ⟨_ | _ | _ | ⟨c', r'⟩⟩ | _ | _ | _ | _ | _ | _ | _ <;>
        simp [eraseAnn, eraseAnnV] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact ⟨_, _, .ifFalse p a' b', hb, Or.inl rfl⟩
  | def_ f ps qs t ē body hD hl hn =>
      rcases n with _ | _ | _ | _ | _ | _ | _ | ⟨f', ps'⟩ <;> simp [Same, eraseAnn] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact ⟨_, _, .def_ f ps qs t ē body hD hl hn, rfl, Or.inl rfl⟩
  | commute f a m0 hside =>
      obtain ⟨ctx', n0, rfl, he, hm⟩ := Same.decomp (.frame f (.ans a .nil)) hs
      rcases ctx' with _ | ⟨f', rest⟩ | _ <;> simp [eraseCtx] at he
      rcases rest with _ | _ | ⟨a', rest'⟩ <;> simp [eraseCtx] at he
      rcases rest' with _ | _ | _ <;> simp [eraseCtx] at he
      obtain ⟨hf, ha⟩ := he
      have hside' : ¬(∃ H, f' = Frame.handle H ∧ H.eff.params.toFinset ⊆ a'.blk Γ') := by
        rintro ⟨H, rfl, -⟩
        cases f <;> simp [eraseFrame] at hf
        simp [NoHandle, EvalCtx.fill, Frame.fill] at hnh
      have hbc : a'.binderCount = a.binderCount := by
        cases a <;> cases a' <;> simp_all [eraseAns, AnsCtx.binderCount]
      refine ⟨_, _, .commute f' a' n0 hside', ?_, Or.inl rfl⟩
      simp only [Same, EvalCtx.fill] at hm ⊢
      rw [eraseAnn_ans_fill, eraseAnn_ans_fill, eraseAnn_frame_fill, eraseAnn_frame_fill,
        eraseFrame_shift, eraseFrame_shift, hbc, hf, ha, hm]
  | handle sig ctx h v _ _ _ _ => simp [NoHandle] at hnh
  | return_ h v => simp [NoHandle] at hnh
  | retEarly h m _ _ => simp [NoHandle] at hnh

end Choreff.Choreo

namespace Choreff.Choreo

-- ─── retightening at `q` does not disturb another process ──────────────────

theorem pnTy_eraseP_lower (q : PName) : ∀ (T : Ty) {x : PName}, x ≠ q → x ∈ pnTy T →
    x ∈ pnTy (eraseP q T)
  | .baseat _ _, _, _, h => h
  | .arrow t ps e t', x, hxq, h => by
      simp only [pnTy, Finset.mem_union, List.mem_toFinset] at h
      simp only [eraseP, pnTy, Finset.mem_union, List.mem_toFinset, List.mem_filter,
        List.mem_append, decide_eq_true_eq, pnEffRow_eraseRow, mem_lostNames]
      rcases h with ((hx | hx) | hx) | hx
      · exact Or.inl (Or.inl (Or.inl ⟨Or.inl hx, hxq⟩))
      · exact Or.inl (Or.inl (Or.inr hx))
      · exact Or.inl (Or.inr (pnTy_eraseP_lower q t' hxq hx))
      · obtain ⟨e₀, he₀, hx⟩ := (pnEffRow_mem_iff' e x).mp hx
        simp only [pnEff, List.mem_toFinset] at hx
        by_cases hq : q ∈ e₀.params
        · exact Or.inl (Or.inl (Or.inl ⟨Or.inr ⟨e₀, he₀, hq, hx⟩, hxq⟩))
        · exact Or.inr ⟨e₀, he₀, hq, hx⟩

theorem mem_pnTy_eraseP_iff {q x : PName} (hxq : x ≠ q) (T : Ty) :
    x ∈ pnTy (eraseP q T) ↔ x ∈ pnTy T :=
  ⟨fun h => pnTy_eraseP_sub q T h, pnTy_eraseP_lower q T hxq⟩

mutual
  theorem retightV_pn_ne {p q : PName} (hpq : p ≠ q) : ∀ (V : Val) {Γ Γ' : TyCtx},
      CtxAgree p Γ Γ' → (p ∈ pnVal Γ' (retightV q Γ' V) ↔ p ∈ pnVal Γ V)
    | .var x, Γ, Γ', a => by
        simp only [retightV]; rw [pnVal_var_eq, pnVal_var_eq]; exact (a.lookup x).symm
    | .lam t b, _, _, a => by
        simp only [retightV, pnVal, Finset.mem_union]
        rw [retight_pn_ne hpq b (.cons Iff.rfl a)]
    | .com _ _, _, _, _ => Iff.rfl
    | .const _ _, _, _, _ => Iff.rfl

  theorem retight_pn_ne {p q : PName} (hpq : p ≠ q) : ∀ (M : Choreo) {Γ Γ' : TyCtx},
      CtxAgree p Γ Γ' → (p ∈ pnChoreo Γ' (retight q Γ' M) ↔ p ∈ pnChoreo Γ M)
    | .val v, _, _, a => by simp only [retight, pnChoreo]; exact retightV_pn_ne hpq v a
    | .app v m, _, _, a => by
        simp only [retight, pnChoreo, Finset.mem_union]
        rw [retightV_pn_ne hpq v a, retight_pn_ne hpq m a]
    | .letIn t m1 m2, Γ, Γ', a => by
        simp only [retight]
        split
        · simp only [pnChoreo, Finset.mem_union]
          rw [retight_pn_ne hpq m1 a, retight_pn_ne hpq m2 (.cons Iff.rfl a)]
        · simp only [pnChoreo, Finset.mem_union]
          rw [mem_pnTy_eraseP_iff hpq, retight_pn_ne hpq m1 a,
            retight_pn_ne hpq m2 (.cons (mem_pnTy_eraseP_iff hpq t).symm a)]
    | .ite _ m m1 m2, _, _, a => by
        simp only [retight, pnChoreo, Finset.mem_union]
        rw [retight_pn_ne hpq m a, retight_pn_ne hpq m1 a, retight_pn_ne hpq m2 a]
    | .select _ _ _ m, _, _, a => by
        simp only [retight, pnChoreo, Finset.mem_union]; rw [retight_pn_ne hpq m a]
    | .handle m h, _, _, a => by
        simp only [retight, pnChoreo, Finset.mem_union]
        rw [retight_pn_ne hpq m a, retightH_pn_ne hpq h a]
    | .raise _ v, _, _, a => by
        simp only [retight, pnChoreo, Finset.mem_union]; rw [retightV_pn_ne hpq v a]
    | .call _ _, _, _, _ => Iff.rfl

  theorem retightH_pn_ne {p q : PName} (hpq : p ≠ q) : ∀ (h : CHandler) {Γ Γ' : TyCtx},
      CtxAgree p Γ Γ' → (p ∈ pnCHandler Γ' (retightH q Γ' h) ↔ p ∈ pnCHandler Γ h)
    | .mk e tx tk be tr br, _, _, a => by
        simp only [retightH, pnCHandler, Finset.mem_union]
        rw [retight_pn_ne hpq be (.cons Iff.rfl (.cons Iff.rfl a)),
          retight_pn_ne hpq br (.cons Iff.rfl a)]
end

mutual
  theorem retightV_tight_ne {p q : PName} (hpq : p ≠ q) : ∀ (V : Val) {Γ Γ' : TyCtx},
      CtxAgree p Γ Γ' → TightV p Γ V → TightV p Γ' (retightV q Γ' V)
    | .var _, _, _, _, _ => trivial
    | .lam t b, _, _, a, h => retight_tight_ne hpq b (.cons Iff.rfl a) h
    | .com _ _, _, _, _, _ => trivial
    | .const _ _, _, _, _, _ => trivial

  theorem retight_tight_ne {p q : PName} (hpq : p ≠ q) : ∀ (M : Choreo) {Γ Γ' : TyCtx},
      CtxAgree p Γ Γ' → TightC p Γ M → TightC p Γ' (retight q Γ' M)
    | .val v, _, _, a, h => retightV_tight_ne hpq v a h
    | .app v m, _, _, a, h => ⟨retightV_tight_ne hpq v a h.1, retight_tight_ne hpq m a h.2⟩
    | .letIn t m1 m2, Γ, Γ', a, h => by
        simp only [TightC] at h
        simp only [retight]
        split
        · refine ⟨fun hm => h.1 (fun x => hm ((retight_pn_ne hpq m1 a).mpr x)),
            retight_tight_ne hpq m1 a h.2.1, retight_tight_ne hpq m2 (.cons Iff.rfl a) h.2.2⟩
        · refine ⟨fun hm x => h.1 (fun y => hm ((retight_pn_ne hpq m1 a).mpr y))
              ((mem_pnTy_eraseP_iff hpq t).mp x),
            retight_tight_ne hpq m1 a h.2.1,
            retight_tight_ne hpq m2 (.cons (mem_pnTy_eraseP_iff hpq t).symm a) h.2.2⟩
    | .ite _ m m1 m2, _, _, a, h =>
        ⟨retight_tight_ne hpq m a h.1, retight_tight_ne hpq m1 a h.2.1,
          retight_tight_ne hpq m2 a h.2.2⟩
    | .select _ _ _ m, _, _, a, h => retight_tight_ne hpq m a h
    | .handle m hd, _, _, a, h => ⟨retight_tight_ne hpq m a h.1, retightH_tight_ne hpq hd a h.2⟩
    | .raise _ v, _, _, a, h => retightV_tight_ne hpq v a h
    | .call _ _, _, _, _, _ => trivial

  theorem retightH_tight_ne {p q : PName} (hpq : p ≠ q) : ∀ (hd : CHandler) {Γ Γ' : TyCtx},
      CtxAgree p Γ Γ' → TightH p Γ hd → TightH p Γ' (retightH q Γ' hd)
    | .mk e tx tk be tr br, _, _, a, h =>
        ⟨retight_tight_ne hpq be (.cons Iff.rfl (.cons Iff.rfl a)) h.1,
          retight_tight_ne hpq br (.cons Iff.rfl a) h.2⟩
end

/-- Retighten at every process of a list. -/
def retightAll (ps : List PName) (M : Choreo) : Choreo := ps.foldr (fun p M => retight p [] M) M

theorem retightAll_same : ∀ (ps : List PName) (M : Choreo), Same (retightAll ps M) M
  | [], _ => rfl
  | p :: ps, M => Same.trans (retight_same p [] _) (retightAll_same ps M)

theorem retightAll_typed (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) {Θ : PCtx} {T : Ty}
    {ē : List Effect} : ∀ (ps : List PName) {M : Choreo}, TypedC F D Θ [] M T ē →
      TypedC F D Θ [] (retightAll ps M) T ē
  | [], _, h => h
  | p :: ps, M, h => (retight_typed hWFF hWFD p (retightAll_typed hWFF hWFD ps h) (by simp)
      (CtxSub.refl [])).1

theorem retightAll_tight (hWFF : WFEffSigs F) (hWFD : WFProcDefs F D) {Θ : PCtx} {T : Ty}
    {ē : List Effect} : ∀ (ps : List PName) {M : Choreo}, TypedC F D Θ [] M T ē →
      ∀ p ∈ ps, TightC p [] (retightAll ps M)
  | [], _, _, _, h => by simp at h
  | q :: ps, M, hM, p, hp => by
      simp only [retightAll, List.foldr_cons]
      by_cases hpq : p = q
      · subst hpq
        exact (retight_typed hWFF hWFD p (retightAll_typed hWFF hWFD ps hM) (by simp)
          (CtxSub.refl [])).2
      · have hp' : p ∈ ps := by simpa [hpq] using hp
        exact retight_tight_ne hpq _ (CtxAgree.refl p []) (retightAll_tight hWFF hWFD ps hM p hp')

/-- A process outside `Θ` is never in an annotation: every view is tight at it. -/
theorem tight_of_not_mem {p : PName} {Θ : PCtx} {Γ : TyCtx} {M : Choreo} {T : Ty}
    {ē : List Effect} (hM : TypedC F D Θ Γ M T ē) (hp : p ∉ Θ) : TightC p Γ M := by
  induction hM with
  | com => trivial
  | sel _ _ _ _ _ _ _ _ _ _ _ ih => exact ih hp
  | var => trivial
  | const => trivial
  | abs Θ Γ t t' ps ē body hBody hNodup hPn ih => exact ih (fun h => hp (hPn h))
  | app _ _ _ _ _ _ _ _ _ _ ihv ihm => exact ⟨ihv hp, ihm hp⟩
  | ite _ _ _ _ _ _ _ _ _ _ _ _ ih ih1 ih2 => exact ⟨ih hp, ih1 hp, ih2 hp⟩
  | letIn Θ Γ t1 t2 m1 m2 ē ht _ _ ih1 ih2 => exact ⟨fun _ h => hp (ht h), ih1 hp, ih2 hp⟩
  | call => trivial
  | handle Θ Γ m h t ē qs rs sig _ _ _ _ _ _ _ hIn hTkPn _ _ _ ihEff ihRet ihm =>
      cases h with
      | mk e tx tk be tr br =>
          exact ⟨ihm (fun h => hp (hTkPn (hIn h))), ihEff (fun h => hp (hTkPn h)),
            ihRet (fun h => hp (hTkPn h))⟩
  | raise _ _ _ _ _ _ _ _ _ _ _ ih => exact ih hp
  | sub _ _ _ _ _ _ _ _ _ _ ih => exact ih hp

end Choreff.Choreo

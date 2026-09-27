import Choreff.Bisim.Transport

/-!
# The handler-free fragment is closed under steps

`NoHandle` is shape-invariant (`Same`), survives shifting, substitution of
handler-free values and process-name renaming, and so every `ChoreoRed` step of a
handler-free term (with handler-free procedure bodies) stays handler-free.
-/

namespace Choreff.Choreo

mutual
  theorem noHandleV_shift (c d : Nat) : ∀ (V : Val), NoHandleV V → NoHandleV (shiftVal c d V)
    | .var _, _ => by simp [shiftVal, NoHandleV]
    | .lam _ b, h => by simp only [shiftVal, NoHandleV] at h ⊢; exact noHandle_shift _ d b h
    | .com _ _, _ => by simp [shiftVal, NoHandleV]
    | .const _ _, _ => by simp [shiftVal, NoHandleV]
  theorem noHandle_shift (c d : Nat) : ∀ (M : Choreo), NoHandle M → NoHandle (shiftChoreo c d M)
    | .val v, h => by simp only [shiftChoreo, NoHandle] at h ⊢; exact noHandleV_shift c d v h
    | .app v m, h => by
        simp only [shiftChoreo, NoHandle] at h ⊢
        exact ⟨noHandleV_shift c d v h.1, noHandle_shift c d m h.2⟩
    | .letIn _ m1 m2, h => by
        simp only [shiftChoreo, NoHandle] at h ⊢
        exact ⟨noHandle_shift c d m1 h.1, noHandle_shift _ d m2 h.2⟩
    | .ite _ m m1 m2, h => by
        simp only [shiftChoreo, NoHandle] at h ⊢
        exact ⟨noHandle_shift c d m h.1, noHandle_shift c d m1 h.2.1, noHandle_shift c d m2 h.2.2⟩
    | .select _ _ _ m, h => by simp only [shiftChoreo, NoHandle] at h ⊢; exact noHandle_shift c d m h
    | .handle _ _, h => by simp [NoHandle] at h
    | .raise _ v, h => by simp only [shiftChoreo, NoHandle] at h ⊢; exact noHandleV_shift c d v h
    | .call _ _, _ => by simp [shiftChoreo, NoHandle]
end

mutual
  theorem noHandleV_subst {W : Val} (hW : NoHandleV W) : ∀ (i : Nat) (V : Val), NoHandleV V →
      NoHandleV (substVal i W V)
    | i, .var j, _ => by
        simp only [substVal]
        split
        · exact noHandleV_shift 0 i W hW
        · split <;> simp [NoHandleV]
    | i, .lam _ b, h => by simp only [substVal, NoHandleV] at h ⊢; exact noHandle_subst hW _ b h
    | _, .com _ _, _ => by simp [substVal, NoHandleV]
    | _, .const _ _, _ => by simp [substVal, NoHandleV]
  theorem noHandle_subst {W : Val} (hW : NoHandleV W) : ∀ (i : Nat) (M : Choreo), NoHandle M →
      NoHandle (substChoreo i W M)
    | i, .val v, h => by simp only [substChoreo, NoHandle] at h ⊢; exact noHandleV_subst hW i v h
    | i, .app v m, h => by
        simp only [substChoreo, NoHandle] at h ⊢
        exact ⟨noHandleV_subst hW i v h.1, noHandle_subst hW i m h.2⟩
    | i, .letIn _ m1 m2, h => by
        simp only [substChoreo, NoHandle] at h ⊢
        exact ⟨noHandle_subst hW i m1 h.1, noHandle_subst hW _ m2 h.2⟩
    | i, .ite _ m m1 m2, h => by
        simp only [substChoreo, NoHandle] at h ⊢
        exact ⟨noHandle_subst hW i m h.1, noHandle_subst hW i m1 h.2.1, noHandle_subst hW i m2 h.2.2⟩
    | i, .select _ _ _ m, h => by
        simp only [substChoreo, NoHandle] at h ⊢; exact noHandle_subst hW i m h
    | _, .handle _ _, h => by simp [NoHandle] at h
    | i, .raise _ v, h => by simp only [substChoreo, NoHandle] at h ⊢; exact noHandleV_subst hW i v h
    | _, .call _ _, _ => by simp [substChoreo, NoHandle]
end

mutual
  theorem noHandleV_substPNames (qs ps : List PName) : ∀ (V : Val), NoHandleV V →
      NoHandleV (substPNamesVal qs ps V)
    | .var _, _ => by simp [substPNamesVal, NoHandleV]
    | .lam _ b, h => by
        simp only [substPNamesVal, NoHandleV] at h ⊢; exact noHandle_substPNames qs ps b h
    | .com _ _, _ => by simp [substPNamesVal, NoHandleV]
    | .const _ _, _ => by simp [substPNamesVal, NoHandleV]
  theorem noHandle_substPNames (qs ps : List PName) : ∀ (M : Choreo), NoHandle M →
      NoHandle (substPNamesChoreo qs ps M)
    | .val v, h => by
        simp only [substPNamesChoreo, NoHandle] at h ⊢; exact noHandleV_substPNames qs ps v h
    | .app v m, h => by
        simp only [substPNamesChoreo, NoHandle] at h ⊢
        exact ⟨noHandleV_substPNames qs ps v h.1, noHandle_substPNames qs ps m h.2⟩
    | .letIn _ m1 m2, h => by
        simp only [substPNamesChoreo, NoHandle] at h ⊢
        exact ⟨noHandle_substPNames qs ps m1 h.1, noHandle_substPNames qs ps m2 h.2⟩
    | .ite _ m m1 m2, h => by
        simp only [substPNamesChoreo, NoHandle] at h ⊢
        exact ⟨noHandle_substPNames qs ps m h.1, noHandle_substPNames qs ps m1 h.2.1,
          noHandle_substPNames qs ps m2 h.2.2⟩
    | .select _ _ _ m, h => by
        simp only [substPNamesChoreo, NoHandle] at h ⊢; exact noHandle_substPNames qs ps m h
    | .handle _ _, h => by simp [NoHandle] at h
    | .raise _ v, h => by
        simp only [substPNamesChoreo, NoHandle] at h ⊢; exact noHandleV_substPNames qs ps v h
    | .call _ _, _ => by simp [substPNamesChoreo, NoHandle]
end

mutual
  theorem noHandleV_of_eq : ∀ (V V' : Val), eraseAnnV V = eraseAnnV V' → NoHandleV V → NoHandleV V'
    | .var _, V', h, _ => by cases V' <;> simp_all [eraseAnnV, NoHandleV]
    | .lam _ b, V', h, hn => by
        cases V' with
        | lam _ b' =>
            simp only [eraseAnnV, Val.lam.injEq, NoHandleV] at h hn ⊢
            exact noHandle_of_eq b b' h.2 hn
        | _ => simp [eraseAnnV] at h
    | .com _ _, V', h, _ => by cases V' <;> simp_all [eraseAnnV, NoHandleV]
    | .const _ _, V', h, _ => by cases V' <;> simp_all [eraseAnnV, NoHandleV]
  theorem noHandle_of_eq : ∀ (M M' : Choreo), eraseAnn M = eraseAnn M' → NoHandle M → NoHandle M'
    | .val v, M', h, hn => by
        cases M' <;> simp only [eraseAnn, reduceCtorEq, Choreo.val.injEq] at h
        exact noHandleV_of_eq v _ h hn
    | .app v m, M', h, hn => by
        cases M' <;> simp only [eraseAnn, reduceCtorEq, Choreo.app.injEq] at h
        exact ⟨noHandleV_of_eq v _ h.1 hn.1, noHandle_of_eq m _ h.2 hn.2⟩
    | .letIn _ m1 m2, M', h, hn => by
        cases M' <;> simp only [eraseAnn, reduceCtorEq, Choreo.letIn.injEq] at h
        exact ⟨noHandle_of_eq m1 _ h.2.1 hn.1, noHandle_of_eq m2 _ h.2.2 hn.2⟩
    | .ite _ m m1 m2, M', h, hn => by
        cases M' <;> simp only [eraseAnn, reduceCtorEq, Choreo.ite.injEq] at h
        exact ⟨noHandle_of_eq m _ h.2.1 hn.1, noHandle_of_eq m1 _ h.2.2.1 hn.2.1,
          noHandle_of_eq m2 _ h.2.2.2 hn.2.2⟩
    | .select _ _ _ m, M', h, hn => by
        cases M' <;> simp only [eraseAnn, reduceCtorEq, Choreo.select.injEq] at h
        simp only [NoHandle] at hn ⊢
        exact noHandle_of_eq m _ h.2.2.2 hn
    | .handle _ _, _, _, hn => by simp [NoHandle] at hn
    | .raise _ v, M', h, hn => by
        cases M' <;> simp only [eraseAnn, reduceCtorEq, Choreo.raise.injEq] at h
        simp only [NoHandle] at hn ⊢
        exact noHandleV_of_eq v _ h.2 hn
    | .call _ _, M', h, _ => by
        cases M' <;> simp only [eraseAnn, reduceCtorEq] at h
        simp [NoHandle]
end

theorem NoHandle.of_same {M M' : Choreo} (h : Same M M') (hn : NoHandle M) : NoHandle M' :=
  noHandle_of_eq M M' h hn

/-- Handler-free procedure bodies. -/
def NoHandleDefs (D : List CProcDef) : Prop := ∀ cd ∈ D, NoHandle cd.body

/-- Full tightness implies spine tightness for handler-free terms (a handler's
continuation annotation is not covered by `TightH`). -/
theorem TightC.toSpine {r : PName} : ∀ {Γ : TyCtx} {M : Choreo}, TightC r Γ M →
    NoHandle M → SpineTight r Γ M
  | _, .val _, _, _ => trivial
  | _, .app _ m, h, hn => TightC.toSpine (M := m) h.2 hn.2
  | _, .letIn _ m1 m2, h, hn =>
      ⟨h.1, TightC.toSpine (M := m1) h.2.1 hn.1, TightC.toSpine (M := m2) h.2.2 hn.2⟩
  | _, .ite _ m _ _, h, hn => TightC.toSpine (M := m) h.1 hn.1
  | _, .select _ _ _ m, h, hn => TightC.toSpine (M := m) h hn
  | _, .handle _ _, _, hn => hn.elim
  | _, .raise _ _, _, _ => trivial
  | _, .call _ _, _, _ => trivial

theorem NoHandle.frame_fill {f : Frame} {m : Choreo} (h : NoHandle (f.fill m)) :
    NoHandle m ∧ ∀ m', NoHandle m' → NoHandle (f.fill m') := by
  cases f <;> simp only [NoHandle] at h ⊢
  · exact ⟨h.2, fun _ h' => ⟨h.1, h'⟩⟩
  · exact ⟨h.1, fun _ h' => ⟨h', h.2⟩⟩
  · exact ⟨h.1, fun _ h' => ⟨h', h.2⟩⟩

theorem NoHandle.ans_fill {a : AnsCtx} {m : Choreo} (h : NoHandle (a.fill m)) :
    NoHandle m ∧ ∀ m', NoHandle m' → NoHandle (a.fill m') := by
  cases a <;> simp only [NoHandle] at h ⊢
  · exact ⟨h.2, fun _ h' => ⟨h.1, h'⟩⟩
  · exact ⟨h, fun _ h' => h'⟩

theorem NoHandle.fill : ∀ (ctx : EvalCtx) {m : Choreo}, NoHandle (ctx.fill m) →
    NoHandle m ∧ ∀ m', NoHandle m' → NoHandle (ctx.fill m')
  | .nil, _, h => ⟨h, fun _ h' => h'⟩
  | .frame f rest, m, h => by
      simp only [EvalCtx.fill] at h ⊢
      obtain ⟨h1, h2⟩ := NoHandle.frame_fill h
      obtain ⟨h3, h4⟩ := NoHandle.fill rest h1
      exact ⟨h3, fun m' h' => h2 _ (h4 m' h')⟩
  | .ans a rest, m, h => by
      simp only [EvalCtx.fill] at h ⊢
      obtain ⟨h1, h2⟩ := NoHandle.ans_fill h
      obtain ⟨h3, h4⟩ := NoHandle.fill rest h1
      exact ⟨h3, fun m' h' => h2 _ (h4 m' h')⟩

theorem NoHandle.red {F : List CEffSig} {D : List CProcDef} (hD : NoHandleDefs D) {Γ : TyCtx}
    {m m' : Choreo} {lbl : CLabel} (hRed : ChoreoRed F D Γ m lbl m') (h : NoHandle m) :
    NoHandle m' := by
  cases hRed with
  | com => simp [NoHandle, NoHandleV]
  | select => simpa [NoHandle] using h
  | app t body m0 =>
      simp only [NoHandle, NoHandleV] at h ⊢; exact ⟨h.2, h.1⟩
  | letVal t v m0 =>
      simp only [NoHandle] at h; exact noHandle_subst h.1 0 m0 h.2
  | ifTrue => simp only [NoHandle] at h; exact h.2.1
  | ifFalse => simp only [NoHandle] at h; exact h.2.2
  | def_ f ps qs t ē body hmem _ _ => exact noHandle_substPNames qs ps body (hD _ hmem)
  | commute f a m0 _ =>
      obtain ⟨h1, h2⟩ := NoHandle.frame_fill h
      obtain ⟨h3, h4⟩ := NoHandle.ans_fill h1
      refine h4 _ ?_
      cases f <;> simp only [Frame.fill, shiftFrame, NoHandle] at h ⊢
      · exact ⟨noHandleV_shift _ _ _ h.1, h3⟩
      · exact ⟨h3, noHandle_shift _ _ _ h.2.1, noHandle_shift _ _ _ h.2.2⟩
      · exact ⟨h3, noHandle_shift _ _ _ h.2⟩
  | handle => simp [NoHandle] at h
  | return_ => simp [NoHandle] at h
  | retEarly => simp [NoHandle] at h

end Choreff.Choreo

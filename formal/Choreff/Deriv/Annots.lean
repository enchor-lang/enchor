import Choreff.Prophecy.Defs

/-!
# Type annotations are never invented by the network

`OkP O P`: every type annotation in `P` (λ domains, `fix` types, handler types)
satisfies `O`.  If `O ⊥` holds, `OkP O` is preserved by every real step
(`ProcStep`, any label) and every prophecy step (`ProphecyProcRed`) — for the
empty effect-signature and definition environments, which is all the
`Deriv` fragment projects to (no `raise`, `handle`, `call`).

The only annotation-creating rule is `bottom` (it creates `λ x:⊥. ⊥`); `pHandle`
would create one from a signature, but needs a signature.  Everything else copies
or discards existing annotations.  This is what `Obstruction.lean` uses to show a
derivation-directed EPP cannot move a projected `let` annotation.
-/

namespace Choreff.Deriv.Annot

open Network (Ty Val Proc Handler)

variable (O : Ty → Prop)

mutual
  def OkV : Val → Prop
    | .var _        => True
    | .lam t b      => O t ∧ OkP b
    | .fix t1 t2 b  => O t1 ∧ O t2 ∧ OkP b
    | .send _       => True
    | .recv _       => True
    | .const _      => True
    | .bot          => True

  def OkP : Proc → Prop
    | .val v        => OkV v
    | .app a b      => OkP a ∧ OkP b
    | .ite a b c    => OkP a ∧ OkP b ∧ OkP c
    | .select _ _ b => OkP b
    | .offer _ brs  => OkB brs
    | .handle b h   => OkP b ∧ OkH h
    | .raise _ b    => OkP b
    | .call _ _     => True
    | .mu t b       => O t ∧ OkP b

  def OkH : Handler → Prop
    | .mk _ tx tk be tr br => O tx ∧ O tk ∧ OkP be ∧ O tr ∧ OkP br

  def OkB : List (BrLabel × Proc) → Prop
    | []             => True
    | (_, b) :: rest => OkP b ∧ OkB rest
end

theorem OkB_iff : ∀ (brs : List (BrLabel × Proc)), OkB O brs ↔ ∀ x ∈ brs, OkP O x.2
  | [] => by simp [OkB]
  | (l, b) :: rest => by simp [OkB, OkB_iff rest]

-- ─── shifting and substitution ──────────────────────────────────────────────

mutual
  theorem OkV_shift : ∀ (c d : Nat) (v : Val), OkV O v → OkV O (Network.shiftVal c d v)
    | _, _, .var _, _ => trivial
    | c, d, .lam t b, ⟨h1, h2⟩ => ⟨h1, OkP_shift (c + 1) d b h2⟩
    | c, d, .fix t1 t2 b, ⟨h1, h2, h3⟩ => ⟨h1, h2, OkP_shift (c + 2) d b h3⟩
    | _, _, .send _, _ => trivial
    | _, _, .recv _, _ => trivial
    | _, _, .const _, _ => trivial
    | _, _, .bot, _ => trivial

  theorem OkP_shift : ∀ (c d : Nat) (P : Proc), OkP O P → OkP O (Network.shiftProc c d P)
    | c, d, .val v, h => OkV_shift c d v h
    | c, d, .app a b, ⟨h1, h2⟩ => ⟨OkP_shift c d a h1, OkP_shift c d b h2⟩
    | c, d, .ite a b e, ⟨h1, h2, h3⟩ =>
        ⟨OkP_shift c d a h1, OkP_shift c d b h2, OkP_shift c d e h3⟩
    | c, d, .select _ _ b, h => OkP_shift c d b h
    | c, d, .offer _ brs, h => OkB_shift c d brs h
    | c, d, .handle b hd, ⟨h1, h2⟩ => ⟨OkP_shift c d b h1, OkH_shift c d hd h2⟩
    | c, d, .raise _ b, h => OkP_shift c d b h
    | _, _, .call _ _, _ => trivial
    | c, d, .mu _ b, ⟨h1, h2⟩ => ⟨h1, OkP_shift (c + 2) d b h2⟩

  theorem OkH_shift : ∀ (c d : Nat) (hd : Handler), OkH O hd → OkH O (Network.shiftHandler c d hd)
    | c, d, .mk _ _ _ be _ br, ⟨h1, h2, h3, h4, h5⟩ =>
        ⟨h1, h2, OkP_shift (c + 2) d be h3, h4, OkP_shift (c + 1) d br h5⟩

  theorem OkB_shift : ∀ (c d : Nat) (brs : List (BrLabel × Proc)),
      OkB O brs → OkB O (Network.shiftBrs c d brs)
    | _, _, [], _ => trivial
    | c, d, (_, b) :: rest, ⟨h1, h2⟩ => ⟨OkP_shift c d b h1, OkB_shift c d rest h2⟩
end

mutual
  theorem OkV_subst : ∀ (i : Nat) (u : Val) (v : Val), OkV O u → OkV O v →
      OkV O (Network.substVal i u v)
    | i, u, .var j, hu, _ => by
        simp only [Network.substVal]
        split
        · exact OkV_shift O 0 i u hu
        · split <;> trivial
    | i, u, .lam t b, hu, ⟨h1, h2⟩ => ⟨h1, OkP_subst (i + 1) u b hu h2⟩
    | i, u, .fix t1 t2 b, hu, ⟨h1, h2, h3⟩ => ⟨h1, h2, OkP_subst (i + 2) u b hu h3⟩
    | _, _, .send _, _, _ => trivial
    | _, _, .recv _, _, _ => trivial
    | _, _, .const _, _, _ => trivial
    | _, _, .bot, _, _ => trivial

  theorem OkP_subst : ∀ (i : Nat) (u : Val) (P : Proc), OkV O u → OkP O P →
      OkP O (Network.substProc i u P)
    | i, u, .val v, hu, h => OkV_subst i u v hu h
    | i, u, .app a b, hu, ⟨h1, h2⟩ => ⟨OkP_subst i u a hu h1, OkP_subst i u b hu h2⟩
    | i, u, .ite a b e, hu, ⟨h1, h2, h3⟩ =>
        ⟨OkP_subst i u a hu h1, OkP_subst i u b hu h2, OkP_subst i u e hu h3⟩
    | i, u, .select _ _ b, hu, h => OkP_subst i u b hu h
    | i, u, .offer _ brs, hu, h => OkB_subst i u brs hu h
    | i, u, .handle b hd, hu, ⟨h1, h2⟩ => ⟨OkP_subst i u b hu h1, OkH_subst i u hd hu h2⟩
    | i, u, .raise _ b, hu, h => OkP_subst i u b hu h
    | _, _, .call _ _, _, _ => trivial
    | i, u, .mu _ b, hu, ⟨h1, h2⟩ => ⟨h1, OkP_subst (i + 2) u b hu h2⟩

  theorem OkH_subst : ∀ (i : Nat) (u : Val) (hd : Handler), OkV O u → OkH O hd →
      OkH O (Network.substHandler i u hd)
    | i, u, .mk _ _ _ be _ br, hu, ⟨h1, h2, h3, h4, h5⟩ =>
        ⟨h1, h2, OkP_subst (i + 2) u be hu h3, h4, OkP_subst (i + 1) u br hu h5⟩

  theorem OkB_subst : ∀ (i : Nat) (u : Val) (brs : List (BrLabel × Proc)), OkV O u →
      OkB O brs → OkB O (Network.substBrs i u brs)
    | _, _, [], _, _ => trivial
    | i, u, (_, b) :: rest, hu, ⟨h1, h2⟩ => ⟨OkP_subst i u b hu h1, OkB_subst i u rest hu h2⟩
end

-- ─── frames and evaluation contexts ─────────────────────────────────────────

def OkF : Network.Frame → Prop
  | .appL P     => OkP O P
  | .appR v     => OkV O v
  | .ite a b    => OkP O a ∧ OkP O b
  | .handle h   => OkH O h
  | .raise _    => True

theorem OkP_frame_fill (f : Network.Frame) (X : Proc) :
    OkP O (f.fill X) ↔ OkF O f ∧ OkP O X := by
  cases f <;> simp [Network.Frame.fill, OkP, OkF] <;> tauto

theorem OkF_shift (c d : Nat) (f : Network.Frame) (h : OkF O f) :
    OkF O (Network.shiftFrame c d f) := by
  cases f with
  | appL P => exact OkP_shift O c d P h
  | appR v => exact OkV_shift O c d v h
  | ite a b => exact ⟨OkP_shift O c d a h.1, OkP_shift O c d b h.2⟩
  | handle hd => exact OkH_shift O c d hd h
  | raise _ => trivial

theorem OkP_evalCtx_mono {P P' : Proc} (hPP : OkP O P → OkP O P') :
    ∀ (ctx : Network.EvalCtx), OkP O (ctx.fill P) → OkP O (ctx.fill P') := by
  intro ctx
  induction ctx using List.reverseRecOn with
  | nil => simpa [Network.EvalCtx.fill] using hPP
  | append_singleton rest f ih =>
      simp only [Network.EvalCtx.fill, List.foldl_append, List.foldl_cons, List.foldl_nil]
      intro h
      rw [OkP_frame_fill] at h ⊢
      exact ⟨h.1, ih h.2⟩

-- ─── real steps ─────────────────────────────────────────────────────────────

theorem OkP_procRed (hbot : O .bot) {P P' : Proc} {l : Network.PLabel}
    (hStep : Network.ProcRed [] [] P l P') (h : OkP O P) : OkP O P' := by
  cases hStep with
  | send => trivial
  | recv => trivial
  | choice => exact h
  | offer p l brs body hmem => exact (OkB_iff O brs).mp h _ hmem
  | muOffer t p l brs body hmem =>
      exact OkP_subst O 0 _ _ ⟨hbot, OkP_shift O 0 1 (.mu t (.offer p brs)) h⟩
        (OkP_subst O 1 .bot body trivial ((OkB_iff O brs).mp h.2 _ hmem))
  | pApp t body v => exact OkP_subst O 0 v body h.2 h.1.2
  | pIfTrue => exact h.2.1
  | pIfFalse => exact h.2.2
  | pBot => trivial
  | muBot t => trivial
  | pFix tf t body v =>
      exact OkP_subst O 0 v _ h.2 (OkP_subst O 1 _ body h.1 h.1.2.2)
  | pDef _ _ _ _ _ _ hD => cases hD
  | pHandle _ _ _ _ _ hsig => cases hsig
  | pReturn hd v =>
      cases hd
      simp only [OkP, OkH] at h
      exact OkP_subst O 0 v _ h.1 h.2.2.2.2.2

theorem OkP_procStep (hbot : O .bot) {P P' : Proc} {l : Network.PLabel}
    (hStep : Network.ProcStep [] [] P l P') (h : OkP O P) : OkP O P' := by
  cases hStep with
  | step R R' ctx _ hRed => exact OkP_evalCtx_mono O (OkP_procRed O hbot hRed) ctx h

-- ─── prophecy steps ─────────────────────────────────────────────────────────

theorem OkP_degFrame_fill (df : Prophecy.DegenerateFrame) (X : Proc) :
    OkP O (df.fill X) ↔
      (match df with
        | .lamapp t Q => O t ∧ OkP O Q
        | _ => True) ∧ OkP O X := by
  cases df <;> simp [Prophecy.DegenerateFrame.fill, OkP, OkV, OkB] <;> tauto

/-- The step does not narrow a λ annotation.  `narrow` (branch `global-tight`) is the
one prophecy rule that changes an annotation; everything in this file is about the
relation without it. -/
def NoNarrow (P P' : Proc) : Prop :=
  ∀ τ τ' B Q, P = .app (.val (.lam τ B)) Q → P' = .app (.val (.lam τ' B)) Q → τ' = τ

theorem OkP_prophecyRed (hbot : O .bot) {Θ : Network.PCtx} {Γ : Network.TyCtx}
    {ē : List Effect} {P P' : Proc}
    (hStep : Prophecy.ProphecyRed [] [] Θ Γ ē P P') (hNN : NoNarrow P P') (h : OkP O P) :
    OkP O P' := by
  cases hStep with
  | narrow τ τ' B Q _ _ _ =>
      have := hNN τ τ' B Q rfl rfl
      subst this; exact h
  | compute _ _ hRed => exact OkP_procRed O hbot hRed h
  | prune q brs brs' hSub _ =>
      exact (OkB_iff O brs').mpr fun x hx => (OkB_iff O brs).mp h x (hSub.subset hx)
  | commute F B X _ =>
      rw [OkP_frame_fill, OkP_degFrame_fill] at h
      rw [OkP_degFrame_fill, OkP_frame_fill]
      exact ⟨h.2.1, OkF_shift O _ _ F h.1, h.2.2⟩
  | bottom X => exact ⟨⟨hbot, trivial⟩, h.2⟩
  | handleRet X hd _ =>
      obtain ⟨hb, hh⟩ := h
      cases hd with
      | mk _ _ _ _ _ _ => exact ⟨⟨hh.2.2.2.1, hh.2.2.2.2⟩, hb⟩
  | botLam => trivial
  | botVar => trivial
  | muUnfold t q brs =>
      exact OkP_subst O 0 _ _ ⟨hbot, OkP_shift O 0 1 (.mu t (.offer q brs)) h⟩
        (OkP_subst O 1 .bot _ trivial h.2)

mutual
  theorem OkP_degCtx_mono {P P' : Proc} (hPP : OkP O P → OkP O P') :
      ∀ (C : Prophecy.DegenerateCtx), OkP O (C.fill P) → OkP O (C.fill P')
    | .hole, h => hPP h
    | .frame f C, h => by
        simp only [Prophecy.DegenerateCtx.fill] at h ⊢
        rw [OkP_frame_fill] at h ⊢
        exact ⟨h.1, OkP_degCtx_mono hPP C h.2⟩
    | .degFrame df C, h => by
        simp only [Prophecy.DegenerateCtx.fill] at h ⊢
        rw [OkP_degFrame_fill] at h ⊢
        exact ⟨h.1, OkP_degCtx_mono hPP C h.2⟩
    | .offer q before l C after, h => by
        simp only [Prophecy.DegenerateCtx.fill, OkP] at h ⊢
        rw [OkB_iff] at h ⊢
        intro x hx
        by_cases hxe : x = (l, C.fill P')
        · subst hxe; exact OkP_degCtx_mono hPP C (h (l, C.fill P) (by simp))
        · apply h x
          simp only [List.mem_append, List.mem_singleton] at hx ⊢
          rcases hx with (hx | hx) | hx
          · exact Or.inl (Or.inl hx)
          · exact absurd hx hxe
          · exact Or.inr hx
    | .lam t C, h => ⟨h.1, OkP_degCtx_mono hPP C h.2⟩
    | .appR Q C, h => ⟨h.1, OkP_degCtx_mono hPP C h.2⟩
    | .ifThen a C b, h => ⟨h.1, OkP_degCtx_mono hPP C h.2.1, h.2.2⟩
    | .ifElse a b C, h => ⟨h.1, h.2.1, OkP_degCtx_mono hPP C h.2.2⟩
    | .handle Q hc, h => ⟨h.1, OkH_degCtx_mono hPP hc h.2⟩
    | .fix t1 t2 C, h => ⟨h.1, h.2.1, OkP_degCtx_mono hPP C h.2.2⟩
    | .mu t q before l C after, h => by
        simp only [Prophecy.DegenerateCtx.fill, OkP] at h ⊢
        refine ⟨h.1, ?_⟩
        have h2 := h.2
        rw [OkB_iff] at h2 ⊢
        intro x hx
        by_cases hxe : x = (l, C.fill P')
        · subst hxe; exact OkP_degCtx_mono hPP C (h2 (l, C.fill P) (by simp))
        · apply h2 x
          simp only [List.mem_append, List.mem_singleton] at hx ⊢
          rcases hx with (hx | hx) | hx
          · exact Or.inl (Or.inl hx)
          · exact absurd hx hxe
          · exact Or.inr hx

  theorem OkH_degCtx_mono {P P' : Proc} (hPP : OkP O P → OkP O P') :
      ∀ (hc : Prophecy.DegenerateHdlCtx), OkH O (hc.fill P) → OkH O (hc.fill P')
    | .handler _ _ _ C _ _, ⟨h1, h2, h3, h4, h5⟩ =>
        ⟨h1, h2, OkP_degCtx_mono hPP C h3, h4, h5⟩
    | .return_ _ _ _ _ _ C, ⟨h1, h2, h3, h4, h5⟩ =>
        ⟨h1, h2, h3, h4, OkP_degCtx_mono hPP C h5⟩
end

/-- One move of a single process: a real step (any label), or a prophecy step that
does not narrow an annotation (at any typing indices). -/
def Move (P P' : Proc) : Prop :=
  (∃ l, Network.ProcStep [] [] P l P') ∨
    ∃ (Θ : Network.PCtx) (Γ : Network.TyCtx) (ē : List Effect) (C : Prophecy.DegenerateCtx)
      (X X' : Proc), Prophecy.ProphecyRed [] [] Θ Γ ē X X' ∧ NoNarrow X X' ∧
      P = C.fill X ∧ P' = C.fill X'

/-- **No evolution of a process invents a type annotation** (other than `⊥`), as
long as it does not narrow one. -/
theorem OkP_evolve (hbot : O .bot) {P X : Proc} (hPX : Relation.ReflTransGen Move P X)
    (h : OkP O P) : OkP O X := by
  induction hPX with
  | refl => exact h
  | tail _ hMove ih =>
      rcases hMove with ⟨l, hs⟩ | ⟨Θ, Γ, ē, C, X, X', hRed, hNN, rfl, rfl⟩
      · exact OkP_procStep O hbot hs ih
      · exact OkP_degCtx_mono O (OkP_prophecyRed O hbot hRed hNN) C ih

end Choreff.Deriv.Annot

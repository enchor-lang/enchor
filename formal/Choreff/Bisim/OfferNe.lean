import Choreff.Network.EvalCtx
import Choreff.Projection.Defs

/-!
# Offers in a projection are non-empty

`NeP` mirrors `Bisim.NdP`: every `offer` subterm has at least one branch.  Projections
satisfy it (an observer's `offer` comes from a `select` or from merging two
non-empty offers), which is what `SelectCoherent` needs: a process offering to `p`
is offering *something*.
-/

namespace Choreff.Bisim

open Network (Exp Val Handler)

mutual
  def NeV : Val → Prop
    | .lam _ b     => NeP b
    | _            => True

  def NeP : Exp → Prop
    | .val v        => NeV v
    | .app a b      => NeP a ∧ NeP b
    | .ite a b c    => NeP a ∧ NeP b ∧ NeP c
    | .select _ _ b => NeP b
    | .offer _ brs  => brs ≠ [] ∧ NeB brs
    | .handle b H   => NeP b ∧ NeH H
    | .raise _ b    => NeP b
    | .call _ _     => True
    | .fix _ _ brs  => brs ≠ [] ∧ NeB brs

  def NeH : Handler → Prop
    | .mk _ _ _ be _ br => NeP be ∧ NeP br

  def NeB : List (BrLabel × Exp) → Prop
    | []             => True
    | (_, b) :: rest => NeP b ∧ NeB rest
end

theorem NeB.iff : ∀ (brs : List (BrLabel × Exp)), NeB brs ↔ ∀ x ∈ brs, NeP x.2
  | [] => by simp [NeB]
  | (l, b) :: rest => by simp [NeB, NeB.iff rest]

theorem NeB.append (b₁ b₂ : List (BrLabel × Exp)) : NeB (b₁ ++ b₂) ↔ NeB b₁ ∧ NeB b₂ := by
  simp only [NeB.iff, List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

mutual
  theorem NeV.shift : ∀ (c d : Nat) (v : Val), NeV (Network.shiftVal c d v) ↔ NeV v
    | _, _, .var _ => by simp [Network.shiftVal, NeV]
    | c, d, .lam t b => by simp only [Network.shiftVal, NeV]; exact NeP.shift (c + 1) d b
    | _, _, .send _ => by simp [Network.shiftVal, NeV]
    | _, _, .recv _ => by simp [Network.shiftVal, NeV]
    | _, _, .const _ => by simp [Network.shiftVal, NeV]
    | _, _, .bot => by simp [Network.shiftVal, NeV]

  theorem NeP.shift : ∀ (c d : Nat) (P : Exp), NeP (Network.shiftExp c d P) ↔ NeP P
    | c, d, .val v => by simp only [Network.shiftExp, NeP]; exact NeV.shift c d v
    | c, d, .app a b => by
        simp only [Network.shiftExp, NeP]; rw [NeP.shift c d a, NeP.shift c d b]
    | c, d, .ite a b e => by
        simp only [Network.shiftExp, NeP]
        rw [NeP.shift c d a, NeP.shift c d b, NeP.shift c d e]
    | c, d, .select _ _ b => by simp only [Network.shiftExp, NeP]; exact NeP.shift c d b
    | c, d, .offer _ brs => by
        simp only [Network.shiftExp, NeP]
        rw [NeB.shift c d brs]
        cases brs <;> simp [Network.shiftBrs]
    | c, d, .handle b H => by
        simp only [Network.shiftExp, NeP]; rw [NeP.shift c d b, NeH.shift c d H]
    | c, d, .raise _ b => by simp only [Network.shiftExp, NeP]; exact NeP.shift c d b
    | _, _, .call _ _ => by simp [Network.shiftExp, NeP]
    | c, d, .fix _ _ brs => by
        simp only [Network.shiftExp, NeP]
        rw [NeB.shift (c + 1) d brs]
        cases brs <;> simp [Network.shiftBrs]

  theorem NeH.shift : ∀ (c d : Nat) (H : Handler), NeH (Network.shiftHandler c d H) ↔ NeH H
    | c, d, .mk _ _ _ be _ br => by
        simp only [Network.shiftHandler, NeH]
        rw [NeP.shift (c + 2) d be, NeP.shift (c + 1) d br]

  theorem NeB.shift : ∀ (c d : Nat) (brs : List (BrLabel × Exp)),
      NeB (Network.shiftBrs c d brs) ↔ NeB brs
    | _, _, [] => by simp [Network.shiftBrs, NeB]
    | c, d, (_, b) :: rest => by
        simp only [Network.shiftBrs, NeB]; rw [NeP.shift c d b, NeB.shift c d rest]
end

mutual
  theorem NeV.subst : ∀ (i : Nat) (u v : Val), NeV u → NeV v → NeV (Network.substVal i u v)
    | i, u, .var j, hu, _ => by
        simp only [Network.substVal]
        split
        · exact (NeV.shift 0 i u).mpr hu
        · split <;> simp [NeV]
    | i, u, .lam t b, hu, h => NeP.subst (i + 1) u b hu h
    | _, _, .send _, _, _ => trivial
    | _, _, .recv _, _, _ => trivial
    | _, _, .const _, _, _ => trivial
    | _, _, .bot, _, _ => trivial

  theorem NeP.subst : ∀ (i : Nat) (u : Val) (P : Exp), NeV u → NeP P →
      NeP (Network.substExp i u P)
    | i, u, .val v, hu, h => NeV.subst i u v hu h
    | i, u, .app a b, hu, ⟨h1, h2⟩ => ⟨NeP.subst i u a hu h1, NeP.subst i u b hu h2⟩
    | i, u, .ite a b e, hu, ⟨h1, h2, h3⟩ =>
        ⟨NeP.subst i u a hu h1, NeP.subst i u b hu h2, NeP.subst i u e hu h3⟩
    | i, u, .select _ _ b, hu, h => NeP.subst i u b hu h
    | i, u, .offer _ brs, hu, ⟨h1, h2⟩ =>
        ⟨by cases brs <;> simp_all [Network.substBrs], NeB.subst i u brs hu h2⟩
    | i, u, .handle b H, hu, ⟨h1, h2⟩ => ⟨NeP.subst i u b hu h1, NeH.subst i u H hu h2⟩
    | i, u, .raise _ b, hu, h => NeP.subst i u b hu h
    | _, _, .call _ _, _, _ => trivial
    | i, u, .fix _ _ brs, hu, ⟨h1, h2⟩ =>
        ⟨by cases brs <;> simp_all [Network.substBrs], NeB.subst (i + 1) u brs hu h2⟩

  theorem NeH.subst : ∀ (i : Nat) (u : Val) (H : Handler), NeV u → NeH H →
      NeH (Network.substHandler i u H)
    | i, u, .mk _ _ _ be _ br, hu, ⟨h1, h2⟩ =>
        ⟨NeP.subst (i + 2) u be hu h1, NeP.subst (i + 1) u br hu h2⟩

  theorem NeB.subst : ∀ (i : Nat) (u : Val) (brs : List (BrLabel × Exp)), NeV u → NeB brs →
      NeB (Network.substBrs i u brs)
    | _, _, [], _, _ => trivial
    | i, u, (_, b) :: rest, hu, ⟨h1, h2⟩ => ⟨NeP.subst i u b hu h1, NeB.subst i u rest hu h2⟩
end

-- ─── frames and evaluation contexts ─────────────────────────────────────────

def NeF : Network.Frame → Prop
  | .appL P   => NeP P
  | .appR v   => NeV v
  | .ite a b  => NeP a ∧ NeP b
  | .handle H => NeH H
  | .raise _  => True

theorem NeP.frame_fill (ℱ : Network.Frame) (X : Exp) : NeP (ℱ.fill X) ↔ NeF ℱ ∧ NeP X := by
  cases ℱ <;> simp [Network.Frame.fill, NeP, NeF] <;> tauto

def NeCtx (ℰ : Network.EvalCtx) : Prop := ∀ ℱ ∈ ℰ, NeF ℱ

theorem NeP.fill : ∀ (ℰ : Network.EvalCtx) (X : Exp),
    NeP (Network.EvalCtx.fill ℰ X) ↔ NeCtx ℰ ∧ NeP X := by
  intro ℰ
  induction ℰ using List.reverseRecOn with
  | nil => intro X; simp [NeCtx, Network.EvalCtx.fill_nil]
  | append_singleton rest ℱ ih =>
      intro X
      rw [Network.EvalCtx.fill_snoc, NeP.frame_fill, ih]
      simp only [NeCtx, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨hf, hr, hX⟩; exact ⟨fun ℱ' hg => hg.elim (hr ℱ') (fun h => h ▸ hf), hX⟩
      · rintro ⟨h, hX⟩; exact ⟨h ℱ (Or.inr rfl), fun ℱ' hg => h ℱ' (Or.inl hg), hX⟩

theorem MergeExp.ne {P₁ P₂ P : Exp} (h : MergeExp P₁ P₂ P) (h₁ : NeP P₁) (h₂ : NeP P₂) :
    NeP P := by
  cases h with
  | merge_bot => trivial
  | merge_offer bs1 bs2 q hne1 _ _ =>
      exact ⟨by simp [hne1], (NeB.append bs1 bs2).mpr ⟨h₁.2, h₂.2⟩⟩

section Proj

variable {𝔽 : List Choreo.CEffSig} {𝔻 : List Choreo.CProcDef} {p : PName}

mutual
  theorem ProjVal.ne {Γ : List Choreo.Ty} {V : Choreo.Val} {v : Val} :
      ProjVal 𝔽 𝔻 p Γ V v → NeV v
    | .lam_in _ _ _ B _ hb => (ProjCExp.ne hb : NeP B)
    | .var_in _ _ _ _ => trivial
    | .var_bot _ _ _ _ => trivial
    | .lam_bot _ _ _ _ _ _ => trivial
    | .com_send _ _ _ => trivial
    | .com_recv _ _ _ => trivial
    | .com_bot _ _ _ _ _ => trivial
    | .const_in _ _ => trivial
    | .const_bot _ _ _ _ => trivial

  theorem ProjCExp.ne {Γ : List Choreo.Ty} {M : Choreo.CExp} {P : Exp} :
      ProjCExp 𝔽 𝔻 p Γ M P → NeP P
    | .val _ _ w hv => (ProjVal.ne hv : NeV w)
    | .app_in _ _ _ v P _ h1 h2 => ⟨(ProjVal.ne h1 : NeV v), (ProjCExp.ne h2 : NeP P)⟩
    | .app_bot _ _ _ _ _ _ _ _ => trivial
    | .letIn_in _ _ _ _ P1 P2 _ h1 h2 => ⟨(ProjCExp.ne h2 : NeP P2), (ProjCExp.ne h1 : NeP P1)⟩
    | .letIn_obs _ _ _ _ _ _ h2 => (NeP.shift 0 1 _).mp (ProjCExp.ne h2)
    | .ite_owner _ _ _ _ PM PM1 PM2 hM hM1 hM2 =>
        ⟨(ProjCExp.ne hM : NeP PM), (ProjCExp.ne hM1 : NeP PM1), (ProjCExp.ne hM2 : NeP PM2)⟩
    | .ite_obs_in _ _ _ _ PM _ _ merged _ _ _ hM hM1 hM2 hMerge =>
        ⟨((NeP.shift 0 1 merged).mpr (MergeExp.ne hMerge (ProjCExp.ne hM1) (ProjCExp.ne hM2)) :
            NeP (Network.shiftExp 0 1 merged)),
         (ProjCExp.ne hM : NeP PM)⟩
    | .ite_obs_out _ _ _ _ _ _ _ _ _ _ hM1 hM2 hMerge =>
        MergeExp.ne hMerge (ProjCExp.ne hM1) (ProjCExp.ne hM2)
    | .select_sender _ _ _ _ PM _ hM => (ProjCExp.ne hM : NeP PM)
    | .select_receiver _ _ _ _ PM _ hM => ⟨by simp, (ProjCExp.ne hM : NeP PM), trivial⟩
    | .select_obs _ _ _ _ _ _ _ _ hM => ProjCExp.ne hM
    | .handle_in _ _ _ PM Hn _ hM hh =>
        ⟨(ProjCExp.ne hM : NeP PM), (ProjHandlerInScope.ne hh : NeH Hn)⟩
    | .handle_handler _ _ _ fx _ _ _ hh => (ProjHandlerOutOfScope.ne hh : NeP fx)
    | .handle_bot _ _ _ _ _ => trivial
    | .raise_in _ _ _ _ v _ hv => (ProjVal.ne hv : NeV v)
    | .raise_bot _ _ _ _ _ => trivial
    | .call_in _ _ _ _ _ => trivial
    | .call_bot _ _ _ _ => trivial

  theorem ProjHandlerInScope.ne {Γ : List Choreo.Ty} {H : Choreo.CHandler} {Hn : Handler} :
      ProjHandlerInScope 𝔽 𝔻 p Γ H Hn → NeH Hn
    | .mk _ _ _ _ _ _ _ _ be br _ hEffBody hRetBody =>
        ⟨(ProjCExp.ne hEffBody : NeP be), (ProjCExp.ne hRetBody : NeP br)⟩

  theorem ProjHandlerOutOfScope.ne {Γ : List Choreo.Ty} {H : Choreo.CHandler} {P : Exp} :
      ProjHandlerOutOfScope 𝔽 𝔻 p Γ H P → NeP P
    | .mk _ _ _ _ _ _ _ _ _ q brs hEffBody hRetBody hMerge =>
        NeP.subst 1 .bot (.offer q brs) trivial (MergeExp.ne hMerge (ProjCExp.ne hEffBody)
          ((NeP.shift 0 1 _).mpr (ProjCExp.ne hRetBody)) : NeP (.offer q brs))
end

end Proj

/-- What `SelectCoherent` needs: an `offer` in a projection has a branch. -/
theorem NeP.offer_ne {P : Exp} (h : NeP P) {ℰ : Network.EvalCtx} {q : PName}
    {brs : List (BrLabel × Exp)} (hP : P = Network.EvalCtx.fill ℰ (.offer q brs)) :
    brs ≠ [] := by
  rw [hP, NeP.fill] at h
  exact h.2.1

end Choreff.Bisim

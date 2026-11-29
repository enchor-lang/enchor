import Choreff.Choreo.Syntax

-- Substitution for the choreography language.
--
-- Two independent operations:
--
--  1. Term-variable substitution (de Bruijn):
--       shiftVal/shiftCExp/shiftCHandler  c d τ
--         — add d to every free index ≥ c in τ
--       substVal/substCExp/substCHandler  i V τ
--         — replace index i with V in τ; indices > i shift down by 1
--
--  2. Process-name substitution (pointwise, capture-free):
--       substPNamesVal/substPNamesCExp/substPNamesCHandler  qs ps τ
--         — replace each pname in qs with the corresponding entry in ps

namespace Choreff.Choreo

-- ─── Process-name helpers ─────────────────────────────────────────────────────

def substPName (qs ps : List PName) (p : PName) : PName :=
  ps.getD (qs.findIdx (· == p)) p

def substPNamesEffect (qs ps : List PName) (e : Effect) : Effect :=
  ⟨e.name, e.params.map (substPName qs ps)⟩

def substPNamesEffSet (qs ps : List PName) (ē : EffSet) : EffSet :=
  ē.image (substPNamesEffect qs ps)

-- Note: arrow type also has a set of proxy processes (the p̄ in τ →_p̄^ē τ).
def substPNamesTy (qs ps : List PName) : Ty → Ty
  | .arrow τ₁ pnames ē τ₂ =>
      .arrow (substPNamesTy qs ps τ₁)
             (pnames.image (substPName qs ps))
             (substPNamesEffSet qs ps ē)
             (substPNamesTy qs ps τ₂)
  | .boolAt p => .boolAt (substPName qs ps p)

-- ─── Shifting ────────────────────────────────────────────────────────────────
--
-- shiftVal c d V: add d to every free index ≥ c in V.

mutual
  def shiftVal (c d : Nat) : Val → Val
    | .var i       => .var (if i < c then i else i + d)
    | .lam τ body => .lam τ (shiftCExp (c + 1) d body)
    | .com p q     => .com p q
    | .const k p   => .const k p

  def shiftCExp (c d : Nat) : CExp → CExp
    | .val V             => .val (shiftVal c d V)
    | .app V M         => .app (shiftVal c d V) (shiftCExp c d M)
    | .letIn τ M₁ M₂    => .letIn τ (shiftCExp c d M₁) (shiftCExp (c + 1) d M₂)
    | .ite p M₁ M₂ M₃      => .ite p (shiftCExp c d M₁) (shiftCExp c d M₂) (shiftCExp c d M₃)
    | .select p q l M    => .select p q l (shiftCExp c d M)
    | .handle body H     => .handle (shiftCExp c d body) (shiftCHandler c d H)
    | .raise e V         => .raise e (shiftVal c d V)
    | .call f ps         => .call f ps

  -- M_eff is under 2 extra binders; M_ret is under 1 extra binder.
  def shiftCHandler (c d : Nat) : CHandler → CHandler
    | .mk eff tx tk body_eff tr body_ret =>
        .mk eff tx tk (shiftCExp (c + 2) d body_eff) tr (shiftCExp (c + 1) d body_ret)
end

-- ─── Shift-by-zero lemmas ─────────────────────────────────────────────────────

mutual

theorem shiftVal_zero : ∀ (c : Nat) (V : Val), shiftVal c 0 V = V
  | c, .var i     => by simp [shiftVal]
  | c, .lam τ b   => by
      show Val.lam τ (shiftCExp (c + 1) 0 b) = Val.lam τ b
      exact congrArg (Val.lam τ) (shiftCExp_zero (c + 1) b)
  | _, .com _ _   => rfl
  | _, .const _ _ => rfl

theorem shiftCExp_zero : ∀ (c : Nat) (M : CExp), shiftCExp c 0 M = M
  | c, .val V          => by
      show CExp.val (shiftVal c 0 V) = CExp.val V
      exact congrArg CExp.val (shiftVal_zero c V)
  | c, .app V M      => by simp [shiftCExp, shiftVal_zero c V, shiftCExp_zero c M]
  | c, .letIn τ M₁ M₂  => by
      simp [shiftCExp, shiftCExp_zero c M₁, shiftCExp_zero (c + 1) M₂]
  | c, .ite p M₁ M₂ M₃   => by
      simp [shiftCExp, shiftCExp_zero c M₁, shiftCExp_zero c M₂, shiftCExp_zero c M₃]
  | c, .select _ _ _ M => by simp [shiftCExp, shiftCExp_zero c M]
  | c, .handle body H  => by
      simp [shiftCExp, shiftCExp_zero c body, shiftCHandler_zero c H]
  | c, .raise _ V       => by simp [shiftCExp, shiftVal_zero c V]
  | _, .call _ _       => rfl

theorem shiftCHandler_zero : ∀ (c : Nat) (H : CHandler), shiftCHandler c 0 H = H
  | c, .mk _ _ _ be _ br => by
      simp [shiftCHandler, shiftCExp_zero (c + 2) be, shiftCExp_zero (c + 1) br]

end

-- ─── Term-variable substitution ──────────────────────────────────────────────
--
-- substVal i V u: replace free index i in u with V.

mutual
  def substVal (i : Nat) (V : Val) : Val → Val
    | .var j =>
        if j == i then shiftVal 0 i V
        else if j < i then .var j
        else .var (j - 1)
    | .lam τ body => .lam τ (substCExp (i + 1) V body)
    | .com p q     => .com p q
    | .const k p   => .const k p

  def substCExp (i : Nat) (V : Val) : CExp → CExp
    | .val u             => .val (substVal i V u)
    | .app u M         => .app (substVal i V u) (substCExp i V M)
    | .letIn τ M₁ M₂    => .letIn τ (substCExp i V M₁) (substCExp (i + 1) V M₂)
    | .ite p M₁ M₂ M₃    => .ite p (substCExp i V M₁) (substCExp i V M₂) (substCExp i V M₃)
    | .select p q l M    => .select p q l (substCExp i V M)
    | .handle    body H  => .handle (substCExp i V body) (substCHandler i V H)
    | .raise e u         => .raise e (substVal i V u)
    | .call f ps         => .call f ps

  def substCHandler (i : Nat) (V : Val) : CHandler → CHandler
    | .mk eff tx tk body_eff tr body_ret =>
        .mk eff tx tk (substCExp (i + 2) V body_eff) tr (substCExp (i + 1) V body_ret)
end

-- ─── Process-name substitution over terms ────────────────────────────────────

mutual
  def substPNamesVal (qs ps : List PName) : Val → Val
    | .var i       => .var i
    | .lam τ body => .lam (substPNamesTy qs ps τ) (substPNamesCExp qs ps body)
    | .com p q     => .com (substPName qs ps p) (substPName qs ps q)
    | .const k p   => .const k (substPName qs ps p)

  def substPNamesCExp (qs ps : List PName) : CExp → CExp
    | .val V             => .val (substPNamesVal qs ps V)
    | .app V M         => .app (substPNamesVal qs ps V) (substPNamesCExp qs ps M)
    | .letIn τ M₁ M₂    => .letIn (substPNamesTy qs ps τ)
                                   (substPNamesCExp qs ps M₁)
                                   (substPNamesCExp qs ps M₂)
    | .ite p M₁ M₂ M₃    => .ite (substPName qs ps p) (substPNamesCExp qs ps M₁)
                                  (substPNamesCExp qs ps M₂)
                                  (substPNamesCExp qs ps M₃)
    | .select p q l M    => .select (substPName qs ps p) (substPName qs ps q) l
                                    (substPNamesCExp qs ps M)
    | .handle body H     => .handle (substPNamesCExp qs ps body)
                                    (substPNamesCHandler qs ps H)
    | .raise e V         => .raise (substPNamesEffect qs ps e) (substPNamesVal qs ps V)
    | .call f ps'        => .call f (ps'.map (substPName qs ps))

  def substPNamesCHandler (qs ps : List PName) : CHandler → CHandler
    | .mk eff tx tk body_eff tr body_ret =>
        .mk (substPNamesEffect qs ps eff)
            (substPNamesTy qs ps tx)
            (substPNamesTy qs ps tk)
            (substPNamesCExp qs ps body_eff)
            (substPNamesTy qs ps tr)
            (substPNamesCExp qs ps body_ret)
end

end Choreff.Choreo

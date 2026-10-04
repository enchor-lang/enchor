import Choreff.Choreo.Syntax

-- Substitution for the choreography language.
--
-- Two independent operations:
--
--  1. Term-variable substitution (de Bruijn):
--       shiftVal/shiftChoreo/shiftCHandler  c d t
--         — add d to every free index ≥ c in t
--       substVal/substChoreo/substCHandler  i v t
--         — replace index i with v in t; indices > i shift down by 1
--
--  2. Process-name substitution (pointwise, capture-free):
--       substPNamesVal/substPNamesChoreo/substPNamesCHandler  qs ps t
--         — replace each pname in qs with the corresponding entry in ps

namespace Choreff.Choreo

-- ─── Process-name helpers ─────────────────────────────────────────────────────

def substPName (qs ps : List PName) (p : PName) : PName :=
  ps.getD (qs.findIdx (· == p)) p

def substPNamesEffect (qs ps : List PName) (e : Effect) : Effect :=
  ⟨e.name, e.params.map (substPName qs ps)⟩

def substPNamesEffRow (qs ps : List PName) (ē : List Effect) : List Effect :=
  ē.map (substPNamesEffect qs ps)

-- Note: arrow type also has a list of participant process names (the p̄ in T →_p̄^ē T).
def substPNamesTy (qs ps : List PName) : Ty → Ty
  | .arrow t1 pnames ē t2 =>
      .arrow (substPNamesTy qs ps t1)
             (pnames.map (substPName qs ps))
             (substPNamesEffRow qs ps ē)
             (substPNamesTy qs ps t2)
  | .baseat α p => .baseat α (substPName qs ps p)

-- ─── Shifting ────────────────────────────────────────────────────────────────
--
-- shiftVal c d v: add d to every free index ≥ c in v.

mutual
  def shiftVal (c d : Nat) : Val → Val
    | .var i       => .var (if i < c then i else i + d)
    | .lam ty body => .lam ty (shiftChoreo (c + 1) d body)
    | .com p q     => .com p q
    | .const k p   => .const k p
    -- | .raise e     => .raise e

  def shiftChoreo (c d : Nat) : Choreo → Choreo
    | .val v             => .val (shiftVal c d v)
    | .app v m         => .app (shiftVal c d v) (shiftChoreo c d m)
    | .letIn ty m1 m2    => .letIn ty (shiftChoreo c d m1) (shiftChoreo (c + 1) d m2)
    | .ite p m1 m2 m3      => .ite p (shiftChoreo c d m1) (shiftChoreo c d m2) (shiftChoreo c d m3)
    | .select p q l m    => .select p q l (shiftChoreo c d m)
    | .handle body h     => .handle (shiftChoreo c d body) (shiftCHandler c d h)
    | .raise e v         => .raise e (shiftVal c d v)
    | .call f ps         => .call f ps

  -- M_eff is under 2 extra binders; M_ret is under 1 extra binder.
  def shiftCHandler (c d : Nat) : CHandler → CHandler
    | .mk eff tx tk body_eff tr body_ret =>
        .mk eff tx tk (shiftChoreo (c + 2) d body_eff) tr (shiftChoreo (c + 1) d body_ret)
end

-- ─── Shift-by-zero lemmas ─────────────────────────────────────────────────────

mutual

theorem shiftVal_zero : ∀ (c : Nat) (v : Val), shiftVal c 0 v = v
  | c, .var i     => by simp [shiftVal]
  | c, .lam t b   => by
      show Val.lam t (shiftChoreo (c + 1) 0 b) = Val.lam t b
      exact congrArg (Val.lam t) (shiftChoreo_zero (c + 1) b)
  | _, .com _ _   => rfl
  | _, .const _ _ => rfl
  -- | _, .raise _   => rfl

theorem shiftChoreo_zero : ∀ (c : Nat) (m : Choreo), shiftChoreo c 0 m = m
  | c, .val v          => by
      show Choreo.val (shiftVal c 0 v) = Choreo.val v
      exact congrArg Choreo.val (shiftVal_zero c v)
  | c, .app v m      => by simp [shiftChoreo, shiftVal_zero c v, shiftChoreo_zero c m]
  | c, .letIn t m1 m2  => by
      simp [shiftChoreo, shiftChoreo_zero c m1, shiftChoreo_zero (c + 1) m2]
  | c, .ite p m1 m2 m3   => by
      simp [shiftChoreo, shiftChoreo_zero c m1, shiftChoreo_zero c m2, shiftChoreo_zero c m3]
  | c, .select _ _ _ m => by simp [shiftChoreo, shiftChoreo_zero c m]
  | c, .handle body h  => by
      simp [shiftChoreo, shiftChoreo_zero c body, shiftCHandler_zero c h]
  | c, .raise _ v       => by simp [shiftChoreo, shiftVal_zero c v]
  | _, .call _ _       => rfl

theorem shiftCHandler_zero : ∀ (c : Nat) (h : CHandler), shiftCHandler c 0 h = h
  | c, .mk _ _ _ be _ br => by
      simp [shiftCHandler, shiftChoreo_zero (c + 2) be, shiftChoreo_zero (c + 1) br]

end

-- ─── Term-variable substitution ──────────────────────────────────────────────
--
-- substVal i v u: replace free index i in u with v.

mutual
  def substVal (i : Nat) (v : Val) : Val → Val
    | .var j =>
        if j == i then shiftVal 0 i v
        else if j < i then .var j
        else .var (j - 1)
    | .lam ty body => .lam ty (substChoreo (i + 1) v body)
    | .com p q     => .com p q
    | .const k p   => .const k p
    -- | .raise e     => .raise e

  def substChoreo (i : Nat) (v : Val) : Choreo → Choreo
    | .val u             => .val (substVal i v u)
    | .app u m         => .app (substVal i v u) (substChoreo i v m)
    | .letIn ty m1 m2    => .letIn ty (substChoreo i v m1) (substChoreo (i + 1) v m2)
    | .ite p m1 m2 m3    => .ite p (substChoreo i v m1) (substChoreo i v m2) (substChoreo i v m3)
    | .select p q l m    => .select p q l (substChoreo i v m)
    | .handle    body h  => .handle (substChoreo i v body) (substCHandler i v h)
    | .raise e u         => .raise e (substVal i v u)
    | .call f ps         => .call f ps

  def substCHandler (i : Nat) (v : Val) : CHandler → CHandler
    | .mk eff tx tk body_eff tr body_ret =>
        .mk eff tx tk (substChoreo (i + 2) v body_eff) tr (substChoreo (i + 1) v body_ret)
end

-- ─── Process-name substitution over terms ────────────────────────────────────

mutual
  def substPNamesVal (qs ps : List PName) : Val → Val
    | .var i       => .var i
    | .lam ty body => .lam (substPNamesTy qs ps ty) (substPNamesChoreo qs ps body)
    | .com p q     => .com (substPName qs ps p) (substPName qs ps q)
    | .const k p   => .const k (substPName qs ps p)
    -- | .raise e     => .raise (substPNamesEffect qs ps e)

  def substPNamesChoreo (qs ps : List PName) : Choreo → Choreo
    | .val v             => .val (substPNamesVal qs ps v)
    | .app v m         => .app (substPNamesVal qs ps v) (substPNamesChoreo qs ps m)
    | .letIn ty m1 m2    => .letIn (substPNamesTy qs ps ty)
                                   (substPNamesChoreo qs ps m1)
                                   (substPNamesChoreo qs ps m2)
    | .ite p m1 m2 m3    => .ite (substPName qs ps p) (substPNamesChoreo qs ps m1)
                                  (substPNamesChoreo qs ps m2)
                                  (substPNamesChoreo qs ps m3)
    | .select p q l m    => .select (substPName qs ps p) (substPName qs ps q) l
                                    (substPNamesChoreo qs ps m)
    | .handle body h     => .handle (substPNamesChoreo qs ps body)
                                    (substPNamesCHandler qs ps h)
    | .raise e v         => .raise (substPNamesEffect qs ps e) (substPNamesVal qs ps v)
    | .call f ps'        => .call f (ps'.map (substPName qs ps))

  def substPNamesCHandler (qs ps : List PName) : CHandler → CHandler
    | .mk eff tx tk body_eff tr body_ret =>
        .mk (substPNamesEffect qs ps eff)
            (substPNamesTy qs ps tx)
            (substPNamesTy qs ps tk)
            (substPNamesChoreo qs ps body_eff)
            (substPNamesTy qs ps tr)
            (substPNamesChoreo qs ps body_ret)
end

end Choreff.Choreo

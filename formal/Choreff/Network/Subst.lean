import Choreff.Network.Syntax

-- Substitution for the network language.
--
-- Two independent operations:
--
--  1. Term-variable substitution (de Bruijn):
--       shiftVal/shiftExp/shiftHandler  c d t
--         — add d to every free index ≥ c in t
--       substVal/substExp/substHandler  i V t
--         — replace index i with V in t; indices > i shift down by 1
--         — V is given at depth 0; shiftVal 0 i V is used at depth i
--
--  2. Process-name substitution (pointwise, capture-free):
--       substPNamesVal/substPNamesExp/substPNamesHandler  qs ps t
--         — replace each pname in qs with the corresponding entry in ps

namespace Choreff.Network

-- ─── Process-name helpers ─────────────────────────────────────────────────────

-- Substitute a single process name using a parallel renaming qs → ps.
def substPName (qs ps : List PName) (p : PName) : PName :=
  ps.getD (qs.findIdx (· == p)) p

-- Substitute process names in an effect.
def substPNamesEffect (qs ps : List PName) (e : Effect) : Effect :=
  ⟨e.name, e.params.map (substPName qs ps)⟩

-- Substitute process names in an effect set.
def substPNamesEffSet (qs ps : List PName) (ē : EffSet) : EffSet :=
  ē.image (substPNamesEffect qs ps)

-- Substitute process names in a network type.
def substPNamesTy (qs ps : List PName) : Ty → Ty
  | .arrow t1 ē t2 =>
      .arrow (substPNamesTy qs ps t1) (substPNamesEffSet qs ps ē) (substPNamesTy qs ps t2)
  | .bool => .bool
  | .bot    => .bot

-- ─── Shifting ────────────────────────────────────────────────────────────────
--
-- shiftVal c d v: add d to every free index ≥ c in v.
-- shiftBrs is added to the mutual block to avoid termination issues with map.

mutual
  def shiftVal (c d : Nat) : Val → Val
    | .var i       => .var (if i < c then i else i + d)
    | .lam ty body => .lam ty (shiftExp (c + 1) d body)
    | .send p      => .send p
    | .recv p      => .recv p
    | .const k     => .const k
    | .bot         => .bot

  def shiftExp (c d : Nat) : Exp → Exp
    | .val v             => .val (shiftVal c d v)
    | .app p1 p2         => .app (shiftExp c d p1) (shiftExp c d p2)
    | .ite p1 p2 p3      => .ite (shiftExp c d p1) (shiftExp c d p2) (shiftExp c d p3)
    | .select p l body   => .select p l (shiftExp c d body)
    | .offer p brs       => .offer p (shiftBrs c d brs)
    | .handle body H     => .handle (shiftExp c d body) (shiftHandler c d H)
    | .raise e P         => .raise e (shiftExp c d P)
    | .call f ps         => .call f ps
    | .fix t p brs       => .fix t p (shiftBrs (c + 1) d brs)

  -- P_eff is under 2 extra binders; P_ret is under 1 extra binder.
  def shiftHandler (c d : Nat) : Handler → Handler
    | .mk eff tx tk body_eff tr body_ret =>
        .mk eff tx tk (shiftExp (c + 2) d body_eff) tr (shiftExp (c + 1) d body_ret)

  def shiftBrs (c d : Nat) : List (BrLabel × Exp) → List (BrLabel × Exp)
    | []             => []
    | (l, b) :: rest => (l, shiftExp c d b) :: shiftBrs c d rest
end

mutual

theorem shiftVal_zero : ∀ (c : Nat) (v : Val), shiftVal c 0 v = v
  | c, .var i     => by simp [shiftVal]
  | c, .lam t b   => by
      show Val.lam t (shiftExp (c + 1) 0 b) = Val.lam t b
      exact congrArg (Val.lam t) (shiftExp_zero (c + 1) b)
  | _, .bot     => rfl
  | _, .send _ => rfl
  | _, .recv _ => rfl
  | _, .const _ => rfl

theorem shiftExp_zero : ∀ (c : Nat) (m : Exp), shiftExp c 0 m = m
  | c, .val v          => by
      show Exp.val (shiftVal c 0 v) = Exp.val v
      exact congrArg Exp.val (shiftVal_zero c v)
  | c, .app m1 m2      => by simp [shiftExp, shiftExp_zero c m1, shiftExp_zero c m2]
  | c, .ite m1 m2 m3   => by
      simp [shiftExp, shiftExp_zero c m1, shiftExp_zero c m2, shiftExp_zero c m3]
  | c, .select _ _ m => by simp [shiftExp, shiftExp_zero c m]
  | c, .offer _ m => by simp [shiftExp, shiftBrs_zero c m]
  | c, .handle body H  => by
      simp [shiftExp, shiftExp_zero c body, shiftHandler_zero c H]
  | c, .raise _ P      => by simp [shiftExp, shiftExp_zero c P]
  | _, .call _ _       => rfl
  | c, .fix t _ m       => by simp [shiftExp, shiftBrs_zero (c + 1) m]

theorem shiftHandler_zero : ∀ (c : Nat) (H : Handler), shiftHandler c 0 H = H
  | c, .mk _ _ _ be _ br => by
      simp [shiftHandler, shiftExp_zero (c + 2) be, shiftExp_zero (c + 1) br]

theorem shiftBrs_zero : ∀ (c : Nat) (brs : List (BrLabel × Exp)), shiftBrs c 0 brs = brs
  | c, [] => rfl
  | c, (l, b) :: rest => by
      simp [shiftBrs, shiftExp_zero c b, shiftBrs_zero c rest]

end

-- ─── Shift composition: shifting twice at the same cutoff adds the amounts ────

mutual

theorem shiftVal_add : ∀ (c d1 d2 : Nat) (v : Val),
    shiftVal c d1 (shiftVal c d2 v) = shiftVal c (d1 + d2) v
  | c, d1, d2, .var i => by
      simp only [shiftVal]
      congr 1
      split_ifs <;> omega
  | c, d1, d2, .lam t b => by
      show Val.lam t (shiftExp (c + 1) d1 (shiftExp (c + 1) d2 b))
         = Val.lam t (shiftExp (c + 1) (d1 + d2) b)
      exact congrArg (Val.lam t) (shiftExp_add (c + 1) d1 d2 b)
  | _, _, _, .bot     => rfl
  | _, _, _, .send _  => rfl
  | _, _, _, .recv _  => rfl
  | _, _, _, .const _ => rfl
  -- | _, _, _, .raise _ => rfl

theorem shiftExp_add : ∀ (c d1 d2 : Nat) (m : Exp),
    shiftExp c d1 (shiftExp c d2 m) = shiftExp c (d1 + d2) m
  | c, d1, d2, .val v => by
      show Exp.val (shiftVal c d1 (shiftVal c d2 v)) = Exp.val (shiftVal c (d1 + d2) v)
      exact congrArg Exp.val (shiftVal_add c d1 d2 v)
  | c, d1, d2, .app m1 m2 => by
      simp [shiftExp, shiftExp_add c d1 d2 m1, shiftExp_add c d1 d2 m2]
  | c, d1, d2, .ite m1 m2 m3 => by
      simp [shiftExp, shiftExp_add c d1 d2 m1, shiftExp_add c d1 d2 m2, shiftExp_add c d1 d2 m3]
  | c, d1, d2, .select _ _ m => by simp [shiftExp, shiftExp_add c d1 d2 m]
  | c, d1, d2, .offer _ m => by simp [shiftExp, shiftBrs_add c d1 d2 m]
  | c, d1, d2, .handle body H => by
      simp [shiftExp, shiftExp_add c d1 d2 body, shiftHandler_add c d1 d2 H]
  | c, d1, d2, .raise _ P => by simp [shiftExp, shiftExp_add c d1 d2 P]
  | _, _, _, .call _ _ => rfl
  | c, d1, d2, .fix t _ m => by simp [shiftExp, shiftBrs_add (c + 1) d1 d2 m]

theorem shiftHandler_add : ∀ (c d1 d2 : Nat) (H : Handler),
    shiftHandler c d1 (shiftHandler c d2 H) = shiftHandler c (d1 + d2) H
  | c, d1, d2, .mk _ _ _ be _ br => by
      simp [shiftHandler, shiftExp_add (c + 2) d1 d2 be, shiftExp_add (c + 1) d1 d2 br]

theorem shiftBrs_add : ∀ (c d1 d2 : Nat) (brs : List (BrLabel × Exp)),
    shiftBrs c d1 (shiftBrs c d2 brs) = shiftBrs c (d1 + d2) brs
  | c, d1, d2, [] => rfl
  | c, d1, d2, (l, b) :: rest => by
      simp [shiftBrs, shiftExp_add c d1 d2 b, shiftBrs_add c d1 d2 rest]

end

-- ─── Term-variable substitution ──────────────────────────────────────────────
--
-- substVal i v u: replace free index i in u with v.
-- v is given at depth 0; it is shifted by i when encountered at depth i.

mutual
  def substVal (i : Nat) (v : Val) : Val → Val
    | .var j =>
        if j == i then shiftVal 0 i v   -- v is lifted to the current depth
        else if j < i then .var j
        else .var (j - 1)               -- close the gap left by removing i
    | .lam ty body => .lam ty (substExp (i + 1) v body)
    | .send p      => .send p
    | .recv p      => .recv p
    | .const k     => .const k
    | .bot         => .bot

  def substExp (i : Nat) (v : Val) : Exp → Exp
    | .val u             => .val (substVal i v u)
    | .app p1 p2         => .app (substExp i v p1) (substExp i v p2)
    | .ite p1 p2 p3      => .ite (substExp i v p1) (substExp i v p2) (substExp i v p3)
    | .select p l body   => .select p l (substExp i v body)
    | .offer p brs       => .offer p (substBrs i v brs)
    | .handle body H     => .handle (substExp i v body) (substHandler i v H)
    | .raise e P         => .raise e (substExp i v P)
    | .call f ps         => .call f ps
    | .fix t p brs       => .fix t p (substBrs (i + 1) v brs)

  def substHandler (i : Nat) (v : Val) : Handler → Handler
    | .mk eff tx tk body_eff tr body_ret =>
        .mk eff tx tk (substExp (i + 2) v body_eff) tr (substExp (i + 1) v body_ret)

  def substBrs (i : Nat) (v : Val) : List (BrLabel × Exp) → List (BrLabel × Exp)
    | []             => []
    | (l, b) :: rest => (l, substExp i v b) :: substBrs i v rest
end

-- ─── Process-name substitution over terms ────────────────────────────────────

mutual
  def substPNamesVal (qs ps : List PName) : Val → Val
    | .var i       => .var i
    | .lam ty body => .lam (substPNamesTy qs ps ty) (substPNamesExp qs ps body)
    | .send p      => .send (substPName qs ps p)
    | .recv p      => .recv (substPName qs ps p)
    | .const k     => .const k
    | .bot         => .bot

  def substPNamesExp (qs ps : List PName) : Exp → Exp
    | .val v             => .val (substPNamesVal qs ps v)
    | .app p1 p2         => .app (substPNamesExp qs ps p1) (substPNamesExp qs ps p2)
    | .ite p1 p2 p3      => .ite (substPNamesExp qs ps p1) (substPNamesExp qs ps p2)
                                  (substPNamesExp qs ps p3)
    | .select p l body   => .select (substPName qs ps p) l (substPNamesExp qs ps body)
    | .offer p brs       => .offer (substPName qs ps p) (substPNamesBrs qs ps brs)
    | .handle body H     => .handle (substPNamesExp qs ps body) (substPNamesHandler qs ps H)
    | .raise e P         => .raise (substPNamesEffect qs ps e) (substPNamesExp qs ps P)
    | .call f ps'        => .call f (ps'.map (substPName qs ps))
    | .fix t p brs       => .fix (substPNamesTy qs ps t) (substPName qs ps p) (substPNamesBrs qs ps brs)

  def substPNamesHandler (qs ps : List PName) : Handler → Handler
    | .mk eff tx tk body_eff tr body_ret =>
        .mk (substPNamesEffect qs ps eff)
            (substPNamesTy qs ps tx)
            (substPNamesTy qs ps tk)
            (substPNamesExp qs ps body_eff)
            (substPNamesTy qs ps tr)
            (substPNamesExp qs ps body_ret)

  def substPNamesBrs (qs ps : List PName) : List (BrLabel × Exp) → List (BrLabel × Exp)
    | []             => []
    | (l, b) :: rest => (l, substPNamesExp qs ps b) :: substPNamesBrs qs ps rest
end

end Choreff.Network

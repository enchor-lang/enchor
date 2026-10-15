import Choreff.Network.Syntax

-- Substitution for the network language.
--
-- Two independent operations:
--
--  1. Term-variable substitution (de Bruijn):
--       shiftVal/shiftProc/shiftHandler  c d t
--         — add d to every free index ≥ c in t
--       substVal/substProc/substHandler  i v t
--         — replace index i with v in t; indices > i shift down by 1
--         — v is given at depth 0; shiftVal 0 i v is used at depth i
--
--  2. Process-name substitution (pointwise, capture-free):
--       substPNamesVal/substPNamesProc/substPNamesHandler  qs ps t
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
def substPNamesEffSet (qs ps : List PName) (ē : List Effect) : List Effect :=
  ē.map (substPNamesEffect qs ps)

-- Substitute process names in a network type.
def substPNamesTy (qs ps : List PName) : Ty → Ty
  | .arrow t1 ē t2 =>
      .arrow (substPNamesTy qs ps t1) (substPNamesEffSet qs ps ē) (substPNamesTy qs ps t2)
  | .base α => .base α
  | .bot    => .bot

-- ─── Shifting ────────────────────────────────────────────────────────────────
--
-- shiftVal c d v: add d to every free index ≥ c in v.
-- shiftBrs is added to the mutual block to avoid termination issues with map.

mutual
  def shiftVal (c d : Nat) : Val → Val
    | .var i       => .var (if i < c then i else i + d)
    | .lam ty body => .lam ty (shiftProc (c + 1) d body)
    -- fix has 2 binders (idx 0 = x, idx 1 = f), so free vars start at depth c+2
    | .fix t1 t2 body => .fix t1 t2 (shiftProc (c + 2) d body)
    | .send p      => .send p
    | .recv p      => .recv p
    | .const k     => .const k
    | .bot         => .bot
    -- | .raise e     => .raise e

  def shiftProc (c d : Nat) : Proc → Proc
    | .val v             => .val (shiftVal c d v)
    | .app p1 p2         => .app (shiftProc c d p1) (shiftProc c d p2)
    | .ite p1 p2 p3      => .ite (shiftProc c d p1) (shiftProc c d p2) (shiftProc c d p3)
    | .select p l body   => .select p l (shiftProc c d body)
    | .offer p brs       => .offer p (shiftBrs c d brs)
    | .handle body h     => .handle (shiftProc c d body) (shiftHandler c d h)
    | .raise e P         => .raise e (shiftProc c d P)
    | .call f ps         => .call f ps
    | .mu t P            => .mu t (shiftProc (c + 2) d P)

  -- P_eff is under 2 extra binders; P_ret is under 1 extra binder.
  def shiftHandler (c d : Nat) : Handler → Handler
    | .mk eff tx tk body_eff tr body_ret =>
        .mk eff tx tk (shiftProc (c + 2) d body_eff) tr (shiftProc (c + 1) d body_ret)

  def shiftBrs (c d : Nat) : List (BrLabel × Proc) → List (BrLabel × Proc)
    | []             => []
    | (l, b) :: rest => (l, shiftProc c d b) :: shiftBrs c d rest
end

mutual

theorem shiftVal_zero : ∀ (c : Nat) (v : Val), shiftVal c 0 v = v
  | c, .var i     => by simp [shiftVal]
  | c, .lam t b   => by
      show Val.lam t (shiftProc (c + 1) 0 b) = Val.lam t b
      exact congrArg (Val.lam t) (shiftProc_zero (c + 1) b)
  | c, .fix t1 t2 b   => by
      show Val.fix t1 t2 (shiftProc (c + 2) 0 b) = Val.fix t1 t2 b
      exact congrArg (Val.fix t1 t2) (shiftProc_zero (c + 2) b)
  | _, .bot     => rfl
  | _, .send _ => rfl
  | _, .recv _ => rfl
  | _, .const _ => rfl
  -- | _, .raise _   => rfl

theorem shiftProc_zero : ∀ (c : Nat) (m : Proc), shiftProc c 0 m = m
  | c, .val v          => by
      show Proc.val (shiftVal c 0 v) = Proc.val v
      exact congrArg Proc.val (shiftVal_zero c v)
  | c, .app m1 m2      => by simp [shiftProc, shiftProc_zero c m1, shiftProc_zero c m2]
  | c, .ite m1 m2 m3   => by
      simp [shiftProc, shiftProc_zero c m1, shiftProc_zero c m2, shiftProc_zero c m3]
  | c, .select _ _ m => by simp [shiftProc, shiftProc_zero c m]
  | c, .offer _ m => by simp [shiftProc, shiftBrs_zero c m]
  | c, .handle body h  => by
      simp [shiftProc, shiftProc_zero c body, shiftHandler_zero c h]
  | c, .raise _ P      => by simp [shiftProc, shiftProc_zero c P]
  | _, .call _ _       => rfl
  | c, .mu t P         => by simp [shiftProc, shiftProc_zero (c + 2) P]

theorem shiftHandler_zero : ∀ (c : Nat) (h : Handler), shiftHandler c 0 h = h
  | c, .mk _ _ _ be _ br => by
      simp [shiftHandler, shiftProc_zero (c + 2) be, shiftProc_zero (c + 1) br]

theorem shiftBrs_zero : ∀ (c : Nat) (brs : List (BrLabel × Proc)), shiftBrs c 0 brs = brs
  | c, [] => rfl
  | c, (l, b) :: rest => by
      simp [shiftBrs, shiftProc_zero c b, shiftBrs_zero c rest]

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
      show Val.lam t (shiftProc (c + 1) d1 (shiftProc (c + 1) d2 b))
         = Val.lam t (shiftProc (c + 1) (d1 + d2) b)
      exact congrArg (Val.lam t) (shiftProc_add (c + 1) d1 d2 b)
  | c, d1, d2, .fix t1 t2 b => by
      show Val.fix t1 t2 (shiftProc (c + 2) d1 (shiftProc (c + 2) d2 b))
         = Val.fix t1 t2 (shiftProc (c + 2) (d1 + d2) b)
      exact congrArg (Val.fix t1 t2) (shiftProc_add (c + 2) d1 d2 b)
  | _, _, _, .bot     => rfl
  | _, _, _, .send _  => rfl
  | _, _, _, .recv _  => rfl
  | _, _, _, .const _ => rfl
  -- | _, _, _, .raise _ => rfl

theorem shiftProc_add : ∀ (c d1 d2 : Nat) (m : Proc),
    shiftProc c d1 (shiftProc c d2 m) = shiftProc c (d1 + d2) m
  | c, d1, d2, .val v => by
      show Proc.val (shiftVal c d1 (shiftVal c d2 v)) = Proc.val (shiftVal c (d1 + d2) v)
      exact congrArg Proc.val (shiftVal_add c d1 d2 v)
  | c, d1, d2, .app m1 m2 => by
      simp [shiftProc, shiftProc_add c d1 d2 m1, shiftProc_add c d1 d2 m2]
  | c, d1, d2, .ite m1 m2 m3 => by
      simp [shiftProc, shiftProc_add c d1 d2 m1, shiftProc_add c d1 d2 m2, shiftProc_add c d1 d2 m3]
  | c, d1, d2, .select _ _ m => by simp [shiftProc, shiftProc_add c d1 d2 m]
  | c, d1, d2, .offer _ m => by simp [shiftProc, shiftBrs_add c d1 d2 m]
  | c, d1, d2, .handle body h => by
      simp [shiftProc, shiftProc_add c d1 d2 body, shiftHandler_add c d1 d2 h]
  | c, d1, d2, .raise _ P => by simp [shiftProc, shiftProc_add c d1 d2 P]
  | _, _, _, .call _ _ => rfl
  | c, d1, d2, .mu t P => by simp [shiftProc, shiftProc_add (c + 2) d1 d2 P]

theorem shiftHandler_add : ∀ (c d1 d2 : Nat) (h : Handler),
    shiftHandler c d1 (shiftHandler c d2 h) = shiftHandler c (d1 + d2) h
  | c, d1, d2, .mk _ _ _ be _ br => by
      simp [shiftHandler, shiftProc_add (c + 2) d1 d2 be, shiftProc_add (c + 1) d1 d2 br]

theorem shiftBrs_add : ∀ (c d1 d2 : Nat) (brs : List (BrLabel × Proc)),
    shiftBrs c d1 (shiftBrs c d2 brs) = shiftBrs c (d1 + d2) brs
  | c, d1, d2, [] => rfl
  | c, d1, d2, (l, b) :: rest => by
      simp [shiftBrs, shiftProc_add c d1 d2 b, shiftBrs_add c d1 d2 rest]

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
    | .lam ty body => .lam ty (substProc (i + 1) v body)
    -- fix has 2 binders (idx 0 = x, idx 1 = f), so the outer index shifts by 2
    | .fix t1 t2 body => .fix t1 t2 (substProc (i + 2) v body)
    | .send p      => .send p
    | .recv p      => .recv p
    | .const k     => .const k
    | .bot         => .bot
    -- | .raise e     => .raise e

  def substProc (i : Nat) (v : Val) : Proc → Proc
    | .val u             => .val (substVal i v u)
    | .app p1 p2         => .app (substProc i v p1) (substProc i v p2)
    | .ite p1 p2 p3      => .ite (substProc i v p1) (substProc i v p2) (substProc i v p3)
    | .select p l body   => .select p l (substProc i v body)
    | .offer p brs       => .offer p (substBrs i v brs)
    | .handle body h     => .handle (substProc i v body) (substHandler i v h)
    | .raise e P         => .raise e (substProc i v P)
    | .call f ps         => .call f ps
    | .mu t P            => .mu t (substProc (i + 2) v P)

  def substHandler (i : Nat) (v : Val) : Handler → Handler
    | .mk eff tx tk body_eff tr body_ret =>
        .mk eff tx tk (substProc (i + 2) v body_eff) tr (substProc (i + 1) v body_ret)

  def substBrs (i : Nat) (v : Val) : List (BrLabel × Proc) → List (BrLabel × Proc)
    | []             => []
    | (l, b) :: rest => (l, substProc i v b) :: substBrs i v rest
end

-- ─── Process-name substitution over terms ────────────────────────────────────

mutual
  def substPNamesVal (qs ps : List PName) : Val → Val
    | .var i       => .var i
    | .lam ty body => .lam (substPNamesTy qs ps ty) (substPNamesProc qs ps body)
    | .fix t1 t2 body => .fix (substPNamesTy qs ps t1) (substPNamesTy qs ps t2) (substPNamesProc qs ps body)
    | .send p      => .send (substPName qs ps p)
    | .recv p      => .recv (substPName qs ps p)
    | .const k     => .const k
    | .bot         => .bot
    -- | .raise e     => .raise (substPNamesEffect qs ps e)

  def substPNamesProc (qs ps : List PName) : Proc → Proc
    | .val v             => .val (substPNamesVal qs ps v)
    | .app p1 p2         => .app (substPNamesProc qs ps p1) (substPNamesProc qs ps p2)
    | .ite p1 p2 p3      => .ite (substPNamesProc qs ps p1) (substPNamesProc qs ps p2)
                                  (substPNamesProc qs ps p3)
    | .select p l body   => .select (substPName qs ps p) l (substPNamesProc qs ps body)
    | .offer p brs       => .offer (substPName qs ps p) (substPNamesBrs qs ps brs)
    | .handle body h     => .handle (substPNamesProc qs ps body) (substPNamesHandler qs ps h)
    | .raise e P         => .raise (substPNamesEffect qs ps e) (substPNamesProc qs ps P)
    | .call f ps'        => .call f (ps'.map (substPName qs ps))
    | .mu t P            => .mu (substPNamesTy qs ps t) (substPNamesProc qs ps P)

  def substPNamesHandler (qs ps : List PName) : Handler → Handler
    | .mk eff tx tk body_eff tr body_ret =>
        .mk (substPNamesEffect qs ps eff)
            (substPNamesTy qs ps tx)
            (substPNamesTy qs ps tk)
            (substPNamesProc qs ps body_eff)
            (substPNamesTy qs ps tr)
            (substPNamesProc qs ps body_ret)

  def substPNamesBrs (qs ps : List PName) : List (BrLabel × Proc) → List (BrLabel × Proc)
    | []             => []
    | (l, b) :: rest => (l, substPNamesProc qs ps b) :: substPNamesBrs qs ps rest
end

end Choreff.Network

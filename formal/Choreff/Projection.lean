import Choreff.Choreo.Semantics
import Choreff.Network.Subst

-- Endpoint Projection (EPP) for Choreff.
-- Reference: §3 (Projection) of choreo-par.lyx.
--
-- projChoreo Γ p M  projects choreography M for role p, returning
-- Option Network.Proc where none = merge failure (projection undefined).
--
-- Γ : List Choreo.Ty — choreographic type context (de Bruijn; head = type of index 0).
--   Required to resolve variable projections: ⟦#i⟧_p depends on Γ[i].

namespace Choreff

open Choreo (pnTy pnEff pnChoreo pnVal pnCHandler)

-- ─── Merge (partial) ─────────────────────────────────────────────────────────
--
-- P ⊔ Q is defined only when:
--   * P = ⊥  and  Q = ⊥, or
--   * P = &_p {lᵢ:Pᵢ}_{i∈I}  and  Q = &_p {lⱼ:Pⱼ}_{j∈J}
--     with the same sender p and disjoint label sets I ∩ J = ∅.
-- Undefined (none) in all other cases.

private def labelsDisjoint (bs1 bs2 : List (BrLabel × Network.Proc)) : Bool :=
  (bs1.map Prod.fst).all fun l => !(bs2.map Prod.fst).contains l

def mergeProc : Network.Proc → Network.Proc → Option Network.Proc
  | .val .bot,    .val .bot    => some (.val .bot)
  | .offer p bs1, .offer q bs2 =>
      if p == q && labelsDisjoint bs1 bs2 then some (.offer p (bs1 ++ bs2))
      else none
  | _, _ => none

-- ─── Effect projection ───────────────────────────────────────────────────────
--
-- ⟦F(p₁,...,pₙ)⟧_{pᵢ} = F_i(p₁,...,p_{i-1},p_{i+1},...,pₙ)
-- Returns none if p ∉ F.params.
-- The subscript i in the projected name encodes the position of p in the param list.

-- Effect is Choreff.Effect (shared between Choreo and Network via Common.lean).
def projEffect (eff : Effect) (p : PName) : Option Effect :=
  match eff.params.findIdx? (· == p) with
  | none   => none
  | some i => some { name := eff.name ++ "_" ++ toString i, params := eff.params.eraseIdx i }

-- ⟦ε⟧_p = ε
-- ⟦F(p̄) :: ē⟧_p = ⟦F(p̄)⟧_p :: ⟦ē⟧_p   if p ∈ p̄
--                = ⟦ē⟧_p                  otherwise

def projEffRow (ē : List Effect) (p : PName) : List Effect :=
  ē.foldl (fun acc eff =>
    match projEffect eff p with
    | some e => acc ++ [e]
    | none   => acc) []

-- ─── Type projection ─────────────────────────────────────────────────────────
--
-- ⟦T₁ →_p̄^ē T₂⟧_p = ⟦T₁⟧_p →^{⟦ē⟧_p} ⟦T₂⟧_p
--                    if p ∈ pn(T₁) ∪ pn(T₂) ∪ pn(ē) ∪ p̄
--                  = ⊥  otherwise
-- ⟦α@q⟧_p = α  if p = q
--          = ⊥  otherwise

def projTy : Choreo.Ty → PName → Network.Ty
  | .arrow T1 ps ē T2, p =>
      if p ∈ ps ∨ p ∈ pnTy T1 ∨ p ∈ pnTy T2 ∨ ē.any (fun e => p ∈ e.params) then
        .arrow (projTy T1 p) (projEffRow ē p) (projTy T2 p)
      else .bot
  | .baseat α q, p =>
      if p == q then .base α else .bot

-- ─── Main projection (mutually recursive) ────────────────────────────────────
--
-- The four mutually recursive functions share the context Γ and target role p.
--
-- projHandlerInScope: used when p ∈ h.eff.params (p handles the effect).
--   Returns the projected Network.Handler.
--
-- projHandlerOutOfScope: used when p ∉ h.eff.params but p ∈ pn(H).
--   Returns the "fix k. λy. ⟦M₁⟧_p ⊔ ⟦M₂⟧_p" process (applied to ⊥ at call site).
--
-- de Bruijn layout in CHandler bodies (see Choreo.Syntax):
--   effBody: index 0 = k (contVarTy), index 1 = x (effVarTy)
--   retBody: index 0 = y (retVarTy)

-- Termination note: the recursion is structural on the choreography term. A combined
-- sizeOf measure over Val / Choreo / CHandler drives the mutual termination proof.
-- The handler functions use direct pattern matching on CHandler so that effBody / retBody
-- are visible as syntactic subterms (accessor calls would defeat the size check).

mutual

  -- ─── Value projection ─────────────────────────────────────────────────────

  def projVal (Γ : List Choreo.Ty) (p : PName) : Choreo.Val → Option Network.Val

    -- ⟦#i⟧_p = #i  if p ∈ pn(Γ[i])
    --          ⊥   otherwise
    | .var i =>
        some (match Γ[i]? with
          | some ty => if p ∈ pnTy ty then .var i else .bot
          | none    => .bot)   -- out-of-scope index; ill-typed

    -- ⟦λx:T. M⟧_p = λx:⟦T⟧_p. ⟦M⟧_p   if p ∈ pn(T) ∪ pn(M)
    --             = ⊥                   otherwise
    | .lam T body =>
        projChoreo (T :: Γ) p body >>= fun bodyP =>
        if p ∈ pnTy T ∨ p ∈ pnChoreo (T :: Γ) body then
          some (.lam (projTy T p) bodyP)
        else
          some .bot

    -- ⟦com_{q,r}⟧_p = send_r  if p = q
    --               = recv_q  if p = r
    --               = ⊥       otherwise
    | .com q r =>
        some (if p == q then .send r else if p == r then .recv q else .bot)

    -- ⟦c@q⟧_p = c  if p = q
    --          = ⊥  otherwise
    | .const c q =>
        some (if p == q then .const c else .bot)

    -- ⟦raise_{F(p̄)}⟧_p = raise_{⟦F(p̄)⟧_p}  if p ∈ p̄
    --                   = ⊥                   otherwise
    | .raise eff =>
        some (match projEffect eff p with
          | some e => .raise e
          | none   => .bot)

  -- ─── Choreography projection ──────────────────────────────────────────────

  def projChoreo (Γ : List Choreo.Ty) (p : PName) : Choreo.Choreo → Option Network.Proc

    | .val v => projVal Γ p v >>= fun vP => some (.val vP)

    -- ⟦M₁ M₂⟧_p = ⟦M₁⟧_p ⟦M₂⟧_p  if p ∈ pn(M₁) ∪ pn(M₂)
    --           = ⊥                otherwise
    | .app M1 M2 =>
        projChoreo Γ p M1 >>= fun P1 =>
        projChoreo Γ p M2 >>= fun P2 =>
        if p ∈ pnChoreo Γ M1 ∨ p ∈ pnChoreo Γ M2 then some (.app P1 P2)
        else some (.val .bot)

    -- ⟦let x:T = M₁ in M₂⟧_p
    --   = (λx:⟦T⟧_p. ⟦M₂⟧_p) ⟦M₁⟧_p  if p ∈ pn(T) ∪ pn(M₂)
    --   = ⟦M₂⟧_p                       otherwise
    | .letIn T M1 M2 =>
        projChoreo (T :: Γ) p M2 >>= fun P2 =>
        if p ∈ pnTy T ∨ p ∈ pnChoreo (T :: Γ) M1 then
          projChoreo Γ p M1 >>= fun P1 =>
          some (.app (.val (.lam (projTy T p) P2)) P1)
        else
          -- TODO: shift the indices to account for the binder that is projected away.
          -- Maybe it is better to substitute a dummy value, since all occurences of the binders are projected away?
          some P2

    -- ⟦if q.M then M₁ else M₂⟧_p
    --   = if ⟦M⟧_p then ⟦M₁⟧_p else ⟦M₂⟧_p   if p = q  [M : Bool@p]
    --   = (λx:⊥. ⟦M₁⟧_p ⊔ ⟦M₂⟧_p) ⟦M⟧_p      elif p ∈ pn(M)
    --   = ⟦M₁⟧_p ⊔ ⟦M₂⟧_p                     otherwise
    | .ite q M M1 M2 =>
        projChoreo Γ p M  >>= fun PM  =>
        projChoreo Γ p M1 >>= fun PM1 =>
        projChoreo Γ p M2 >>= fun PM2 =>
          if p == q then
            some (.ite PM PM1 PM2)
          else if p ∈ pnChoreo Γ M then
            mergeProc PM1 PM2 >>= fun merged =>
            some (.app (.val (.lam .bot merged)) PM)
          else
            mergeProc PM1 PM2

    -- ⟦select_{q,r} l M⟧_p
    --   = ⊕_r l ⟦M⟧_p         if p = q  [p sends the selection to r]
    --   = &_q {l: ⟦M⟧_p}       if p = r  [p receives the selection from q]
    --   = ⟦M⟧_p                otherwise  [p is an observer; passes through]
    | .select q r l M =>
        projChoreo Γ p M >>= fun PM =>
        if p == q then some (.select r l PM)
        else if p == r then some (.offer q [(l, PM)])
        else some PM

    -- ⟦handle_p̄ M with H⟧_p   where p̄ = h.eff.params
    --   = handle_p̄ ⟦M⟧_p with ⟦H⟧_p_in   if p ∈ p̄        [p handles the effect]
    --   = ⟦M⟧_p                            elif p ∈ pn(M)   [p participates in body only]
    --   = ⟦H⟧_p_out ⊥                      elif p ∈ pn(H)   [p is in handler but not body]
    --   = ⊥                                otherwise
    | .handle M h =>
        let ps := h.eff.params
        projChoreo Γ p M >>= fun PM =>
        if p ∈ ps then
          projHandlerInScope Γ p h >>= fun nh =>
          some (.handle ps PM nh)
        else if p ∈ pnCHandler Γ h then
          projHandlerOutOfScope Γ p h >>= fun fixProc =>
          some (.app fixProc PM)
        else
          some PM

    -- ⟦f(p₁,...,pₙ)⟧_{pᵢ} = f_i(p₁,...,p_{i-1},p_{i+1},...,pₙ)
    --                      = ⊥  if p ∉ {p₁,...,pₙ}
    | .call f ps =>
        match ps.findIdx? (· == p) with
        | some i => some (.call (f ++ "_" ++ toString i) (ps.eraseIdx i))
        | none   => some (.val .bot)

  -- ─── In-scope handler projection (p ∈ h.eff.params) ─────────────────────
  --
  -- ⟦H⟧_p_in = { ⟦F(p̄)⟧_p ↦ λ(x:⟦T₁⟧_p, k:⟦T_k⟧_p). ⟦M₁⟧_p,
  --               return ↦ λy:⟦T₂⟧_p. ⟦M₂⟧_p }
  --
  -- Γ context for effBody: (contVarTy :: effVarTy :: Γ)
  --   index 0 = k : contVarTy,  index 1 = x : effVarTy
  -- Γ context for retBody: (retVarTy :: Γ)
  --   index 0 = y : retVarTy

  def projHandlerInScope (Γ : List Choreo.Ty) (p : PName) :
      Choreo.CHandler → Option Network.Handler
    | .mk eff effVarTy contVarTy effBody retVarTy retBody =>
        match projEffect eff p with
        | none      => none   -- p ∉ eff.params; caller should use projHandlerOutOfScope
        | some eff' =>
            projChoreo (contVarTy :: effVarTy :: Γ) p effBody >>= fun bodyEff =>
            projChoreo (retVarTy :: Γ) p retBody >>= fun bodyRet =>
            some (.mk eff'
                    (projTy effVarTy  p)
                    (projTy contVarTy p)
                    bodyEff
                    (projTy retVarTy  p)
                    bodyRet)

  -- ─── Out-of-scope handler projection (p ∉ h.eff.params, p ∈ pn(H)) ──────
  --
  -- ⟦H⟧_p_out = μ f : ⟦Tₖ⟧_p. λ y : ⊥.
  --               (λ k : ⟦Tₖ⟧_p. ⟦M₁⟧_p ⊔ ⟦M₂⟧_p) (λ z : ⊥. f ⊥)
  --
  -- Represented as  Val.fix .bot body  (Val.fix binders: idx 0 = y, idx 1 = f).
  --
  -- ── de Bruijn accounting ───────────────────────────────────────────────
  --
  -- bodyEff = projChoreo (contVarTy :: effVarTy :: Γ):  k=0,  x=1,  Γ=2+
  -- bodyRet = projChoreo (retVarTy :: Γ):               y=0,  Γ=1+
  --
  -- Target context inside (λ k. ⟦M₁⟧ ⊔ ⟦M₂⟧) at body-of-fix depth:
  --   k=0,  y=1,  f=2,  Γ=3+
  --
  -- bodyEff': shiftProc 2 1 bodyEff
  --   Moves Γ (2+) → (3+); k (0) and x (1) are unchanged.
  --   Without this, bodyEff's Γ[0] at idx 2 would alias f at idx 2 — capture.
  --
  -- bodyRet': shiftProc 0 1 (shiftProc 1 1 bodyRet)
  --   shiftProc 1 1: Γ (1+) → (2+), y stays at 0.
  --   shiftProc 0 1: y (0) → 1,  Γ (2+) → (3+).
  --
  -- lamZ = λ z : ⊥. f ⊥
  --   At body-of-fix depth f is at idx 1; inside the extra λ z binder f shifts to idx 2.
  --   So  f ⊥  is represented as  .app (.val (.var 2)) (.val .bot)  in the lam body.

  def projHandlerOutOfScope (Γ : List Choreo.Ty) (p : PName) :
      Choreo.CHandler → Option Network.Proc
    | .mk _ effVarTy contVarTy effBody retVarTy retBody =>
        projChoreo (contVarTy :: effVarTy :: Γ) p effBody >>= fun bodyEff =>
        projChoreo (retVarTy :: Γ) p retBody >>= fun bodyRet =>
        let Tk       := projTy contVarTy p
        let bodyEff' := Network.shiftProc 2 1 bodyEff
        let bodyRet' := Network.shiftProc 0 1 (Network.shiftProc 1 1 bodyRet)
        mergeProc bodyEff' bodyRet' >>= fun mergedInsideLamK =>
        let lamK := Network.Proc.val (.lam Tk mergedInsideLamK)
        let lamZ := Network.Proc.val (.lam .bot (.app (.val (.var 2)) (.val .bot)))
        some (.val (.fix .bot (.app lamK lamZ)))

end

end Choreff

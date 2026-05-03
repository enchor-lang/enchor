import Choreff.Choreo.Semantics
import Choreff.Network.Subst

-- Endpoint Projection (EPP) for Choreff.
-- Reference: §3 (Projection) of choreo-par.lyx.
--
-- EPP is defined as a family of inductive relations parameterised by the global
-- effect/process signatures F D. Every ProjVal/ProjChoreo constructor carries a
-- TypedC hypothesis, so typing is available by case-analysis on a projection
-- derivation without needing a separate hypothesis in each theorem.
--
-- ite_owner uses the projection role p directly as the owner in the term
-- (.ite p M M1 M2), deriving ownership from the TypedC.ite typing rule
-- (which requires M : Bool@p). The separate q and hp : p = q are gone.

namespace Choreff

open Choreo (pnTy pnEff pnChoreo pnVal pnCHandler TypedC PCtx)

-- ─── Merge (partial) ─────────────────────────────────────────────────────────

private def labelsDisjoint (bs1 bs2 : List (BrLabel × Network.Proc)) : Bool :=
  (bs1.map Prod.fst).all fun l => !(bs2.map Prod.fst).contains l

def mergeProc : Network.Proc → Network.Proc → Option Network.Proc
  | .val .bot,    .val .bot    => some (.val .bot)
  | .offer p bs1, .offer q bs2 =>
      if p == q && labelsDisjoint bs1 bs2 then some (.offer p (bs1 ++ bs2))
      else none
  | _, _ => none

-- ─── Effect projection ───────────────────────────────────────────────────────

def projEffect (eff : Effect) (p : PName) : Option Effect :=
  match eff.params.findIdx? (· == p) with
  | none   => none
  | some i => some { name := eff.name ++ "_" ++ toString i, params := eff.params.eraseIdx i }

def projEffRow (ē : List Effect) (p : PName) : List Effect :=
  ē.foldl (fun acc eff =>
    match projEffect eff p with
    | some e => acc ++ [e]
    | none   => acc) []

-- ─── Type projection ─────────────────────────────────────────────────────────

def projTy : Choreo.Ty → PName → Network.Ty
  | .arrow T1 ps ē T2, p =>
      if p ∈ ps ∨ p ∈ pnTy T1 ∨ p ∈ pnTy T2 ∨ ē.any (fun e => p ∈ e.params) then
        .arrow (projTy T1 p) (projEffRow ē p) (projTy T2 p)
      else .bot
  | .baseat α q, p =>
      if p == q then .base α else .bot

-- ─── Main projection (mutually inductive relations) ──────────────────────────
--
-- F D are parameters (fixed global context; never vary across mutual refs).
-- Γ p are indices (vary: lam/letIn/handler extend Γ).
-- Each ProjVal/ProjChoreo constructor carries:
--   (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
--   (hTyped : TypedC F D Θ Γ <expr> ty el)

mutual

-- ─── Value projection ─────────────────────────────────────────────────────────

inductive ProjVal (F : List Choreo.CEffSig) (D : List Choreo.CProcDef) :
    List Choreo.Ty → PName → Choreo.Val → Network.Val → Prop where

  | var_in (Γ : List Choreo.Ty) (p : PName) (i : Nat) (ty : Choreo.Ty)
      (Θ : PCtx) (el : List Effect)
      (hTyped : TypedC F D Θ Γ (.val (.var i)) ty el)
      (hty : Γ[i]? = some ty) (hp : p ∈ pnTy ty) :
      ProjVal F D Γ p (.var i) (.var i)

  | var_bot (Γ : List Choreo.Ty) (p : PName) (i : Nat)
      (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (hTyped : TypedC F D Θ Γ (.val (.var i)) ty el)
      (h : ∀ ty', Γ[i]? = some ty' → p ∉ pnTy ty') :
      ProjVal F D Γ p (.var i) .bot

  | lam_in (Γ : List Choreo.Ty) (p : PName)
      (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (T : Choreo.Ty) (body : Choreo.Choreo) (bodyP : Network.Proc)
      (hTyped : TypedC F D Θ Γ (.val (.lam T body)) ty el)
      (hp : p ∈ pnTy T ∨ p ∈ pnChoreo (T :: Γ) body)
      (hb : ProjChoreo F D (T :: Γ) p body bodyP) :
      ProjVal F D Γ p (.lam T body) (.lam (projTy T p) bodyP)

  | lam_bot (Γ : List Choreo.Ty) (p : PName)
      (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (T : Choreo.Ty) (body : Choreo.Choreo) (bodyP : Network.Proc)
      (hTyped : TypedC F D Θ Γ (.val (.lam T body)) ty el)
      (hp : ¬(p ∈ pnTy T ∨ p ∈ pnChoreo (T :: Γ) body))
      (hb : ProjChoreo F D (T :: Γ) p body bodyP) :
      ProjVal F D Γ p (.lam T body) .bot

  | com_send (Γ : List Choreo.Ty) (p q r : PName)
      (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (hTyped : TypedC F D Θ Γ (.val (.com q r)) ty el)
      (h : p = q) :
      ProjVal F D Γ p (.com q r) (.send r)

  | com_recv (Γ : List Choreo.Ty) (p q r : PName)
      (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (hTyped : TypedC F D Θ Γ (.val (.com q r)) ty el)
      (h : p = r) :
      ProjVal F D Γ p (.com q r) (.recv q)

  | com_bot (Γ : List Choreo.Ty) (p q r : PName)
      (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (hTyped : TypedC F D Θ Γ (.val (.com q r)) ty el)
      (hq : p ≠ q) (hr : p ≠ r) :
      ProjVal F D Γ p (.com q r) .bot

  | const_in (Γ : List Choreo.Ty) (p q : PName) (c : Const)
      (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (hTyped : TypedC F D Θ Γ (.val (.const c q)) ty el)
      (h : p = q) :
      ProjVal F D Γ p (.const c q) (.const c)

  | const_bot (Γ : List Choreo.Ty) (p q : PName) (c : Const)
      (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (hTyped : TypedC F D Θ Γ (.val (.const c q)) ty el)
      (h : p ≠ q) :
      ProjVal F D Γ p (.const c q) .bot

  | raise_in (Γ : List Choreo.Ty) (p : PName) (eff e : Effect)
      (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (hTyped : TypedC F D Θ Γ (.val (.raise eff)) ty el)
      (h : projEffect eff p = some e) :
      ProjVal F D Γ p (.raise eff) (.raise e)

  | raise_bot (Γ : List Choreo.Ty) (p : PName) (eff : Effect)
      (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (hTyped : TypedC F D Θ Γ (.val (.raise eff)) ty el)
      (h : projEffect eff p = none) :
      ProjVal F D Γ p (.raise eff) .bot

-- ─── Choreography projection ──────────────────────────────────────────────────

inductive ProjChoreo (F : List Choreo.CEffSig) (D : List Choreo.CProcDef) :
    List Choreo.Ty → PName → Choreo.Choreo → Network.Proc → Prop where

  | val (Γ : List Choreo.Ty) (p : PName) (v : Choreo.Val) (vP : Network.Val)
      (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (hTyped : TypedC F D Θ Γ (.val v) ty el)
      (hv : ProjVal F D Γ p v vP) :
      ProjChoreo F D Γ p (.val v) (.val vP)

  | app_in (Γ : List Choreo.Ty) (p : PName)
      (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (M1 M2 : Choreo.Choreo) (P1 P2 : Network.Proc)
      (hTyped : TypedC F D Θ Γ (.app M1 M2) ty el)
      (hp : p ∈ pnChoreo Γ M1 ∨ p ∈ pnChoreo Γ M2)
      (h1 : ProjChoreo F D Γ p M1 P1) (h2 : ProjChoreo F D Γ p M2 P2) :
      ProjChoreo F D Γ p (.app M1 M2) (.app P1 P2)

  | app_bot (Γ : List Choreo.Ty) (p : PName)
      (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (M1 M2 : Choreo.Choreo) (P1 P2 : Network.Proc)
      (hTyped : TypedC F D Θ Γ (.app M1 M2) ty el)
      (hp : ¬(p ∈ pnChoreo Γ M1 ∨ p ∈ pnChoreo Γ M2))
      (h1 : ProjChoreo F D Γ p M1 P1) (h2 : ProjChoreo F D Γ p M2 P2) :
      ProjChoreo F D Γ p (.app M1 M2) (.val .bot)

  | letIn_in (Γ : List Choreo.Ty) (p : PName)
      (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (T : Choreo.Ty) (M1 M2 : Choreo.Choreo) (P1 P2 : Network.Proc)
      (hTyped : TypedC F D Θ Γ (.letIn T M1 M2) ty el)
      (hp : p ∈ pnTy T ∨ p ∈ pnChoreo (T :: Γ) M1)
      (h1 : ProjChoreo F D Γ p M1 P1) (h2 : ProjChoreo F D (T :: Γ) p M2 P2) :
      ProjChoreo F D Γ p (.letIn T M1 M2) (.app (.val (.lam (projTy T p) P2)) P1)

  -- TODO: shift indices in P2 to account for the projected-away binder.
  | letIn_obs (Γ : List Choreo.Ty) (p : PName)
      (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (T : Choreo.Ty) (M1 M2 : Choreo.Choreo) (P2 : Network.Proc)
      (hTyped : TypedC F D Θ Γ (.letIn T M1 M2) ty el)
      (hp : ¬(p ∈ pnTy T ∨ p ∈ pnChoreo (T :: Γ) M1))
      (h2 : ProjChoreo F D (T :: Γ) p M2 P2) :
      ProjChoreo F D Γ p (.letIn T M1 M2) P2

  -- Owner case: p is the owner, so the term is (.ite p M M1 M2).
  -- TypedC.ite requires M : Bool@p, confirming p is the owner.
  | ite_owner (Γ : List Choreo.Ty) (p : PName)
      (Θ : PCtx) (ty tM : Choreo.Ty) (el : List Effect)
      (M M1 M2 : Choreo.Choreo) (PM PM1 PM2 : Network.Proc)
      (hp : p ∈ pnTy tM)
      (hTyped : TypedC F D Θ Γ (.ite M M1 M2) ty el)
      (hTypedM : TypedC F D Θ Γ M tM el)
      (hM  : ProjChoreo F D Γ p M PM)
      (hM1 : ProjChoreo F D Γ p M1 PM1)
      (hM2 : ProjChoreo F D Γ p M2 PM2) :
      ProjChoreo F D Γ p (.ite M M1 M2) (.ite PM PM1 PM2)

  -- Observer cases: p is not the owner but is involved in the condition M.
  | ite_obs_in (Γ : List Choreo.Ty) (p : PName)
      (Θ : PCtx) (ty tM : Choreo.Ty) (el : List Effect)
      (M M1 M2 : Choreo.Choreo) (PM PM1 PM2 merged : Network.Proc)
      (hp: p ∉ pnTy tM) (hpM : p ∈ pnChoreo Γ M)
      (hTyped  : TypedC F D Θ Γ (.ite M M1 M2) ty el)
      (hTypedM : TypedC F D Θ Γ M tM el)
      (hM      : ProjChoreo F D Γ p M PM)
      (hM1     : ProjChoreo F D Γ p M1 PM1)
      (hM2     : ProjChoreo F D Γ p M2 PM2)
      (hMerge  : mergeProc PM1 PM2 = some merged) :
      ProjChoreo F D Γ p (.ite M M1 M2) (.app (.val (.lam .bot merged)) PM)

  | ite_obs_out (Γ : List Choreo.Ty) (p : PName)
      (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (M M1 M2 : Choreo.Choreo) (PM PM1 PM2 merged : Network.Proc)
      (hpM : p ∉ pnChoreo Γ M)
      (hTyped  : TypedC F D Θ Γ (.ite M M1 M2) ty el)
      (hM      : ProjChoreo F D Γ p M PM)
      (hM1     : ProjChoreo F D Γ p M1 PM1)
      (hM2     : ProjChoreo F D Γ p M2 PM2)
      (hMerge  : mergeProc PM1 PM2 = some merged) :
      ProjChoreo F D Γ p (.ite M M1 M2) merged

  | select_sender (Γ : List Choreo.Ty) (p q r : PName)
      (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (l : BrLabel) (M : Choreo.Choreo) (PM : Network.Proc)
      (hTyped : TypedC F D Θ Γ (.select q r l M) ty el)
      (hp : p = q) (hM : ProjChoreo F D Γ p M PM) :
      ProjChoreo F D Γ p (.select q r l M) (.select r l PM)

  | select_receiver (Γ : List Choreo.Ty) (p q r : PName)
      (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (l : BrLabel) (M : Choreo.Choreo) (PM : Network.Proc)
      (hTyped : TypedC F D Θ Γ (.select q r l M) ty el)
      (hp : p = r) (hM : ProjChoreo F D Γ p M PM) :
      ProjChoreo F D Γ p (.select q r l M) (.offer q [(l, PM)])

  | select_obs (Γ : List Choreo.Ty) (p q r : PName)
      (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (l : BrLabel) (M : Choreo.Choreo) (PM : Network.Proc)
      (hTyped : TypedC F D Θ Γ (.select q r l M) ty el)
      (hpq : p ≠ q) (hpr : p ≠ r) (hM : ProjChoreo F D Γ p M PM) :
      ProjChoreo F D Γ p (.select q r l M) PM

  | handle_in (Γ : List Choreo.Ty) (p : PName)
      (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (M : Choreo.Choreo) (h : Choreo.CHandler)
      (PM : Network.Proc) (nh : Network.Handler)
      (hTyped : TypedC F D Θ Γ (.handle M h) ty el)
      (hps : p ∈ h.eff.params)
      (hM  : ProjChoreo F D Γ p M PM)
      (hh  : ProjHandlerInScope F D Γ p h nh) :
      ProjChoreo F D Γ p (.handle M h) (.handle h.eff.params PM nh)

  | handle_handler (Γ : List Choreo.Ty) (p : PName)
      (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (M : Choreo.Choreo) (h : Choreo.CHandler)
      (PM fixProc : Network.Proc)
      (hTyped : TypedC F D Θ Γ (.handle M h) ty el)
      (hps : p ∉ h.eff.params) (hpn : p ∈ pnCHandler Γ h)
      (hM  : ProjChoreo F D Γ p M PM)
      (hh  : ProjHandlerOutOfScope F D Γ p h fixProc) :
      ProjChoreo F D Γ p (.handle M h) (.app fixProc PM)

  | handle_obs (Γ : List Choreo.Ty) (p : PName)
      (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (M : Choreo.Choreo) (h : Choreo.CHandler) (PM : Network.Proc)
      (hTyped : TypedC F D Θ Γ (.handle M h) ty el)
      (hps : p ∉ h.eff.params) (hpn : p ∉ pnCHandler Γ h)
      (hM  : ProjChoreo F D Γ p M PM) :
      ProjChoreo F D Γ p (.handle M h) PM

  | call_in (Γ : List Choreo.Ty) (p : PName)
      (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (f : String) (ps : List PName) (i : Nat)
      (hTyped : TypedC F D Θ Γ (.call f ps) ty el)
      (h : ps.findIdx? (· == p) = some i) :
      ProjChoreo F D Γ p (.call f ps) (.call (f ++ "_" ++ toString i) (ps.eraseIdx i))

  | call_bot (Γ : List Choreo.Ty) (p : PName)
      (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (f : String) (ps : List PName)
      (hTyped : TypedC F D Θ Γ (.call f ps) ty el)
      (h : ps.findIdx? (· == p) = none) :
      ProjChoreo F D Γ p (.call f ps) (.val .bot)

-- ─── In-scope handler projection ──────────────────────────────────────────────

inductive ProjHandlerInScope (F : List Choreo.CEffSig) (D : List Choreo.CProcDef) :
    List Choreo.Ty → PName → Choreo.CHandler → Network.Handler → Prop where
  | mk (Γ : List Choreo.Ty) (p : PName)
       (eff : Effect) (effVarTy contVarTy retVarTy : Choreo.Ty)
       (effBody retBody : Choreo.Choreo)
       (eff' : Effect) (bodyEff bodyRet : Network.Proc)
       (hEff'    : projEffect eff p = some eff')
       (hEffBody : ProjChoreo F D (contVarTy :: effVarTy :: Γ) p effBody bodyEff)
       (hRetBody : ProjChoreo F D (retVarTy :: Γ) p retBody bodyRet) :
       ProjHandlerInScope F D Γ p
         (.mk eff effVarTy contVarTy effBody retVarTy retBody)
         (.mk eff' (projTy effVarTy p) (projTy contVarTy p) bodyEff
                   (projTy retVarTy p) bodyRet)

-- ─── Out-of-scope handler projection ──────────────────────────────────────────

inductive ProjHandlerOutOfScope (F : List Choreo.CEffSig) (D : List Choreo.CProcDef) :
    List Choreo.Ty → PName → Choreo.CHandler → Network.Proc → Prop where
  | mk (Γ : List Choreo.Ty) (p : PName)
       (eff : Effect) (effVarTy contVarTy retVarTy : Choreo.Ty)
       (effBody retBody : Choreo.Choreo)
       (bodyEff bodyRet merged : Network.Proc)
       (hEffBody : ProjChoreo F D (contVarTy :: effVarTy :: Γ) p effBody bodyEff)
       (hRetBody : ProjChoreo F D (retVarTy :: Γ) p retBody bodyRet)
       (hMerge   : mergeProc (Network.shiftProc 2 1 bodyEff)
                              (Network.shiftProc 0 1 (Network.shiftProc 1 1 bodyRet))
                   = some merged) :
       ProjHandlerOutOfScope F D Γ p
         (.mk eff effVarTy contVarTy effBody retVarTy retBody)
         (.val (.fix .bot
                 (.app (.val (.lam (projTy contVarTy p) merged))
                       (.val (.lam .bot (.app (.val (.var 2)) (.val .bot)))))))

end

end Choreff

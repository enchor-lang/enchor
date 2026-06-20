import Choreff.Choreo.Semantics
import Choreff.Network.Subst
import Mathlib.Data.Finmap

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

inductive MergeProc : Network.Proc → Network.Proc → Network.Proc → Prop where
  | merge_bot : MergeProc (.val .bot) (.val .bot) (.val .bot)
  | merge_offer (bs1 bs2 : List (BrLabel × Network.Proc)) (p : PName) :
      bs1 ≠ [] →
      bs2 ≠ [] →
      labelsDisjoint bs1 bs2 →
      MergeProc (.offer p bs1) (.offer p bs2) (.offer p (bs1 ++ bs2))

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

inductive ProjVal (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) (p : PName) :
    List Choreo.Ty → Choreo.Val → Network.Val → Prop where

  | var_in (Γ : List Choreo.Ty) (i : Nat)
--   (ty : Choreo.Ty)
    --   (Θ : PCtx) (el : List Effect)
    --   (hTyped : TypedC F D Θ Γ (.val (.var i)) ty [])
      (hLookup : Γ[i]? = some ty)
      (hp : p ∈ pnTy ty) :
      ProjVal F D hWFF hWFD p Γ (.var i) (.var i)

  | var_bot (Γ : List Choreo.Ty) (i : Nat)
    --   (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
    --   (hTyped : TypedC F D Θ Γ (.val (.var i)) ty el)
    --   (h : ∀ ty', Γ[i]? = some ty' → p ∉ pnTy ty') :
    --   (hTyped : TypedC F D Θ Γ (.val (.var i)) ty [])
      (hLookup : Γ[i]? = some ty)
      (hp : p ∉ pnTy ty) :
      ProjVal F D hWFF hWFD p Γ (.var i) .bot

  | lam_in (Γ : List Choreo.Ty)
    --   (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (T : Choreo.Ty) (body : Choreo.Choreo) (bodyP : Network.Proc)
    --   (hTyped : TypedC F D Θ Γ (.val (.lam T body)) ty [])
      (hp : p ∈ pnTy T ∨ p ∈ pnChoreo (T :: Γ) body)
      (hb : ProjChoreo F D hWFF hWFD p (T :: Γ) body bodyP) :
      ProjVal F D hWFF hWFD p Γ (.lam T body) (.lam (projTy T p) bodyP)

  | lam_bot (Γ : List Choreo.Ty)
    --   (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (T : Choreo.Ty) (body : Choreo.Choreo) (bodyP : Network.Proc)
    --   (hTyped : TypedC F D Θ Γ (.val (.lam T body)) ty [])
      (hp : ¬(p ∈ pnTy T ∨ p ∈ pnChoreo (T :: Γ) body))
      (hb : ProjChoreo F D hWFF hWFD p (T :: Γ) body bodyP) :
      ProjVal F D hWFF hWFD p Γ (.lam T body) .bot

  | com_send (Γ : List Choreo.Ty) (q : PName)
    --   (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
    --   (hTyped : TypedC F D Θ Γ (.val (.com p q)) ty [])
    (hpq : p ≠ q)
    :
      ProjVal F D hWFF hWFD p Γ (.com p q) (.send q)

  | com_recv (Γ : List Choreo.Ty) (q : PName)
    --   (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
    --   (hTyped : TypedC F D Θ Γ (.val (.com q r)) ty [])
    (hpq : p ≠ q)
    :
      ProjVal F D hWFF hWFD p Γ (.com q p) (.recv q)

  | com_bot (Γ : List Choreo.Ty) (q r : PName)
    --   (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
    --   (hTyped : TypedC F D Θ Γ (.val (.com q r)) ty [])
      (hq : p ≠ q) (hr : p ≠ r) :
      ProjVal F D hWFF hWFD p Γ (.com q r) .bot

  | const_in (Γ : List Choreo.Ty) (c : Const)
    --   (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
    --   (hTyped : TypedC F D Θ Γ (.val (.const c q)) ty [])
      :
      ProjVal F D hWFF hWFD p Γ (.const c p) (.const c)

  | const_bot (Γ : List Choreo.Ty) (q : PName) (c : Const)
    --   (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
    --   (hTyped : TypedC F D Θ Γ (.val (.const c q)) ty [])
      (h : p ≠ q) :
      ProjVal F D hWFF hWFD p Γ (.const c q) .bot

  | raise_in (Γ : List Choreo.Ty) (eff e : Effect)
    --   (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
    --   (hTyped : TypedC F D Θ Γ (.val (.raise eff)) ty [])
      (h : projEffect eff p = some e) :
      ProjVal F D hWFF hWFD p Γ (.raise eff) (.raise e)

  | raise_bot (Γ : List Choreo.Ty) (eff : Effect)
    --   (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
    --   (hTyped : TypedC F D Θ Γ (.val (.raise eff)) ty [])
      (h : projEffect eff p = none) :
      ProjVal F D hWFF hWFD p Γ (.raise eff) .bot

-- ─── Choreography projection ──────────────────────────────────────────────────

inductive ProjChoreo (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (p : PName) :
    List Choreo.Ty → Choreo.Choreo → Network.Proc → Prop where

  | val (Γ : List Choreo.Ty) (v : Choreo.Val) (vP : Network.Val)
      (hv : ProjVal F D hWFF hWFD p Γ v vP) :
      ProjChoreo F D hWFF hWFD p Γ (.val v) (.val vP)

  | app_in (Γ : List Choreo.Ty)
    --   (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (M1 M2 : Choreo.Choreo) (P1 P2 : Network.Proc)
    --   (hTyped : TypedC F D Θ Γ (.app M1 M2) ty el)
      (hp : p ∈ pnChoreo Γ M1 ∨ p ∈ pnChoreo Γ M2)
      (h1 : ProjChoreo F D hWFF hWFD p Γ M1 P1) (h2 : ProjChoreo F D hWFF hWFD p Γ M2 P2) :
      ProjChoreo F D hWFF hWFD p Γ (.app M1 M2) (.app P1 P2)

  | app_bot (Γ : List Choreo.Ty)
    --   (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (M1 M2 : Choreo.Choreo) (P1 P2 : Network.Proc)
    --   (hTyped : TypedC F D Θ Γ (.app M1 M2) ty el)
      (hp : ¬(p ∈ pnChoreo Γ M1 ∨ p ∈ pnChoreo Γ M2))
      (h1 : ProjChoreo F D hWFF hWFD p Γ M1 P1) (h2 : ProjChoreo F D hWFF hWFD p Γ M2 P2) :
      ProjChoreo F D hWFF hWFD p Γ (.app M1 M2) (.val .bot)

  | letIn_in (Γ : List Choreo.Ty)
    --   (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (T : Choreo.Ty) (M1 M2 : Choreo.Choreo) (P1 P2 : Network.Proc)
    --   (hTyped : TypedC F D Θ Γ (.letIn T M1 M2) ty el)
      (hp : p ∈ pnTy T ∨ p ∈ pnChoreo Γ M1)
      (h1 : ProjChoreo F D hWFF hWFD p Γ M1 P1) (h2 : ProjChoreo F D hWFF hWFD p (T :: Γ) M2 P2) :
      ProjChoreo F D hWFF hWFD p Γ (.letIn T M1 M2) (.app (.val (.lam (projTy T p) P2)) P1)

  -- TODO: shift indices in P2 to account for the projected-away binder.
  | letIn_obs (Γ : List Choreo.Ty)
      --   (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (T : Choreo.Ty) (M1 M2 : Choreo.Choreo) (P2 : Network.Proc)
    --   (hTyped : TypedC F D Θ Γ (.letIn T M1 M2) ty el)
      (hp : ¬(p ∈ pnTy T ∨ p ∈ pnChoreo Γ M1))
      (h2 : ProjChoreo F D hWFF hWFD p (T :: Γ) M2 P2) :
      ProjChoreo F D hWFF hWFD p Γ (.letIn T M1 M2) P2

  -- Owner case: p is the owner, so the term is (.ite p M M1 M2).
  -- TypedC.ite requires M : Bool@p, confirming p is the owner.
  | ite_owner (Γ : List Choreo.Ty)
    --   (Θ : PCtx) (tM : Choreo.Ty) (el : List Effect)
      (M M1 M2 : Choreo.Choreo) (PM PM1 PM2 : Network.Proc)
      -- (hp : p ∈ pnTy tM)
    --   (hTyped : TypedC F D Θ Γ (.ite M M1 M2) ty el)
      (hTypedM : TypedC F D Θ Γ M (Choreo.Ty.baseat α p) el)
      (hM  : ProjChoreo F D hWFF hWFD p Γ M PM)
      (hM1 : ProjChoreo F D hWFF hWFD p Γ M1 PM1)
      (hM2 : ProjChoreo F D hWFF hWFD p Γ M2 PM2) :
      ProjChoreo F D hWFF hWFD p Γ (.ite M M1 M2) (.ite PM PM1 PM2)

  -- Observer cases: p is not the owner but is involved in the condition M.
  | ite_obs_in (Γ : List Choreo.Ty)
        -- (Θ : PCtx) (ty tM : Choreo.Ty) (el : List Effect)
      (M M1 M2 : Choreo.Choreo) (PM PM1 PM2 merged : Network.Proc)
      -- (hp: p ∉ pnTy tM)
      (hpM : p ∈ pnChoreo Γ M)
    --   (hTyped  : TypedC F D Θ Γ (.ite M M1 M2) ty el)
      (q: PName) (hpq : p ≠ q)
      (hTypedM : TypedC F D Θ Γ M (Choreo.Ty.baseat α q) el)
      (hM      : ProjChoreo F D hWFF hWFD p Γ M PM)
      (hM1     : ProjChoreo F D hWFF hWFD p Γ M1 PM1)
      (hM2     : ProjChoreo F D hWFF hWFD p Γ M2 PM2)
      (hMerge  : MergeProc PM1 PM2 merged) :
      ProjChoreo F D hWFF hWFD p Γ (.ite M M1 M2) (.app (.val (.lam .bot merged)) PM)

  | ite_obs_out (Γ : List Choreo.Ty)
    --   (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (M M1 M2 : Choreo.Choreo) (PM1 PM2 merged : Network.Proc)
      (hpM : p ∉ pnChoreo Γ M)
    --   (hTyped  : TypedC F D Θ Γ (.ite M M1 M2) ty el)
      (hM1     : ProjChoreo F D hWFF hWFD p Γ M1 PM1)
      (hM2     : ProjChoreo F D hWFF hWFD p Γ M2 PM2)
      (hMerge  : MergeProc PM1 PM2 merged) :
      ProjChoreo F D hWFF hWFD p Γ (.ite M M1 M2) merged

  | select_sender (Γ : List Choreo.Ty) (q : PName)
      (l : BrLabel) (M : Choreo.Choreo) (PM : Network.Proc)
      (hpq : p ≠ q)
      (hM : ProjChoreo F D hWFF hWFD p Γ M PM) :
      ProjChoreo F D hWFF hWFD p Γ (.select p q l M) (.select q l PM)

  | select_receiver (Γ : List Choreo.Ty) (q : PName)
      (l : BrLabel) (M : Choreo.Choreo) (PM : Network.Proc)
      (hpq : p ≠ q)
      (hM : ProjChoreo F D hWFF hWFD p Γ M PM) :
      ProjChoreo F D hWFF hWFD p Γ (.select q p l M) (.offer q [(l, PM)])

  | select_obs (Γ : List Choreo.Ty) (q r : PName)
      (l : BrLabel) (M : Choreo.Choreo) (PM : Network.Proc)
      (hpq : p ≠ q) (hpr : p ≠ r) (hM : ProjChoreo F D hWFF hWFD p Γ M PM) :
      ProjChoreo F D hWFF hWFD p Γ (.select q r l M) PM

  | handle_in (Γ : List Choreo.Ty)
    --   (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (M : Choreo.Choreo) (h : Choreo.CHandler)
      (PM : Network.Proc) (nh : Network.Handler)
    --   (hTyped : TypedC F D Θ Γ (.handle M h) ty el)
      (hps : p ∈ h.eff.params)
      (hM  : ProjChoreo F D hWFF hWFD p Γ M PM)
      (hh  : ProjHandlerInScope F D hWFF hWFD p Γ h nh) :
      ProjChoreo F D hWFF hWFD p Γ (.handle M h) (.handle PM nh)

  | handle_handler (Γ : List Choreo.Ty)
    --   (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (M : Choreo.Choreo) (h : Choreo.CHandler)
      (PM fixProc : Network.Proc)
    --   (hTyped : TypedC F D Θ Γ (.handle M h) ty el)
      (hps : p ∉ h.eff.params) (hpn : p ∈ pnCHandler Γ h)
      (hM  : ProjChoreo F D hWFF hWFD p Γ M PM)
      (hh  : ProjHandlerOutOfScope F D hWFF hWFD p Γ h fixProc) :
      ProjChoreo F D hWFF hWFD p Γ (.handle M h) (.app fixProc PM)

  | handle_obs (Γ : List Choreo.Ty)
    --   (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (M : Choreo.Choreo) (h : Choreo.CHandler) (PM : Network.Proc)
    --   (hTyped : TypedC F D Θ Γ (.handle M h) ty el)
      (hps : p ∉ h.eff.params) (hpn : p ∉ pnCHandler Γ h)
      (hM  : ProjChoreo F D hWFF hWFD p Γ M PM) :
      ProjChoreo F D hWFF hWFD p Γ (.handle M h) PM

  | call_in (Γ : List Choreo.Ty)
    --   (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (f : String) (ps : List PName) (i : Nat)
    --   (hTyped : TypedC F D Θ Γ (.call f ps) ty el)
      (h : ps.findIdx? (· == p) = some i) :
      ProjChoreo F D hWFF hWFD p Γ (.call f ps) (.call (f ++ "_" ++ toString i) (ps.eraseIdx i))

  | call_bot (Γ : List Choreo.Ty)
    --   (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (f : String) (ps : List PName)
    --   (hTyped : TypedC F D Θ Γ (.call f ps) ty el)
      (h : ps.findIdx? (· == p) = none) :
      ProjChoreo F D hWFF hWFD p Γ (.call f ps) (.val .bot)

-- ─── In-scope handler projection ──────────────────────────────────────────────

inductive ProjHandlerInScope (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) (p : PName) :
    List Choreo.Ty → Choreo.CHandler → Network.Handler → Prop where
  | mk (Γ : List Choreo.Ty)
       (eff : Effect) (effVarTy contVarTy retVarTy : Choreo.Ty)
       (effBody retBody : Choreo.Choreo)
       (eff' : Effect) (bodyEff bodyRet : Network.Proc)
       (hEff'    : projEffect eff p = some eff')
       (hEffBody : ProjChoreo F D hWFF hWFD p (contVarTy :: effVarTy :: Γ) effBody bodyEff)
       (hRetBody : ProjChoreo F D hWFF hWFD p (retVarTy :: Γ) retBody bodyRet) :
       ProjHandlerInScope F D hWFF hWFD p Γ
         (.mk eff effVarTy contVarTy effBody retVarTy retBody)
         (.mk eff' (projTy effVarTy p) (projTy contVarTy p) bodyEff
                   (projTy retVarTy p) bodyRet)

-- ─── Out-of-scope handler projection ──────────────────────────────────────────

inductive ProjHandlerOutOfScope (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) (p : PName) :
    List Choreo.Ty → Choreo.CHandler → Network.Proc → Prop where
  | mk (Γ : List Choreo.Ty)
       (eff : Effect) (effVarTy contVarTy retVarTy : Choreo.Ty)
       (effBody retBody : Choreo.Choreo)
       (bodyEff bodyRet merged : Network.Proc)
       (hEffBody : ProjChoreo F D hWFF hWFD p (contVarTy :: effVarTy :: Γ) effBody bodyEff)
       (hRetBody : ProjChoreo F D hWFF hWFD p (retVarTy :: Γ) retBody bodyRet)
       (hMerge   : MergeProc (Network.shiftProc 2 1 bodyEff)
                              (Network.shiftProc 0 1 (Network.shiftProc 1 1 bodyRet))
                              merged) :
       ProjHandlerOutOfScope F D hWFF hWFD p Γ
         (.mk eff effVarTy contVarTy effBody retVarTy retBody)
         (.val (.fix .bot
                 (.app (.val (.lam (projTy contVarTy p) merged))
                       (.val (.lam .bot (.app (.val (.var 2)) (.val .bot)))))))

end

-- ─── Global effect-signature projection ──────────────────────────────────────
--
-- A CEffSig with n parameters projects to n network-level EffSigs,
-- one per participant position.  The name/params mangling is the same as
-- projEffect: position i with participant p gives name (sig.name ++ "_" ++ i)
-- and params (sig.params.eraseIdx i).

def projCEffSig (sig : Choreo.CEffSig) : List Network.EffSig :=
  List.zipWith
    (fun p i =>
      { name    := sig.name ++ "_" ++ toString i
      , params  := sig.params.eraseIdx i
      , argType := projTy sig.argType p
      , retType := projTy sig.retType p })
    sig.params
    (List.range sig.params.length)

def projCEffSigs (F : List Choreo.CEffSig) : List Network.EffSig :=
  F.foldl (fun acc sig => acc ++ projCEffSig sig) []

-- ─── Procedure-definition projection ─────────────────────────────────────────
--
-- Defined as a relation (not a function) because the body projection is
-- relational (ProjChoreo).  The name mangling matches ProjChoreo.call_in:
-- position i with participant p ∈ params gives
--   name   = def.name ++ "_" ++ toString i
--   params = def.params.eraseIdx i

inductive ProjCProcDef (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) :
    Choreo.CProcDef → Network.ProcDef → Prop where
  | mk (cdef : Choreo.CProcDef) (i : Nat) (p : PName) (Pbody : Network.Proc)
      (hIdx  : cdef.params[i]? = some p)
      (hBody : ProjChoreo F D hWFF hWFD p [] cdef.body Pbody) :
      ProjCProcDef F D hWFF hWFD cdef
        { name   := cdef.name ++ "_" ++ toString i
        , params := cdef.params.eraseIdx i
        , ty     := projTy cdef.ty p
        , effs   := projEffRow cdef.effs p
        , body   := Pbody }

-- D_n is a valid projection of D when it contains exactly those network
-- ProcDefs that are the projection of some element of D.
def IsProjProcDefs (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (D_n : List Network.ProcDef) : Prop :=
  ∀ nd, nd ∈ D_n ↔ ∃ cd ∈ D, ProjCProcDef F D hWFF hWFD cd nd

-- ─── Network projection ───────────────────────────────────────────────────────
--
-- Projection F D hWFF hWFD ps M N holds when N is the EPP of M for the
-- participant list ps: each p ∈ ps is mapped in N to the Proc obtained by
-- projecting M at p (with empty term context []).

inductive Projection (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D) :
    Finset PName → Choreo.Choreo → Network.Network → Prop where
  | nil (M : Choreo.Choreo) :
      Projection F D hWFF hWFD ∅ M (∅ : Network.Network)
  | cons (p : PName) (ps : Finset PName) (M : Choreo.Choreo)
         (Pp : Network.Proc) (N : Network.Network)
      (hProj : ProjChoreo F D hWFF hWFD p [] M Pp)
      (hRest : Projection F D hWFF hWFD ps M N) :
      Projection F D hWFF hWFD ({p} ∪ ps) M (Finmap.insert p Pp N)

end Choreff

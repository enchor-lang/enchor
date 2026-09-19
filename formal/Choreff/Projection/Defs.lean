import Choreff.Choreo.Semantics
import Choreff.Network.Subst
import Mathlib.Data.Finmap
import Mathlib.Data.List.TakeWhile

-- Endpoint Projection (EPP) for Choreff.
-- Reference: §3 (Projection) of choreo-par.lyx.
--
-- EPP is defined as a family of inductive relations parameterised by the global
-- effect/process signatures F D. Every ProjVal/ProjChoreo constructor carries a
-- TypedC hypothesis, so typing is available by case-analysis on a projection
-- derivation without needing a separate hypothesis in each theorem.

namespace Choreff

open Choreo (pnTy pnEff pnChoreo pnVal pnCHandler TypedC PCtx)

-- ─── Merge (partial) ─────────────────────────────────────────────────────────

def labelsDisjoint (bs1 bs2 : List (BrLabel × Network.Proc)) : Bool :=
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

-- Inversion lemma exposing the slot index i hidden inside a successful
-- projEffect, mirroring how ProjChoreo.call_in/ProjCProcDef.mk expose their
-- slot index explicitly rather than leaving it implicit.
theorem projEffect_eq_some_iff {eff : Effect} {p : PName} {e : Effect} :
    projEffect eff p = some e ↔
      ∃ i, eff.params.findIdx? (· == p) = some i ∧
        e = { name := eff.name ++ "_" ++ toString i, params := eff.params.eraseIdx i } := by
  unfold projEffect
  cases eff.params.findIdx? (· == p) with
  | none => simp
  | some i => simp [eq_comm]

theorem projEffect_eq_none_iff {eff : Effect} {p : PName} :
    projEffect eff p = none ↔ eff.params.findIdx? (· == p) = none := by
  unfold projEffect
  cases eff.params.findIdx? (· == p) <;> simp

-- projEffect is injective: distinct source effects can't project to the same
-- result. Needed to show a freshly-raised effect isn't accidentally "already
-- bound" by some unrelated handler that happens to project identically.
-- The crux is that `name ++ "_" ++ toString i` determines both `name` and `i`
-- back: toString never produces '_', so the inserted separator is always the
-- last '_' whose suffix is a valid Nat literal, regardless of what's in `name`.

private theorem sep_free_suffix_inj {α : Type*} [DecidableEq α] {x1 x2 z1 z2 : List α} {a : α}
    (h1 : a ∉ z1) (h2 : a ∉ z2) (heq : x1 ++ a :: z1 = x2 ++ a :: z2) :
    x1 = x2 ∧ z1 = z2 := by
  have key : ∀ (x z : List α), a ∉ z → (x ++ a :: z).reverse.takeWhile (· ≠ a) = z.reverse := by
    intro x z hz
    rw [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [List.takeWhile_append]
    have hself : z.reverse.takeWhile (· ≠ a) = z.reverse := by
      rw [List.takeWhile_eq_self_iff]
      intro c hc
      simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]
      intro hca
      exact hz (hca ▸ (List.mem_reverse.mp hc))
    rw [hself]
    simp
  have e1 := key x1 z1 h1
  have e2 := key x2 z2 h2
  rw [heq] at e1
  have hz : z1.reverse = z2.reverse := e1.symm.trans e2
  have hz' : z1 = z2 := by
    have := congrArg List.reverse hz
    simpa using this
  subst hz'
  exact ⟨List.append_left_injective (a :: z1) heq, rfl⟩

private theorem nat_toString_injective {i1 i2 : Nat} (h : toString i1 = toString i2) : i1 = i2 := by
  have h1 := Nat.toNat?_repr i1
  have h2 := Nat.toNat?_repr i2
  rw [show toString i1 = i1.repr from rfl] at h
  rw [show toString i2 = i2.repr from rfl] at h
  rw [h] at h1
  rw [h1] at h2
  exact Option.some.inj h2

private theorem underscore_not_in_toString (i : Nat) : '_' ∉ (toString i).toList := by
  have : (toString i).toList = Nat.toDigits 10 i := by
    rw [show toString i = i.repr from rfl, Nat.toList_repr]
  rw [this]
  exact Nat.underscore_not_in_toDigits

private theorem string_toList_injective {s1 s2 : String} (h : s1.toList = s2.toList) : s1 = s2 := by
  have := congrArg String.ofList h
  simpa [String.ofList_toList] using this

theorem string_mangle_inj {n1 n2 : String} {i1 i2 : Nat}
    (heq : n1 ++ "_" ++ toString i1 = n2 ++ "_" ++ toString i2) :
    n1 = n2 ∧ i1 = i2 := by
  have hdata : n1.toList ++ '_' :: (toString i1).toList
      = n2.toList ++ '_' :: (toString i2).toList := by
    have := congrArg String.toList heq
    simpa [String.toList_append] using this
  obtain ⟨hn, hz⟩ := sep_free_suffix_inj (underscore_not_in_toString i1) (underscore_not_in_toString i2) hdata
  exact ⟨string_toList_injective hn, nat_toString_injective (string_toList_injective hz)⟩

private theorem eraseIdx_and_getElem_inj {α : Type*} {l1 l2 : List α} {i : Nat} {x : α}
    (h1 : l1.eraseIdx i = l2.eraseIdx i) (hi1 : l1[i]? = some x) (hi2 : l2[i]? = some x) :
    l1 = l2 := by
  apply List.ext_getElem?
  intro j
  rcases lt_trichotomy j i with hj | hj | hj
  · have := congrArg (fun l : List α => l[j]?) h1
    simpa [List.getElem?_eraseIdx, hj] using this
  · subst hj; rw [hi1, hi2]
  · have := congrArg (fun l : List α => l[j - 1]?) h1
    have hij : ¬ (j - 1 < i) := by omega
    have hj1 : j - 1 + 1 = j := by omega
    simpa [List.getElem?_eraseIdx, hij, hj1] using this

theorem projEffect_injective {e1 e2 e : Effect} {p : PName}
    (h1 : projEffect e1 p = some e) (h2 : projEffect e2 p = some e) : e1 = e2 := by
  obtain ⟨i1, hi1, rfl⟩ := projEffect_eq_some_iff.mp h1
  obtain ⟨i2, hi2, heq⟩ := projEffect_eq_some_iff.mp h2
  have hname : e1.name ++ "_" ++ toString i1 = e2.name ++ "_" ++ toString i2 :=
    congrArg Effect.name heq
  have hparams : e1.params.eraseIdx i1 = e2.params.eraseIdx i2 := congrArg Effect.params heq
  obtain ⟨hn, hi⟩ := string_mangle_inj hname
  subst hi
  have hp1 : e1.params[i1]? = some p := by
    have := (List.findIdx?_eq_some_iff_getElem.mp hi1).2.1
    simp only [beq_iff_eq] at this
    rw [List.getElem?_eq_getElem (List.findIdx?_eq_some_iff_getElem.mp hi1).1, this]
  have hp2 : e2.params[i1]? = some p := by
    have := (List.findIdx?_eq_some_iff_getElem.mp hi2).2.1
    simp only [beq_iff_eq] at this
    rw [List.getElem?_eq_getElem (List.findIdx?_eq_some_iff_getElem.mp hi2).1, this]
  have hparams' : e1.params = e2.params := eraseIdx_and_getElem_inj hparams hp1 hp2
  cases e1; cases e2; simp_all

def projEffRow (ē : List Effect) (p : PName) : List Effect :=
  ē.foldl (fun acc eff =>
    match projEffect eff p with
    | some e => acc ++ [e]
    | none   => acc) []

theorem projEffRow_eq_filterMap (ē : List Effect) (p : PName) :
    projEffRow ē p = ē.filterMap (projEffect · p) := by
  unfold projEffRow
  suffices h : ∀ acc, ē.foldl (fun a e => match projEffect e p with | some e' => a ++ [e'] | none => a) acc
      = acc ++ ē.filterMap (projEffect · p) by simpa using h []
  induction ē with
  | nil => simp
  | cons e es ih =>
    intro acc
    simp only [List.foldl_cons, List.filterMap_cons]
    cases projEffect e p with
    | none => simp [ih]
    | some e' => simp [ih, List.append_assoc]

theorem mem_projEffRow_iff {ē : List Effect} {p : PName} {e : Effect} :
    e ∈ projEffRow ē p ↔ ∃ e' ∈ ē, projEffect e' p = some e := by
  rw [projEffRow_eq_filterMap, List.mem_filterMap]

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
      (V : Choreo.Val) (M : Choreo.Choreo) (v : Network.Val) (P : Network.Proc)
    --   (hTyped : TypedC F D Θ Γ (.app M1 M2) ty el)
      (hp : p ∈ pnVal Γ V ∨ p ∈ pnChoreo Γ M)
      (h1 : ProjVal F D hWFF hWFD p Γ V v) (h2 : ProjChoreo F D hWFF hWFD p Γ M P) :
      ProjChoreo F D hWFF hWFD p Γ (.app V M) (.app (.val v) P)

  | app_bot (Γ : List Choreo.Ty)
    --   (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (V : Choreo.Val) (M : Choreo.Choreo) (v : Network.Val) (P : Network.Proc)
    --   (hTyped : TypedC F D Θ Γ (.app M1 M2) ty el)
      (hp : ¬(p ∈ pnVal Γ V ∨ p ∈ pnChoreo Γ M))
      (h1 : ProjVal F D hWFF hWFD p Γ V v) (h2 : ProjChoreo F D hWFF hWFD p Γ M P) :
      ProjChoreo F D hWFF hWFD p Γ (.app V M) (.val .bot)

  | letIn_in (Γ : List Choreo.Ty)
    --   (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (T : Choreo.Ty) (M1 M2 : Choreo.Choreo) (P1 P2 : Network.Proc)
    --   (hTyped : TypedC F D Θ Γ (.letIn T M1 M2) ty el)
      (hp : p ∈ pnTy T ∨ p ∈ pnChoreo Γ M1)
      (h1 : ProjChoreo F D hWFF hWFD p Γ M1 P1) (h2 : ProjChoreo F D hWFF hWFD p (T :: Γ) M2 P2) :
      ProjChoreo F D hWFF hWFD p Γ (.letIn T M1 M2) (.app (.val (.lam (projTy T p) P2)) P1)

  | letIn_obs (Γ : List Choreo.Ty)
      --   (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (T : Choreo.Ty) (M1 M2 : Choreo.Choreo) (P2 : Network.Proc)
    --   (hTyped : TypedC F D Θ Γ (.letIn T M1 M2) ty el)
      (hp : ¬(p ∈ pnTy T ∨ p ∈ pnChoreo Γ M1))
      (h2 : ProjChoreo F D hWFF hWFD p (T :: Γ) M2 (Network.shiftProc 0 1 P2)) :
      ProjChoreo F D hWFF hWFD p Γ (.letIn T M1 M2) P2

  -- Owner case: p is the owner, so the term is (.ite p M M1 M2).
  -- TypedC.ite requires M : Bool@p, confirming p is the owner.
  | ite_owner (Γ : List Choreo.Ty)
    --   (Θ : PCtx) (tM : Choreo.Ty) (el : List Effect)
      (M M1 M2 : Choreo.Choreo) (PM PM1 PM2 : Network.Proc)
      -- (hp : p ∈ pnTy tM)
    --   (hTyped : TypedC F D Θ Γ (.ite M M1 M2) ty el)
      -- (hTypedM : TypedC F D Θ Γ M (Choreo.Ty.baseat α p) el)
      (hM  : ProjChoreo F D hWFF hWFD p Γ M PM)
      (hM1 : ProjChoreo F D hWFF hWFD p Γ M1 PM1)
      (hM2 : ProjChoreo F D hWFF hWFD p Γ M2 PM2) :
      ProjChoreo F D hWFF hWFD p Γ (.ite p M M1 M2) (.ite PM PM1 PM2)

  -- Observer cases: p is not the owner but is involved in the condition M.
  -- Observer-in: p ≠ q (q is the owner), p is involved in the condition M.
  | ite_obs_in (Γ : List Choreo.Ty)
        -- (Θ : PCtx) (ty tM : Choreo.Ty) (el : List Effect)
      (M M1 M2 : Choreo.Choreo) (PM PM1 PM2 merged : Network.Proc)
      -- (hp: p ∉ pnTy tM)
      (hpM : p ∈ pnChoreo Γ M)
    --   (hTyped  : TypedC F D Θ Γ (.ite q M M1 M2) ty el)
      (q: PName) (hpq : p ≠ q)
      (hM      : ProjChoreo F D hWFF hWFD p Γ M PM)
      (hM1     : ProjChoreo F D hWFF hWFD p Γ M1 PM1)
      (hM2     : ProjChoreo F D hWFF hWFD p Γ M2 PM2)
      (hMerge  : MergeProc PM1 PM2 merged) :
      ProjChoreo F D hWFF hWFD p Γ (.ite q M M1 M2) (.app (.val (.lam .bot (Network.shiftProc 0 1 merged))) PM)

  -- Observer-out: p ≠ q (q is the owner), p is not involved in the condition M.
  | ite_obs_out (Γ : List Choreo.Ty)
    --   (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (M M1 M2 : Choreo.Choreo) (PM1 PM2 merged : Network.Proc)
      (hpM : p ∉ pnChoreo Γ M)
    --   (hTyped  : TypedC F D Θ Γ (.ite q M M1 M2) ty el)
      (q : PName) (hpq : p ≠ q)
      (hM1     : ProjChoreo F D hWFF hWFD p Γ M1 PM1)
      (hM2     : ProjChoreo F D hWFF hWFD p Γ M2 PM2)
      (hMerge  : MergeProc PM1 PM2 merged) :
      ProjChoreo F D hWFF hWFD p Γ (.ite q M M1 M2) merged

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
      (PM : Network.Proc)
      (fixProc : Network.Val)
    --   (hTyped : TypedC F D Θ Γ (.handle M h) ty el)
      (hps : p ∉ h.eff.params) (hpn : p ∈ pnChoreo Γ M ∪ pnCHandler Γ h)
      (hM  : ProjChoreo F D hWFF hWFD p Γ M PM)
      (hh  : ProjHandlerOutOfScope F D hWFF hWFD p Γ h fixProc) :
      ProjChoreo F D hWFF hWFD p Γ (.handle M h) (.app (.val fixProc) PM)

  | handle_bot (Γ : List Choreo.Ty)
    --   (Θ : PCtx) (ty : Choreo.Ty) (el : List Effect)
      (M : Choreo.Choreo) (h : Choreo.CHandler)
    --   (hTyped : TypedC F D Θ Γ (.handle M h) ty el)
      (hps : p ∉ h.eff.params) (hpn : p ∉ pnChoreo Γ M ∪ pnCHandler Γ h) :
      ProjChoreo F D hWFF hWFD p Γ (.handle M h) (.val .bot)

  -- `raise` is a term former now, so its projection lives here rather than in
  -- ProjVal.  p participates exactly when it occupies one of eff's slots.
  | raise_in (Γ : List Choreo.Ty) (eff e : Effect)
      (V : Choreo.Val) (v : Network.Val)
      (h : projEffect eff p = some e)
      (hv : ProjVal F D hWFF hWFD p Γ V v) :
      ProjChoreo F D hWFF hWFD p Γ (.raise eff V) (.raise e (.val v))

  -- `hp` mirrors the non-participation premise of `app_bot`/`handle_bot`: for a
  -- well-typed `raise eff V` it is implied by `h` (pn(V) ⊆ pn(argType) ⊆ eff.params),
  -- but ProjChoreo carries no typing hypotheses, so it is stated explicitly.
  | raise_bot (Γ : List Choreo.Ty) (eff : Effect) (V : Choreo.Val)
      (h : projEffect eff p = none)
      (hp : p ∉ pnVal Γ V) :
      ProjChoreo F D hWFF hWFD p Γ (.raise eff V) (.val .bot)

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
    List Choreo.Ty → Choreo.CHandler → Network.Val → Prop where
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
         -- DEFERRED (see `DEFERRED.md` §1): the dummy continuation's annotation should be
         -- `.bot` (the projected resumed type); `projTy effVarTy p` is only equal to it
         -- because `p ∉ eff.params` and `WFEffSig`.
         (.fix (projTy contVarTy p) (projTy retVarTy p)
                 (.app (.val (.lam (projTy contVarTy p) merged))
                       (.val (.lam (projTy effVarTy p) (.app (.val (.var 2)) (.val .bot))))))

end

-- ─── Global effect-signature projection ──────────────────────────────────────
--
-- A CEffSig with n parameters projects to n network-level EffSigs,
-- one per participant position.  The name/params mangling is the same as
-- projEffect: position i with participant p gives name (sig.name ++ "_" ++ i)
-- and params (sig.params.eraseIdx i).
--
-- projCEffSigAt is indexed by the *slot* i, not by a participant name: unlike
-- projEffect (which searches a raise site's actual argument list, the right
-- list to search), sig.params only holds the signature's formal placeholder
-- names, so searching it for a real participant would almost always fail.
-- The caller already knows the slot (e.g. recovered from projEffect at the
-- raise site), so it's simplest to just take it directly, matching how
-- ProjCProcDef.mk below takes its slot index i explicitly rather than
-- looking a participant up in cdef.params.
def projCEffSigAt (sig : Choreo.CEffSig) (i : Nat) : Network.EffSig :=
  { name    := sig.name ++ "_" ++ toString i
  , params  := sig.params.eraseIdx i
  , argType := projTy sig.argType (sig.params.getD i "")
  , retType := projTy sig.retType (sig.params.getD i "") }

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

theorem projCEffSigAt_mem_projCEffSig (sig : Choreo.CEffSig) (i : Nat)
    (hi : i < sig.params.length) :
    projCEffSigAt sig i ∈ projCEffSig sig := by
  have hp : sig.params[i]? = some (sig.params.getD i "") := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hr : (List.range sig.params.length)[i]? = some i := List.getElem?_range hi
  have : (projCEffSig sig)[i]? = some (projCEffSigAt sig i) := by
    unfold projCEffSig projCEffSigAt; rw [List.getElem?_zipWith, hp, hr]
  exact List.mem_of_getElem? this

-- Membership survives further `acc ++ projCEffSig s` folding steps, since
-- each step only ever appends onto the accumulator.
private theorem foldl_append_mem {α β : Type*} (g : α → List β) :
    ∀ (l : List α) (acc : List β) (x : β), x ∈ acc →
      x ∈ l.foldl (fun a y => a ++ g y) acc
  | [], _, _, hx => hx
  | y :: l, acc, x, hx =>
      foldl_append_mem g l (acc ++ g y) x (List.mem_append_left _ hx)

theorem projCEffSigAt_mem_projCEffSigs {F : List Choreo.CEffSig} {sig : Choreo.CEffSig}
    (hsig : sig ∈ F) (i : Nat) (hi : i < sig.params.length) :
    projCEffSigAt sig i ∈ projCEffSigs F := by
  obtain ⟨l1, l2, rfl⟩ := List.mem_iff_append.mp hsig
  unfold projCEffSigs
  rw [List.foldl_append, List.foldl_cons]
  exact foldl_append_mem projCEffSig l2 _ _
    (List.mem_append_right _ (projCEffSigAt_mem_projCEffSig sig i hi))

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

-- D_n is a valid projection of D when:
--   (1) it contains exactly those network ProcDefs that are the projection
--       of some element of D (extensional characterisation), and
--   (2) every (procedure definition, parameter slot) pair actually has a
--       projection witness.
--
-- (2) is needed because ProjChoreo is a relation, not a checked-total
-- function: (1) alone only pins down what's *in* D_n once a witness for
-- ProjCProcDef already exists, it doesn't rule out a D_n that's simply
-- missing an entry because nobody has shown the corresponding cdef.body
-- actually projects at that slot. Whoever eventually constructs a concrete
-- D_n (e.g. to invoke projection_completeness/soundness) still owes a real
-- totality proof for ProjChoreo to discharge (2); this just makes explicit
-- what "a valid projection of D" has to mean for lem_proj_redex_to_redex
-- (and friends) to go through.
def IsProjProcDefs (F : List Choreo.CEffSig) (D : List Choreo.CProcDef)
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (D_n : List Network.ProcDef) : Prop :=
  (∀ nd, nd ∈ D_n ↔ ∃ cd ∈ D, ProjCProcDef F D hWFF hWFD cd nd) ∧
  (∀ cd ∈ D, ∀ (i : Nat) (p : PName), cd.params[i]? = some p →
      ∃ Pbody, ProjChoreo F D hWFF hWFD p [] cd.body Pbody) ∧
  D_n.Nodup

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

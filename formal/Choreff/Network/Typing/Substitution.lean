import Choreff.Network.Typing.Weakening

/-!
# Substitution

Substituting a value preserves typing, with the effect set unchanged (`TypedN.subst_general`).
-/

namespace Choreff.Network

-- If Θ ; Γ1 ++ τ2 :: Γ ⊢ P : τ | ē  and  Θ ; Γ ⊢ V : τ2 | ē2, then
-- Θ ; Γ1 ++ Γ ⊢ P[Γ1.length := V] : τ | ē.
--
-- Simpler than the Choreo analogue: since Θ never changes across TypedN, there is
-- no need for the Θ-resizing lemmas (TypedC.narrow_pctx_val/TypedN.mono_pctx) that
-- Choreo's version needs — we just normalize V to effect-free (TypedN.val_effectFree)
-- and shift it into place (TypedN.weaken_val).
private lemma substBrs_mem (i : Nat) (V : Val) (l : BrLabel) (P : Proc)
    (brs : List (BrLabel × Proc)) :
    (l, P) ∈ substBrs i V brs ↔ ∃ P', (l, P') ∈ brs ∧ P = substProc i V P' := by
  induction brs with
  | nil => simp [substBrs]
  | cons hd rest ih =>
      obtain ⟨l', P'⟩ := hd
      simp only [substBrs, List.mem_cons, Prod.mk.injEq, ih]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨P'', hmem, rfl⟩)
        · exact ⟨P', Or.inl ⟨rfl, rfl⟩, rfl⟩
        · exact ⟨P'', Or.inr hmem, rfl⟩
      · rintro ⟨P'', (⟨rfl, rfl⟩ | hmem), rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨P'', hmem, rfl⟩

lemma TypedN.subst_general
    (F : List EffSig) (D : List ProcDef)
    (Θ : PCtx) (Γ1 Γ : TyCtx) (P : Proc) (V : Val) (τ τ2 : Ty) (ē ē2 : List Effect)
    (hP : TypedN F D Θ (Γ1 ++ τ2 :: Γ) P τ ē)
    (hV : TypedN F D Θ Γ (.val V) τ2 ē2) :
    TypedN F D Θ (Γ1 ++ Γ) (substProc Γ1.length V P) τ ē := by
  generalize hΓ' : Γ1 ++ τ2 :: Γ = Γ' at hP
  induction hP generalizing Γ Γ1 with
  | bot Γ' => exact TypedN.bot Θ (Γ1 ++ Γ)
  | var Γ' x t hx hPn =>
      by_cases hVarSub : x = Γ1.length
      · subst hVarSub
        have ht : τ2 = t := by rw [← hΓ'] at hx; simpa using hx
        subst ht
        simp only [substProc, substVal]
        simpa using TypedN.weaken_val F D Θ Γ Γ1 V τ2 [] (TypedN.val_effectFree F D Θ Γ V τ2 ē2 hV)
      · have hVarSub' : (x == Γ1.length) = false := by simp [hVarSub]
        simp only [substProc, substVal, hVarSub']
        by_cases hVar : x < Γ1.length
        · simp only [hVar, ↓reduceIte]
          refine TypedN.var (F := F) (D := D) Θ (Γ1 ++ Γ) x t ?_ hPn
          rw [← hΓ'] at hx
          rw [List.getElem?_append_left hVar] at hx
          rwa [List.getElem?_append_left hVar]
        · simp only [hVar, ↓reduceIte]
          refine TypedN.var (F := F) (D := D) Θ (Γ1 ++ Γ) (x - 1) t ?_ hPn
          rw [← hΓ'] at hx
          simp only [List.getElem?_append, hVar, ↓reduceIte] at hx
          obtain ⟨m, hm⟩ : ∃ m, x - Γ1.length = m + 1 := ⟨x - Γ1.length - 1, by omega⟩
          rw [hm, List.getElem?_cons_succ] at hx
          simp only [List.getElem?_append, show ¬x - 1 < Γ1.length from by omega, ↓reduceIte]
          rwa [show x - 1 - Γ1.length = m from by omega]
  | const Γ' c => exact TypedN.const Θ (Γ1 ++ Γ) c
  | send Γ' p τ' hp hPn => exact TypedN.send Θ (Γ1 ++ Γ) p τ' hp hPn
  | recv Γ' p τ' hp hPn => exact TypedN.recv Θ (Γ1 ++ Γ) p τ' hp hPn
  | abs Γ' τ1' τ2' ē' body hBody hPn ihBody =>
      simp only [substProc, substVal]
      exact TypedN.abs Θ (Γ1 ++ Γ) τ1' τ2' ē' (substProc (Γ1.length + 1) V body)
        (ihBody (τ1' :: Γ1) Γ hV (by simp [hΓ'])) hPn
  | app Γ' P1 P2 τ1' τ2' ē' hP1 hP2 ihP1 ihP2 =>
      simp only [substProc]
      exact TypedN.app Θ (Γ1 ++ Γ) (substProc Γ1.length V P1) (substProc Γ1.length V P2)
        τ1' τ2' ē' (ihP1 Γ1 Γ hV hΓ') (ihP2 Γ1 Γ hV hΓ')
  | appBot Γ' P1 P2 ē' hP1 hP2 ihP1 ihP2 =>
      simp only [substProc]
      exact TypedN.appBot Θ (Γ1 ++ Γ) (substProc Γ1.length V P1) (substProc Γ1.length V P2)
        ē' (ihP1 Γ1 Γ hV hΓ') (ihP2 Γ1 Γ hV hΓ')
  | ite Γ' P0 P1 P2 τ' ē' hP0 hP1 hP2 ihP0 ihP1 ihP2 =>
      simp only [substProc]
      exact TypedN.ite Θ (Γ1 ++ Γ) (substProc Γ1.length V P0) (substProc Γ1.length V P1)
        (substProc Γ1.length V P2) τ' ē' (ihP0 Γ1 Γ hV hΓ') (ihP1 Γ1 Γ hV hΓ') (ihP2 Γ1 Γ hV hΓ')
  | choose Γ' p l P0 τ' ē' hp hP0 ihP0 =>
      simp only [substProc]
      exact TypedN.choose Θ (Γ1 ++ Γ) p l (substProc Γ1.length V P0) τ' ē' hp
        (ihP0 Γ1 Γ hV hΓ')
  | offer Γ' p branches τ' ē' hp hNe hBrs ihBrs =>
      simp only [substProc]
      refine TypedN.offer Θ (Γ1 ++ Γ) p (substBrs Γ1.length V branches) τ' ē' hp ?_ ?_
      · cases branches with
        | nil => exact absurd rfl hNe
        | cons hd rest => simp [substBrs]
      · intro l P0 hmem
        obtain ⟨P0', hmem', rfl⟩ := (substBrs_mem Γ1.length V l P0 branches).mp hmem
        exact ihBrs l P0' hmem' Γ1 Γ hV hΓ'
  | mu Γ' τk τ' ē' P hk hPn hB hP ihP =>
      simp only [substProc]
      exact TypedN.mu Θ (Γ1 ++ Γ) τk τ' ē' (substProc (Γ1.length + 2) V P) hk hPn
        (hB.subst _ _)
        (ihP (τk :: .bot :: Γ1) Γ hV (by simp [hΓ']))
  | fix Γ' τ1' τ2' ē' body hBody hPn ihBody =>
      simp only [substProc, substVal]
      exact TypedN.fix Θ (Γ1 ++ Γ) τ1' τ2' ē' (substProc (Γ1.length + 2) V body)
        (ihBody (τ1' :: .arrow τ1' ē' τ2' :: Γ1) Γ hV (by simp [hΓ'])) hPn
  | call Γ' f ps qs τ' ē' body hDef hLen hNodup hIn =>
      exact TypedN.call Θ (Γ1 ++ Γ) f ps qs τ' ē' body hDef hLen hNodup hIn
  | handle Γ' P0 h τ' ē' sig hSig hName hLen hNodup hEffTy hContTy hEffBody hRetBody hP0 ihEffBody ihRetBody ihP0 =>
      generalize hSigPs : sig.params = qs at hLen hEffTy hContTy
      simp only [substProc]
      cases h with
      | mk eff tx tk body_eff tr body_ret =>
        simp only [Handler.eff, Handler.effVarTy, Handler.contVarTy, Handler.retVarTy,
          Handler.effBody, Handler.retBody] at hEffTy hContTy hEffBody hRetBody hP0
        refine TypedN.handle_qs Θ (Γ1 ++ Γ) qs (substProc Γ1.length V P0)
          (substHandler Γ1.length V (.mk eff tx tk body_eff tr body_ret))
          τ' ē' sig hSig hName hSigPs hLen hNodup ?_ ?_ ?_ ?_ (ihP0 Γ1 Γ hV hΓ')
        · simpa [substHandler] using hEffTy
        · simpa [substHandler] using hContTy
        · have := ihEffBody (tk :: tx :: Γ1) Γ hV
            (by simp [hΓ', Handler.contVarTy, Handler.effVarTy])
          simpa [substHandler] using this
        · have := ihRetBody (tr :: Γ1) Γ hV (by simp [hΓ', Handler.retVarTy])
          simpa [substHandler] using this
  | raise Γ' sig eff P0 hSig hName hLen hNodup hPs hP0 ihP0 =>
      exact TypedN.raise Θ (Γ1 ++ Γ) sig eff (substProc Γ1.length V P0)
        hSig hName hLen hNodup hPs (ihP0 Γ1 Γ hV hΓ')
  | sub Γ' P0 τ1' τ2' ē1' ē2' hInner hTySub hEffSub ihInner =>
      exact TypedN.sub Θ (Γ1 ++ Γ) _ τ1' τ2' ē1' ē2' (ihInner Γ1 Γ hV hΓ') hTySub hEffSub

lemma TypedN.subst
    (F : List EffSig) (D : List ProcDef)
    (Θ : PCtx) (Γ : TyCtx) (P : Proc) (V : Val) (τ τ2 : Ty) (ē : List Effect)
    (hP : TypedN F D Θ (τ2 :: Γ) P τ ē)
    (hV : TypedN F D Θ Γ (.val V) τ2 []) :
    TypedN F D Θ Γ (substProc 0 V P) τ ē :=
  TypedN.subst_general F D Θ [] Γ P V τ τ2 ē [] hP hV

end Choreff.Network

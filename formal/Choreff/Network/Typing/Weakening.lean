import Choreff.Network.Typing.Inversion

/-!
# Weakening

Weakening of the term context (`TypedN.weaken_general`, `TypedEC.weaken`).
-/

namespace Choreff.Network

lemma TypedN.weaken_general
    (F : List EffSig) (D : List ProcDef)
    (Θ : PCtx) (Γ Δ Γ' : TyCtx) (P : Proc) (τ : Ty) (ē : List Effect)
    (h : TypedN F D Θ (Γ' ++ Γ) P τ ē) :
    TypedN F D Θ (Γ' ++ Δ ++ Γ) (shiftProc Γ'.length Δ.length P) τ ē := by
  generalize hΓ : (Γ' ++ Γ) = Γ'' at h
  induction h generalizing Γ' with
  | bot Γ'' => simp only [shiftProc, shiftVal]; exact TypedN.bot Θ (Γ' ++ Δ ++ Γ)
  | var Γ'' x t' hLookup hPn =>
      simp only [shiftProc, shiftVal]
      by_cases hLen : x < Γ'.length
      · simp only [hLen, ↓reduceIte]
        have hLookup' : (Γ' ++ Δ ++ Γ)[x]? = some t' := by
          rw [← hΓ] at hLookup
          rw [List.getElem?_append_left hLen] at hLookup
          rw [List.getElem?_append_left
            (show x < (Γ' ++ Δ).length from by simp [List.length_append]; omega)]
          rw [List.getElem?_append_left hLen]
          exact hLookup
        exact TypedN.var Θ (Γ' ++ Δ ++ Γ) x t' hLookup' hPn
      · simp only [hLen, ↓reduceIte]
        have hLookup' : (Γ' ++ Δ ++ Γ)[x + Δ.length]? = some t' := by
          rw [← hΓ] at hLookup
          simp only [List.getElem?_append, if_neg hLen] at hLookup
          simp only [List.getElem?_append, List.length_append,
            show ¬ x + Δ.length < Γ'.length + Δ.length from by omega, ↓reduceIte]
          rw [show x + Δ.length - (Γ'.length + Δ.length) = x - Γ'.length from by omega]
          exact hLookup
        exact TypedN.var Θ (Γ' ++ Δ ++ Γ) (x + Δ.length) t' hLookup' hPn
  | const Γ'' c => simp only [shiftProc, shiftVal]; exact TypedN.const Θ (Γ' ++ Δ ++ Γ) c
  | send Γ'' p τ' hp hPn =>
      simp only [shiftProc, shiftVal]; exact TypedN.send Θ (Γ' ++ Δ ++ Γ) p τ' hp hPn
  | recv Γ'' p τ' hp hPn =>
      simp only [shiftProc, shiftVal]; exact TypedN.recv Θ (Γ' ++ Δ ++ Γ) p τ' hp hPn
  | abs Γ'' τ1 τ2 ē' body hBody hPn ihBody =>
      simp only [shiftProc, shiftVal]
      exact TypedN.abs Θ (Γ' ++ Δ ++ Γ) τ1 τ2 ē' (shiftProc (Γ'.length + 1) Δ.length body)
        (ihBody (τ1 :: Γ') (by simp [hΓ])) hPn
  | app Γ'' P1 P2 τ1 τ2 ē' hP1 hP2 ihP1 ihP2 =>
      simp only [shiftProc]
      exact TypedN.app Θ (Γ' ++ Δ ++ Γ) (shiftProc Γ'.length Δ.length P1)
        (shiftProc Γ'.length Δ.length P2) τ1 τ2 ē' (ihP1 Γ' hΓ) (ihP2 Γ' hΓ)
  | appBot Γ'' P1 P2 ē' hP1 hP2 ihP1 ihP2 =>
      simp only [shiftProc]
      exact TypedN.appBot Θ (Γ' ++ Δ ++ Γ) (shiftProc Γ'.length Δ.length P1)
        (shiftProc Γ'.length Δ.length P2) ē' (ihP1 Γ' hΓ) (ihP2 Γ' hΓ)
  | ite Γ'' P0 P1 P2 τ' ē' hP0 hP1 hP2 ihP0 ihP1 ihP2 =>
      simp only [shiftProc]
      exact TypedN.ite Θ (Γ' ++ Δ ++ Γ) (shiftProc Γ'.length Δ.length P0)
        (shiftProc Γ'.length Δ.length P1) (shiftProc Γ'.length Δ.length P2) τ' ē'
        (ihP0 Γ' hΓ) (ihP1 Γ' hΓ) (ihP2 Γ' hΓ)
  | choose Γ'' p l P0 τ' ē' hp hP0 ihP0 =>
      simp only [shiftProc]
      exact TypedN.choose Θ (Γ' ++ Δ ++ Γ) p l (shiftProc Γ'.length Δ.length P0) τ' ē' hp
        (ihP0 Γ' hΓ)
  | offer Γ'' p branches τ' ē' hp hNe hBrs ihBrs =>
      simp only [shiftProc]
      refine TypedN.offer Θ (Γ' ++ Δ ++ Γ) p (shiftBrs Γ'.length Δ.length branches) τ' ē' hp ?_ ?_
      · cases branches with
        | nil => exact absurd rfl hNe
        | cons hd rest => simp [shiftBrs]
      · intro l P0 hmem
        obtain ⟨P0', hmem', rfl⟩ := (shiftBrs_mem Γ'.length Δ.length l P0 branches).mp hmem
        exact ihBrs l P0' hmem' Γ' hΓ
  | mu Γ'' τk τ' ē' P hk hPn hB hP ihP =>
      simp only [shiftProc]
      exact TypedN.mu Θ (Γ' ++ Δ ++ Γ) τk τ' ē' (shiftProc (Γ'.length + 1) Δ.length P) hk hPn
        (hB.shift _ _)
        (ihP (τk :: Γ') (by simp [hΓ]))
  | fix Γ'' τ1 τ2 ē' body hBody hPn ihBody =>
      simp only [shiftProc, shiftVal]
      exact TypedN.fix Θ (Γ' ++ Δ ++ Γ) τ1 τ2 ē' (shiftProc (Γ'.length + 2) Δ.length body)
        (ihBody (τ1 :: .arrow τ1 ē' τ2 :: Γ') (by simp [hΓ])) hPn
  | call Γ'' f ps qs τ' ē' body hDef hLen hNodup hIn =>
      simp only [shiftProc]
      exact TypedN.call Θ (Γ' ++ Δ ++ Γ) f ps qs τ' ē' body hDef hLen hNodup hIn
  | handle Γ'' P0 h τ' ē' sig hSig hName hLen hNodup hEffTy hContTy hEffBody hRetBody hP ihEffBody ihRetBody ihP =>
      generalize hSigPs : sig.params = qs at hLen hEffTy hContTy
      simp only [shiftProc]
      cases h with
      | mk eff tx tk body_eff tr body_ret =>
        simp only [Handler.eff, Handler.effVarTy, Handler.contVarTy, Handler.retVarTy,
          Handler.effBody, Handler.retBody] at hEffTy hContTy hEffBody hRetBody hP
        refine TypedN.handle_qs Θ (Γ' ++ Δ ++ Γ) qs (shiftProc Γ'.length Δ.length P0)
          (shiftHandler Γ'.length Δ.length (.mk eff tx tk body_eff tr body_ret))
          τ' ē' sig hSig hName hSigPs hLen hNodup ?_ ?_ ?_ ?_ (ihP Γ' hΓ)
        · simpa [shiftHandler] using hEffTy
        · simpa [shiftHandler] using hContTy
        · have := ihEffBody (tk :: tx :: Γ')
            (by simp [hΓ, Handler.contVarTy, Handler.effVarTy])
          simpa [shiftHandler] using this
        · have := ihRetBody (tr :: Γ') (by simp [hΓ, Handler.retVarTy])
          simpa [shiftHandler] using this
  | raise Γ'' sig eff P0 ē0 hSig hName hLen hNodup hPs hP0 ihP0 =>
      simp only [shiftProc]
      exact TypedN.raise Θ (Γ' ++ Δ ++ Γ) sig eff (shiftProc Γ'.length Δ.length P0) _
        hSig hName hLen hNodup hPs (ihP0 Γ' hΓ)
  | sub Γ'' P0 τ1 τ2 ē1 ē2 hInner hTySub hEffSub ihInner =>
      exact TypedN.sub Θ (Γ' ++ Δ ++ Γ) _ τ1 τ2 ē1 ē2 (ihInner Γ' hΓ) hTySub hEffSub

lemma TypedN.weaken_val
    (F : List EffSig) (D : List ProcDef)
    (Θ : PCtx) (Γ Γ' : TyCtx) (V : Val) (τ : Ty) (ē : List Effect)
    (h : TypedN F D Θ Γ (.val V) τ ē) :
    TypedN F D Θ (Γ' ++ Γ) (.val (shiftVal 0 Γ'.length V)) τ ē := by
  have hP := TypedN.weaken_general F D Θ Γ Γ' [] (.val V) τ ē (by simpa using h)
  simpa [shiftProc] using hP

-- Weakening for evaluation contexts: inserting a fresh prefix Δ in front of Γ
-- shifts ctx by Δ.length and leaves the hole/result types and effects alone
-- (Γ never appears in TypedEC's own conclusion type/effects, only implicitly
-- through the Proc premises it carries).
lemma TypedEC.weaken
    (F : List EffSig) (D : List ProcDef)
    (Θ : PCtx) (Γ Δ : TyCtx) (ctx : EvalCtx) (τ1 τ2 : Ty) (ē1 ē2 : List Effect)
    (hCtx : TypedEC F D Θ Γ ctx τ1 τ2 ē1 ē2) :
    TypedEC F D Θ (Δ ++ Γ) (ctx.map (shiftFrame 0 Δ.length)) τ1 τ2 ē1 ē2 := by
  induction hCtx with
  | empty τ ē hPnτ hPnē => exact TypedEC.empty τ ē hPnτ hPnē
  | appL rest P2 τ2' τ3 τresult ē ēresult hP2 hRest ihRest =>
      simp only [List.map_cons, shiftFrame]
      exact TypedEC.appL _ (shiftProc 0 Δ.length P2) τ2' τ3 τresult ē ēresult
        (TypedN.weaken_general F D Θ Γ Δ [] P2 τ2' ē (by simpa using hP2)) ihRest
  | appR rest v τ2' τ3 τresult ē ēresult hV hRest ihRest =>
      simp only [List.map_cons, shiftFrame]
      exact TypedEC.appR _ (shiftVal 0 Δ.length v) τ2' τ3 τresult ē ēresult
        (by simpa using TypedN.weaken_val F D Θ Γ Δ v (.arrow τ2' ē τ3) [] hV) ihRest
  | appLBot rest P2 τresult ē ēresult hP2 hRest ihRest =>
      simp only [List.map_cons, shiftFrame]
      exact TypedEC.appLBot _ (shiftProc 0 Δ.length P2) τresult ē ēresult
        (TypedN.weaken_general F D Θ Γ Δ [] P2 .bot ē (by simpa using hP2)) ihRest
  | appRBot rest v τresult ē ēresult hV hRest ihRest =>
      simp only [List.map_cons, shiftFrame]
      exact TypedEC.appRBot _ (shiftVal 0 Δ.length v) τresult ē ēresult
        (by simpa using TypedN.weaken_val F D Θ Γ Δ v .bot [] hV) ihRest
  | ite rest Pt Pe τ2' τresult ē ēresult hPt hPe hRest ihRest =>
      simp only [List.map_cons, shiftFrame]
      exact TypedEC.ite _ (shiftProc 0 Δ.length Pt) (shiftProc 0 Δ.length Pe) τ2' τresult ē ēresult
        (TypedN.weaken_general F D Θ Γ Δ [] Pt τ2' ē (by simpa using hPt))
        (TypedN.weaken_general F D Θ Γ Δ [] Pe τ2' ē (by simpa using hPe)) ihRest
  | handle rest h τ2' τresult ē ēresult sig hSig hName hLen hNodup hEffTy hContTy hSub hPnRet hEffBody hRetBody hRestT ihRest =>
      generalize hSigPs : sig.params = qs at hLen hEffTy hContTy
      simp only [List.map_cons, shiftFrame]
      cases h with
      | mk eff tx tk body_eff tr body_ret =>
        simp only [Handler.eff, Handler.effVarTy, Handler.contVarTy, Handler.retVarTy,
          Handler.effBody, Handler.retBody] at hEffTy hContTy hSub hEffBody hRetBody
        refine TypedEC.handle_qs (rest.map (shiftFrame 0 Δ.length))
          (.mk eff tx tk (shiftProc 2 Δ.length body_eff) tr (shiftProc 1 Δ.length body_ret))
          τ2' τresult ē ēresult qs sig hSig hName hSigPs hLen hNodup hEffTy hContTy hSub
          (by simpa [Handler.retVarTy] using hPnRet) ?_ ?_ ihRest
        · simpa using TypedN.weaken_general F D Θ Γ Δ [tk, tx] body_eff τ2' ē (by simpa using hEffBody)
        · simpa using TypedN.weaken_general F D Θ Γ Δ [tr] body_ret τ2' ē (by simpa using hRetBody)
  | raise rest τresult ē0 ēresult sig eff hSig hName hLen hNodup hPs hRest ihRest =>
      simp only [List.map_cons, shiftFrame]
      exact TypedEC.raise _ τresult _ ēresult sig eff hSig hName hLen hNodup hPs ihRest
  | sub ctx' τ1' τ2'' τ1'' τ2''' ē1' ē2' ē1'' ē2'' hTySub1 hTySub2 hEffSub1 hEffSub2 hInner ihInner =>
      exact TypedEC.sub _ τ1' τ2'' τ1'' τ2''' ē1' ē2' ē1'' ē2'' hTySub1 hTySub2 hEffSub1 hEffSub2
        ihInner

end Choreff.Network

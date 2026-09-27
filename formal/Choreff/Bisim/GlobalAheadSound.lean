import Choreff.Bisim.GlobalAhead
import Choreff.Bisim.GlobalBisim

/-!
# The soundness half with the network allowed ahead (handler-free)

Branch `global-tight`, `GLOBAL_TIGHT.md` stage 7.  With `GRelA`:

- a **silent** network step is always absorbed: stripping it against `P ⇝* X` either
  absorbs it or extends the silent run `⟦M⟧_r →τ* X` by one step;
- a **visible** step at `p` (and `q`) first lets the choreography **catch up**: while the
  run at `p` is non-empty, its first step is a silent step of `⟦M⟧_p`, matched by a
  choreography τ step (`g_soundness_tau`).  The run's length never grows under
  `push_ahead_n`, so this terminates with an empty run at `p`, and runs at other processes
  are no longer.  Then `g_soundness_com` / `g_soundness_sel` apply to the projection.

Handler-free here (as `GlobalSound.lean`), since `g_soundness_tau` classifies only
handler-free redexes.
-/

namespace Choreff

open Choreo (ChoreoRed pnChoreo Same NoHandle EvalCtx TypedC)
open Choreo (Choreo)
open Network (Proc TypedN ProcDef)
open Prophecy (ProphecyProcRedStar SilentStar)

section GASound

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D} {D_n : List ProcDef}

variable (F D hWFF hWFD D_n) in
/-- The bisimulation relation with the network allowed ahead, one official term. -/
structure GBisimA (Θ : Choreo.PCtx) (T : Choreo.Ty) (M : Choreo) (N : Network.Network) : Prop where
  official : GOfficial F D Θ T [] M
  nh : NoHandle M
  rel : GRelA F D hWFF hWFD D_n Θ T [] M N

variable (F D hWFF hWFD D_n) in
/-- Process `r`'s entry of `GRelA`, with the length of its silent run. -/
def RunAt (Θ : Choreo.PCtx) (T : Choreo.Ty) (M : Choreo) (N : Network.Network) (r : PName)
    (n : Nat) : Prop :=
  ∃ Q P X, ProjChoreo F D hWFF hWFD r [] M Q ∧ N.lookup r = some P ∧
    RunN (projCEffSigs F) D_n n Q X ∧
    ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) [] (projTy T r) (projEffRow [] r) P X

variable (F D hWFF hWFD D_n) in
/-- Every process's projection of `M` `⇝*`-reaches its projection of `M'`. -/
def Moves (Θ : Choreo.PCtx) (T : Choreo.Ty) (M M' : Choreo) : Prop :=
  ∀ r Q, ProjChoreo F D hWFF hWFD r [] M Q → ∃ Q', ProjChoreo F D hWFF hWFD r [] M' Q' ∧
    ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) [] (projTy T r) (projEffRow [] r) Q Q'

variable (F D) in
/-- One step of the official choreography: a τ step, or a `.norm` reduction, each
followed by spine re-tightening. -/
def OStep (Θ : Choreo.PCtx) (M M'' : Choreo) : Prop :=
  (∃ M', Choreo.ChoreoStep F D [] M .tau M' ∧ M'' = Choreo.spineRetightAll Θ.toList M') ∨
  (∃ M₀, Choreo.ChoreoNormRed F D [] M M₀ ∧ M'' = Choreo.spineRetightAll Θ.toList M₀)

variable (F D) in
/-- Official τ steps, any number. -/
def OTauStar (Θ : Choreo.PCtx) : Choreo → Choreo → Prop := Relation.ReflTransGen (OStep F D Θ)

theorem GRelA.runAt {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N : Network.Network}
    (hR : GRelA F D hWFF hWFD D_n Θ T [] M N) {r : PName} {P : Proc}
    (hP : N.lookup r = some P) : ∃ n, RunAt F D hWFF hWFD D_n Θ T M N r n := by
  obtain ⟨Q, hQ, X, hrun, hc⟩ := hR.2 r P hP
  obtain ⟨n, hn⟩ := RunN.ofStar hrun
  exact ⟨n, Q, P, X, hQ, hP, hn, hc⟩

theorem Moves.trans {Θ : Choreo.PCtx} {T : Choreo.Ty} {M M' M'' : Choreo}
    (h1 : Moves F D hWFF hWFD D_n Θ T M M') (h2 : Moves F D hWFF hWFD D_n Θ T M' M'') :
    Moves F D hWFF hWFD D_n Θ T M M'' := fun r Q hQ => by
  obtain ⟨Q', h, c⟩ := h1 r Q hQ
  obtain ⟨Q'', h', c'⟩ := h2 r Q' h
  exact ⟨Q'', h', c.append c'⟩

theorem Moves.normRed (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) {Θ : Choreo.PCtx} {T : Choreo.Ty} :
    ∀ {M M₀ : Choreo}, Choreo.ChoreoNormRed F D [] M M₀ → TypedC F D Θ [] M T [] →
      Moves F D hWFF hWFD D_n Θ T M M₀ := by
  intro M M₀ h
  induction h with
  | base m => exact fun _ r Q hQ => ⟨Q, hQ, .refl _⟩
  | step ctx m m' m'' hRed hRest ih =>
      intro hT
      have hT' := Choreo.thm_preservation_red hWFF hWFD (by simp) ctx hT hRed
      refine Moves.trans (fun r Q hQ => ?_) (ih hT')
      obtain ⟨Q', hQ'⟩ := proj_succ_exists hDn hT hRed hQ
      exact ⟨Q', hQ', projection_normal (by simp) hT
        (.step [] ctx m m' _ hRed (.base _ _)) hQ hQ' hDn hWFFn⟩

theorem Moves.retightAll (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo}
    (hT : TypedC F D Θ [] M T []) :
    Moves F D hWFF hWFD D_n Θ T M (Choreo.spineRetightAll Θ.toList M) :=
  fun _ _ hQ => retightAll_chain hDn hWFFn hT Θ.toList hQ

/-- A run survives a move of the reference term, and does not get longer. -/
theorem RunAt.move (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) {Θ : Choreo.PCtx} {T : Choreo.Ty}
    {M M' : Choreo} {N : Network.Network} {r : PName} {n : Nat}
    (hT : TypedC F D Θ [] M T []) (hMv : Moves F D hWFF hWFD D_n Θ T M M')
    (h : RunAt F D hWFF hWFD D_n Θ T M N r n) :
    ∃ m ≤ n, RunAt F D hWFF hWFD D_n Θ T M' N r m := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  obtain ⟨Q, P, X, hQ, hP, hrun, hc⟩ := h
  obtain ⟨Q', hQ', c'⟩ := hMv r Q hQ
  have hQty : TypedN (projCEffSigs F) D_n (Θ \ {r}) [] Q (projTy T r) (projEffRow [] r) := by
    simpa [projCtx] using proj_type_preservation F D hWFF hWFD (by simp) D_n hDn hT r Q hQ
  obtain ⟨m, X', hm, hr', hx⟩ := push_ahead_n hWFFn hWFDn hrun hQty c'
  exact ⟨m, hm, Q', P, X', hQ', hP, hr', hc.append hx⟩

/-- The relation survives a move of the reference term. -/
theorem GRelA.move (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) {Θ : Choreo.PCtx} {T : Choreo.Ty}
    {M M' : Choreo} {N : Network.Network}
    (hT : TypedC F D Θ [] M T []) (hMv : Moves F D hWFF hWFD D_n Θ T M M')
    (hR : GRelA F D hWFF hWFD D_n Θ T [] M N) : GRelA F D hWFF hWFD D_n Θ T [] M' N := by
  refine ⟨hR.1, fun r P hP => ?_⟩
  obtain ⟨n, hn⟩ := hR.runAt hP
  obtain ⟨m, -, Q, P', X, hQ, hP', hrun, hc⟩ := RunAt.move hDn hWFFn hT hMv hn
  rw [hP] at hP'; cases hP'
  exact ⟨Q, hQ, X, hrun.toStar, hc⟩

/-- **Normalization keeps the relation** (and does not lengthen any run). -/
theorem ga_normalize (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) (hDnh : Choreo.NoHandleDefs D)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N : Network.Network}
    (hB : GBisimA F D hWFF hWFD D_n Θ T M N) :
    ∃ M₀, Choreo.ChoreoNormRed F D [] M M₀ ∧
      normalForm F D [] (Choreo.spineRetightAll Θ.toList M₀) ∧
      GBisimA F D hWFF hWFD D_n Θ T (Choreo.spineRetightAll Θ.toList M₀) N ∧
      ∀ r n, RunAt F D hWFF hWFD D_n Θ T M N r n →
        ∃ m ≤ n, RunAt F D hWFF hWFD D_n Θ T (Choreo.spineRetightAll Θ.toList M₀) N r m := by
  obtain ⟨M₀, hNF, hRed⟩ := lem_existenceNormalForm (F := F) (D := D) (M := M)
  have hT₀ := normRed_typed hWFF hWFD hRed hB.official.1
  have hnh₀ := normRed_noHandle hDnh hRed hB.nh
  have hsame := Choreo.spineRetightAll_same Θ.toList M₀ hnh₀
  have hMv := (Moves.normRed hDn hWFFn hRed hB.official.1).trans (Moves.retightAll hDn hWFFn hT₀)
  exact ⟨M₀, hRed, normalForm_of_same hnh₀ hsame.symm hNF,
    ⟨GOfficial.of_typed hWFF hWFD hT₀, hnh₀.of_same hsame.symm,
      GRelA.move hDn hWFFn hB.official.1 hMv hB.rel⟩,
    fun r n h => RunAt.move hDn hWFFn hB.official.1 hMv h⟩

/-- **One catch-up step.**  The first step of `r`'s silent run is a silent step of
`⟦M⟧_r`, matched by a choreography τ step; the run at `r` gets shorter, others do not
get longer. -/
theorem ga_catch_step (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) (hDnh : Choreo.NoHandleDefs D)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N : Network.Network} {r : PName} {n : Nat}
    (hB : GBisimA F D hWFF hWFD D_n Θ T M N) (hNF : normalForm F D [] M)
    (hr : RunAt F D hWFF hWFD D_n Θ T M N r (n + 1)) :
    ∃ M', Choreo.ChoreoStep F D [] M .tau M' ∧
      GBisimA F D hWFF hWFD D_n Θ T (Choreo.spineRetightAll Θ.toList M') N ∧
      (∃ m ≤ n, RunAt F D hWFF hWFD D_n Θ T (Choreo.spineRetightAll Θ.toList M') N r m) ∧
      ∀ s k, s ≠ r → RunAt F D hWFF hWFD D_n Θ T M N s k →
        ∃ k' ≤ k, RunAt F D hWFF hWFD D_n Θ T (Choreo.spineRetightAll Θ.toList M') N s k' := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  obtain ⟨Q, P, X, hQ, hP, hrun, hc⟩ := hr
  obtain ⟨N₁, hV⟩ := hB.rel.projection
  have hTyOf : ∀ s Q, ProjChoreo F D hWFF hWFD s [] M Q →
      TypedN (projCEffSigs F) D_n (Θ \ {s}) [] Q (projTy T s) (projEffRow [] s) := fun s Q hQ => by
    simpa [projCtx] using proj_type_preservation F D hWFF hWFD (by simp) D_n hDn hB.official.1 s Q hQ
  have lkOf : ∀ s Q P, ProjChoreo F D hWFF hWFD s [] M Q → N.lookup s = some P →
      N₁.lookup s = some Q := by
    intro s Q P hQ hP
    have hs : s ∈ Θ := by
      by_contra h; rw [(hB.rel.1 s).mpr h] at hP; cases hP
    obtain ⟨Q₁, hQ₁⟩ := hV.exists_lookup hs
    rw [hQ₁, ProjChoreo.inj_eq (hV.lookup_some hQ₁).2 hQ]
  have hQ₀ := lkOf r Q P hQ hP
  have hQty := hTyOf r Q hQ
  cases hrun with
  | head hs hrun1 =>
  cases hs with
  | step R R' ctx _ hRed =>
  have hNS : Network.NetStep (projCEffSigs F) D_n N₁ .silent (N₁.insert r (ctx.fill R')) :=
    .tau r ctx R R' N₁ hQ₀ hRed
  obtain ⟨M', hStepM, hRel⟩ := g_soundness_tau hDn hWFFn hB.official hB.nh hNF hV hNS
  have hO := hB.official.step hWFF hWFD hStepM
  have hnh' : NoHandle (Choreo.spineRetightAll Θ.toList M') :=
    (hB.nh.step hDnh hStepM).of_same (Choreo.spineRetightAll_same Θ.toList M' (hB.nh.step hDnh hStepM)).symm
  -- the run at `r`: its first step is the matched one
  have hQ1ty := Prophecy.SilentStar.preservation hWFFn hWFDn
    (Relation.ReflTransGen.single (Network.ProcStep.step R R' ctx _ hRed)) hQty
  obtain ⟨Qr, hQr, hcr⟩ := hRel.2 r _ (Finmap.lookup_insert _)
  obtain ⟨m, Xr, hm, hrunr, hxr⟩ := push_ahead_n hWFFn hWFDn hrun1 hQ1ty hcr
  -- the others: their projections of `M` reach those of the successor
  have other : ∀ s k, s ≠ r → RunAt F D hWFF hWFD D_n Θ T M N s k →
      ∃ k' ≤ k, RunAt F D hWFF hWFD D_n Θ T (Choreo.spineRetightAll Θ.toList M') N s k' := by
    intro s k hsr ⟨Qs, Ps, Xs, hQs, hPs, hruns, hcs⟩
    obtain ⟨Q'', hQ'', c''⟩ := hRel.2 s Qs
      (by rw [Finmap.lookup_insert_of_ne _ hsr]; exact lkOf s Qs Ps hQs hPs)
    obtain ⟨k', X', hk, hr', hx⟩ := push_ahead_n hWFFn hWFDn hruns (hTyOf s Qs hQs) c''
    exact ⟨k', hk, Q'', Ps, X', hQ'', hPs, hr', hcs.append hx⟩
  refine ⟨M', hStepM, ⟨hO, hnh', hB.rel.1, fun s Ps hPs => ?_⟩,
    ⟨m, hm, Qr, P, Xr, hQr, hP, hrunr, hc.append hxr⟩, other⟩
  by_cases hsr : s = r
  · subst hsr
    rw [hP] at hPs; cases hPs
    exact ⟨Qr, hQr, Xr, hrunr.toStar, hc.append hxr⟩
  · obtain ⟨k, hk⟩ := hB.rel.runAt hPs
    obtain ⟨k', -, Q', P', X', hQ', hP', hr', hc'⟩ := other s k hsr hk
    rw [hPs] at hP'; cases hP'
    exact ⟨Q', hQ', X', hr'.toStar, hc'⟩

/-- **Catch-up.**  The choreography takes τ steps until the run at `r` is empty; runs at
other processes do not get longer. -/
theorem ga_catch_up (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) (hDnh : Choreo.NoHandleDefs D)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {N : Network.Network} (r : PName) (n : Nat) :
    ∀ {M : Choreo}, GBisimA F D hWFF hWFD D_n Θ T M N → normalForm F D [] M →
      RunAt F D hWFF hWFD D_n Θ T M N r n →
      ∃ M', OTauStar F D Θ M M' ∧ GBisimA F D hWFF hWFD D_n Θ T M' N ∧
        normalForm F D [] M' ∧ RunAt F D hWFF hWFD D_n Θ T M' N r 0 ∧
        ∀ s k, s ≠ r → RunAt F D hWFF hWFD D_n Θ T M N s k →
          ∃ k' ≤ k, RunAt F D hWFF hWFD D_n Θ T M' N s k' := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M hB hNF hr
  cases n with
  | zero => exact ⟨M, .refl, hB, hNF, hr, fun s k _ h => ⟨k, le_refl _, h⟩⟩
  | succ n =>
      obtain ⟨M', hStepM, hB', ⟨m, hm, hr'⟩, hother⟩ := ga_catch_step hDn hWFFn hDnh hB hNF hr
      obtain ⟨M₀, hRed₀, hNF₀, hB₀, hkeep₀⟩ := ga_normalize hDn hWFFn hDnh hB'
      obtain ⟨m', hm', hr₀⟩ := hkeep₀ r m hr'
      obtain ⟨M'', hτ, hB'', hNF'', hz, hkeep⟩ := ih m' (by omega) hB₀ hNF₀ hr₀
      refine ⟨M'', ?_, hB'', hNF'', hz, fun s k hs h => ?_⟩
      · exact Relation.ReflTransGen.head (Or.inl ⟨M', hStepM, rfl⟩)
          (Relation.ReflTransGen.head (Or.inr ⟨M₀, hRed₀, rfl⟩) hτ)
      · obtain ⟨k₁, hk₁, h₁⟩ := hother s k hs h
        obtain ⟨k₂, hk₂, h₂⟩ := hkeep₀ s k₁ h₁
        obtain ⟨k₃, hk₃, h₃⟩ := hkeep s k₂ hs h₂
        exact ⟨k₃, by omega, h₃⟩

/-- After a two-process step matched on the projection: the relation for the
successor.  The acting processes are related through the matched step; everyone else
keeps its silent run, pushed along. -/
theorem ga_finish_two (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {Mc M'' : Choreo} {N N₁ : Network.Network} {p q : PName}
    {Ap Aq Yp Yq : Proc} (hpq : p ≠ q)
    (hT : TypedC F D Θ [] Mc T []) (hR : GRelA F D hWFF hWFD D_n Θ T [] Mc N)
    (hV : Projection F D hWFF hWFD Θ Mc N₁)
    (hdom : ∀ s, ((N.insert p Ap).insert q Aq).lookup s = none ↔ s ∉ Θ)
    (hcp : ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {p}) [] (projTy T p) (projEffRow [] p) Ap Yp)
    (hcq : ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {q}) [] (projTy T q) (projEffRow [] q) Aq Yq)
    (hRel : GRel F D hWFF hWFD D_n Θ T [] M'' ((N₁.insert p Yp).insert q Yq)) :
    GRelA F D hWFF hWFD D_n Θ T [] M'' ((N.insert p Ap).insert q Aq) := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  refine ⟨hdom, fun s P hP => ?_⟩
  by_cases hsq : s = q
  · subst hsq
    rw [Finmap.lookup_insert] at hP; cases hP
    obtain ⟨Q'', hQ'', c⟩ := hRel.2 s Yq (Finmap.lookup_insert _)
    exact ⟨Q'', hQ'', Q'', .refl, hcq.append c⟩
  by_cases hsp : s = p
  · subst hsp
    rw [Finmap.lookup_insert_of_ne _ hsq, Finmap.lookup_insert] at hP; cases hP
    obtain ⟨Q'', hQ'', c⟩ := hRel.2 s Yp
      (by rw [Finmap.lookup_insert_of_ne _ hsq, Finmap.lookup_insert])
    exact ⟨Q'', hQ'', Q'', .refl, hcp.append c⟩
  rw [Finmap.lookup_insert_of_ne _ hsq, Finmap.lookup_insert_of_ne _ hsp] at hP
  obtain ⟨Qs, hQs, Xs, hruns, hcs⟩ := hR.2 s P hP
  have hs : s ∈ Θ := by
    by_contra h; rw [(hR.1 s).mpr h] at hP; cases hP
  obtain ⟨Q₁, hQ₁⟩ := hV.exists_lookup hs
  obtain rfl := ProjChoreo.inj_eq hQs (hV.lookup_some hQ₁).2
  obtain ⟨Q'', hQ'', c⟩ := hRel.2 s Qs
    (by rw [Finmap.lookup_insert_of_ne _ hsq, Finmap.lookup_insert_of_ne _ hsp]; exact hQ₁)
  have hQty : TypedN (projCEffSigs F) D_n (Θ \ {s}) [] Qs (projTy T s) (projEffRow [] s) := by
    simpa [projCtx] using proj_type_preservation F D hWFF hWFD (by simp) D_n hDn hT s Qs hQs
  obtain ⟨X', hr', hx⟩ := push_ahead hWFFn hWFDn hruns hQty c
  exact ⟨Q'', hQ'', X', hr', hcs.append hx⟩

/-- Catching up two processes: both runs empty. -/
theorem ga_catch_up_two (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) (hDnh : Choreo.NoHandleDefs D)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N : Network.Network} {p q : PName}
    {Pp Pq : Proc} (hpq : p ≠ q)
    (hB : GBisimA F D hWFF hWFD D_n Θ T M N) (hNF : normalForm F D [] M)
    (h1 : N.lookup p = some Pp) (h2 : N.lookup q = some Pq) :
    ∃ Mc, OTauStar F D Θ M Mc ∧ GBisimA F D hWFF hWFD D_n Θ T Mc N ∧ normalForm F D [] Mc ∧
      RunAt F D hWFF hWFD D_n Θ T Mc N p 0 ∧ RunAt F D hWFF hWFD D_n Θ T Mc N q 0 := by
  obtain ⟨n₁, hr1⟩ := hB.rel.runAt h1
  obtain ⟨M₁, hτ1, hB1, hNF1, hz1, -⟩ := ga_catch_up hDn hWFFn hDnh p n₁ hB hNF hr1
  obtain ⟨n₂, hr2⟩ := hB1.rel.runAt h2
  obtain ⟨Mc, hτ2, hBc, hNFc, hz2, hkeep⟩ := ga_catch_up hDn hWFFn hDnh q n₂ hB1 hNF1 hr2
  obtain ⟨k, hk, hz1'⟩ := hkeep p 0 hpq hz1
  obtain rfl : k = 0 := by omega
  exact ⟨Mc, hτ1.trans hτ2, hBc, hNFc, hz1', hz2⟩

/-- An empty run: the network process `⇝*`-reaches the projection itself. -/
theorem RunAt.zero {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N : Network.Network}
    {r : PName} {P : Proc} (h : RunAt F D hWFF hWFD D_n Θ T M N r 0) (hP : N.lookup r = some P) :
    ∃ Q, ProjChoreo F D hWFF hWFD r [] M Q ∧
      ProphecyProcRedStar (projCEffSigs F) D_n (Θ \ {r}) [] (projTy T r) (projEffRow [] r) P Q := by
  obtain ⟨Q, P', X, hQ, hP', hrun, hc⟩ := h
  rw [hP] at hP'; cases hP'
  rw [hrun.zero] at hc
  exact ⟨Q, hQ, hc⟩

/-- **Soundness, network allowed ahead (handler-free).**  A silent network step is
absorbed.  A visible one is matched by official τ steps (the choreography catching up
with the acting processes) and then the matching visible step.  The side conditions are
`net_soundness`'s (typed result, distinct offer labels). -/
theorem ga_sound (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) (hDnh : Choreo.NoHandleDefs D)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N N' : Network.Network}
    {μ : Network.NLabel}
    (hB : GBisimA F D hWFF hWFD D_n Θ T M N) (hNF : normalForm F D [] M)
    (hStep : Network.NetStep (projCEffSigs F) D_n N μ N')
    (hTy : ∀ r P, N'.lookup r = some P →
      TypedN (projCEffSigs F) D_n (Θ \ {r}) [] P (projTy T r) (projEffRow [] r))
    (hNodup : ∀ r P, N.lookup r = some P → Prophecy.OfferNodup P) :
    (μ = .silent ∧ GBisimA F D hWFF hWFD D_n Θ T M N') ∨
    ∃ (M₁ : Choreo) (μc : Choreo.EvalLabel) (M₂ : Choreo), OTauStar F D Θ M M₁ ∧
      Choreo.ChoreoStep F D [] M₁ μc M₂ ∧ μc.toNLabel = μ ∧
      GBisimA F D hWFF hWFD D_n Θ T (Choreo.spineRetightAll Θ.toList M₂) N' := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  have hdom := Network.NetStep.lookup_none_iff hStep
  cases hStep with
  | tau r ctx P P' _ hLk hRed =>
      refine Or.inl ⟨rfl, hB.official, hB.nh, fun s => by rw [hdom s]; exact hB.rel.1 s,
        fun s Y hY => ?_⟩
      by_cases hs : s = r
      · subst hs
        rw [Finmap.lookup_insert] at hY; cases hY
        obtain ⟨Q, hQ, X, hrun, hc⟩ := hB.rel.2 s _ hLk
        rcases Prophecy.proc_soundness hWFFn hWFDn hc (.step P P' ctx .silent hRed)
            (hTy s _ (Finmap.lookup_insert _)) (fun _ _ h => by cases h) with
          ⟨-, hc'⟩ | ⟨X', hX', hc'⟩ | hF
        · exact ⟨Q, hQ, X, hrun, hc'⟩
        · exact ⟨Q, hQ, X', hrun.tail hX', hc'⟩
        · obtain ⟨_, _, _, _, h, -⟩ := hF; cases h
      · rw [Finmap.lookup_insert_of_ne _ hs] at hY
        exact hB.rel.2 s Y hY
  | com p q ctx1 ctx2 P1 P1' P2 P2' _ c h1 h2 hRed1 hRed2 =>
      have hS1 : Network.ProcStep (projCEffSigs F) D_n (ctx1.fill P1) (.sendL q c)
          (ctx1.fill P1') := .step _ _ _ _ hRed1
      have hS2 : Network.ProcStep (projCEffSigs F) D_n (ctx2.fill P2) (.recvL p c)
          (ctx2.fill P2') := .step _ _ _ _ hRed2
      have hpq : p ≠ q := by
        intro e; subst e
        rw [h1] at h2
        have heq := Option.some.inj h2
        rw [heq] at hS1
        simpa [DF.SameAct] using
          (DF.ProcStep.det hWFFn hWFDn hS1 hS2 (hNodup p _ (h1.trans (congrArg some heq)))).1
      obtain ⟨Mc, hτ, hBc, hNFc, hz1, hz2⟩ := ga_catch_up_two hDn hWFFn hDnh hpq hB hNF h1 h2
      obtain ⟨Qp, hQp, hcp⟩ := hz1.zero h1
      obtain ⟨Qq, hQq, hcq⟩ := hz2.zero h2
      have hLp' : ((N.insert p (ctx1.fill P1')).insert q (ctx2.fill P2')).lookup p =
          some (ctx1.fill P1') := by rw [Finmap.lookup_insert_of_ne _ hpq, Finmap.lookup_insert]
      rcases Prophecy.proc_soundness hWFFn hWFDn hcp hS1 (hTy p _ hLp')
          (fun _ _ h => by cases h) with ⟨h, -⟩ | ⟨Yp, hYp, hcYp⟩ | hF
      · cases h
      swap
      · obtain ⟨_, _, _, _, h, -⟩ := hF; cases h
      rcases Prophecy.proc_soundness hWFFn hWFDn hcq hS2 (hTy q _ (Finmap.lookup_insert _))
          (fun _ _ h => by cases h) with ⟨h, -⟩ | ⟨Yq, hYq, hcYq⟩ | hF
      · cases h
      swap
      · obtain ⟨_, _, _, _, h, -⟩ := hF; cases h
      obtain ⟨N₁, hV⟩ := hBc.rel.projection
      have lk : ∀ {s Q P}, ProjChoreo F D hWFF hWFD s [] Mc Q → N.lookup s = some P →
          N₁.lookup s = some Q := by
        intro s Q P hQ hP
        have hs : s ∈ Θ := by
          by_contra h; rw [(hBc.rel.1 s).mpr h] at hP; cases hP
        obtain ⟨Q₁, hQ₁⟩ := hV.exists_lookup hs
        rw [hQ₁, ProjChoreo.inj_eq (hV.lookup_some hQ₁).2 hQ]
      have hLp := lk hQp h1
      have hLq := lk hQq h2
      cases hYp with
      | step R1 R1' c1 _ hR1 =>
      cases hYq with
      | step R2 R2' c2 _ hR2 =>
      have hNS := Network.NetStep.com p q c1 c2 R1 R1' R2 R2' N₁ c hLp hLq hR1 hR2
      obtain ⟨M₂, hStepM, hRel⟩ := g_soundness_com hDn hWFFn hBc.official hBc.nh hNFc hV hNS
      refine Or.inr ⟨Mc, .com p q, M₂, hτ, hStepM, rfl, hBc.official.step hWFF hWFD hStepM,
        (hBc.nh.step hDnh hStepM).of_same (Choreo.spineRetightAll_same Θ.toList M₂ (hBc.nh.step hDnh hStepM)).symm, ?_⟩
      exact ga_finish_two hDn hWFFn hpq hBc.official.1 hBc.rel hV
        (fun s => by rw [hdom s]; exact hBc.rel.1 s) hcYp hcYq hRel
  | select p q ctx1 ctx2 P1 P1' P2 P2' _ l h1 h2 hRed1 hRed2 =>
      have hS1 : Network.ProcStep (projCEffSigs F) D_n (ctx1.fill P1) (.selectL q l)
          (ctx1.fill P1') := .step _ _ _ _ hRed1
      have hS2 : Network.ProcStep (projCEffSigs F) D_n (ctx2.fill P2) (.offerL p l)
          (ctx2.fill P2') := .step _ _ _ _ hRed2
      have hpq : p ≠ q := by
        intro e; subst e
        rw [h1] at h2
        have heq := Option.some.inj h2
        rw [heq] at hS1
        simpa [DF.SameAct] using
          (DF.ProcStep.det hWFFn hWFDn hS1 hS2 (hNodup p _ (h1.trans (congrArg some heq)))).1
      obtain ⟨Mc, hτ, hBc, hNFc, hz1, hz2⟩ := ga_catch_up_two hDn hWFFn hDnh hpq hB hNF h1 h2
      obtain ⟨Qp, hQp, hcp⟩ := hz1.zero h1
      obtain ⟨Qq, hQq, hcq⟩ := hz2.zero h2
      obtain ⟨N₁, hV⟩ := hBc.rel.projection
      have lk : ∀ {s Q P}, ProjChoreo F D hWFF hWFD s [] Mc Q → N.lookup s = some P →
          N₁.lookup s = some Q := by
        intro s Q P hQ hP
        have hs : s ∈ Θ := by
          by_contra h; rw [(hBc.rel.1 s).mpr h] at hP; cases hP
        obtain ⟨Q₁, hQ₁⟩ := hV.exists_lookup hs
        rw [hQ₁, ProjChoreo.inj_eq (hV.lookup_some hQ₁).2 hQ]
      have hLp := lk hQp h1
      have hLq := lk hQq h2
      have hLp' : ((N.insert p (ctx1.fill P1')).insert q (ctx2.fill P2')).lookup p =
          some (ctx1.fill P1') := by rw [Finmap.lookup_insert_of_ne _ hpq, Finmap.lookup_insert]
      rcases Prophecy.proc_soundness hWFFn hWFDn hcp hS1 (hTy p _ hLp')
          (fun _ _ h => by cases h) with ⟨h, -⟩ | ⟨Yp, hYp, hcYp⟩ | hF
      · cases h
      swap
      · obtain ⟨_, _, _, _, h, -⟩ := hF; cases h
      rcases Prophecy.proc_soundness hWFFn hWFDn hcq hS2 (hTy q _ (Finmap.lookup_insert _))
          (fun _ _ _ => hNodup q _ h2) with ⟨h, -⟩ | ⟨Yq, hYq, hcYq⟩ | hF
      · cases h
      swap
      · -- the projection is `SelectCoherent`: the offer has the selected label
        obtain ⟨q', l', ctxo, brs, hlab, hQo, hnot⟩ := hF
        injection hlab with e1 e2
        subst e1; subst e2
        exact absurd (g_selectCoherent hDn hWFFn hBc.official hBc.nh hNFc hV p q l Qp Yp ctxo brs
          hLp hYp (by rw [← hQo]; exact hLq)) hnot
      cases hYp with
      | step R1 R1' c1 _ hR1 =>
      cases hYq with
      | step R2 R2' c2 _ hR2 =>
      have hNS := Network.NetStep.select p q c1 c2 R1 R1' R2 R2' N₁ l hLp hLq hR1 hR2
      obtain ⟨M₂, hStepM, hRel⟩ := g_soundness_sel hDn hWFFn hBc.official hBc.nh hNFc hV hNS
      refine Or.inr ⟨Mc, .sel p q l, M₂, hτ, hStepM, rfl, hBc.official.step hWFF hWFD hStepM,
        (hBc.nh.step hDnh hStepM).of_same (Choreo.spineRetightAll_same Θ.toList M₂ (hBc.nh.step hDnh hStepM)).symm, ?_⟩
      exact ga_finish_two hDn hWFFn hpq hBc.official.1 hBc.rel hV
        (fun s => by rw [hdom s]; exact hBc.rel.1 s) hcYp hcYq hRel

/-- In a handler-free official term the tight successor is the successor itself. -/
theorem TightSucc.of_noHandle {M M' Mt : Choreo} (hnh : NoHandle M) (h : TightSucc M M' Mt) :
    Mt = M' := by
  rcases h with h | ⟨ctx, hd, m, rfl, -, -⟩
  · exact h
  · exact absurd (Choreo.NoHandle.fill ctx hnh).1 (by simp [NoHandle])

/-- **Completeness half, network allowed ahead (handler-free packaging).** -/
theorem gabisim_complete (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F)) (hDnh : Choreo.NoHandleDefs D)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M M' : Choreo} {N : Network.Network}
    {μ : Choreo.EvalLabel}
    (hB : GBisimA F D hWFF hWFD D_n Θ T M N) (hStep : Choreo.ChoreoStep F D [] M μ M') :
    (μ = .tau ∧ GBisimA F D hWFF hWFD D_n Θ T (Choreo.spineRetightAll Θ.toList M') N) ∨
    ∃ N₂ N'', Network.NetStepSilent_Star (projCEffSigs F) D_n N N₂ ∧
      Network.NetStep (projCEffSigs F) D_n N₂ μ.toNLabel N'' ∧
      GBisimA F D hWFF hWFD D_n Θ T (Choreo.spineRetightAll Θ.toList M') N'' := by
  have hnh' : NoHandle (Choreo.spineRetightAll Θ.toList M') :=
    (hB.nh.step hDnh hStep).of_same (Choreo.spineRetightAll_same Θ.toList M' (hB.nh.step hDnh hStep)).symm
  obtain ⟨Mt, hS, hOff, hrest⟩ := global_simulation_ahead hDn hWFFn hB.official hB.rel hStep
  obtain rfl := hS.of_noHandle hB.nh
  rcases hrest with ⟨N₂, N'', h1, h2, h3⟩ | ⟨hμ, h3⟩
  · exact Or.inr ⟨N₂, N'', h1, h2, ⟨hOff, hnh', h3⟩⟩
  · exact Or.inl ⟨hμ, ⟨hOff, hnh', h3⟩⟩

/-- **Start**: the projection of a typed handler-free choreography is related to its
official form. -/
theorem gabisim_init (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M : Choreo} {N : Network.Network}
    (hT : TypedC F D Θ [] M T []) (hnh : NoHandle M) (hN : Projection F D hWFF hWFD Θ M N) :
    GBisimA F D hWFF hWFD D_n Θ T (Choreo.spineRetightAll Θ.toList M) N := by
  obtain ⟨hO, hR⟩ := GRelA.init (D_n := D_n) hDn hWFFn hT hN
  exact ⟨hO, hnh.of_same (Choreo.spineRetightAll_same Θ.toList M hnh).symm, hR⟩

end GASound

end Choreff

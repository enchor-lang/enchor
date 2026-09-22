import Choreff.DF.Diamond
import Choreff.DF.RandomDescent
import Choreff.Prophecy.ProjCompleteness
import Choreff.Steps

/-!
# Deadlock freedom

**`deadlock_freedom`**: if `⟦M₀⟧ →* N` for a closed, well-typed, effect-free
choreography `M₀`, and `N` cannot step, then every process of `N` is a value.

No projection *soundness* is used.  The argument:

1. the network step relation has the diamond property (`net_diamond`) on networks
   whose offers have distinct labels, an invariant of projected networks
   (`Nodup.lean`);
2. so, by random descent, every execution from `⟦M₀⟧` is at most as long as the
   one reaching `N` and can still reach `N`;
3. projection completeness builds an execution that follows the choreography:
   normalise (`projection_normal`), take a non-`.norm` step (`thm_progress` on a
   normal form), match it (`projection_completeness`, `net_completeness`).  Each
   round adds at least one network step, so it cannot go on for ever; it can only
   stop once the choreography is a value, and then the network silently reaches
   an all-values state (bifurcation);
4. an all-values network is terminal, so by (2) it *is* `N`.
-/

namespace Choreff.DF

open Network (Proc Network)
open Prophecy (IsVal NetProphecyStar ProphecyProcRedStar SilentStar)

/-- One network step, any label. -/
def NStep (FSig : List Network.EffSig) (D : List Network.ProcDef) (A B : Network) : Prop :=
  ∃ l, Network.NetStep FSig D A l B

def AllVal (N : Network) : Prop := ∀ p P, N.lookup p = some P → IsVal P

def NetNd (N : Network) : Prop := ∀ p P, N.lookup p = some P → NdP P

section Net

variable {FSig : List Network.EffSig} {D : List Network.ProcDef}

theorem NetNd.insert {N : Network} (h : NetNd N) {p : PName} {X : Proc} (hX : NdP X) :
    NetNd (N.insert p X) := by
  intro q Q hq
  by_cases hqp : q = p
  · subst hqp; rw [Finmap.lookup_insert] at hq; cases hq; exact hX
  · rw [Finmap.lookup_insert_of_ne _ hqp] at hq; exact h q Q hq

theorem NetNd.step (hD : ∀ d ∈ D, NdP d.body) {N N' : Network} (h : NetNd N)
    (hs : NStep FSig D N N') : NetNd N' := by
  obtain ⟨l, hs⟩ := hs
  cases hs with
  | tau p ctx P P' _ hLk hRed =>
      exact h.insert (NdP_procStep hD (.step P P' ctx _ hRed) (h p _ hLk))
  | com p q ctx1 ctx2 P1 P1' P2 P2' _ c h1 h2 hR1 hR2 =>
      exact (h.insert (NdP_procStep hD (.step _ _ ctx1 _ hR1) (h p _ h1))).insert
        (NdP_procStep hD (.step _ _ ctx2 _ hR2) (h q _ h2))
  | select p q ctx1 ctx2 P1 P1' P2 P2' _ l h1 h2 hR1 hR2 =>
      exact (h.insert (NdP_procStep hD (.step _ _ ctx1 _ hR1) (h p _ h1))).insert
        (NdP_procStep hD (.step _ _ ctx2 _ hR2) (h q _ h2))

theorem AllVal.terminal {N N' : Network} (h : AllVal N) : ¬ NStep FSig D N N' := by
  rintro ⟨l, hs⟩
  have bad : ∀ {p ctx R R' l}, N.lookup p = some (Network.EvalCtx.fill ctx R) →
      Network.ProcRed FSig D R l R' → False := fun hLk hRed =>
    Prophecy.EvalCtx.fill_not_isVal (Prophecy.ProcRed.not_isVal hRed) (h _ _ hLk)
  cases hs with
  | tau _ _ _ _ _ hLk hRed => exact bad hLk hRed
  | com _ _ _ _ _ _ _ _ _ _ h1 _ hR1 _ => exact bad h1 hR1
  | select _ _ _ _ _ _ _ _ _ _ h1 _ hR1 _ => exact bad h1 hR1

theorem silentStar_rtg {N N' : Network} (h : Network.NetStepSilent_Star FSig D N N') :
    Relation.ReflTransGen (NStep FSig D) N N' := by
  induction h with
  | refl => exact .refl
  | step A B C hAB _ ih => exact .head ⟨_, hAB⟩ ih

/-- If every process can silently reach a value, the network can reach an
all-values state. -/
theorem to_values : ∀ (L : List PName) (N : Network),
    (∀ p ∈ L, ∀ P, N.lookup p = some P → ∃ S, SilentStar FSig D P S ∧ IsVal S) →
    ∃ W, Relation.ReflTransGen (NStep FSig D) N W ∧
      (∀ p ∈ L, ∀ P, W.lookup p = some P → IsVal P) ∧ (∀ p, p ∉ L → W.lookup p = N.lookup p)
  | [], N, _ => ⟨N, .refl, by simp, fun _ _ => rfl⟩
  | p :: rest, N, h => by
      cases hp : N.lookup p with
      | none =>
          obtain ⟨W, hW, hval, hsame⟩ := to_values rest N (fun q hq => h q (by simp [hq]))
          refine ⟨W, hW, ?_, fun q hq => hsame q (fun h' => hq (by simp [h']))⟩
          intro q hq Q hQ
          rcases List.mem_cons.mp hq with rfl | hq
          · by_cases hr : q ∈ rest
            · exact hval q hr Q hQ
            · rw [hsame q hr, hp] at hQ; cases hQ
          · exact hval q hq Q hQ
      | some P =>
          obtain ⟨S, hPS, hS⟩ := h p (by simp) P hp
          obtain ⟨N₁, hN₁, hN₁p, hN₁q⟩ := Prophecy.silentStar_net hPS hp
          have h' : ∀ q ∈ rest, ∀ Q, N₁.lookup q = some Q →
              ∃ S, SilentStar FSig D Q S ∧ IsVal S := by
            intro q hq Q hQ
            by_cases hqp : q = p
            · subst hqp; rw [hN₁p] at hQ; cases hQ; exact ⟨_, .refl, hS⟩
            · rw [hN₁q q hqp] at hQ; exact h q (by simp [hq]) Q hQ
          obtain ⟨W, hW, hval, hsame⟩ := to_values rest N₁ h'
          refine ⟨W, (silentStar_rtg hN₁).trans hW, ?_, ?_⟩
          · intro q hq Q hQ
            by_cases hr : q ∈ rest
            · exact hval q hr Q hQ
            · have hqp : q = p := by
                rcases List.mem_cons.mp hq with h | h
                · exact h
                · exact absurd h hr
              subst hqp
              rw [hsame q hr, hN₁p] at hQ; cases hQ; exact hS
          · intro q hq
            have hqp : q ≠ p := fun h' => hq (by simp [h'])
            rw [hsame q (fun h' => hq (by simp [h'])), hN₁q q hqp]

theorem to_values_net (N : Network)
    (h : ∀ p P, N.lookup p = some P → ∃ S, SilentStar FSig D P S ∧ IsVal S) :
    ∃ W, Relation.ReflTransGen (NStep FSig D) N W ∧ AllVal W := by
  obtain ⟨W, hW, hval, hsame⟩ := to_values N.keys.toList N (fun p _ P hP => h p P hP)
  refine ⟨W, hW, fun p P hP => ?_⟩
  by_cases hk : p ∈ N.keys.toList
  · exact hval p hk P hP
  · rw [hsame p hk] at hP
    exact absurd (Finmap.mem_of_lookup_eq_some hP)
      (by simpa [Finmap.mem_keys] using hk)

theorem NetProphecyStar.refl {Θn : PName → Network.PCtx} {T : PName → Network.Ty × List Effect}
    (N : Network) : NetProphecyStar FSig D Θn T N N := by
  intro p
  cases h : N.lookup p with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some P => exact Or.inr ⟨P, P, rfl, rfl, .refl _⟩

theorem NetProphecyStar.trans {Θn : PName → Network.PCtx} {T : PName → Network.Ty × List Effect}
    {N₁ N₂ N₃ : Network} (h₁ : NetProphecyStar FSig D Θn T N₁ N₂)
    (h₂ : NetProphecyStar FSig D Θn T N₂ N₃) : NetProphecyStar FSig D Θn T N₁ N₃ := by
  intro p
  rcases h₁ p with ⟨a, b⟩ | ⟨P, P', hP, hP', hc⟩ <;> rcases h₂ p with ⟨c, d⟩ | ⟨Q, Q', hQ, hQ', hc'⟩
  · exact Or.inl ⟨a, d⟩
  · rw [b] at hQ; cases hQ
  · rw [hP'] at c; cases c
  · rw [hP'] at hQ; cases hQ
    exact Or.inr ⟨P, Q', hP, hQ', hc.append hc'⟩

/-- A process related by `⇝*` to a value silently reaches a value. -/
theorem silent_to_value (hWFF : Network.WFEffSigs FSig) (hWFD : Network.WFProcDefs FSig D)
    {Θ : Network.PCtx} {τ : Network.Ty} {ē : List Effect} {P : Proc} {w : Network.Val}
    (h : ProphecyProcRedStar FSig D Θ [] τ ē P (.val w)) :
    ∃ S, SilentStar FSig D P S ∧ IsVal S := by
  obtain ⟨S, hPS, hSw⟩ := Prophecy.ParStar.bifurcate hWFF hWFD (Prophecy.ParStar.ofProphecyStar hWFF hWFD h)
  refine ⟨S, hPS, ?_⟩
  have key : ∀ {A B}, Prophecy.ParIntStar FSig D Θ [] τ ē A B → (IsVal A ↔ IsVal B) := by
    intro A B hAB
    induction hAB with
    | refl => exact Iff.rfl
    | tail _ hstep ih => exact ih.trans hstep.isVal_iff
  exact (key hSw).mpr (by simp [IsVal])

end Net

section Main

variable {F : List Choreo.CEffSig} {D : List Choreo.CProcDef}
  {hWFF : Choreo.WFEffSigs F} {hWFD : Choreo.WFProcDefs F D} {D_n : List Network.ProcDef}

theorem normRed_typed (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    {T : Choreo.Ty} {ē : List Effect} {M M' : Choreo.Choreo}
    (hR : Choreo.ChoreoNormRed F D Γ M M') (hT : Choreo.TypedC F D Θ Γ M T ē) :
    Choreo.TypedC F D Θ Γ M' T ē := by
  induction hR with
  | base => exact hT
  | step ctx m m' m'' hRed _ ih =>
      exact ih (Choreo.thm_preservation hWFF hWFD hΓ _ _ _ hT (.tau_norm "" ctx m m' hRed))

theorem normRed_proj (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    {Θ : Choreo.PCtx} {Γ : Choreo.TyCtx} (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    {T : Choreo.Ty} {ē : List Effect} {M M' : Choreo.Choreo}
    (hR : Choreo.ChoreoNormRed F D Γ M M') (hT : Choreo.TypedC F D Θ Γ M T ē)
    {r : PName} {P : Proc} (hP : ProjChoreo F D hWFF hWFD r Γ M P) :
    ∃ P', ProjChoreo F D hWFF hWFD r Γ M' P' := by
  induction hR generalizing P with
  | base => exact ⟨P, hP⟩
  | step ctx m m' m'' hRed _ ih =>
      have hs : Choreo.ChoreoStep F D _ (ctx.fill m) .tau (ctx.fill m') :=
        .tau_norm "" ctx m m' hRed
      obtain ⟨P₁, hP₁⟩ := proj_step_preserves hΓ hDn.2.1 hT hs hP
      exact ih (Choreo.thm_preservation hWFF hWFD hΓ _ _ _ hT hs) hP₁

/-- A choreography typed at `Θ` whose every process projects has a projected
network on `Θ`. -/
theorem proj_net_of {Θ : Choreo.PCtx} {M : Choreo.Choreo}
    (h : ∀ r ∈ Θ, ∃ P, ProjChoreo F D hWFF hWFD r [] M P) :
    ∃ N, Projection F D hWFF hWFD Θ M N := Projection.exists Θ h

theorem Projection.all {Θ : Choreo.PCtx} {M : Choreo.Choreo} {N : Network}
    (h : Projection F D hWFF hWFD Θ M N) : ∀ r ∈ Θ, ∃ P, ProjChoreo F D hWFF hWFD r [] M P := by
  intro r hr
  obtain ⟨P, hP⟩ := h.exists_lookup hr
  exact ⟨P, (h.lookup_some hP).2⟩

theorem Projection.typed (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {ē : List Effect} {M : Choreo.Choreo} {N : Network}
    (hT : Choreo.TypedC F D Θ [] M T ē) (h : Projection F D hWFF hWFD Θ M N) :
    ∀ p P, N.lookup p = some P →
      Network.TypedN (projCEffSigs F) D_n ((fun r => Θ \ {r}) p) []
        P ((fun r => (projTy T r, projEffRow ē r)) p).1 ((fun r => (projTy T r, projEffRow ē r)) p).2 := by
  intro p P hP
  exact proj_type_preservation F D hWFF hWFD (by simp) D_n hDn hT p P (h.lookup_some hP).2

/-- **Deadlock freedom.** -/
theorem deadlock_freedom (hDn : IsProjProcDefs F D hWFF hWFD D_n)
    (hWFFn : Network.WFEffSigs (projCEffSigs F))
    {Θ : Choreo.PCtx} {T : Choreo.Ty} {M₀ : Choreo.Choreo} {N₀ N : Network}
    (hT : Choreo.TypedC F D Θ [] M₀ T []) (hN₀ : Projection F D hWFF hWFD Θ M₀ N₀)
    (hReach : Relation.ReflTransGen (NStep (projCEffSigs F) D_n) N₀ N)
    (hStuck : ∀ N', ¬ NStep (projCEffSigs F) D_n N N') : AllVal N := by
  have hWFDn := proj_WFDef_preservation hWFD hDn
  -- projected procedure bodies have distinct offer labels
  have hDnd : ∀ d ∈ D_n, NdP d.body := by
    intro d hd
    obtain ⟨cd, -, hcd⟩ := (hDn.1 d).mp hd
    cases hcd with
    | mk _ _ _ _ hBody => exact ProjChoreo.nd hBody
  have hI₀ : NetNd N₀ := fun p P hP => ProjChoreo.nd (hN₀.lookup_some hP).2
  obtain ⟨n, hn⟩ := NSteps.of_rtg hReach
  have hRD := random_descent (R := NStep (projCEffSigs F) D_n) (I := NetNd)
    (fun a b ha hab => ha.step hDnd hab)
    (fun a b c ha ⟨l₁, h₁⟩ ⟨l₂, h₂⟩ => by
      rcases net_diamond hWFFn hWFDn (fun p P hP => (ha p P hP).offerNodup) h₁ h₂ with
        h | ⟨C, l₃, l₄, h₃, h₄⟩
      · exact Or.inl h
      · exact Or.inr ⟨C, ⟨l₃, h₃⟩, ⟨l₄, h₄⟩⟩)
    n N₀ N hn hStuck hI₀
  -- the choreography-following execution
  let Θn : PName → Network.PCtx := fun r => Θ \ {r}
  let Tn : PName → Network.Ty × List Effect := fun r => (projTy T r, projEffRow [] r)
  let Good : Network → Choreo.Choreo → Prop := fun N' M =>
    Choreo.TypedC F D Θ [] M T [] ∧ ∃ NM, Projection F D hWFF hWFD Θ M NM ∧
      NetProphecyStar (projCEffSigs F) D_n Θn Tn N' NM
  suffices main : ∀ d, ∀ m N' M, n - m = d → NSteps (NStep (projCEffSigs F) D_n) m N₀ N' →
      Good N' M → AllVal N from
    main _ 0 N₀ M₀ rfl (.zero _) ⟨hT, N₀, hN₀, NetProphecyStar.refl N₀⟩
  intro d
  induction d using Nat.strong_induction_on with
  | _ d IH =>
  intro m N' M hd hm ⟨hTM, NM, hNM, hRel⟩
  -- normalise
  obtain ⟨M_r, hNF, hNR⟩ := lem_existenceNormalForm (F := F) (D := D) (M := M)
  have hTr := normRed_typed hWFF hWFD (by simp) hNR hTM
  obtain ⟨N_r, hN_r⟩ := proj_net_of (Θ := Θ) (M := M_r) (fun r hr => by
    obtain ⟨P, hP⟩ := Projection.all hNM r hr
    exact normRed_proj hDn (by simp) hNR hTM hP)
  have hRel_r : NetProphecyStar (projCEffSigs F) D_n Θn Tn N' N_r := by
    refine NetProphecyStar.trans hRel (fun r => ?_)
    cases h1 : NM.lookup r with
    | none =>
        refine Or.inl ⟨rfl, ?_⟩
        rw [hN_r.lookup_none_iff]; exact (hNM.lookup_none_iff r).mp h1
    | some P₁ =>
        obtain ⟨P₂, h2⟩ := hN_r.exists_lookup (hNM.lookup_some h1).1
        exact Or.inr ⟨P₁, P₂, rfl, h2, projection_normal (by simp) hTM hNR
          (hNM.lookup_some h1).2 (hN_r.lookup_some h2).2 hDn hWFFn⟩
  rcases Choreo.thm_progress F D hWFF hWFD M_r T Θ hTr with ⟨v, rfl⟩ | ⟨M', lbl, hStep⟩
  · -- a value: the network silently reaches an all-values state, which must be `N`
    have hsil : ∀ p P, N'.lookup p = some P →
        ∃ S, SilentStar (projCEffSigs F) D_n P S ∧ IsVal S := by
      intro p P hP
      obtain ⟨P₀, hP₀, hc⟩ := hRel_r.target hP
      have hv : ∃ w, P₀ = .val w := by
        have := (hN_r.lookup_some hP₀).2
        cases this with
        | val _ _ w _ => exact ⟨w, rfl⟩
      obtain ⟨w, rfl⟩ := hv
      exact silent_to_value hWFFn hWFDn hc
    obtain ⟨W, hW, hWval⟩ := to_values_net N' hsil
    obtain ⟨j, hj⟩ := NSteps.of_rtg hW
    obtain ⟨-, hWN⟩ := hRD (m + j) W (hm.append hj)
    obtain ⟨-, rfl⟩ := hWN.terminal_eq (fun _ h => hWval.terminal h)
    exact hWval
  · -- a step, necessarily not `.norm`: the network follows it
    have hTM' := Choreo.thm_preservation hWFF hWFD (by simp) _ _ _ hTr hStep
    obtain ⟨N'', hN''⟩ := proj_net_of (Θ := Θ) (M := M') (fun r hr => by
      obtain ⟨P, hP⟩ := Projection.all hN_r r hr
      exact proj_step_preserves (by simp) hDn.2.1 hTr hStep hP)
    have hps : Choreo.pnChoreo [] M_r ⊆ Θ := (Choreo.lem_pn_in_pctx hWFF hWFD hTr).1
    rcases projection_completeness hDn hWFFn hTr hStep hN_r hN'' hps with
      ⟨Ñ, hs, hRelÑ⟩ | ⟨-, ⟨ctx, m₀, m₀', hfill, hRed⟩, -⟩
    · have hTyÑ := Prophecy.NetProphecyStar.typed_of_target hWFFn hWFDn hRelÑ
        (Projection.typed hDn hTM' hN'')
      obtain ⟨N₂, N₃, hsil, hs₃, hRel₃⟩ := Prophecy.net_completeness hWFFn hWFDn hRel_r hs hTyÑ
      obtain ⟨j, hj⟩ := NSteps.of_rtg (silentStar_rtg hsil)
      have hm₃ : NSteps (NStep (projCEffSigs F) D_n) (m + (j + 1)) N₀ N₃ :=
        hm.append (hj.append (.succ ⟨_, hs₃⟩ (.zero _)))
      obtain ⟨hle, -⟩ := hRD _ _ hm₃
      exact IH (n - (m + (j + 1))) (by omega) _ N₃ M' rfl hm₃
        ⟨hTM', N'', hN'', NetProphecyStar.trans hRel₃ hRelÑ⟩
    · exact absurd ⟨m₀', hRed⟩ (hNF ctx m₀ hfill)

end Main

end Choreff.DF

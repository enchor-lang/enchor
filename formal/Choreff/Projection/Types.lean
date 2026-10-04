import Choreff.Network.Typing.Inversion
import Choreff.Projection.EvalCtx

/-!
# Projecting types and effect rows

`projTy` / `projEffRow` against subtyping and process-name substitution.
-/

namespace Choreff
open Choreo (pnTy pnChoreo pnCHandler pnVal AnsCtx Frame EvalCtx TypedC PCtx Steppable)
open Network  (ProcRed PLabel Proc)

-- Membership in pnTy of an arrow is equivalent to the if-condition inside projTy.
private lemma pnTy_arrow_iff {r : PName} {t1 : Choreo.Ty} {ps : List PName}
    {ē : List Effect} {t2 : Choreo.Ty} :
    r ∈ Choreo.pnTy (.arrow t1 ps ē t2) ↔
    (r ∈ ps ∨ r ∈ Choreo.pnTy t1 ∨ r ∈ Choreo.pnTy t2 ∨
     ē.any (fun e => decide (r ∈ e.params)) = true) := by
  simp only [Choreo.pnTy, Finset.mem_union, List.mem_toFinset]
  constructor
  · rintro (((h | h) | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · right; right; right
      simp only [List.any_eq_true, decide_eq_true_eq]
      exact mem_pnEffRow_iff.mp h
  · rintro (h | h | h | h)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · apply Or.inr; rw [mem_pnEffRow_iff]
      simp only [List.any_eq_true, decide_eq_true_eq] at h; exact h

lemma projTy_arrow_of_mem {r : PName} {t1 : Choreo.Ty} {ps : List PName}
    {ē : List Effect} {t2 : Choreo.Ty}
    (h : r ∈ Choreo.pnTy (.arrow t1 ps ē t2)) :
    projTy (.arrow t1 ps ē t2) r = .arrow (projTy t1 r) (projEffRow ē r) (projTy t2 r) := by
  simp only [projTy, if_pos (pnTy_arrow_iff.mp h)]

-- ─── Helper: projEffRow preserves effect-row subset ──────────────────────────

-- `hND` is the same Nodup caveat as `pnEffRow_projEffRow_sub`: without it,
-- an effect in `ē2` repeating `r` in its params could survive projection and
-- violate the "r excluded" property that `Network.EffRow.sub`'s pn side
-- condition needs.
lemma projEffRow_sub (Θ : PCtx) (r : PName) {ē1 ē2 : List Effect}
    (h : Choreo.EffRow.Sub Θ ē1 ē2) (hND : Choreo.EffRowNodup ē2) :
    Network.EffRow.Sub (Θ \ {r}) (projEffRow ē1 r) (projEffRow ē2 r) := by
  simp only [Choreo.EffRow.Sub] at h
  refine ⟨?_, (pnEffRow_projEffRow_sub hND).trans (Finset.sdiff_subset_sdiff h.1 (Finset.Subset.refl _))⟩
  simp only [projEffRow_eq_filterMap]
  intro x hx
  simp only [List.mem_filterMap] at *
  obtain ⟨e, he, hpe⟩ := hx
  exact ⟨e, h.2.1 he, hpe⟩

-- ─── Helper: projTy preserves Choreo type subtyping ──────────────────────────

-- Recursive closure of `EffRowNodup` over every arrow layer of a type: needed
-- to discharge the same Nodup caveat (see `EffRowNodup`) at every nested
-- effect row `projTy_tySub` recurses through, not just the top one.
-- private def TyEffNodup : Choreo.Ty → Prop
--   | .baseat _ _      => True
--   | .arrow t1 _ ē t2 => EffRowNodup ē ∧ TyEffNodup t1 ∧ TyEffNodup t2

lemma projTy_tySub (Θ : PCtx) (r : PName) : ∀ {t t' : Choreo.Ty},
    Choreo.TySub Θ t t' → Choreo.TyEffNodup t → Choreo.TyEffNodup t' →
    Network.TySub (Θ \ {r}) (projTy t r) (projTy t' r)
  | _, _, .baseat α p hp, _, _ => by
      by_cases h : r = p
      · subst h; simp only [projTy, beq_self_eq_true, ↓reduceIte]; exact .base α
      · simp only [projTy, show (r == p) = false from beq_false_of_ne h]; exact .bot
  | _, _, .arrow t1 t1' t2 t2' ps ps' e1 e2 h1 h2 hpn hpnθ heff hpnRev, hND, hND' => by
      obtain ⟨hNDe1, hNDt1, hNDt1'⟩ := hND
      obtain ⟨hNDe2, hNDt2, hNDt2'⟩ := hND'
      have ih1 := projTy_tySub Θ r h1 hNDt2 hNDt1  -- Network.TySub (projTy t2 r) (projTy t1 r)
      have ih2 := projTy_tySub Θ r h2 hNDt1' hNDt2'  -- Network.TySub (projTy t1' r) (projTy t2' r)
      have heff' := projEffRow_sub Θ r heff hNDe2
      by_cases hr1 : r ∈ Choreo.pnTy (.arrow t1 ps e1 t1')
      · -- r is in the domain arrow's pnTy, so also in the codomain arrow's
        have hr2 := hpn hr1
        rw [projTy_arrow_of_mem hr1, projTy_arrow_of_mem hr2]
        exact .arrow _ _ _ _ _ _ ih1 ih2 heff'
      · -- pn-tight: subtyping never adds participants, so r is in neither arrow
        have hr2 : r ∉ Choreo.pnTy (.arrow t2 ps' e2 t2') := fun h => hr1 (hpnRev h)
        rw [projTy_bot_of_not_mem hr1, projTy_bot_of_not_mem hr2]; exact .bot

-- ─── Helper: pnTy of a projected type excludes the projection target ────────
--
-- Network.pnTy only ever accumulates through arrow effect-row annotations
-- (base/bot types contribute ∅), so the only way `p` could survive into
-- `Network.pnTy (projTy t p)` is via a nested effect row's params — precisely
-- what `EffRowNodup`/`TyEffNodup` guard against.
lemma pnTy_projTy_sub {p : PName} : ∀ {t : Choreo.Ty}, Choreo.TyEffNodup t →
    Network.pnTy (projTy t p) ⊆ Choreo.pnTy t \ {p}
  | .baseat _ _, _ => by unfold projTy; split <;> simp [Network.pnTy]
  | .arrow t1 ps ē t2, hND => by
      obtain ⟨hNDe, hNDt1, hNDt2⟩ := hND
      by_cases hp : p ∈ Choreo.pnTy (.arrow t1 ps ē t2)
      · rw [projTy_arrow_of_mem hp]
        have ih1 := pnTy_projTy_sub (p := p) hNDt1
        have ih2 := pnTy_projTy_sub (p := p) hNDt2
        have ihe := pnEffRow_projEffRow_sub (p := p) hNDe
        intro x hx
        simp only [Network.pnTy, Finset.mem_union] at hx
        simp only [Finset.mem_sdiff, Finset.mem_singleton, Choreo.pnTy, Finset.mem_union]
        rcases hx with (hx | hx) | hx
        · have h1 := ih1 hx; simp only [Finset.mem_sdiff, Finset.mem_singleton] at h1; tauto
        · have h2 := ih2 hx; simp only [Finset.mem_sdiff, Finset.mem_singleton] at h2; tauto
        · have he := ihe hx; simp only [Finset.mem_sdiff, Finset.mem_singleton] at he; tauto
      · rw [projTy_bot_of_not_mem hp]; simp [Network.pnTy]

-- ─── Helper: projection commutes with process-name substitution ─────────────
--
-- Needed for `call`/`raise`/`handle`: their network-level types/signatures are
-- stated via `substPNamesTy`/`projCEffSigAt` over the *formal* parameter names
-- `qs`, while the choreography-level ones use the real participants `ps`.

-- Only `qs[i] = q0` maps to `r = ps[i]` under `substPName qs ps`, among names
-- actually drawn from `qs` (names outside `qs` pass through unchanged, so this
-- restriction to `q ∈ qs` is essential — a real participant name coincidentally
-- outside `qs` is not excluded by anything here).
lemma substPName_eq_r_iff {qs ps : List PName} {i : Nat} {q0 r : PName}
    (hNDqs : qs.Nodup) (hNDps : ps.Nodup) (hLen : ps.length = qs.length)
    (hq0 : qs[i]? = some q0) (hr : ps[i]? = some r) {q : PName} (hq : q ∈ qs) :
    Choreo.substPName qs ps q = r ↔ q = q0 := by
  have hilt : i < qs.length := (List.getElem?_eq_some_iff.mp hq0).1
  have hilt' : i < ps.length := hLen ▸ hilt
  have hq0' : qs[i] = q0 := by
    have h := hq0; rw [List.getElem?_eq_getElem hilt] at h; exact Option.some.inj h
  have hr' : ps[i] = r := by
    have h := hr; rw [List.getElem?_eq_getElem hilt'] at h; exact Option.some.inj h
  have hk : qs.idxOf q < qs.length := List.idxOf_lt_length_iff.mpr hq
  have hk' : qs.idxOf q < ps.length := hLen ▸ hk
  have hval : Choreo.substPName qs ps q = ps.getD (qs.idxOf q) q := by
    simp only [Choreo.substPName, List.idxOf]
  have hqk? : qs[qs.idxOf q]? = some q := List.getElem?_idxOf hq
  constructor
  · intro hsub
    rw [hval, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk'] at hsub
    simp only [Option.getD_some] at hsub
    have hki : qs.idxOf q = i := hNDps.getElem_inj_iff.mp (hsub.trans hr'.symm)
    rw [hki, hq0] at hqk?
    exact Option.some.inj hqk?.symm
  · intro heq
    rw [heq]
    have hqi : qs.idxOf q0 = i := by
      have h := hNDqs.idxOf_getElem i hilt
      rwa [hq0'] at h
    have hval0 : Choreo.substPName qs ps q0 = ps.getD (qs.idxOf q0) q0 := by
      simp only [Choreo.substPName, List.idxOf]
    rw [hval0, hqi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt']
    simpa using hr'

-- Two boolean predicates that agree on every element of `l` yield the same
-- `findIdx?` result (needed since `substPName qs ps` only needs to match
-- `projEffect`'s target predicate on elements actually drawn from `qs`).
lemma findIdx?_congr_of_mem {α : Type*} {l : List α} {p q : α → Bool}
    (hpq : ∀ x ∈ l, p x = q x) : l.findIdx? p = l.findIdx? q := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.findIdx?_cons]
    rw [hpq x List.mem_cons_self, ih (fun y hy => hpq y (List.mem_cons_of_mem _ hy))]

-- Combinatorial fact: substituting via qs/ps agrees with the reduced substitution
-- (qs with index i removed, ps likewise) on any name other than qs[i]. Intuitively:
-- erasing a single (unrelated) entry from a Nodup list only shifts *other* names'
-- positions, it never changes which *name* an unrelated lookup resolves to. Left
lemma substPName_eraseIdx_eq {qs ps : List PName} {i : Nat} {q0 : PName}
    (hNDqs : qs.Nodup) (hq0 : qs[i]? = some q0)
    {x : PName} (hx : x ∈ qs) (hxne : x ≠ q0) :
    Choreo.substPName qs ps x = Choreo.substPName (qs.eraseIdx i) (ps.eraseIdx i) x := by
  have hilt : i < qs.length := (List.getElem?_eq_some_iff.mp hq0).1
  set j := qs.idxOf x with hjdef
  have hjqsOpt : qs[j]? = some x := List.getElem?_idxOf hx
  have hji : j ≠ i := by
    rintro rfl
    exact hxne (Option.some.inj (hjqsOpt.symm.trans hq0))
  have hNDqsErase : (qs.eraseIdx i).Nodup := hNDqs.eraseIdx i
  have hidxOf_of_getElem? : ∀ {l : List PName}, l.Nodup → ∀ {k : Nat}, l[k]? = some x → l.idxOf x = k := by
    intro l hl k hk
    obtain ⟨hb, hEq⟩ := List.getElem?_eq_some_iff.mp hk
    have h := hl.idxOf_getElem k hb
    rwa [hEq] at h
  have hsubst : ∀ (l m : List PName) (y : PName), Choreo.substPName l m y = m.getD (l.idxOf y) y :=
    fun l m y => rfl
  rw [hsubst qs ps x, hsubst (qs.eraseIdx i) (ps.eraseIdx i) x, ← hjdef]
  rcases Nat.lt_or_ge j i with hlt | hge
  · have hk : (qs.eraseIdx i)[j]? = some x := (List.getElem?_eraseIdx_of_lt hlt).trans hjqsOpt
    have hidx : (qs.eraseIdx i).idxOf x = j := hidxOf_of_getElem? hNDqsErase hk
    have hopt : ps[j]? = (ps.eraseIdx i)[j]? := (List.getElem?_eraseIdx_of_lt hlt).symm
    rw [hidx, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hopt]
  · have hj1 : i ≤ j - 1 := by omega
    have hk : (qs.eraseIdx i)[j - 1]? = some x := by
      rw [List.getElem?_eraseIdx_of_ge hj1, show j - 1 + 1 = j from by omega]
      exact hjqsOpt
    have hidx : (qs.eraseIdx i).idxOf x = j - 1 := hidxOf_of_getElem? hNDqsErase hk
    have hopt : ps[j]? = (ps.eraseIdx i)[j - 1]? := by
      rw [List.getElem?_eraseIdx_of_ge hj1, show j - 1 + 1 = j from by omega]
    rw [hidx, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hopt]

-- projEffect commutes with process-name substitution, provided `e`'s own params
-- are Nodup (see `EffRowNodup`) and drawn from `qs` (`hContain`).
lemma projEffect_substPNames {qs ps : List PName} {i : Nat} {q0 r : PName} {e : Effect}
    (hNDqs : qs.Nodup) (hNDps : ps.Nodup) (hLen : ps.length = qs.length)
    (hq0 : qs[i]? = some q0) (hr : ps[i]? = some r)
    (hContain : e.params.toFinset ⊆ qs.toFinset) (hNDe : e.params.Nodup) :
    projEffect (Choreo.substPNamesEffect qs ps e) r =
      (projEffect e q0).map (Choreo.substPNamesEffect (qs.eraseIdx i) (ps.eraseIdx i)) := by
  have hfind : (e.params.map (Choreo.substPName qs ps)).findIdx? (· == r)
      = e.params.findIdx? (· == q0) := by
    rw [List.findIdx?_map]
    apply findIdx?_congr_of_mem
    intro x hx
    have hxqs : x ∈ qs := List.mem_toFinset.mp (hContain (List.mem_toFinset.mpr hx))
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp, beq_iff_eq]
    exact substPName_eq_r_iff hNDqs hNDps hLen hq0 hr hxqs
  unfold projEffect Choreo.substPNamesEffect
  simp only [hfind]
  cases h : e.params.findIdx? (· == q0) with
  | none => rfl
  | some j =>
    refine congrArg some ?_
    congr 1
    have hq0notin : q0 ∉ e.params.eraseIdx j := nodup_eraseIdx_findIdx_not_mem hNDe h
    rw [List.eraseIdx_map]
    apply List.map_congr_left
    intro x hx
    have hxne : x ≠ q0 := fun hxeq => hq0notin (hxeq ▸ hx)
    have hxqs : x ∈ qs :=
      List.mem_toFinset.mp (hContain (List.mem_toFinset.mpr (List.eraseIdx_subset hx)))
    exact substPName_eraseIdx_eq hNDqs hq0 hxqs hxne

-- Lifting `projEffect_substPNames` from a single effect to a whole row.
lemma projEffRow_substPNames {qs ps : List PName} {i : Nat} {q0 r : PName} {ē : List Effect}
    (hNDqs : qs.Nodup) (hNDps : ps.Nodup) (hLen : ps.length = qs.length)
    (hq0 : qs[i]? = some q0) (hr : ps[i]? = some r)
    (hContain : Choreo.pnEffRow ē ⊆ qs.toFinset) (hNDē : Choreo.EffRowNodup ē) :
    projEffRow (Choreo.substPNamesEffRow qs ps ē) r =
      Choreo.substPNamesEffRow (qs.eraseIdx i) (ps.eraseIdx i) (projEffRow ē q0) := by
  simp only [projEffRow_eq_filterMap, Choreo.substPNamesEffRow]
  rw [List.filterMap_map, List.map_filterMap]
  apply List.filterMap_congr
  intro e he
  have hContainE : e.params.toFinset ⊆ qs.toFinset := by
    intro x hx
    exact hContain (mem_pnEffRow_iff.mpr ⟨e, he, List.mem_toFinset.mp hx⟩)
  exact projEffect_substPNames hNDqs hNDps hLen hq0 hr hContainE (hNDē e he)

-- Projection commutes with process-name substitution: projecting the type of a
-- procedure/effect-signature instantiated at real participants `ps` (for participant
-- `r = ps[i]`) equals projecting the *template* type (in terms of the formal
-- parameters `qs`) at the formal name `q0 = qs[i]`, then re-instantiating the
-- remaining formal parameters. `hContain` (every name in `t` is a formal parameter)
-- and `hND` (Nodup caveat, see `EffRowNodup`) mirror `pnTy_projTy_sub`.
lemma projTy_substPNames {qs ps : List PName} {i : Nat} {q0 r : PName}
    (hNDqs : qs.Nodup) (hNDps : ps.Nodup) (hLen : ps.length = qs.length)
    (hq0 : qs[i]? = some q0) (hr : ps[i]? = some r) :
    ∀ {t : Choreo.Ty}, Choreo.pnTy t ⊆ qs.toFinset → Choreo.TyEffNodup t →
      projTy (Choreo.substPNamesTy qs ps t) r =
        Network.substPNamesTy (qs.eraseIdx i) (ps.eraseIdx i) (projTy t q0)
  | .baseat α q => fun hContain _ => by
      have hqqs : q ∈ qs := List.mem_toFinset.mp (hContain (by simp [Choreo.pnTy]))
      have hiff : (r == Choreo.substPName qs ps q) = (q0 == q) := by
        apply Bool.eq_iff_iff.mpr
        rw [beq_iff_eq, beq_iff_eq, eq_comm (a := r), eq_comm (a := q0)]
        exact substPName_eq_r_iff hNDqs hNDps hLen hq0 hr hqqs
      simp only [Choreo.substPNamesTy, projTy, hiff]
      by_cases h : q0 == q <;> simp [h, Network.substPNamesTy]
  | .arrow t1 pnames ē t2 => fun hContain hND => by
      obtain ⟨hNDē, hNDt1, hNDt2⟩ := hND
      have hContainT1 : Choreo.pnTy t1 ⊆ qs.toFinset := by
        intro x hx; apply hContain; simp only [Choreo.pnTy, Finset.mem_union]; tauto
      have hContainT2 : Choreo.pnTy t2 ⊆ qs.toFinset := by
        intro x hx; apply hContain; simp only [Choreo.pnTy, Finset.mem_union]; tauto
      have hContainĒ : Choreo.pnEffRow ē ⊆ qs.toFinset := by
        intro x hx; apply hContain; simp only [Choreo.pnTy, Finset.mem_union]; tauto
      have ih1 := projTy_substPNames hNDqs hNDps hLen hq0 hr hContainT1 hNDt1
      have ih2 := projTy_substPNames hNDqs hNDps hLen hq0 hr hContainT2 hNDt2
      have ihe := projEffRow_substPNames hNDqs hNDps hLen hq0 hr hContainĒ hNDē
      have hcond_iff : r ∈ Choreo.pnTy (Choreo.substPNamesTy qs ps (.arrow t1 pnames ē t2)) ↔
          q0 ∈ Choreo.pnTy (.arrow t1 pnames ē t2) := by
        rw [Choreo.pnTy_substPNames, Finset.mem_image]
        constructor
        · rintro ⟨q, hqmem, hqeq⟩
          have hqqs : q ∈ qs := List.mem_toFinset.mp (hContain hqmem)
          rwa [(substPName_eq_r_iff hNDqs hNDps hLen hq0 hr hqqs).mp hqeq] at hqmem
        · intro hq0mem
          have hqqs : q0 ∈ qs := List.mem_toFinset.mp (hContain hq0mem)
          exact ⟨q0, hq0mem, (substPName_eq_r_iff hNDqs hNDps hLen hq0 hr hqqs).mpr rfl⟩
      simp only [Choreo.substPNamesTy]
      by_cases hcond : r ∈ Choreo.pnTy
          (.arrow (Choreo.substPNamesTy qs ps t1) (pnames.map (Choreo.substPName qs ps))
            (Choreo.substPNamesEffRow qs ps ē) (Choreo.substPNamesTy qs ps t2))
      · have hcond0 := hcond_iff.mp (by simpa [Choreo.substPNamesTy] using hcond)
        rw [projTy_arrow_of_mem hcond, projTy_arrow_of_mem hcond0]
        -- `Choreo.substPNamesEffRow`/`Network.substPNamesEffRow` are definitionally
        -- the same computation (both just `List.map` over the shared `substPName`),
        -- so `ihe` (stated on the Choreo side, matching `projEffRow_substPNames`)
        -- transfers to the Network-side goal by `rfl`.
        have iheNet : projEffRow (Choreo.substPNamesEffRow qs ps ē) r =
            Network.substPNamesEffRow (qs.eraseIdx i) (ps.eraseIdx i) (projEffRow ē q0) := ihe
        simp only [Network.substPNamesTy]
        rw [ih1, ih2, iheNet]
      · have hcond0 : q0 ∉ Choreo.pnTy (.arrow t1 pnames ē t2) := fun h =>
          hcond (by simpa [Choreo.substPNamesTy] using hcond_iff.mpr h)
        rw [projTy_bot_of_not_mem hcond, projTy_bot_of_not_mem hcond0]
        simp [Network.substPNamesTy]

-- ─── §5.3 Auxiliary subtyping lemmas for ⊥ ───────────────────────────────────

-- If .val .bot typechecks at type τ, then ⊥ ≤ τ.
-- Proved by tactic induction with P kept as a free variable so Lean's motive is
-- well-formed.  The sub case chains via TySub.trans; all other constructors
-- produce P ≠ .val .bot and are closed by simp_all from hP.
lemma tySub_bot_of_typed_bot
    {FN : List Network.EffSig} {DN : List Network.ProcDef}
    {Θ : Network.PCtx} {Γ : Network.TyCtx} {τ : Network.Ty} {ē : List Effect}
    (h : Network.TypedN FN DN Θ Γ (.val .bot) τ ē) : Network.TySub Θ .bot τ := by
  generalize hP : Network.Proc.val .bot = P at h
  induction h with
  | bot => exact .bot
  | sub _ _ _ _ _ _ _ h_tysub _ ih => exact Network.TySub.trans _ _ _ (ih hP) h_tysub
  | _ => simp_all

-- ─── §5.3 Theorem: Projection preserves typing ────────────────────────────────
--
-- If  Θ ; Γ ⊢ M : T | ē  (choreo, signed F / D_c), and D_n is a valid projection
-- of D_c (via hDn : IsProjProcDefs), then for every participant p ∈ Θ there exists
-- a network process PM such that:
--   (1)  ProjChoreo F D_c hWFF hWFD p Γ M PM
--   (2)  (Θ \ {p}) ; projCtx Γ p ⊢_N PM : projTy T p | projEffRow ē p
--          (signed projCEffSigs F / D_n)

/-- `MergeProc` preserves typing: merging two projected branches (e.g. from
projecting `ite`/`offer` for a non-participant) that both have type `τ | ē`
yields a merged process of the same type. -/
lemma MergeProc.typed
    (hMerge : MergeProc PM1 PM2 merged)
    (hTyped1 : Network.TypedN F D Γ Θ PM1 τ ē) (hTyped2 : Network.TypedN F D Γ Θ PM2 τ ē) :
    Network.TypedN F D Γ Θ merged τ ē := by
  cases hMerge with
  | merge_bot => exact hTyped1
  | merge_offer bs1 bs2 p hBs1 hBs2 hDisjoint =>
    -- `hTyped1 : TypedN ... (.offer p bs1) τ ē` might be derived through `.sub` layers
    -- wrapping the actual `offer` constructor, so a bare `match`/`cases` on it can't see
    -- through to `hp`/`hNe1`/`hBr1s` directly; `Network.TypedN.inv_offer` peels those off.
    obtain ⟨hp, hNe1, hBr1s⟩ := Network.TypedN.inv_offer F D Γ Θ p bs1 τ ē hTyped1
    obtain ⟨-, -, hBr2s⟩ := Network.TypedN.inv_offer F D Γ Θ p bs2 τ ē hTyped2
    have hBrs : ∀ (l : BrLabel) (P : Proc), (l, P) ∈ bs1 ++ bs2 → Network.TypedN F D Γ Θ P τ ē := by
      intro l P h
      simp only [List.mem_append] at h
      cases h with
      | inl h1 => exact hBr1s l P h1
      | inr h2 => exact hBr2s l P h2
    exact Network.TypedN.offer _ _ _ _ _ _ hp
      (fun h => hNe1 (by cases bs1 with | nil => rfl | cons a as => exact absurd h (by simp)))
      hBrs

-- pn-tight: `TypedC.app` only asks the function's latent row `ē₁` to be contained in the
-- ambient row `ē`.  On the network side the projected function type is widened from
-- `ē₁` to `ē` by subtyping, which is unrestricted there (network types carry no
-- participants).
lemma proj_latent_widen
    (hWFF : Choreo.WFEffSigs F) (hWFD : Choreo.WFProcDefs F D)
    (hΓ : ∀ t ∈ Γ, Choreo.TyEffNodup t)
    {v : Choreo.Val} {m : Choreo.Choreo} {t T : Choreo.Ty} {ps : List PName} {ē₁ ē : List Effect}
    (hV : Choreo.TypedC F D Θ Γ (.val v) (.arrow t ps ē₁ T) ē) (hē₁ : ē₁ ⊆ ē)
    (hM : Choreo.TypedC F D Θ Γ m t ē) (r : PName) :
    Network.TySub (Θ \ {r}) (.arrow (projTy t r) (projEffRow ē₁ r) (projTy T r))
      (.arrow (projTy t r) (projEffRow ē r) (projTy T r)) ∧
    Network.pnEffRow (projEffRow ē r) ⊆ Θ \ {r} := by
  have hWFV := Choreo.well_typed_tyEffNodup_effRowNodup hWFF hWFD hV hΓ
  have hWFM := Choreo.well_typed_tyEffNodup_effRowNodup hWFF hWFD hM hΓ
  obtain ⟨_, hNDt, hNDT⟩ := hWFV.1
  have hArrPn := (Choreo.TypedC.pn_subset_pctx hWFF hWFD hV).2.1
  simp only [Choreo.pnTy, Finset.union_subset_iff] at hArrPn
  have hTPn : Network.pnTy (projTy t r) ⊆ Θ \ {r} :=
    (pnTy_projTy_sub hNDt).trans (Finset.sdiff_subset_sdiff hArrPn.1.1.2 (Finset.Subset.refl _))
  have hT'Pn : Network.pnTy (projTy T r) ⊆ Θ \ {r} :=
    (pnTy_projTy_sub hNDT).trans (Finset.sdiff_subset_sdiff hArrPn.1.2 (Finset.Subset.refl _))
  have hRowSub := projEffRow_sub Θ r (ē1 := ē₁) (ē2 := ē)
    ⟨(Choreo.TypedC.pn_subset_pctx hWFF hWFD hM).2.2, hē₁, hWFM.2⟩ hWFM.2
  exact ⟨Network.TySub.arrow _ _ _ _ _ _ (Network.TySub.refl _ _ hTPn)
    (Network.TySub.refl _ _ hT'Pn) hRowSub, hRowSub.2⟩

end Choreff

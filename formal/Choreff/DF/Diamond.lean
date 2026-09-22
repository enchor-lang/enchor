import Choreff.DF.Nodup

/-!
# The network step relation has the diamond property

A network step is a list of per-process moves (`Shape`: one silent move, or a
send/receive pair, or a select/offer pair).  Two steps touching disjoint processes
commute; two steps sharing a process are equal, because a process has at most one
action (`ProcStep.det`) and the action names its partner.  Hence (`net_diamond`):

    N → A,  N → B   ⟹   A = B  ∨  ∃ C, A → C ∧ B → C

for any network whose offers have distinct labels.
-/

namespace Choreff.DF

open Network (Proc Network)
open Prophecy (OfferNodup)

variable {FSig : List Network.EffSig} {D : List Network.ProcDef}

/-- Process `p` of `N` can take action `l`, becoming `X`. -/
def Local (FSig : List Network.EffSig) (D : List Network.ProcDef) (N : Network) (p : PName)
    (l : Network.PLabel) (X : Proc) : Prop :=
  ∃ P, N.lookup p = some P ∧ Network.ProcStep FSig D P l X

abbrev Move := PName × Network.PLabel × Proc

inductive Shape : List Move → Prop where
  | tau (p : PName) (X : Proc) : Shape [(p, .silent, X)]
  | com (p q : PName) (c : Const) (X Y : Proc) : p ≠ q →
      Shape [(p, .sendL q c, X), (q, .recvL p c, Y)]
  | sel (p q : PName) (l : BrLabel) (X Y : Proc) : p ≠ q →
      Shape [(p, .selectL q l, X), (q, .offerL p l, Y)]

def applyMoves (L : List Move) (N : Network) : Network :=
  L.foldl (fun N e => N.insert e.1 e.2.2) N

theorem applyMoves_cons (e : Move) (rest : List Move) (N : Network) :
    applyMoves (e :: rest) N = applyMoves rest (N.insert e.1 e.2.2) := rfl

def NetNodup (N : Network) : Prop := ∀ p P, N.lookup p = some P → OfferNodup P

theorem local_det (hWFF : Network.WFEffSigs FSig) (hWFD : Network.WFProcDefs FSig D)
    {N : Network} (hN : NetNodup N) {p : PName} {l₁ l₂ : Network.PLabel} {X₁ X₂ : Proc}
    (h₁ : Local FSig D N p l₁ X₁) (h₂ : Local FSig D N p l₂ X₂) :
    SameAct l₁ l₂ ∧ (l₁ = l₂ → X₁ = X₂) := by
  obtain ⟨P, hP, hs₁⟩ := h₁
  obtain ⟨P', hP', hs₂⟩ := h₂
  rw [hP] at hP'; cases hP'
  obtain ⟨hs, he⟩ := ProcStep.det hWFF hWFD hs₁ hs₂ (hN p P hP)
  exact ⟨hs, fun h => (he h).symm⟩

-- ─── NetStep ↔ moves ────────────────────────────────────────────────────────

theorem NetStep.toMoves (hWFF : Network.WFEffSigs FSig) (hWFD : Network.WFProcDefs FSig D)
    {N N' : Network} {lbl : Network.NLabel} (hN : NetNodup N)
    (h : Network.NetStep FSig D N lbl N') :
    ∃ L, Shape L ∧ (∀ e ∈ L, Local FSig D N e.1 e.2.1 e.2.2) ∧ N' = applyMoves L N := by
  cases h with
  | tau p ctx P P' _ hLk hRed =>
      exact ⟨_, .tau p _, by simpa using ⟨_, hLk, .step P P' ctx _ hRed⟩, rfl⟩
  | com p q ctx1 ctx2 P1 P1' P2 P2' _ c h1 h2 hR1 hR2 =>
      have l1 : Local FSig D N p (.sendL q c) (Network.EvalCtx.fill ctx1 P1') :=
        ⟨_, h1, .step _ _ ctx1 _ hR1⟩
      have l2 : Local FSig D N q (.recvL p c) (Network.EvalCtx.fill ctx2 P2') :=
        ⟨_, h2, .step _ _ ctx2 _ hR2⟩
      have hpq : p ≠ q := by
        rintro rfl; exact (local_det hWFF hWFD hN l1 l2).1
      exact ⟨_, .com p q c _ _ hpq, by simpa using ⟨l1, l2⟩, rfl⟩
  | select p q ctx1 ctx2 P1 P1' P2 P2' _ l h1 h2 hR1 hR2 =>
      have l1 : Local FSig D N p (.selectL q l) (Network.EvalCtx.fill ctx1 P1') :=
        ⟨_, h1, .step _ _ ctx1 _ hR1⟩
      have l2 : Local FSig D N q (.offerL p l) (Network.EvalCtx.fill ctx2 P2') :=
        ⟨_, h2, .step _ _ ctx2 _ hR2⟩
      have hpq : p ≠ q := by
        rintro rfl; exact (local_det hWFF hWFD hN l1 l2).1
      exact ⟨_, .sel p q l _ _ hpq, by simpa using ⟨l1, l2⟩, rfl⟩

theorem Shape.toNetStep {L : List Move} {N : Network} (hS : Shape L)
    (hL : ∀ e ∈ L, Local FSig D N e.1 e.2.1 e.2.2) :
    ∃ lbl, Network.NetStep FSig D N lbl (applyMoves L N) := by
  cases hS with
  | tau p X =>
      obtain ⟨P, hP, hs⟩ : Local FSig D N p .silent X := hL (p, .silent, X) (by simp)
      cases hs with
      | step R R' ctx _ hRed => exact ⟨_, .tau p ctx R R' N hP hRed⟩
  | com p q c X Y _ =>
      obtain ⟨P, hP, hs⟩ : Local FSig D N p (.sendL q c) X := hL (p, (.sendL q c), X) (by simp)
      obtain ⟨P', hP', hs'⟩ : Local FSig D N q (.recvL p c) Y := hL (q, (.recvL p c), Y) (by simp)
      cases hs with
      | step R R' ctx _ hRed =>
        cases hs' with
        | step R₂ R₂' ctx₂ _ hRed₂ =>
            exact ⟨_, .com p q ctx ctx₂ R R' R₂ R₂' N c hP hP' hRed hRed₂⟩
  | sel p q l X Y _ =>
      obtain ⟨P, hP, hs⟩ : Local FSig D N p (.selectL q l) X := hL (p, (.selectL q l), X) (by simp)
      obtain ⟨P', hP', hs'⟩ : Local FSig D N q (.offerL p l) Y := hL (q, (.offerL p l), Y) (by simp)
      cases hs with
      | step R R' ctx _ hRed =>
        cases hs' with
        | step R₂ R₂' ctx₂ _ hRed₂ =>
            exact ⟨_, .select p q ctx ctx₂ R R' R₂ R₂' N l hP hP' hRed hRed₂⟩

-- ─── disjoint moves commute ─────────────────────────────────────────────────

theorem applyMoves_insert (L : List Move) (k : PName) (x : Proc) (hk : k ∉ L.map (·.1)) :
    ∀ N : Network, applyMoves L (N.insert k x) = (applyMoves L N).insert k x := by
  induction L with
  | nil => intro N; rfl
  | cons e rest ih =>
      intro N
      simp only [List.map_cons, List.mem_cons, not_or] at hk
      rw [applyMoves_cons, applyMoves_cons, Finmap.insert_insert_of_ne N hk.1]
      exact ih hk.2 _

theorem applyMoves_comm (L₁ L₂ : List Move)
    (hdisj : ∀ k ∈ L₁.map (·.1), k ∉ L₂.map (·.1)) :
    ∀ N : Network, applyMoves L₂ (applyMoves L₁ N) = applyMoves L₁ (applyMoves L₂ N) := by
  induction L₂ with
  | nil => intro N; rfl
  | cons e rest ih =>
      intro N
      have he : e.1 ∉ L₁.map (·.1) := fun h => hdisj _ h (by simp)
      have hr : ∀ k ∈ L₁.map (·.1), k ∉ rest.map (·.1) :=
        fun k hk h => hdisj k hk (by simp [h])
      rw [applyMoves_cons, applyMoves_cons, ← applyMoves_insert L₁ e.1 e.2.2 he N]
      exact ih hr _

theorem applyMoves_lookup (L : List Move) (k : PName) (hk : k ∉ L.map (·.1)) :
    ∀ N : Network, (applyMoves L N).lookup k = N.lookup k := by
  induction L with
  | nil => intro N; rfl
  | cons e rest ih =>
      intro N
      simp only [List.map_cons, List.mem_cons, not_or] at hk
      rw [applyMoves_cons, ih hk.2, Finmap.lookup_insert_of_ne _ hk.1]

-- ─── moves sharing a process coincide ───────────────────────────────────────

section Shared

variable (hWFF : Network.WFEffSigs FSig) (hWFD : Network.WFProcDefs FSig D)
  {N : Network} (hN : NetNodup N)

include hWFF hWFD hN

theorem com_eq {p q p' q' : PName} {c c' : Const} {X Y X' Y' : Proc}
    (hX : Local FSig D N p (.sendL q c) X) (hY : Local FSig D N q (.recvL p c) Y)
    (hX' : Local FSig D N p' (.sendL q' c') X') (hY' : Local FSig D N q' (.recvL p' c') Y')
    (hp : p = p') :
    [(p, Network.PLabel.sendL q c, X), (q, Network.PLabel.recvL p c, Y)] =
      [(p', .sendL q' c', X'), (q', .recvL p' c', Y')] := by
  subst hp
  obtain ⟨⟨rfl, rfl⟩, hXe⟩ := local_det hWFF hWFD hN hX hX'
  rw [hXe rfl, (local_det hWFF hWFD hN hY hY').2 rfl]

theorem sel_eq {p q p' q' : PName} {l l' : BrLabel} {X Y X' Y' : Proc}
    (hX : Local FSig D N p (.selectL q l) X) (hY : Local FSig D N q (.offerL p l) Y)
    (hX' : Local FSig D N p' (.selectL q' l') X') (hY' : Local FSig D N q' (.offerL p' l') Y')
    (hp : p = p') :
    [(p, Network.PLabel.selectL q l, X), (q, Network.PLabel.offerL p l, Y)] =
      [(p', .selectL q' l', X'), (q', .offerL p' l', Y')] := by
  subst hp
  obtain ⟨⟨rfl, rfl⟩, hXe⟩ := local_det hWFF hWFD hN hX hX'
  rw [hXe rfl, (local_det hWFF hWFD hN hY hY').2 rfl]

/-- Two steps with a process in common are the same step. -/
theorem shared_eq {L₁ L₂ : List Move} (hS₁ : Shape L₁) (hS₂ : Shape L₂)
    (hL₁ : ∀ e ∈ L₁, Local FSig D N e.1 e.2.1 e.2.2)
    (hL₂ : ∀ e ∈ L₂, Local FSig D N e.1 e.2.1 e.2.2)
    {k : PName} (hk₁ : k ∈ L₁.map (·.1)) (hk₂ : k ∈ L₂.map (·.1)) : L₁ = L₂ := by
  have det := fun {k l₁ l₂ X₁ X₂} (h₁ : Local FSig D N k l₁ X₁) (h₂ : Local FSig D N k l₂ X₂) =>
    local_det hWFF hWFD hN h₁ h₂
  cases hS₁ with
  | tau p X =>
    have a : Local FSig D N p (.silent) X := hL₁ (p, (.silent), X) (by simp)
    simp at hk₁; subst hk₁
    cases hS₂ with
    | tau p' X' =>
        simp at hk₂; subst hk₂
        rw [(det a (show Local FSig D N k .silent X' from hL₂ (k, .silent, X') (by simp))).2 rfl]
    | com p' q' c' X' Y' _ =>
        simp at hk₂
        rcases hk₂ with rfl | rfl
        · exact absurd (det a (show Local FSig D N k (.sendL q' c') X' from hL₂ (k, (.sendL q' c'), X') (by simp))).1 (by simp [SameAct])
        · exact absurd (det a (show Local FSig D N k (.recvL p' c') Y' from hL₂ (k, (.recvL p' c'), Y') (by simp))).1 (by simp [SameAct])
    | sel p' q' l' X' Y' _ =>
        simp at hk₂
        rcases hk₂ with rfl | rfl
        · exact absurd (det a (show Local FSig D N k (.selectL q' l') X' from hL₂ (k, (.selectL q' l'), X') (by simp))).1 (by simp [SameAct])
        · exact absurd (det a (show Local FSig D N k (.offerL p' l') Y' from hL₂ (k, (.offerL p' l'), Y') (by simp))).1 (by simp [SameAct])
  | com p q c X Y _ =>
    have a : Local FSig D N p (.sendL q c) X := hL₁ (p, (.sendL q c), X) (by simp)
    have b : Local FSig D N q (.recvL p c) Y := hL₁ (q, (.recvL p c), Y) (by simp)
    simp at hk₁
    cases hS₂ with
    | tau p' X' =>
        have a' : Local FSig D N p' (.silent) X' := hL₂ (p', (.silent), X') (by simp)
        simp at hk₂; subst hk₂
        rcases hk₁ with rfl | rfl
        · exact absurd (det a a').1 (by simp [SameAct])
        · exact absurd (det b a').1 (by simp [SameAct])
    | com p' q' c' X' Y' _ =>
        have a' : Local FSig D N p' (.sendL q' c') X' := hL₂ (p', (.sendL q' c'), X') (by simp)
        have b' : Local FSig D N q' (.recvL p' c') Y' := hL₂ (q', (.recvL p' c'), Y') (by simp)
        simp at hk₂
        rcases hk₁ with rfl | rfl <;> rcases hk₂ with h | h
        · exact com_eq hWFF hWFD hN a b a' b' h
        · subst h; exact absurd (det a b').1 (by simp [SameAct])
        · subst h; exact absurd (det b a').1 (by simp [SameAct])
        · subst h
          have hp : p = p' := (det b b').1
          exact com_eq hWFF hWFD hN a b a' b' hp
    | sel p' q' l' X' Y' _ =>
        have a' : Local FSig D N p' (.selectL q' l') X' := hL₂ (p', (.selectL q' l'), X') (by simp)
        have b' : Local FSig D N q' (.offerL p' l') Y' := hL₂ (q', (.offerL p' l'), Y') (by simp)
        simp at hk₂
        rcases hk₁ with rfl | rfl <;> rcases hk₂ with h | h <;> subst h
        · exact absurd (det a a').1 (by simp [SameAct])
        · exact absurd (det a b').1 (by simp [SameAct])
        · exact absurd (det b a').1 (by simp [SameAct])
        · exact absurd (det b b').1 (by simp [SameAct])
  | sel p q l X Y _ =>
    have a : Local FSig D N p (.selectL q l) X := hL₁ (p, (.selectL q l), X) (by simp)
    have b : Local FSig D N q (.offerL p l) Y := hL₁ (q, (.offerL p l), Y) (by simp)
    simp at hk₁
    cases hS₂ with
    | tau p' X' =>
        have a' : Local FSig D N p' (.silent) X' := hL₂ (p', (.silent), X') (by simp)
        simp at hk₂; subst hk₂
        rcases hk₁ with rfl | rfl
        · exact absurd (det a a').1 (by simp [SameAct])
        · exact absurd (det b a').1 (by simp [SameAct])
    | com p' q' c' X' Y' _ =>
        have a' : Local FSig D N p' (.sendL q' c') X' := hL₂ (p', (.sendL q' c'), X') (by simp)
        have b' : Local FSig D N q' (.recvL p' c') Y' := hL₂ (q', (.recvL p' c'), Y') (by simp)
        simp at hk₂
        rcases hk₁ with rfl | rfl <;> rcases hk₂ with h | h <;> subst h
        · exact absurd (det a a').1 (by simp [SameAct])
        · exact absurd (det a b').1 (by simp [SameAct])
        · exact absurd (det b a').1 (by simp [SameAct])
        · exact absurd (det b b').1 (by simp [SameAct])
    | sel p' q' l' X' Y' _ =>
        have a' : Local FSig D N p' (.selectL q' l') X' := hL₂ (p', (.selectL q' l'), X') (by simp)
        have b' : Local FSig D N q' (.offerL p' l') Y' := hL₂ (q', (.offerL p' l'), Y') (by simp)
        simp at hk₂
        rcases hk₁ with rfl | rfl <;> rcases hk₂ with h | h
        · exact sel_eq hWFF hWFD hN a b a' b' h
        · subst h; exact absurd (det a b').1 (by simp [SameAct])
        · subst h; exact absurd (det b a').1 (by simp [SameAct])
        · subst h
          have hp : p = p' := (det b b').1
          exact sel_eq hWFF hWFD hN a b a' b' hp

end Shared

/-- **Diamond property of network steps.** -/
theorem net_diamond (hWFF : Network.WFEffSigs FSig) (hWFD : Network.WFProcDefs FSig D)
    {N A B : Network} {l₁ l₂ : Network.NLabel} (hN : NetNodup N)
    (h₁ : Network.NetStep FSig D N l₁ A) (h₂ : Network.NetStep FSig D N l₂ B) :
    A = B ∨ ∃ C l₃ l₄, Network.NetStep FSig D A l₃ C ∧ Network.NetStep FSig D B l₄ C := by
  obtain ⟨L₁, hS₁, hL₁, rfl⟩ := NetStep.toMoves hWFF hWFD hN h₁
  obtain ⟨L₂, hS₂, hL₂, rfl⟩ := NetStep.toMoves hWFF hWFD hN h₂
  by_cases hdisj : ∀ k ∈ L₁.map (·.1), k ∉ L₂.map (·.1)
  · right
    have hdisj' : ∀ k ∈ L₂.map (·.1), k ∉ L₁.map (·.1) := fun k h2 h1 => hdisj k h1 h2
    obtain ⟨l₃, h₃⟩ := Shape.toNetStep (N := applyMoves L₁ N) hS₂ (fun e he => by
      obtain ⟨P, hP, hs⟩ := hL₂ e he
      refine ⟨P, ?_, hs⟩
      rw [applyMoves_lookup L₁ e.1 (hdisj' _ (List.mem_map.mpr ⟨e, he, rfl⟩)) N]; exact hP)
    obtain ⟨l₄, h₄⟩ := Shape.toNetStep (N := applyMoves L₂ N) hS₁ (fun e he => by
      obtain ⟨P, hP, hs⟩ := hL₁ e he
      refine ⟨P, ?_, hs⟩
      rw [applyMoves_lookup L₂ e.1 (hdisj _ (List.mem_map.mpr ⟨e, he, rfl⟩)) N]; exact hP)
    refine ⟨_, l₃, l₄, h₃, ?_⟩
    rw [applyMoves_comm L₁ L₂ hdisj N]
    exact h₄
  · left
    obtain ⟨k, hk₁, hk₂⟩ : ∃ k ∈ L₁.map (·.1), k ∈ L₂.map (·.1) := by
      by_contra hc; exact hdisj (fun k h1 h2 => hc ⟨k, h1, h2⟩)
    rw [shared_eq hWFF hWFD hN hS₁ hS₂ hL₁ hL₂ hk₁ hk₂]

end Choreff.DF

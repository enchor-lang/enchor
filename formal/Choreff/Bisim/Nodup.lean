import Choreff.Projection.Defs
import Choreff.Prophecy.Soundness.OfferTrack

/-!
# Offer labels stay distinct

`NdP P`: every `offer` anywhere in `P` has distinct labels.  It is preserved by
every real step (`NdP.procStep`), implies the evaluation-position `OfferNodup`
that `ProcStep.det` needs, and holds of every projection (`ProjChoreo.nd`).
-/

namespace Choreff.Bisim

open Network (Proc Val Handler)

mutual
  def NdV : Val → Prop
    | .lam _ b     => NdP b
    | .fix _ _ b   => NdP b
    | _            => True

  def NdP : Proc → Prop
    | .val v        => NdV v
    | .app a b      => NdP a ∧ NdP b
    | .ite a b c    => NdP a ∧ NdP b ∧ NdP c
    | .select _ _ b => NdP b
    | .offer _ brs  => (brs.map Prod.fst).Nodup ∧ NdB brs
    | .handle b h   => NdP b ∧ NdH h
    | .raise _ b    => NdP b
    | .call _ _     => True
    | .mu _ b       => NdP b

  def NdH : Handler → Prop
    | .mk _ _ _ be _ br => NdP be ∧ NdP br

  def NdB : List (BrLabel × Proc) → Prop
    | []             => True
    | (_, b) :: rest => NdP b ∧ NdB rest
end

theorem NdB.iff : ∀ (brs : List (BrLabel × Proc)), NdB brs ↔ ∀ x ∈ brs, NdP x.2
  | [] => by simp [NdB]
  | (l, b) :: rest => by simp [NdB, NdB.iff rest]

theorem NdB.append (b₁ b₂ : List (BrLabel × Proc)) : NdB (b₁ ++ b₂) ↔ NdB b₁ ∧ NdB b₂ := by
  simp only [NdB.iff, List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

-- ─── labels survive shifting and substitution ───────────────────────────────

theorem shiftBrs_fst (c d : Nat) : ∀ (brs : List (BrLabel × Proc)),
    (Network.shiftBrs c d brs).map Prod.fst = brs.map Prod.fst
  | [] => rfl
  | (l, b) :: rest => by simp [Network.shiftBrs, shiftBrs_fst c d rest]

theorem substBrs_fst (i : Nat) (v : Val) : ∀ (brs : List (BrLabel × Proc)),
    (Network.substBrs i v brs).map Prod.fst = brs.map Prod.fst
  | [] => rfl
  | (l, b) :: rest => by simp [Network.substBrs, substBrs_fst i v rest]

theorem substPNamesBrs_fst (qs ps : List PName) : ∀ (brs : List (BrLabel × Proc)),
    (Network.substPNamesBrs qs ps brs).map Prod.fst = brs.map Prod.fst
  | [] => rfl
  | (l, b) :: rest => by simp [Network.substPNamesBrs, substPNamesBrs_fst qs ps rest]

mutual
  theorem NdV.shift : ∀ (c d : Nat) (v : Val), NdV (Network.shiftVal c d v) ↔ NdV v
    | _, _, .var _ => by simp [Network.shiftVal, NdV]
    | c, d, .lam t b => by simp only [Network.shiftVal, NdV]; exact NdP.shift (c + 1) d b
    | c, d, .fix t1 t2 b => by simp only [Network.shiftVal, NdV]; exact NdP.shift (c + 2) d b
    | _, _, .send _ => by simp [Network.shiftVal, NdV]
    | _, _, .recv _ => by simp [Network.shiftVal, NdV]
    | _, _, .const _ => by simp [Network.shiftVal, NdV]
    | _, _, .bot => by simp [Network.shiftVal, NdV]

  theorem NdP.shift : ∀ (c d : Nat) (P : Proc), NdP (Network.shiftProc c d P) ↔ NdP P
    | c, d, .val v => by simp only [Network.shiftProc, NdP]; exact NdV.shift c d v
    | c, d, .app a b => by
        simp only [Network.shiftProc, NdP]; rw [NdP.shift c d a, NdP.shift c d b]
    | c, d, .ite a b e => by
        simp only [Network.shiftProc, NdP]
        rw [NdP.shift c d a, NdP.shift c d b, NdP.shift c d e]
    | c, d, .select _ _ b => by simp only [Network.shiftProc, NdP]; exact NdP.shift c d b
    | c, d, .offer _ brs => by
        simp only [Network.shiftProc, NdP]; rw [shiftBrs_fst, NdB.shift c d brs]
    | c, d, .handle b h => by
        simp only [Network.shiftProc, NdP]; rw [NdP.shift c d b, NdH.shift c d h]
    | c, d, .raise _ b => by simp only [Network.shiftProc, NdP]; exact NdP.shift c d b
    | _, _, .call _ _ => by simp [Network.shiftProc, NdP]
    | c, d, .mu _ b => by simp only [Network.shiftProc, NdP]; exact NdP.shift (c + 2) d b

  theorem NdH.shift : ∀ (c d : Nat) (h : Handler), NdH (Network.shiftHandler c d h) ↔ NdH h
    | c, d, .mk _ _ _ be _ br => by
        simp only [Network.shiftHandler, NdH]
        rw [NdP.shift (c + 2) d be, NdP.shift (c + 1) d br]

  theorem NdB.shift : ∀ (c d : Nat) (brs : List (BrLabel × Proc)),
      NdB (Network.shiftBrs c d brs) ↔ NdB brs
    | _, _, [] => by simp [Network.shiftBrs, NdB]
    | c, d, (_, b) :: rest => by
        simp only [Network.shiftBrs, NdB]; rw [NdP.shift c d b, NdB.shift c d rest]
end

mutual
  theorem NdV.subst : ∀ (i : Nat) (u v : Val), NdV u → NdV v → NdV (Network.substVal i u v)
    | i, u, .var j, hu, _ => by
        simp only [Network.substVal]
        split
        · exact (NdV.shift 0 i u).mpr hu
        · split <;> simp [NdV]
    | i, u, .lam t b, hu, h => NdP.subst (i + 1) u b hu h
    | i, u, .fix t1 t2 b, hu, h => NdP.subst (i + 2) u b hu h
    | _, _, .send _, _, _ => trivial
    | _, _, .recv _, _, _ => trivial
    | _, _, .const _, _, _ => trivial
    | _, _, .bot, _, _ => trivial

  theorem NdP.subst : ∀ (i : Nat) (u : Val) (P : Proc), NdV u → NdP P →
      NdP (Network.substProc i u P)
    | i, u, .val v, hu, h => NdV.subst i u v hu h
    | i, u, .app a b, hu, ⟨h1, h2⟩ => ⟨NdP.subst i u a hu h1, NdP.subst i u b hu h2⟩
    | i, u, .ite a b e, hu, ⟨h1, h2, h3⟩ =>
        ⟨NdP.subst i u a hu h1, NdP.subst i u b hu h2, NdP.subst i u e hu h3⟩
    | i, u, .select _ _ b, hu, h => NdP.subst i u b hu h
    | i, u, .offer _ brs, hu, ⟨h1, h2⟩ =>
        ⟨by rw [substBrs_fst]; exact h1,
         NdB.subst i u brs hu h2⟩
    | i, u, .handle b h, hu, ⟨h1, h2⟩ => ⟨NdP.subst i u b hu h1, NdH.subst i u h hu h2⟩
    | i, u, .raise _ b, hu, h => NdP.subst i u b hu h
    | _, _, .call _ _, _, _ => trivial
    | i, u, .mu _ b, hu, h => NdP.subst (i + 2) u b hu h

  theorem NdH.subst : ∀ (i : Nat) (u : Val) (h : Handler), NdV u → NdH h →
      NdH (Network.substHandler i u h)
    | i, u, .mk _ _ _ be _ br, hu, ⟨h1, h2⟩ =>
        ⟨NdP.subst (i + 2) u be hu h1, NdP.subst (i + 1) u br hu h2⟩

  theorem NdB.subst : ∀ (i : Nat) (u : Val) (brs : List (BrLabel × Proc)), NdV u → NdB brs →
      NdB (Network.substBrs i u brs)
    | _, _, [], _, _ => trivial
    | i, u, (_, b) :: rest, hu, ⟨h1, h2⟩ => ⟨NdP.subst i u b hu h1, NdB.subst i u rest hu h2⟩
end

mutual
  theorem NdV.pn : ∀ (qs ps : List PName) (v : Val), NdV v → NdV (Network.substPNamesVal qs ps v)
    | _, _, .var _, _ => trivial
    | qs, ps, .lam _ b, h => NdP.pn qs ps b h
    | qs, ps, .fix _ _ b, h => NdP.pn qs ps b h
    | _, _, .send _, _ => trivial
    | _, _, .recv _, _ => trivial
    | _, _, .const _, _ => trivial
    | _, _, .bot, _ => trivial

  theorem NdP.pn : ∀ (qs ps : List PName) (P : Proc), NdP P → NdP (Network.substPNamesProc qs ps P)
    | qs, ps, .val v, h => NdV.pn qs ps v h
    | qs, ps, .app a b, ⟨h1, h2⟩ => ⟨NdP.pn qs ps a h1, NdP.pn qs ps b h2⟩
    | qs, ps, .ite a b e, ⟨h1, h2, h3⟩ => ⟨NdP.pn qs ps a h1, NdP.pn qs ps b h2, NdP.pn qs ps e h3⟩
    | qs, ps, .select _ _ b, h => NdP.pn qs ps b h
    | qs, ps, .offer _ brs, ⟨h1, h2⟩ =>
        ⟨by simpa [Network.substPNamesProc, substPNamesBrs_fst] using h1, NdB.pn qs ps brs h2⟩
    | qs, ps, .handle b h, ⟨h1, h2⟩ => ⟨NdP.pn qs ps b h1, NdH.pn qs ps h h2⟩
    | qs, ps, .raise _ b, h => NdP.pn qs ps b h
    | _, _, .call _ _, _ => trivial
    | qs, ps, .mu _ b, h => NdP.pn qs ps b h

  theorem NdH.pn : ∀ (qs ps : List PName) (h : Handler), NdH h → NdH (Network.substPNamesHandler qs ps h)
    | qs, ps, .mk _ _ _ be _ br, ⟨h1, h2⟩ => ⟨NdP.pn qs ps be h1, NdP.pn qs ps br h2⟩

  theorem NdB.pn : ∀ (qs ps : List PName) (brs : List (BrLabel × Proc)), NdB brs →
      NdB (Network.substPNamesBrs qs ps brs)
    | _, _, [], _ => trivial
    | qs, ps, (_, b) :: rest, ⟨h1, h2⟩ => ⟨NdP.pn qs ps b h1, NdB.pn qs ps rest h2⟩
end

-- ─── frames and evaluation contexts ─────────────────────────────────────────

def NdF : Network.Frame → Prop
  | .appL P   => NdP P
  | .appR v   => NdV v
  | .ite a b  => NdP a ∧ NdP b
  | .handle h => NdH h
  | .raise _  => True

theorem NdP.frame_fill (f : Network.Frame) (X : Proc) : NdP (f.fill X) ↔ NdF f ∧ NdP X := by
  cases f <;> simp [Network.Frame.fill, NdP, NdF] <;> tauto

theorem NdF.shift (c d : Nat) (f : Network.Frame) : NdF (Network.shiftFrame c d f) ↔ NdF f := by
  cases f with
  | appL P => exact NdP.shift c d P
  | appR v => exact NdV.shift c d v
  | ite a b => simp only [Network.shiftFrame, NdF]; rw [NdP.shift, NdP.shift]
  | handle h => exact NdH.shift c d h
  | raise _ => exact Iff.rfl

def NdCtx (ctx : Network.EvalCtx) : Prop := ∀ f ∈ ctx, NdF f

theorem NdP.fill : ∀ (ctx : Network.EvalCtx) (X : Proc),
    NdP (Network.EvalCtx.fill ctx X) ↔ NdCtx ctx ∧ NdP X := by
  intro ctx
  induction ctx using List.reverseRecOn with
  | nil => intro X; simp [NdCtx, Network.EvalCtx.fill_nil]
  | append_singleton rest f ih =>
      intro X
      rw [Network.EvalCtx.fill_snoc, NdP.frame_fill, ih]
      simp only [NdCtx, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨hf, hr, hX⟩; exact ⟨fun g hg => hg.elim (hr g) (fun h => h ▸ hf), hX⟩
      · rintro ⟨h, hX⟩; exact ⟨h f (Or.inr rfl), fun g hg => h g (Or.inl hg), hX⟩

theorem NdCtx.shift (c d : Nat) (ctx : Network.EvalCtx) (h : NdCtx ctx) :
    NdCtx (Network.shiftEvalCtx c d ctx) := by
  intro f hf
  simp only [Network.shiftEvalCtx, List.mem_map] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  exact (NdF.shift c d g).mpr (h g hg)

theorem NdP.offerNodup {P : Proc} (h : NdP P) : Prophecy.OfferNodup P := by
  refine ⟨fun ctx q brs hP => ?_, fun ctx t q brs hP => ?_⟩
  · rw [hP, NdP.fill] at h
    exact h.2.1
  · rw [hP, NdP.fill] at h
    exact h.2.1

-- ─── real steps ─────────────────────────────────────────────────────────────

variable {FSig : List Network.EffSig} {D : List Network.ProcDef}

theorem NdP.procRed (hD : ∀ d ∈ D, NdP d.body) {P P' : Proc} {l : Network.PLabel}
    (hStep : Network.ProcRed FSig D P l P') (h : NdP P) : NdP P' := by
  cases hStep with
  | send => trivial
  | recv => trivial
  | choice => exact h
  | offer p l brs body hmem => exact (NdB.iff brs).mp h.2 _ hmem
  | pApp t body v => exact NdP.subst 0 v body h.2 h.1
  | pIfTrue => exact h.2.1
  | pIfFalse => exact h.2.2
  | pBot => trivial
  | muBot => trivial
  | muOffer t p l brs body hmem =>
      refine NdP.subst 0 _ _ ((NdP.shift 0 1 (.mu t (.offer p brs))).mpr h) ?_
      exact NdP.subst 1 .bot body trivial ((NdB.iff brs).mp h.2 _ hmem)
  | pFix tf t body v => exact NdP.subst 0 v _ h.2 (NdP.subst 1 _ body h.1 h.1)
  | pDef f ps qs ty ē body hmem _ => exact NdP.pn qs ps body (hD _ hmem)
  | pHandle ctx hd v sig _ _ _ =>
      obtain ⟨hB, hH⟩ := h
      rw [NdP.fill] at hB
      obtain ⟨hctx, hv⟩ := hB
      cases hd with
      | mk eff tx tk be tr br =>
        obtain ⟨hbe, hbr⟩ := hH
        refine NdP.subst 0 _ _ ?_ (NdP.subst 1 v be hv hbe)
        show NdP _
        refine ⟨?_, ?_⟩
        · rw [NdP.fill]; exact ⟨NdCtx.shift 0 1 ctx hctx, trivial⟩
        · exact (NdH.shift 0 1 (.mk eff tx tk be tr br)).mpr ⟨hbe, hbr⟩
  | pReturn hd v =>
      cases hd with
      | mk _ _ _ _ _ br => exact NdP.subst 0 v br h.1 h.2.2

theorem NdP.procStep (hD : ∀ d ∈ D, NdP d.body) {P P' : Proc} {l : Network.PLabel}
    (hStep : Network.ProcStep FSig D P l P') (h : NdP P) : NdP P' := by
  cases hStep with
  | step R R' ctx _ hRed =>
      rw [NdP.fill] at h ⊢
      exact ⟨h.1, NdP.procRed hD hRed h.2⟩

-- ─── projections ────────────────────────────────────────────────────────────

theorem labelsDisjoint_disj {bs1 bs2 : List (BrLabel × Proc)} (h : labelsDisjoint bs1 bs2 = true) :
    (bs1.map Prod.fst).Disjoint (bs2.map Prod.fst) := by
  unfold labelsDisjoint at h
  rw [List.all_eq_true] at h
  intro l h1 h2
  have := h l h1
  simp only [Bool.not_eq_true', List.contains_eq_any_beq] at this
  simp only [List.any_eq_false, beq_iff_eq] at this
  exact this l h2 rfl

theorem MergeProc.nd {P₁ P₂ P : Proc} (h : MergeProc P₁ P₂ P) (h₁ : NdP P₁) (h₂ : NdP P₂) :
    NdP P := by
  cases h with
  | merge_bot => trivial
  | merge_offer bs1 bs2 q _ _ hdisj =>
      refine ⟨?_, (NdB.append bs1 bs2).mpr ⟨h₁.2, h₂.2⟩⟩
      rw [List.map_append]
      exact List.nodup_append.mpr ⟨h₁.1, h₂.1,
        fun a ha b hb hab => labelsDisjoint_disj hdisj ha (hab ▸ hb)⟩

section Proj

variable {F : List Choreo.CEffSig} {Dc : List Choreo.CProcDef} {hWFF : Choreo.WFEffSigs F}
  {hWFD : Choreo.WFProcDefs F Dc} {p : PName}

mutual
  theorem ProjVal.nd {Γ : List Choreo.Ty} {V : Choreo.Val} {v : Val} :
      ProjVal F Dc hWFF hWFD p Γ V v → NdV v
    | .lam_in _ _ _ B _ hb => (ProjChoreo.nd hb : NdP B)
    | .var_in _ _ _ _ => trivial
    | .var_bot _ _ _ _ => trivial
    | .lam_bot _ _ _ _ _ _ => trivial
    | .com_send _ _ _ => trivial
    | .com_recv _ _ _ => trivial
    | .com_bot _ _ _ _ _ => trivial
    | .const_in _ _ => trivial
    | .const_bot _ _ _ _ => trivial

  theorem ProjChoreo.nd {Γ : List Choreo.Ty} {M : Choreo.Choreo} {P : Proc} :
      ProjChoreo F Dc hWFF hWFD p Γ M P → NdP P
    | .val _ _ w hv => (ProjVal.nd hv : NdV w)
    | .app_in _ _ _ v P _ h1 h2 => ⟨(ProjVal.nd h1 : NdV v), (ProjChoreo.nd h2 : NdP P)⟩
    | .app_bot _ _ _ _ _ _ _ _ => trivial
    | .letIn_in _ _ _ _ P1 P2 _ h1 h2 => ⟨(ProjChoreo.nd h2 : NdP P2), (ProjChoreo.nd h1 : NdP P1)⟩
    | .letIn_obs _ _ _ _ _ _ h2 => (NdP.shift 0 1 _).mp (ProjChoreo.nd h2)
    | .ite_owner _ _ _ _ PM PM1 PM2 hM hM1 hM2 =>
        ⟨(ProjChoreo.nd hM : NdP PM), (ProjChoreo.nd hM1 : NdP PM1), (ProjChoreo.nd hM2 : NdP PM2)⟩
    | .ite_obs_in _ _ _ _ PM _ _ merged _ _ _ hM hM1 hM2 hMerge =>
        ⟨((NdP.shift 0 1 merged).mpr (MergeProc.nd hMerge (ProjChoreo.nd hM1) (ProjChoreo.nd hM2)) :
            NdP (Network.shiftProc 0 1 merged)),
         (ProjChoreo.nd hM : NdP PM)⟩
    | .ite_obs_out _ _ _ _ _ _ _ _ _ _ hM1 hM2 hMerge =>
        MergeProc.nd hMerge (ProjChoreo.nd hM1) (ProjChoreo.nd hM2)
    | .select_sender _ _ _ _ PM _ hM => (ProjChoreo.nd hM : NdP PM)
    | .select_receiver _ _ _ _ PM _ hM => ⟨by simp, (ProjChoreo.nd hM : NdP PM), trivial⟩
    | .select_obs _ _ _ _ _ _ _ _ hM => ProjChoreo.nd hM
    | .handle_in _ _ _ PM nh _ hM hh => ⟨(ProjChoreo.nd hM : NdP PM), (ProjHandlerInScope.nd hh : NdH nh)⟩
    | .handle_handler _ _ _ fx _ _ _ hh => (ProjHandlerOutOfScope.nd hh : NdP fx)
    | .handle_bot _ _ _ _ _ => trivial
    | .raise_in _ _ _ _ v _ hv => (ProjVal.nd hv : NdV v)
    | .raise_bot _ _ _ _ _ => trivial
    | .call_in _ _ _ _ _ => trivial
    | .call_bot _ _ _ _ => trivial

  theorem ProjHandlerInScope.nd {Γ : List Choreo.Ty} {h : Choreo.CHandler} {nh : Handler} :
      ProjHandlerInScope F Dc hWFF hWFD p Γ h nh → NdH nh
    | .mk _ _ _ _ _ _ _ _ be br _ hEffBody hRetBody =>
        ⟨(ProjChoreo.nd hEffBody : NdP be), (ProjChoreo.nd hRetBody : NdP br)⟩

  theorem ProjHandlerOutOfScope.nd {Γ : List Choreo.Ty} {h : Choreo.CHandler} {P : Proc} :
      ProjHandlerOutOfScope F Dc hWFF hWFD p Γ h P → NdP P
    | .mk _ _ _ _ _ _ _ _ _ merged hEffBody hRetBody hMerge =>
        (MergeProc.nd hMerge (ProjChoreo.nd hEffBody)
          ((NdP.shift 0 1 _).mpr (ProjChoreo.nd hRetBody)) : NdP merged)
end

end Proj

end Choreff.Bisim

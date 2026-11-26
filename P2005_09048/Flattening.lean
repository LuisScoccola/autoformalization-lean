import P2005_09048.Defs

/-!
# Section 6 and Appendix A.5 of 2005.09048: persistence-based flattening

Algorithm 2 (ExhaustivePF), Lemma 123 and Remark 127 are not stated.
-/

open MeasureTheory Topology Filter Set
open scoped NNReal ENNReal Classical

noncomputable section

namespace P2005_09048

open Clustering

variable {X Y : Type}

/-- Proposition 83. Two thresholds in the `n`-th gap give the same leaves, up to a bijection
that preserves underlying sets. -/
theorem proposition83 (H : ℝ → Clustering X) (hH : Monotone H) (hHf : IsEssFinite H) (n : ℕ)
    (hn : 1 ≤ n) (τ τ' : ℝ≥0∞) (hτ : pr H n < τ ∧ τ < pr H (n - 1))
    (hτ' : pr H n < τ' ∧ τ' < pr H (n - 1)) :
    ∃ m : leaves (prune H τ) ≃ leaves (prune H τ'), ∀ C, (m C).1.U = C.1.U := by
  sorry

/-- Theorem 84. Stability of persistence-based flattening. -/
theorem theorem84 (H : ℝ → Clustering X) (E : ℝ → Clustering Y) (hH : Monotone H)
    (hE : Monotone E) (hHf : IsEssFinite H) (hEf : IsEssFinite E) (n : ℕ) (hn : 1 ≤ n)
    (ε : ℝ) (hε : 0 ≤ ε) (hgap : ENNReal.ofReal ε < gapsize H n / 16) (R : Set (X × Y))
    (hR : IsCorr R) (hI : InterleavedWrt H E R ε) :
    ∃ m : PF H n ≃ PF E n, ∀ C,
      InterleavedWrt C.1.toPersistent.toHC (m C).1.toPersistent.toHC R (3 * ε) := by
  sorry

/-- Corollary 85. Stability of `PF ∘ λ_cov-link` in the data. -/
theorem corollary85 (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (M N : MPS) [CompactSpace M.carrier]
    [CompactSpace N.carrier] (n : ℕ) (hn : 1 ≤ n)
    (hgap : pr (lamCov x y M) n < pr (lamCov x y M) (n - 1))
    (hMN : ghp M N < gapsize (lamCov x y M) n / (16 * ENNReal.ofReal (max |1 / (-y / x)| 2))) :
    ∃ ε : ℝ, 0 ≤ ε ∧ ENNReal.ofReal ε < gapsize (lamCov x y M) n / 16 ∧
      ∃ R : Set (M.carrier × N.carrier), IsCorr R ∧
        ∃ m : PF (lamCov x y M) n ≃ PF (lamCov x y N) n, ∀ C,
          InterleavedWrt C.1.toPersistent.toHC (m C).1.toPersistent.toHC R (3 * ε) := by
  sorry

/-- Corollary 86. Stability of `PF ∘ λ_cov-link` in `λ`. -/
theorem corollary86 (x y x' y' : ℝ) (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y')
    (M : MPS) [CompactSpace M.carrier] (n : ℕ) (hn : 1 ≤ n)
    (hε : ENNReal.ofReal (max |x - x'| (|y - y'| * min |1 / (-y / x)| |1 / (-y' / x')|)) <
      gapsize (lamCov x y M) n / 16) :
    ∃ m : PF (lamCov x y M) n ≃ PF (lamCov x' y' M) n, ∀ C,
      Interleaved C.1.toPersistent.toHC (m C).1.toPersistent.toHC
        (3 * max |x - x'| (|y - y'| * min |1 / (-y / x)| |1 / (-y' / x')|)) := by
  sorry

/-- Lemma 120. Sorting minimizes the `d_∞` distance between prominence diagrams. -/
theorem lemma120 (P Q : ℕ → ℝ≥0∞) (hP : IsProminenceDiagram P) (hQ : IsProminenceDiagram Q)
    (σ : ℕ ≃ ℕ) : dInf P Q ≤ ⨆ i, (P i - Q (σ i)) ⊔ (Q (σ i) - P i) := by
  have cross (f : ℕ ≃ ℕ) (i : ℕ) : ∃ j ≤ i, i ≤ f j := by
    by_contra! h
    have hc := Finset.card_le_card_of_injOn f (s := Finset.range (i + 1))
      (t := Finset.range i) (fun j hj => Finset.mem_range.mpr
        (h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))) f.injective.injOn
    simp at hc
  unfold dInf
  refine iSup_le fun i => sup_le ?_ ?_
  · obtain ⟨j, hj, hf⟩ := cross σ i
    exact (tsub_le_tsub (hP.1 hj) (hQ.1 hf)).trans
      (le_iSup_of_le j le_sup_left)
  · obtain ⟨j, hj, hf⟩ := cross σ.symm i
    apply (tsub_le_tsub (hQ.1 hj) (hP.1 hf)).trans
    exact le_iSup_of_le (σ.symm j) (by simp)

private theorem flOverlap {S : Clustering X} {A B : Set X} (hA : A ∈ S.clusters)
    (hB : B ∈ S.clusters) (h : (A ∩ B).Nonempty) : A = B := by
  by_contra hn
  obtain ⟨x, hx, hx'⟩ := h
  exact (Set.disjoint_left.mp (S.disjoint A hA B hB hn)) hx hx'

private theorem flBelowRefl {H : ℝ → Clustering X} (a : Cl H) : a.1 ≤ a.1 ∧ a.2.1 ⊆ a.2.1 :=
  ⟨le_rfl, subset_rfl⟩

private theorem flBelowTrans {H : ℝ → Clustering X} {a b c : Cl H}
    (hab : a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1) (hbc : b.1 ≤ c.1 ∧ b.2.1 ⊆ c.2.1) :
    a.1 ≤ c.1 ∧ a.2.1 ⊆ c.2.1 :=
  ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩

private theorem flUp {H : ℝ → Clustering X} (hH : Monotone H) {a : Cl H} {r : ℝ}
    (hr : a.1 ≤ r) : ∃ b : Cl H, b.1 = r ∧ a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1 := by
  obtain ⟨B, hB, hAB⟩ := hH hr _ a.2.2
  exact ⟨⟨r, ⟨B, hB⟩⟩, rfl, hr, hAB⟩

private theorem flNested {H : ℝ → Clustering X} (hH : Monotone H) {a b : Cl H}
    (ht : a.1 ≤ b.1) (hx : (a.2.1 ∩ b.2.1).Nonempty) :
    a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1 := by
  obtain ⟨B, hB, hab⟩ := hH ht _ a.2.2
  obtain ⟨x, hx, hy⟩ := hx
  have he := flOverlap hB b.2.2 ⟨x, hab hx, hy⟩
  exact ⟨ht, he ▸ hab⟩

private theorem flBelowCommon {H : ℝ → Clustering X} {a b c : Cl H}
    (hab : a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1) (hac : a.1 ≤ c.1 ∧ a.2.1 ⊆ c.2.1) : (b.2.1 ∩ c.2.1).Nonempty := by
  obtain ⟨x, hx⟩ := (H a.1).nonempty _ a.2.2
  exact ⟨x, hab.2 hx, hac.2 hx⟩

private theorem flRelCut {H : ℝ → Clustering X} (hH : Monotone H) {a b d : Cl H}
    (hab : pcRel H a b) (hdb : d.1 ≤ b.1 ∧ d.2.1 ⊆ b.2.1) (had : a.1 ≤ d.1) :
    pcRel H a d ∧ pcRel H d b := by
  have key : ∀ c : Cl H, c.1 = d.1 → (c.1 ≤ b.1 ∧ c.2.1 ⊆ b.2.1) → c.2.1 = d.2.1 := by
    rintro ⟨r, C⟩ heq hc
    change r = d.1 at heq
    subst r
    obtain ⟨_, hA, hu⟩ := hab.2.2 d.1 ⟨had, hdb.1⟩
    exact (hu _ ⟨C.2, hc.2⟩).trans (hu _ ⟨d.2.2, hdb.2⟩).symm
  obtain ⟨c, hc, hac⟩ := flUp hH had
  obtain ⟨x, hx⟩ := (H a.1).nonempty _ a.2.2
  have hcd : c.1 ≤ b.1 ∧ c.2.1 ⊆ b.2.1 := flNested hH (hc.trans_le hdb.1) ⟨x, hac.2 hx, hab.2.1 hx⟩
  have he := key c hc hcd
  refine ⟨⟨had, he ▸ hac.2, ?_⟩, ⟨hdb.1, hdb.2, ?_⟩⟩
  · intro r hr
    obtain ⟨A, hA, hu⟩ := hab.2.2 r ⟨hr.1, hr.2.trans hdb.1⟩
    obtain ⟨B, hB, hAB⟩ := hH hr.1 _ a.2.2
    have hBB := flNested hH (show r ≤ d.1 from hr.2)
      (a := ⟨r, ⟨B, hB⟩⟩) (b := d) ⟨x, hAB hx, he ▸ hac.2 hx⟩
    exact ⟨B, ⟨hB, hBB.2⟩, fun D hD =>
      (hu D ⟨hD.1, hD.2.trans hdb.2⟩).trans (hu B ⟨hB, hBB.2.trans hdb.2⟩).symm⟩
  · exact fun r hr => hab.2.2 r ⟨had.trans hr.1, hr.2⟩

private theorem flRelJoin {H : ℝ → Clustering X} (hH : Monotone H) {a b c : Cl H}
    (hab : pcRel H a b) (hbc : pcRel H b c) : pcRel H a c := by
  refine ⟨hab.1.trans hbc.1, hab.2.1.trans hbc.2.1, ?_⟩
  intro r hr
  by_cases h : b.1 ≤ r
  · exact hbc.2.2 r ⟨h, hr.2⟩
  · have hrb := le_of_not_ge h
    obtain ⟨B, hB, hu⟩ := hab.2.2 r ⟨hr.1, hrb⟩
    refine ⟨B, ⟨hB.1, hB.2.trans hbc.2.1⟩, fun D hD => hu D ⟨hD.1, ?_⟩⟩
    obtain ⟨A, hA, hDA⟩ := hH hrb _ hD.1
    obtain ⟨x, hx⟩ := (H r).nonempty _ hD.1
    have hs := (flNested hH (a := ⟨b.1, ⟨A, hA⟩⟩) (b := c) hbc.1
      ⟨x, hDA hx, hD.2 hx⟩).2
    obtain ⟨_, _, hu'⟩ := hbc.2.2 b.1 ⟨le_rfl, hbc.1⟩
    have he := (hu' A ⟨hA, hs⟩).trans (hu' _ ⟨b.2.2, hbc.2.1⟩).symm
    exact he ▸ hDA

private theorem flRelRefl {H : ℝ → Clustering X} (a : Cl H) : pcRel H a a := by
  refine ⟨le_rfl, subset_rfl, fun r hr => ?_⟩
  obtain rfl : r = a.1 := le_antisymm hr.2 hr.1
  refine ⟨a.2.1, ⟨a.2.2, subset_rfl⟩, fun A hA => ?_⟩
  obtain ⟨x, hx⟩ := (H a.1).nonempty _ hA.1
  exact flOverlap hA.1 a.2.2 ⟨x, hx, hA.2 hx⟩

private theorem flMkEq {H : ℝ → Clustering X} (hH : Monotone H) {a b : Cl H} :
    Quot.mk (pcRel H) a = Quot.mk (pcRel H) b ↔ pcRel H a b ∨ pcRel H b a := by
  let e : Setoid (Cl H) := ⟨fun a b => pcRel H a b ∨ pcRel H b a,
    fun a => Or.inl (flRelRefl a), fun h => h.symm, ?_⟩
  · constructor
    · intro hab
      have he := congrArg (Quot.lift (fun a => Quotient.mk e a)
        (fun _ _ h => Quotient.sound (Or.inl h))) hab
      exact Quotient.exact he
    · exact fun h => h.elim Quot.sound (fun h => (Quot.sound h).symm)
  · intro a b c hab hbc
    rcases hab with hab | hba <;> rcases hbc with hbc | hcb
    · exact Or.inl (flRelJoin hH hab hbc)
    · by_cases h : a.1 ≤ c.1
      · exact Or.inl (flRelCut hH hab ⟨hcb.1, hcb.2.1⟩ h).1
      · exact Or.inr (flRelCut hH hcb ⟨hab.1, hab.2.1⟩ (le_of_not_ge h)).1
    · by_cases h : a.1 ≤ c.1
      · have hs := flNested hH h (flBelowCommon ⟨hba.1, hba.2.1⟩ ⟨hbc.1, hbc.2.1⟩)
        exact Or.inl (flRelCut hH hbc hs hba.1).2
      · have hs := flNested hH (le_of_not_ge h)
          (flBelowCommon ⟨hbc.1, hbc.2.1⟩ ⟨hba.1, hba.2.1⟩)
        exact Or.inr (flRelCut hH hba hs hbc.1).2
    · exact Or.inr (flRelJoin hH hcb hba)

private theorem flMoveLeft {H : ℝ → Clustering X} (hH : Monotone H) {a b a' : Cl H}
    (hab : a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1) (hne : Quot.mk (pcRel H) a ≠ Quot.mk (pcRel H) b)
    (ha' : Quot.mk (pcRel H) a' = Quot.mk (pcRel H) a) :
    a'.1 ≤ b.1 ∧ a'.2.1 ⊆ b.2.1 := by
  rcases (flMkEq hH).mp ha' with hr | hr
  · exact flBelowTrans ⟨hr.1, hr.2.1⟩ hab
  · by_cases h : a'.1 ≤ b.1
    · exact flNested hH h (flBelowCommon ⟨hr.1, hr.2.1⟩ hab)
    · have hba' := flNested hH (le_of_not_ge h) (flBelowCommon hab ⟨hr.1, hr.2.1⟩)
      exact (hne ((flMkEq hH).mpr (Or.inl (flRelCut hH hr hba' hab.1).1))).elim

private theorem flMoveRight {H : ℝ → Clustering X} (hH : Monotone H) {a b b' : Cl H}
    (hab : a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1) (hne : Quot.mk (pcRel H) a ≠ Quot.mk (pcRel H) b)
    (hb' : Quot.mk (pcRel H) b' = Quot.mk (pcRel H) b) :
    (a.1 ≤ b'.1 ∧ a.2.1 ⊆ b'.2.1) ∧ a.1 < b'.1 := by
  rcases (flMkEq hH).mp hb' with hr | hr
  · have ht : a.1 < b'.1 := by
      by_contra! ht
      exact hne ((flMkEq hH).mpr (Or.inl (flRelCut hH hr hab ht).2))
    obtain ⟨d, hd, had⟩ := flUp hH ht.le
    obtain ⟨x, hx⟩ := (H a.1).nonempty _ a.2.2
    have hdb := flNested hH (hd.trans_le hr.1) ⟨x, had.2 hx, hab.2 hx⟩
    obtain ⟨_, _, hu⟩ := hr.2.2 b'.1 ⟨le_rfl, hr.1⟩
    have he : d.2.1 = b'.2.1 := by
      obtain ⟨r, D⟩ := d
      change r = b'.1 at hd
      subst r
      exact (hu _ ⟨D.2, hdb.2⟩).trans (hu _ ⟨b'.2.2, hr.2.1⟩).symm
    exact ⟨⟨ht.le, he ▸ had.2⟩, ht⟩
  · refine ⟨flBelowTrans hab ⟨hr.1, hr.2.1⟩, lt_of_le_of_ne (hab.1.trans hr.1) ?_⟩
    intro he
    have ht : a.1 = b.1 := le_antisymm hab.1 (hr.1.trans (le_of_eq he.symm))
    obtain ⟨x, hx⟩ := (H a.1).nonempty _ a.2.2
    obtain ⟨r, A⟩ := a
    change r = b.1 at ht
    subst r
    have he' := flOverlap A.2 b.2.2 ⟨x, hx, hab.2 hx⟩
    have ee : (⟨b.1, A⟩ : Cl H) = b := by
      obtain ⟨r, B⟩ := b
      exact congrArg (Sigma.mk r) (Subtype.ext he')
    exact hne (congrArg (Quot.mk (pcRel H)) ee)

private theorem flUProp {H : ℝ → Clustering X} (hH : Monotone H) {a b : Cl H}
    (hab : a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1) : PC.U (Quot.mk (pcRel H) a) ⊆ PC.U (Quot.mk (pcRel H) b) := by
  by_cases h : Quot.mk (pcRel H) a = Quot.mk (pcRel H) b
  · simp [h]
  · rintro x ⟨a', ha', hx⟩
    exact ⟨b, rfl, (flMoveLeft hH hab h ha').2 hx⟩

private theorem flUStrict {H : ℝ → Clustering X} (hH : Monotone H) {a b : Cl H}
    (hab : a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1) (hne : Quot.mk (pcRel H) a ≠ Quot.mk (pcRel H) b) :
    ¬PC.U (Quot.mk (pcRel H) b) ⊆ PC.U (Quot.mk (pcRel H) a) := by
  intro hs
  apply hne
  apply (flMkEq hH).mpr ∘ Or.inl
  refine ⟨hab.1, hab.2, fun r hr => ?_⟩
  obtain ⟨A, hA, haA⟩ := hH hr.1 _ a.2.2
  obtain ⟨x, hx⟩ := (H a.1).nonempty _ a.2.2
  let aR : Cl H := ⟨r, ⟨A, hA⟩⟩
  have hAr : aR.1 ≤ b.1 ∧ aR.2.1 ⊆ b.2.1 := flNested hH hr.2 ⟨x, haA hx, hab.2 hx⟩
  refine ⟨A, ⟨hA, hAr.2⟩, fun D hD => ?_⟩
  obtain ⟨y, hy⟩ := (H r).nonempty _ hD.1
  obtain ⟨a', ha', hy'⟩ := hs (show y ∈ PC.U (Quot.mk (pcRel H) b) from ⟨b, rfl, hD.2 hy⟩)
  let d : Cl H := ⟨r, ⟨D, hD.1⟩⟩
  by_cases ht : a'.1 ≤ r
  · have hxa : (a'.2.1 ∩ A).Nonempty := by
      rcases (flMkEq hH).mp ha' with h | h
      · exact flBelowCommon (c := aR) (flBelowRefl a') (flBelowTrans (b := a) ⟨h.1, h.2.1⟩ ⟨hr.1, haA⟩)
      · exact flBelowCommon (c := aR) ⟨h.1, h.2.1⟩ ⟨hr.1, haA⟩
    exact flOverlap hD.1 hA ⟨y, hy, (flNested hH (b := aR) ht hxa).2 hy'⟩
  · have ht' := lt_of_not_ge ht
    have had : pcRel H a a' := by
      rcases (flMkEq hH).mp ha'.symm with h | h
      · exact h
      · exact False.elim (by linarith [h.1, hr.1])
    have hd := flNested hH (a := d) ht'.le ⟨y, hy, hy'⟩
    have haR := flNested hH (a := aR) ht'.le ⟨x, haA hx, had.2.1 hx⟩
    obtain ⟨_, _, hu⟩ := had.2.2 r ⟨hr.1, ht'.le⟩
    exact (hu D ⟨hD.1, hd.2⟩).trans (hu A ⟨hA, haR.2⟩).symm

private theorem flRep {H : ℝ → Clustering X} (C : PC H) : ∃ a : Cl H, Quot.mk (pcRel H) a = C := by
  induction C using Quot.inductionOn with
  | _ a => exact ⟨a, rfl⟩

private theorem flLife {H : ℝ → Clustering X} {C : PC H} {r : ℝ} :
    r ∈ C.life ↔ ∃ a : Cl H, Quot.mk (pcRel H) a = C ∧ a.1 = r := Iff.rfl

private theorem flUSubBelow {H : ℝ → Clustering X} (hH : Monotone H) {C : PC H}
    {b : Cl H} (hs : C.U ⊆ PC.U (Quot.mk (pcRel H) b)) (hne : C ≠ Quot.mk (pcRel H) b) {a : Cl H}
    (ha : Quot.mk (pcRel H) a = C) : (a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1) ∧ a.1 < b.1 := by
  obtain ⟨x, hx⟩ := (H a.1).nonempty _ a.2.2
  obtain ⟨b', hb', hx'⟩ := hs (show x ∈ C.U from ⟨a, ha, hx⟩)
  rcases le_total a.1 b'.1 with ht | ht
  · exact flMoveRight hH (flNested hH ht ⟨x, hx, hx'⟩) (by rwa [ha, hb']) hb'.symm
  · exact (flUStrict hH (flNested hH ht ⟨x, hx', hx⟩)
      (by rw [ha, hb']; exact Ne.symm hne) (by rwa [ha, hb'])).elim

private theorem flUEq {H : ℝ → Clustering X} (hH : Monotone H) {C D : PC H}
    (he : C.U = D.U) : C = D := by
  by_contra hne
  obtain ⟨a, rfl⟩ := flRep C
  obtain ⟨b, rfl⟩ := flRep D
  have h1 := (flUSubBelow hH he.le hne (a := a) rfl).2
  have h2 := (flUSubBelow hH he.ge (Ne.symm hne) (a := b) rfl).2
  exact (lt_asymm h1 h2)

private theorem flConvex {H : ℝ → Clustering X} (hH : Monotone H) (C : PC H) :
    C.life.OrdConnected := by
  constructor
  intro r hr s hs t ht
  obtain ⟨a, ha, har⟩ := flLife.mp hr
  obtain ⟨b, hb, hbs⟩ := flLife.mp hs
  have hab : pcRel H a b := by
    rcases (flMkEq hH).mp (ha.trans hb.symm) with h | h
    · exact h
    · have hr' : a.1 ≤ b.1 := by linarith [ht.1, ht.2]
      obtain ⟨x, hx⟩ := (H b.1).nonempty _ b.2.2
      have he : a.1 = b.1 := le_antisymm hr' h.1
      obtain ⟨u, A⟩ := a
      change u = b.1 at he
      subst u
      have he' := flOverlap A.2 b.2.2 ⟨x, h.2.1 hx, hx⟩
      have ee : (⟨b.1, A⟩ : Cl H) = b := by
        obtain ⟨u, B⟩ := b
        exact congrArg (Sigma.mk u) (Subtype.ext he')
      rw [ee]
      exact flRelRefl b
  obtain ⟨d, hdt, had⟩ := flUp hH (har.trans_le ht.1)
  obtain ⟨x, hx⟩ := (H a.1).nonempty _ a.2.2
  have hdb := flNested hH (hdt.trans_le (ht.2.trans_eq hbs.symm)) ⟨x, had.2 hx, hab.2.1 hx⟩
  exact flLife.mpr ⟨d, (Quot.sound (flRelCut hH hab hdb had.1).1).symm.trans ha, hdt⟩

private theorem flLong {I : Set ℝ} (hne : I.Nonempty) {k : ℝ} (hk : 0 ≤ k)
    (h : ENNReal.ofReal k < intervalLength I) : ∃ r ∈ I, ∃ s ∈ I, r + k < s := by
  unfold intervalLength at h
  rw [ite_eq_left hne] at h
  by_cases hb : BddAbove I
  · by_cases hl : BddBelow I
    · rw [ite_eq_left ⟨hb, hl⟩, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hk] at h
      obtain ⟨r, hr, hr'⟩ := exists_lt_of_csInf_lt hne (show sInf I < sSup I - k by linarith)
      obtain ⟨s, hs, hs'⟩ := exists_lt_of_lt_csSup hne (show r + k < sSup I by linarith)
      exact ⟨r, hr, s, hs, hs'⟩
    · obtain ⟨s, hs⟩ := hne
      obtain ⟨r, hr, hr'⟩ := not_bddBelow_iff.mp hl (s - k)
      exact ⟨r, hr, s, hs, by linarith⟩
  · obtain ⟨r, hr⟩ := hne
    obtain ⟨s, hs, hs'⟩ := not_bddAbove_iff.mp hb (r + k)
    exact ⟨r, hr, s, hs, hs'⟩

private theorem flLeafBelow {H : ℝ → Clustering X} (hH : Monotone H) [Finite (PC H)]
    (C : PC H) : ∃ D ∈ leaves H, D.U ⊆ C.U := by
  let S : Set (PC H) := {D | D.U ⊆ C.U}
  have hS : S.Nonempty := ⟨C, show C.U ⊆ C.U from subset_rfl⟩
  have hf : (PC.U '' S).Finite := (Set.toFinite S).image PC.U
  obtain ⟨D, hD, hm⟩ := hf.isPWO.exists_minimalFor PC.U S hS
  refine ⟨D, ?_, hD⟩
  intro E hED
  exact flUEq hH (Subset.antisymm hED (hm (show E ∈ S from hED.trans hD) hED))

private theorem flEarlier {H : ℝ → Clustering X} {E : ℝ → Clustering Y}
    (hE : Monotone E) [Finite (PC E)] (F : Cl H → Cl E)
    (hF : ∀ a a' : Cl H, Quot.mk (pcRel H) a = Quot.mk (pcRel H) a' → ((F a).2.1 ∩ (F a').2.1).Nonempty)
    (C : PC H) :
    ∃ a : Cl H, Quot.mk (pcRel H) a = C ∧ ∀ a' : Cl H, Quot.mk (pcRel H) a' = C →
      PC.U (Quot.mk (pcRel E) (F a)) ⊆ PC.U (Quot.mk (pcRel E) (F a')) := by
  let S : Set (PC E) := {D | ∃ a : Cl H, Quot.mk (pcRel H) a = C ∧ Quot.mk (pcRel E) (F a) = D}
  obtain ⟨a, ha⟩ := flRep C
  have hS : S.Nonempty := ⟨Quot.mk (pcRel E) (F a), a, ha, rfl⟩
  have hf : (PC.U '' S).Finite := (Set.toFinite S).image PC.U
  obtain ⟨D, ⟨a₀, ha₀, rfl⟩, hm⟩ := hf.isPWO.exists_minimalFor PC.U S hS
  exact ⟨a₀, ha₀, fun a' ha' => by
    rcases le_total (F a₀).1 (F a').1 with ht | ht
    · exact flUProp hE (flNested hE ht (hF a₀ a' (ha₀.trans ha'.symm)))
    · exact hm (show Quot.mk (pcRel E) (F a') ∈ S from ⟨a', ha', rfl⟩)
        (flUProp hE (flNested hE ht (hF a' a₀ (ha'.trans ha₀.symm))))⟩

private theorem flShift {Z : Type} {H : ℝ → Clustering X} {E : ℝ → Clustering Y}
    {f : Z → X} {g : Z → Y} (hf : Function.Surjective f) (ε : ℝ)
    (hI : ∀ r, (H r).comap f ≤ (E (r + ε)).comap g) :
    ∃ F : Cl H → Cl E, ∀ a, (F a).1 = a.1 + ε ∧ f ⁻¹' a.2.1 ⊆ g ⁻¹' (F a).2.1 := by
  have he (a : Cl H) : ∃ b : Cl E, b.1 = a.1 + ε ∧ f ⁻¹' a.2.1 ⊆ g ⁻¹' b.2.1 := by
    obtain ⟨x, hx⟩ := (H a.1).nonempty _ a.2.2
    obtain ⟨z, rfl⟩ := hf x
    obtain ⟨B, ⟨D, hD, rfl, -⟩, hsub⟩ := hI a.1 _ ⟨_, a.2.2, rfl, ⟨z, hx⟩⟩
    exact ⟨⟨a.1 + ε, ⟨D, hD⟩⟩, rfl, hsub⟩
  exact ⟨fun a => (he a).choose, fun a => (he a).choose_spec⟩

private theorem flShiftOverlap {Z : Type} {H : ℝ → Clustering X} {E : ℝ → Clustering Y}
    {f : Z → X} {g : Z → Y} (hf : Function.Surjective f) {ε : ℝ} {F : Cl H → Cl E}
    (hF : ∀ a, (F a).1 = a.1 + ε ∧ f ⁻¹' a.2.1 ⊆ g ⁻¹' (F a).2.1)
    {a b : Cl H} (hab : (a.2.1 ∩ b.2.1).Nonempty) :
    ((F a).2.1 ∩ (F b).2.1).Nonempty := by
  obtain ⟨x, hxa, hxb⟩ := hab
  obtain ⟨z, rfl⟩ := hf x
  exact ⟨g z, (hF a).2 hxa, (hF b).2 hxb⟩

private theorem flShiftBelow {Z : Type} {H : ℝ → Clustering X} {E : ℝ → Clustering Y}
    (hE : Monotone E) {f : Z → X} {g : Z → Y} (hf : Function.Surjective f)
    {ε : ℝ} {F : Cl H → Cl E} (hF : ∀ a, (F a).1 = a.1 + ε ∧ f ⁻¹' a.2.1 ⊆ g ⁻¹' (F a).2.1)
    {a b : Cl H} (hab : a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1) :
    (F a).1 ≤ (F b).1 ∧ (F a).2.1 ⊆ (F b).2.1 := by
  refine flNested hE ?_ (flShiftOverlap hf hF (flBelowCommon (flBelowRefl a) hab))
  rw [(hF a).1, (hF b).1]
  linarith [hab.1]

private theorem flShiftRound {Z : Type} {H : ℝ → Clustering X} {E : ℝ → Clustering Y}
    (_hH : Monotone H) {f : Z → X} {g : Z → Y} (hf : Function.Surjective f)
    {ε : ℝ} (hε : 0 ≤ ε) {F : Cl H → Cl E} {G : Cl E → Cl H}
    (hF : ∀ a, (F a).1 = a.1 + ε ∧ f ⁻¹' a.2.1 ⊆ g ⁻¹' (F a).2.1)
    (hG : ∀ b, (G b).1 = b.1 + ε ∧ g ⁻¹' b.2.1 ⊆ f ⁻¹' (G b).2.1) (a : Cl H) :
    a.1 ≤ (G (F a)).1 ∧ a.2.1 ⊆ (G (F a)).2.1 := by
  refine ⟨?_, ?_⟩
  · rw [(hG (F a)).1, (hF a).1]
    linarith
  · intro x hx
    obtain ⟨z, rfl⟩ := hf x
    exact (hG (F a)).2 ((hF a).2 hx)

private theorem flEarlyRep {Z : Type} {H : ℝ → Clustering X} {E : ℝ → Clustering Y}
    (hH : Monotone H) (hE : Monotone E) [Finite (PC E)]
    {f : Z → X} {g : Z → Y} (hf : Function.Surjective f) {ε : ℝ} (hε : 0 ≤ ε)
    {F : Cl H → Cl E} (hF : ∀ a, (F a).1 = a.1 + ε ∧ f ⁻¹' a.2.1 ⊆ g ⁻¹' (F a).2.1)
    {C : PC H} (hl : ENNReal.ofReal (2 * ε) < intervalLength C.life) :
    ∃ a a₂ : Cl H, (Quot.mk (pcRel H) a = C ∧ ∀ a' : Cl H, Quot.mk (pcRel H) a' = C →
      PC.U (Quot.mk (pcRel E) (F a)) ⊆ PC.U (Quot.mk (pcRel E) (F a'))) ∧
      Quot.mk (pcRel H) a₂ = C ∧ a₂.1 = a.1 + 2 * ε := by
  have hover : ∀ a b : Cl H, Quot.mk (pcRel H) a = Quot.mk (pcRel H) b →
      ((F a).2.1 ∩ (F b).2.1).Nonempty := by
    intro a b h
    apply flShiftOverlap hf hF
    rcases (flMkEq hH).mp h with hr | hr
    · exact flBelowCommon (flBelowRefl a) ⟨hr.1, hr.2.1⟩
    · exact flBelowCommon ⟨hr.1, hr.2.1⟩ (flBelowRefl b)
  obtain ⟨a₀, ha₀, hmin⟩ := flEarlier hE F hover C
  have hl0 : a₀.1 ∈ C.life := flLife.mpr ⟨a₀, ha₀, rfl⟩
  obtain ⟨r, hr, s, hs, hrs⟩ := flLong ⟨a₀.1, hl0⟩ (by linarith) hl
  obtain ⟨a₁, ha₁, ha₁r⟩ := flLife.mp hr
  let a := if a₀.1 ≤ a₁.1 then a₀ else a₁
  have hat : a.1 ≤ r := by
    dsimp [a]
    split <;> linarith
  have hmin' : Quot.mk (pcRel H) a = C ∧ ∀ a' : Cl H, Quot.mk (pcRel H) a' = C →
      PC.U (Quot.mk (pcRel E) (F a)) ⊆ PC.U (Quot.mk (pcRel E) (F a')) := by
    dsimp [a]
    split
    · exact ⟨ha₀, hmin⟩
    · rename_i hle
      refine ⟨ha₁, fun t ht => ?_⟩
      have hb : (F a₁).1 ≤ (F a₀).1 ∧ (F a₁).2.1 ⊆ (F a₀).2.1 := flNested hE (by rw [(hF a₀).1, (hF a₁).1]; linarith)
        (hover _ _ (ha₁.trans ha₀.symm))
      exact (flUProp hE hb).trans (hmin t ht)
  have ha₂ : a.1 + 2 * ε ∈ C.life := (flConvex hH C).out
    (flLife.mpr ⟨a, hmin'.1, rfl⟩) hs ⟨by linarith, by linarith⟩
  obtain ⟨a₂, ha₂, ht₂⟩ := flLife.mp ha₂
  exact ⟨a, a₂, hmin', ha₂, ht₂⟩

private theorem flSame {H : ℝ → Clustering X} {a b : Cl H} (ht : a.1 = b.1)
    (h : (a.2.1 ∩ b.2.1).Nonempty) : a = b := by
  obtain ⟨r, A⟩ := a
  obtain ⟨s, B⟩ := b
  change r = s at ht
  subst s
  exact congrArg (Sigma.mk r) (Subtype.ext (flOverlap A.2 B.2 h))

private theorem flRoundClass {Z : Type} {H : ℝ → Clustering X} {E : ℝ → Clustering Y}
    (hH : Monotone H) {f : Z → X} {g : Z → Y} (hf : Function.Surjective f)
    {ε : ℝ} (hε : 0 ≤ ε) {F : Cl H → Cl E} {G : Cl E → Cl H}
    (hF : ∀ a, (F a).1 = a.1 + ε ∧ f ⁻¹' a.2.1 ⊆ g ⁻¹' (F a).2.1)
    (hG : ∀ b, (G b).1 = b.1 + ε ∧ g ⁻¹' b.2.1 ⊆ f ⁻¹' (G b).2.1) {a a₂ : Cl H}
    (h : Quot.mk (pcRel H) a = Quot.mk (pcRel H) a₂) (ht : a₂.1 = a.1 + 2 * ε) : G (F a) = a₂ := by
  have hr := flShiftRound hH hf hε hF hG a
  have he : (G (F a)).1 = a₂.1 := by rw [(hG (F a)).1, (hF a).1, ht]; ring
  rcases (flMkEq hH).mp h with h | h
  · exact flSame he (flBelowCommon hr ⟨h.1, h.2.1⟩)
  · obtain ⟨x, hx⟩ := (H a₂.1).nonempty _ a₂.2.2
    exact flSame he ⟨x, hr.2 (h.2.1 hx), hx⟩

private theorem flMatchOne {Z : Type} {H : ℝ → Clustering X} {E : ℝ → Clustering Y}
    (hH : Monotone H) (hE : Monotone E) [Finite (PC H)] [Finite (PC E)]
    {f : Z → X} {g : Z → Y} (hf : Function.Surjective f) (hg : Function.Surjective g)
    {ε : ℝ} (hε : 0 ≤ ε) {F : Cl H → Cl E} {G : Cl E → Cl H}
    (hF : ∀ a, (F a).1 = a.1 + ε ∧ f ⁻¹' a.2.1 ⊆ g ⁻¹' (F a).2.1)
    (hG : ∀ b, (G b).1 = b.1 + ε ∧ g ⁻¹' b.2.1 ⊆ f ⁻¹' (G b).2.1)
    (hlD : ∀ D ∈ leaves E, ENNReal.ofReal (2 * ε) < intervalLength D.life)
    {C : PC H} (hC : C ∈ leaves H) {a a₂ : Cl H}
    (ha : Quot.mk (pcRel H) a = C ∧ ∀ a' : Cl H, Quot.mk (pcRel H) a' = C →
      PC.U (Quot.mk (pcRel E) (F a)) ⊆ PC.U (Quot.mk (pcRel E) (F a')))
    (ha₂ : Quot.mk (pcRel H) a₂ = C) (ht : a₂.1 = a.1 + 2 * ε) :
    Quot.mk (pcRel E) (F a) ∈ leaves E := by
  obtain ⟨D, hD, hsub⟩ := flLeafBelow hE (Quot.mk (pcRel E) (F a))
  suffices he : D = Quot.mk (pcRel E) (F a) by
    have h : (Quot.mk (pcRel E) (F a) : PC E) ∈ leaves E := he ▸ hD
    exact h
  by_contra hne
  obtain ⟨d, d₂, hd, hd₂, htd⟩ := flEarlyRep hE hH hg hε hG (hlD D hD)
  have hdb : d.1 ≤ (F a).1 ∧ d.2.1 ⊆ (F a).2.1 := (flUSubBelow hE hsub hne hd.1).1
  have hgdb := flShiftBelow hH hg hG hdb
  rw [flRoundClass hH hf hε hF hG (ha.1.trans ha₂.symm) ht] at hgdb
  have hgD : Quot.mk (pcRel H) (G d) = C := hC _ (by rw [← ha₂]; exact flUProp hH hgdb)
  have hr := flRoundClass hE hg hε hG hF (hd.1.trans hd₂.symm) htd
  have hbD : PC.U (Quot.mk (pcRel E) (F a)) ⊆ D.U := by
    have hs := ha.2 (G d) hgD
    rwa [hr, hd₂] at hs
  exact hne (flUEq hE (Subset.antisymm hsub hbD))

private theorem flAnotherLeaf {H : ℝ → Clustering X} (hH : Monotone H) [Finite (PC H)]
    {a b : Cl H} (hab : a.1 ≤ b.1 ∧ a.2.1 ⊆ b.2.1)
    (hne : Quot.mk (pcRel H) a ≠ Quot.mk (pcRel H) b) :
    ∃ C ∈ leaves H, C ≠ Quot.mk (pcRel H) a ∧
      ∃ c : Cl H, Quot.mk (pcRel H) c = C ∧ c.1 ≤ b.1 ∧ c.2.1 ⊆ b.2.1 := by
  have hn : ¬pcRel H a b := fun h => hne (Quot.sound h)
  have hn' : ¬∀ r ∈ Icc a.1 b.1, ∃! D, D ∈ (H r).clusters ∧ D ⊆ b.2.1 :=
    fun h => hn ⟨hab.1, hab.2, h⟩
  push Not at hn'
  obtain ⟨r, hr, h⟩ := hn'
  obtain ⟨d, hd, had⟩ := flUp hH (show a.1 ≤ r from hr.1)
  have hdb := flNested hH (hd.trans_le hr.2) (flBelowCommon had hab)
  have hh : ∃ V : Set X, (V ∈ (H r).clusters ∧ V ⊆ b.2.1) ∧ V ≠ d.2.1 := by
    by_contra! hh
    exact h ⟨d.2.1, ⟨hd ▸ d.2.2, hdb.2⟩, hh⟩
  obtain ⟨V, ⟨hV, hVb⟩, hVd⟩ := hh
  let v : Cl H := ⟨r, ⟨V, hV⟩⟩
  have hvb : v.1 ≤ b.1 ∧ v.2.1 ⊆ b.2.1 := ⟨hr.2, hVb⟩
  obtain ⟨C, hC, hsub⟩ := flLeafBelow hH (Quot.mk (pcRel H) v)
  obtain ⟨c, hc⟩ := flRep C
  have hneC : C ≠ Quot.mk (pcRel H) a := by
    intro he
    have haV : a.1 ≤ v.1 ∧ a.2.1 ⊆ v.2.1 := by
      by_cases h : Quot.mk (pcRel H) a = Quot.mk (pcRel H) v
      · rcases (flMkEq hH).mp h with h' | h'
        · exact ⟨h'.1, h'.2.1⟩
        · have he := flSame (le_antisymm hr.1 h'.1) (flBelowCommon ⟨h'.1, h'.2.1⟩ (flBelowRefl v))
          rw [he]
          exact flBelowRefl v
      · exact (flUSubBelow hH (he ▸ hsub) h rfl).1
    exact hVd (flOverlap hV (hd ▸ d.2.2) (flBelowCommon haV had))
  refine ⟨C, hC, hneC, ?_⟩
  by_cases h : C = Quot.mk (pcRel H) v
  · exact ⟨v, h.symm, hvb⟩
  · exact ⟨c, hc, flBelowTrans (flUSubBelow hH hsub h hc).1 hvb⟩

private theorem flAtRep {H : ℝ → Clustering X} (hH : Monotone H) {C : PC H} {a : Cl H}
    (ha : Quot.mk (pcRel H) a = C) : C.atLevel a.1 = a.2.1 := by
  ext x
  constructor
  · rintro ⟨b, hb, ht, hx⟩
    have hba : b = a := by
      apply flSame ht
      rcases (flMkEq hH).mp (hb.trans ha.symm) with h | h
      · exact flBelowCommon (flBelowRefl b) ⟨h.1, h.2.1⟩
      · exact flBelowCommon ⟨h.1, h.2.1⟩ (flBelowRefl a)
    exact hba ▸ hx
  · exact fun hx => ⟨a, ha, rfl, hx⟩

private theorem flComapLe {Z : Type} {A : Clustering X} {B : Clustering Y} {f : Z → X}
    {g : Z → Y} (h : ∀ C ∈ A.clusters, ∃ D ∈ B.clusters, f ⁻¹' C ⊆ g ⁻¹' D) :
    A.comap f ≤ B.comap g := by
  rintro _ ⟨C, hC, rfl, hne⟩
  obtain ⟨D, hD, hCD⟩ := h C hC
  exact ⟨g ⁻¹' D, ⟨D, hD, rfl, hne.mono hCD⟩, hCD⟩

private theorem flRestrictedShift {Z : Type} {H : ℝ → Clustering X} {E : ℝ → Clustering Y}
    (hH : Monotone H) (hE : Monotone E) [Finite (PC H)]
    {f : Z → X} {g : Z → Y} (hf : Function.Surjective f)
    {ε : ℝ} {F : Cl H → Cl E} (hF : ∀ a, (F a).1 = a.1 + ε ∧ f ⁻¹' a.2.1 ⊆ g ⁻¹' (F a).2.1)
    (M : leaves H → leaves E) (hM : Function.Injective M)
    (hm : ∀ (C : leaves H) (a : Cl H), Quot.mk (pcRel H) a = C.1 →
      (M C).1.U ⊆ PC.U (Quot.mk (pcRel E) (F a)))
    (C : leaves H) (r : ℝ) :
    (C.1.toPersistent.toHC r).comap f ≤ ((M C).1.toPersistent.toHC (r + ε)).comap g := by
  let D := (M C).1
  apply flComapLe
  intro A hA
  change A ∈ (extend C.1.life (fun r => single (C.1.atLevel r)) r).clusters at hA
  change ∃ B ∈ (extend D.life (fun r => single (D.atLevel r)) (r + ε)).clusters,
    f ⁻¹' A ⊆ g ⁻¹' B
  by_cases hr : r ∈ C.1.life
  · simp only [extend, ite_eq_left hr] at hA
    have hAA : A = C.1.atLevel r := hA.1
    obtain ⟨a, ha, ht⟩ := flLife.mp hr
    rw [← ht, flAtRep hH ha] at hAA
    have hFt : (F a).1 = r + ε := by rw [(hF a).1, ht]
    by_cases he : D = Quot.mk (pcRel E) (F a)
    · have hD : r + ε ∈ D.life := flLife.mpr ⟨F a, he.symm, hFt⟩
      simp only [extend, ite_eq_left hD]
      have hB : D.atLevel (r + ε) = (F a).2.1 := by
        rw [← hFt, flAtRep hE he.symm]
      refine ⟨(F a).2.1, ⟨hB.symm, (E (F a).1).nonempty _ (F a).2.2⟩, ?_⟩
      rw [hAA]
      exact (hF a).2
    · obtain ⟨d, hd⟩ := flRep D
      have hlt := (flUSubBelow hE (hm C a ha) he hd).2
      have hD : ∃ t ∈ D.life, t < r + ε := ⟨d.1, flLife.mpr ⟨d, hd, rfl⟩, hFt ▸ hlt⟩
      have hnot : r + ε ∉ D.life := by
        intro h
        obtain ⟨b, hb, hbt⟩ := flLife.mp h
        exact (lt_irrefl (r + ε)) (by simpa [hbt, hFt] using (flUSubBelow hE (hm C a ha) he hb).2)
      simp only [extend, ite_eq_right hnot, ite_eq_left hD]
      have hne : (univ : Set Y).Nonempty := (E (F a).1).nonempty _ (F a).2.2 |>.mono (subset_univ _)
      exact ⟨univ, ⟨rfl, hne⟩, subset_univ _⟩
  · rw [extend, ite_eq_right hr] at hA
    by_cases hp : ∃ s ∈ C.1.life, s < r
    · obtain ⟨s, hs, hsr⟩ := hp
      obtain ⟨a, ha, hts⟩ := flLife.mp hs
      obtain ⟨b, hb, hab⟩ := flUp hH (hts.trans_le hsr.le)
      have hb' : Quot.mk (pcRel H) b ≠ C.1 := fun h => hr (flLife.mpr ⟨b, h, hb⟩)
      have hFt : (F b).1 = r + ε := by rw [(hF b).1, hb]
      have hDF : D.U ⊆ PC.U (Quot.mk (pcRel E) (F b)) :=
        (hm C a ha).trans (flUProp hE (flShiftBelow hE hf hF hab))
      have hDa : ∃ t ∈ D.life, t < r + ε := by
        by_cases he : D = Quot.mk (pcRel E) (F a)
        · exact ⟨(F a).1, flLife.mpr ⟨F a, he.symm, rfl⟩,
            by rw [(hF a).1, hts]; linarith⟩
        · obtain ⟨d, hd⟩ := flRep D
          have hlt := (flUSubBelow hE (hm C a ha) he hd).2
          exact ⟨d.1, flLife.mpr ⟨d, hd, rfl⟩, by rw [(hF a).1, hts] at hlt; linarith⟩
      have hnot : r + ε ∉ D.life := by
        intro hl
        obtain ⟨d, hd, htd⟩ := flLife.mp hl
        have he : D = Quot.mk (pcRel E) (F b) := by
          by_contra hne
          have hh := (flUSubBelow hE hDF hne hd).2
          rw [htd, hFt] at hh
          exact (lt_irrefl _) hh
        obtain ⟨C', hC', hne, c, hc, hcb⟩ := flAnotherLeaf hH hab (fun h => hb' (h.symm.trans ha))
        let C₀ : leaves H := ⟨C', hC'⟩
        have hsub : (M C₀).1.U ⊆ D.U := by
          rw [he]
          exact (hm C₀ c hc).trans (flUProp hE (flShiftBelow hE hf hF hcb))
        have hh := hM (Subtype.ext ((M C).2 _ hsub))
        exact hne ((congrArg Subtype.val hh).trans ha.symm)
      simp only [extend, ite_eq_right hnot, ite_eq_left hDa]
      have hne : (univ : Set Y).Nonempty := (E (F b).1).nonempty _ (F b).2.2 |>.mono (subset_univ _)
      exact ⟨univ, ⟨rfl, hne⟩, subset_univ _⟩
    · simp [hp, Clustering.bot] at hA

private theorem flMatchMap {Z : Type} {H : ℝ → Clustering X} {E : ℝ → Clustering Y}
    (hH : Monotone H) (hE : Monotone E) [Finite (PC H)] [Finite (PC E)]
    {f : Z → X} {g : Z → Y} (hf : Function.Surjective f) (hg : Function.Surjective g)
    {ε : ℝ} (hε : 0 ≤ ε) {F : Cl H → Cl E} {G : Cl E → Cl H}
    (hF : ∀ a, (F a).1 = a.1 + ε ∧ f ⁻¹' a.2.1 ⊆ g ⁻¹' (F a).2.1)
    (hG : ∀ b, (G b).1 = b.1 + ε ∧ g ⁻¹' b.2.1 ⊆ f ⁻¹' (G b).2.1)
    (hlH : ∀ C ∈ leaves H, ENNReal.ofReal (2 * ε) < intervalLength C.life)
    (hlE : ∀ D ∈ leaves E, ENNReal.ofReal (2 * ε) < intervalLength D.life) :
    ∃ M : leaves H → leaves E, ∀ C : leaves H,
      ∃ a a₂ : Cl H, (Quot.mk (pcRel H) a = C.1 ∧ ∀ a' : Cl H, Quot.mk (pcRel H) a' = C.1 →
        PC.U (Quot.mk (pcRel E) (F a)) ⊆ PC.U (Quot.mk (pcRel E) (F a'))) ∧
        Quot.mk (pcRel H) a₂ = C.1 ∧ a₂.1 = a.1 + 2 * ε ∧ (M C).1 = Quot.mk (pcRel E) (F a) := by
  have h (C : leaves H) : ∃ (D : leaves E) (a a₂ : Cl H),
      (Quot.mk (pcRel H) a = C.1 ∧ ∀ a' : Cl H, Quot.mk (pcRel H) a' = C.1 →
        PC.U (Quot.mk (pcRel E) (F a)) ⊆ PC.U (Quot.mk (pcRel E) (F a'))) ∧
      Quot.mk (pcRel H) a₂ = C.1 ∧ a₂.1 = a.1 + 2 * ε ∧ D.1 = Quot.mk (pcRel E) (F a) := by
    obtain ⟨a, a₂, ha, ha₂, ht⟩ := flEarlyRep hH hE hf hε hF (hlH C.1 C.2)
    exact ⟨⟨_, flMatchOne hH hE hf hg hε hF hG hlE C.2 ha ha₂ ht⟩, a, a₂, ha, ha₂, ht, rfl⟩
  exact ⟨fun C => (h C).choose, fun C => (h C).choose_spec⟩

/-- Lemma 124. If all leaves are longer than `2ε`, an `ε`-interleaving with respect to `R`
matches the leaves, with `ε`-interleaved matched leaves. -/
theorem lemma124 (H : ℝ → Clustering X) (E : ℝ → Clustering Y) (hH : Monotone H)
    (hE : Monotone E) (hHf : IsFiniteHC H) (hEf : IsFiniteHC E) (R : Set (X × Y))
    (hR : IsCorr R) (ε : ℝ) (hε : 0 ≤ ε) (hI : InterleavedWrt H E R ε)
    (hlH : ∀ C ∈ leaves H, ENNReal.ofReal (2 * ε) < intervalLength C.life)
    (hlE : ∀ D ∈ leaves E, ENNReal.ofReal (2 * ε) < intervalLength D.life) :
    ∃ m : leaves H ≃ leaves E, ∀ C,
      InterleavedWrt C.1.toPersistent.toHC (m C).1.toPersistent.toHC R ε := by
  let : Finite (PC H) := hHf
  let : Finite (PC E) := hEf
  let f : R → X := fun p => p.1.1
  let g : R → Y := fun p => p.1.2
  have hf : Function.Surjective f := fun x => by
    obtain ⟨y, hy⟩ := hR.1 x
    exact ⟨⟨(x, y), hy⟩, rfl⟩
  have hg : Function.Surjective g := fun y => by
    obtain ⟨x, hx⟩ := hR.2 y
    exact ⟨⟨(x, y), hx⟩, rfl⟩
  obtain ⟨F, hF⟩ := flShift hf ε (fun r => (hI r).1)
  obtain ⟨G, hG⟩ := flShift hg ε (fun r => (hI r).2)
  obtain ⟨M, hM⟩ := flMatchMap hH hE hf hg hε hF hG hlH hlE
  obtain ⟨N, hN⟩ := flMatchMap hE hH hg hf hε hG hF hlE hlH
  have hMF (C : leaves H) (a : Cl H) (ha : Quot.mk (pcRel H) a = C.1) :
      (M C).1.U ⊆ PC.U (Quot.mk (pcRel E) (F a)) := by
    obtain ⟨a₀, _, ha₀, _, _, he⟩ := hM C
    rw [he]
    exact ha₀.2 a ha
  have hNG (D : leaves E) (b : Cl E) (hb : Quot.mk (pcRel E) b = D.1) :
      (N D).1.U ⊆ PC.U (Quot.mk (pcRel H) (G b)) := by
    obtain ⟨b₀, _, hb₀, _, _, he⟩ := hN D
    rw [he]
    exact hb₀.2 b hb
  have hNM : Function.LeftInverse N M := by
    intro C
    obtain ⟨a, a₂, ha, ha₂, ht, he⟩ := hM C
    apply Subtype.ext
    apply C.2
    simpa [flRoundClass hH hf hε hF hG (ha.1.trans ha₂.symm) ht, ha₂] using hNG (M C) (F a) he.symm
  have hMN : Function.LeftInverse M N := by
    intro D
    obtain ⟨b, b₂, hb, hb₂, ht, he⟩ := hN D
    apply Subtype.ext
    apply D.2
    simpa [flRoundClass hE hg hε hG hF (hb.1.trans hb₂.symm) ht, hb₂] using hMF (N D) (G b) he.symm
  let m : leaves H ≃ leaves E := ⟨M, N, hNM, hMN⟩
  refine ⟨m, fun C r => ⟨flRestrictedShift hH hE hf hF M hNM.injective hMF C r, ?_⟩⟩
  change ((M C).1.toPersistent.toHC r).comap g ≤ (C.1.toPersistent.toHC (r + ε)).comap f
  simpa only [hNM C] using flRestrictedShift hE hH hg hG N hMN.injective hNG (M C) r

/-- Lemma 126. For `τ` in the `n`-th gap, every leaf of `H_{≥τ}` has length at least
`Pr(H)(n - 1) - τ`. -/
theorem lemma126 (H : ℝ → Clustering X) (hH : Monotone H) (hHf : IsEssFinite H) (n : ℕ)
    (hn : 1 ≤ n) (τ : ℝ≥0∞) (hτ : pr H n < τ ∧ τ < pr H (n - 1)) :
    ∀ C ∈ leaves (prune H τ), pr H (n - 1) - τ ≤ intervalLength C.life := by
  sorry

end P2005_09048

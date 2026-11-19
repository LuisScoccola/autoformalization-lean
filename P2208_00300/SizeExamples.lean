import P2208_00300.SizeBounds

open CategoryTheory CategoryTheory.Limits P2112_11901
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2208_00300

variable {k : Type} [Field k]

def planar (x y : ℝ) : Grade 2 := fun i => if i = 0 then x else y

def ascendingAntichain {m : ℕ} (a : Fin m → Grade 2) : Prop :=
  StrictMono (fun i => a i 0) ∧ StrictAnti (fun i => a i 1)

noncomputable def joinGrade {n : ℕ} (a b : Grade n) : Grade n := fun i => max (a i) (b i)

def generatedPlanarUpset {m : ℕ} (g : Fin m → Grade 2) : PM 2 k :=
  (upsetSupport {x | ∃ i, g i ≤ x} (fun _ _ hab ⟨i, hi⟩ => ⟨i, hi.trans hab⟩)).module k

def antichainBandSupport {m ℓ : ℕ} (g : Fin m → Grade 2) (c : Fin ℓ → Grade 2) : ConvexSupport (Grade 2) :=
  ⟨{x | (∃ i, g i ≤ x) ∧ ∃ j, ∀ d, x d < c j d}, by
    rintro a b d ⟨⟨i, hi⟩, _⟩ ⟨_, j, hj⟩ hab hbd
    exact ⟨⟨i, hi.trans hab⟩, j, fun p => (hbd p).trans_lt (hj p)⟩⟩

def antichainBand {m ℓ : ℕ} (g : Fin m → Grade 2) (c : Fin ℓ → Grade 2) : PM 2 k :=
  (antichainBandSupport g c).module k

/-- Lemma 5.25, p. 23. The minimal ordinary presentation of a two-parameter upset
uses the minimal births and the joins of consecutive births. -/
theorem lemma5_25 {m : ℕ} (hm : 1 ≤ m) (g : Fin m → Grade 2) (hg : ascendingAntichain g) :
    FinitelyPresented (generatedPlanarUpset (k := k) g) ∧
      bettiBarcode (generatedPlanarUpset (k := k) g) = ⟨barcode g,
        barcode fun i : Fin (m - 1) => joinGrade (g ⟨i.val, by omega⟩) (g ⟨i.val + 1, by omega⟩)⟩ ∧
      ordinarySize (generatedPlanarUpset (k := k) g) = 2 * m - 1 ∧
      ∃ (R : P2410_22242.Resolution (generatedPlanarUpset (k := k) g))
        (hR : FreeLengthAtMost R 1), MinimalResolution R ∧
        layerBarcode R 0 (hR.1 0 |>.1 0 (by decide)) = barcode g ∧
        layerBarcode R 1 (hR.1 1 |>.1 1 le_rfl) =
          barcode (fun i : Fin (m - 1) => joinGrade (g ⟨i.val, by omega⟩) (g ⟨i.val + 1, by omega⟩)) := by
  sorry

def closedUnitSquare : ConvexSupport (Grade 2) where
  set := Set.Icc 0 (fun _ => 1)
  convex := fun _ _ _ ha hc hab hbc => ⟨ha.1.trans hab, hbc.trans hc.2⟩

/-- Lemma 5.26, p. 23. The closed unit square is not finitely presented.
Results used: every finite presentation is controlled by a finite coordinate grid. -/
theorem lemma5_26_closed_counterexample : ¬ FinitelyPresented (closedUnitSquare.module k) := by
  sorry

/-- Lemma 5.26, p. 23. **Gap (error).** Use a right-open upper boundary.
A closed death boundary need not give a finitely presented module. -/
theorem lemma5_26 {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ)
    (g : Fin m → Grade 2) (c : Fin ℓ → Grade 2) (hg : ascendingAntichain g) (hc : ascendingAntichain c)
    (hsep : ∀ i j d, g i d < c j d) :
    ∃ h : FinitelyPresented (antichainBand (k := k) g c),
      ordinarySize (antichainBand (k := k) g c) ≤ 2 * (m + ℓ) ∧ m * ℓ ≤ rectangleSize h := by
  sorry

/-- Proposition 5.28 and Result E, pp. 5 and 24. A family gives quadratic growth
relative to the ordinary Betti count. The factor of three comes from Lemma 5.27 in dimension two. -/
theorem proposition5_28_lower (k : Type) [Field k] :
    ∃ (M : ℕ → PM 2 k) (hM : ∀ j, FinitelyPresented (M j)),
      (∀ j, ordinarySize (M j) ≤ 4 * j ∧ j ^ 2 ≤ 3 * rankSize (hM j) ∧
        ordinarySize (M j) ^ 2 ≤ 48 * rankSize (hM j)) ∧
      ∀ b, ∃ j, b < ordinarySize (M j) := by
  sorry

def staircaseSupport (s : ℕ) : ConvexSupport (Grade 2) :=
  ⟨{x | 0 ≤ x ∧ ∃ j : Fin s, x 0 < (j.val + 1 : ℕ) ∧ x 1 < (s - j.val : ℕ)}, by
    rintro a b c ⟨ha, _⟩ ⟨_, j, hj₀, hj₁⟩ hab hbc
    exact ⟨ha.trans hab, j, (hbc 0).trans_lt hj₀, (hbc 1).trans_lt hj₁⟩⟩

def staircase (k : Type) [Field k] (s : ℕ) : PM 2 k := (staircaseSupport s).module k

private def staircaseHook (x y : ℕ) (h : 0 < x + y) : GradeInterval 2 :=
  (show Hook (Grade 2) from ⟨0, ↑(planar x y), WithTop.coe_lt_coe.mpr (lt_of_le_not_ge
    (fun i => by
      change (0 : ℝ) ≤ planar x y i
      fin_cases i <;> simp [planar]) (fun hc => by
      have hx := hc 0
      have hy := hc 1
      change ((x : ℝ) ≤ 0) at hx
      change ((y : ℝ) ≤ 0) at hy
      have hx' : x = 0 := by exact_mod_cast (le_antisymm hx (Nat.cast_nonneg x))
      have hy' : y = 0 := by exact_mod_cast (le_antisymm hy (Nat.cast_nonneg y))
      omega))⟩).interval

/-- Example 2.8, pp. 10–11. **Gap (proof gap).** The printed cases on one
coordinate do not establish hook lifting. Choose a minimal complement grade below the death. -/
theorem example2_8 : ∃ h : FinitelyPresented (staircase k 2),
    (rankExactBarcode h).positive = {staircaseHook 0 2 (by decide), staircaseHook 1 1 (by decide),
      staircaseHook 2 0 (by decide)} ∧
    (rankExactBarcode h).negative = {staircaseHook 2 1 (by decide), staircaseHook 1 2 (by decide)} := by
  sorry

/-- Example 5.29, p. 24. The staircase has the stated ordinary and rank Betti sizes. -/
theorem example5_29 (s : ℕ) (hs : 2 ≤ s) :
    ∃ h : FinitelyPresented (staircase k s), ordinarySize (staircase k s) = 2 * s + 2 ∧
      rankSize h = 2 * s + 1 := by
  sorry

end P2208_00300

import P2010_05378.Basic

/-!
# Rectification of interleavings: Sections 3.2 and 3.3

Statements of Lanari and Scoccola, arXiv 2010.05378, Sections 3.2 and 3.3, for `S = Top`.

Definition 3.6, Proposition 3.7, Lemma 3.8, Corollary 3.9 and Proposition 3.10 are not stated.
They need Toda brackets and the pointed homotopy category, which Mathlib does not have.
Proposition 3.12 is stated, and its proof uses them.
Remark 3.13 states open questions and has no statement.
-/

open CategoryTheory Limits

noncomputable section

namespace P2010_05378

universe u

private theorem gridInterleaved {P Q : Type} [AddCommGroup P] [PartialOrder P]
    [IsOrderedAddMonoid P] [AddCommGroup Q] [PartialOrder Q] [IsOrderedAddMonoid Q]
    {C : Type u} [Category.{0} C] {X Y : Q ⥤ C} {r : P} {d : Q} (F : P ⥤ Q)
    (s : Q → P) (ms : Monotone s) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (lo : ∀ n, n ≤ F.obj (s n)) (hi : ∀ n, F.obj (s n + r) ≤ n + d)
    (t : Q → P) (ht₁ : ∀ n, s n + r ≤ t n) (ht₂ : ∀ n, s (n + d) ≤ t n)
    (ht₃ : ∀ n, F.obj (t n + r) ≤ n + d + d)
    (h : Interleaved (F ⋙ X) (F ⋙ Y) r r) : Interleaved X Y d d := by
  obtain ⟨I⟩ := h
  let point {A B : Q ⥤ C} (f : F ⋙ A ⟶ shift r (F ⋙ B)) (a : P) :
      A.obj (F.obj a) ⟶ B.obj (F.obj (a + r)) := f.app a
  have natural {A B : Q ⥤ C} (f : F ⋙ A ⟶ shift r (F ⋙ B)) {a b : P} (hab : a ≤ b) :
      A.map (F.map (homOfLE hab)) ≫ point f b =
        point f a ≫ B.map (F.map (homOfLE (add_le_add_left hab r))) :=
    f.naturality (homOfLE hab)
  let lift {A B : Q ⥤ C} (f : F ⋙ A ⟶ shift r (F ⋙ B)) : A ⟶ shift d B := by
    refine { app := fun n => A.map (homOfLE (lo n)) ≫ point f (s n) ≫ B.map (homOfLE (hi n)),
             naturality := ?_ }
    intro a b k
    let m := F.map (homOfLE (ms (leOfHom k)))
    let m' := F.map (homOfLE (add_le_add_left (ms (leOfHom k)) r))
    change A.map k ≫ (A.map (homOfLE (lo b)) ≫ point f (s b) ≫ B.map (homOfLE (hi b))) =
      (A.map (homOfLE (lo a)) ≫ point f (s a) ≫ B.map (homOfLE (hi a))) ≫
        B.map (homOfLE (add_le_add_left (leOfHom k) d))
    calc
      _ = A.map (homOfLE (lo a)) ≫ (A.map m ≫ point f (s b)) ≫ B.map (homOfLE (hi b)) := by
        simp only [Category.assoc, ← Functor.map_comp_assoc]
        rfl
      _ = A.map (homOfLE (lo a)) ≫ (point f (s a) ≫ B.map m') ≫ B.map (homOfLE (hi b)) :=
        congrArg (fun x => A.map (homOfLE (lo a)) ≫ x ≫ B.map (homOfLE (hi b)))
          (natural f (ms (leOfHom k)))
      _ = _ := by
        simp only [Category.assoc, ← Functor.map_comp]
        rfl
  have trip {A B : Q ⥤ C} (f : F ⋙ A ⟶ shift r (F ⋙ B)) (g : F ⋙ B ⟶ shift r (F ⋙ A))
      (hfg : f ≫ (shiftFunctor r).map g = shiftUnit₂ hr hr (F ⋙ A)) (n : Q) :
      (lift f).app n ≫ (lift g).app (n + d) = A.map (homOfLE (le_add_add hd hd)) := by
    let a := s n
    let b := s (n + d)
    let w := t n
    let p := F.map (homOfLE (ht₁ n))
    let q := F.map (homOfLE (ht₂ n))
    let p' := F.map (homOfLE (add_le_add_left (ht₁ n) r))
    let q' := F.map (homOfLE (add_le_add_left (ht₂ n) r))
    let j := homOfLE (ht₃ n)
    let k := F.map (homOfLE (le_add_add (r := a) hr hr))
    have h₁ : B.map p ≫ point g w = point g (a + r) ≫ A.map p' := natural g (ht₁ n)
    have h₂ : B.map q ≫ point g w = point g b ≫ A.map q' := natural g (ht₂ n)
    have h₃ : point f a ≫ point g (a + r) = A.map k := NatTrans.congr_app hfg a
    change (A.map (homOfLE (lo n)) ≫ point f a ≫ B.map (homOfLE (hi n))) ≫
      (B.map (homOfLE (lo (n + d))) ≫ point g b ≫
        A.map (homOfLE (hi (n + d)))) = _
    calc
      _ = A.map (homOfLE (lo n)) ≫ point f a ≫ B.map (homOfLE (hi n)) ≫
          B.map (homOfLE (lo (n + d))) ≫ ((point g b ≫ A.map q') ≫ A.map j) := by
        simp only [Category.assoc, ← Functor.map_comp]
        rfl
      _ = A.map (homOfLE (lo n)) ≫ point f a ≫ B.map (homOfLE (hi n)) ≫
          B.map (homOfLE (lo (n + d))) ≫ ((B.map q ≫ point g w) ≫ A.map j) := by rw [h₂]
      _ = A.map (homOfLE (lo n)) ≫ point f a ≫ ((B.map p ≫ point g w) ≫ A.map j) := by
        simp only [Category.assoc, ← Functor.map_comp_assoc]
        rfl
      _ = A.map (homOfLE (lo n)) ≫ (point f a ≫ point g (a + r)) ≫ A.map p' ≫ A.map j := by
        rw [h₁]
        simp only [Category.assoc]
      _ = _ := by
        rw [h₃]
        simp only [← Functor.map_comp]
        rfl
  refine ⟨⟨hd, hd, lift I.f, lift I.g, ?_, ?_⟩⟩
  · ext n
    exact trip I.f I.g I.gf n
  · ext n
    exact trip I.g I.f I.fg n

/-- Lemma 3.11. Let `X, Y ∈ C^ℤ`. If `i_* X, i_* Y ∈ C^ℝ` are `r`-interleaved for some
`0 ≤ r < 3/2`, then `X` and `Y` are `1`-interleaved. -/
theorem lemma3_11 {C : Type u} [Category.{0} C] (X Y : ℤ ⥤ C) {r : ℝ} (hr₀ : 0 ≤ r)
    (hr : r < 3 / 2) (h : Interleaved (floorF ⋙ X) (floorF ⋙ Y) r r) :
    Interleaved X Y (1 : ℤ) (1 : ℤ) := by
  refine gridInterleaved floorF (fun n : ℤ => (n : ℝ)) Int.cast_mono hr₀ (by decide)
    ?_ ?_ (fun n => max ((n : ℝ) + r) (↑(n + 1 : ℤ) : ℝ))
    (fun _ => le_max_left _ _) (fun _ => le_max_right _ _) ?_ h
  · intro n
    change n ≤ ⌊(n : ℝ)⌋
    simp
  · intro n
    change ⌊(n : ℝ) + r⌋ ≤ n + 1
    apply Int.floor_le_iff.mpr
    push_cast
    linarith
  · intro n
    change ⌊max ((n : ℝ) + r) (↑(n + 1 : ℤ) : ℝ) + r⌋ ≤ n + 1 + 1
    apply Int.floor_le_iff.mpr
    rw [← max_add_add_right, max_lt_iff]
    push_cast
    constructor <;> linarith

/-- Proposition 3.12. Let `M = Top`. If `d_HI ≤ c d_HC`, then `c ≥ 3/2`. The proof uses the
Toda bracket of `S⁴ → S⁴ → S³ → S³` (degree 2, suspended Hopf map, degree 2). -/
theorem proposition3_12 (c : ℝ)
    (h : ∀ X Y : ℝ ⥤ TopCat.{0}, dHI topW X Y ≤ ENNReal.ofReal c * dHC topW X Y) :
    3 / 2 ≤ c := by
  sorry

/-- The poset `sq = {0, 1}²`, as a type synonym so that functors out of it use the poset
category. -/
def Sq : Type := Fin 2 × Fin 2

instance : PartialOrder Sq := inferInstanceAs (PartialOrder (Fin 2 × Fin 2))

/-- Lemma 3.15. There exist `A, B : sq → Top` with `hA ≅ hB` in `Ho(Top)^sq` and `A ≄ B`. -/
theorem lemma3_15 :
    ∃ A B : Sq ⥤ TopCat.{0}, Nonempty (A ⋙ topW.Q ≅ B ⋙ topW.Q) ∧
      ¬ WeaklyEquivalent topW A B := by
  sorry

/-- Proposition 3.14. If `m = 2`, there is no constant `c > 0` such that for all `δ > 0` in
`ℝ²`, `δ`-homotopy commutative interleaved `X, Y ∈ Top^{ℝ²}` are `cδ`-homotopy interleaved. -/
theorem proposition3_14 :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ δ : Rm 2, (∀ i, 0 < δ i) → ∀ X Y : Rm 2 ⥤ TopCat.{0},
      HomotopyCommutativeInterleaved topW X Y δ δ →
        HomotopyInterleaved topW X Y (c • δ) (c • δ) := by
  sorry

end P2010_05378

import P2506_01828.LadderCertificate.WidthFour.Masks

open CategoryTheory CategoryTheory.Limits P2208_00300 P2410_22242 P2506_01828

noncomputable section

namespace P2506_01828.LadderCertificate.WidthFour

variable {k : Type} [Field k]

local instance complexFiniteBiproducts : HasFiniteBiproducts (PMod Grade k) := HasFiniteBiproducts.of_hasFiniteProducts

def integralIndicator (m : ℕ) (c : ℤ) (x : Grade) : ℤ := if hasGrade m x then c else 0

def IntegralCell (s t m : ℕ) (c : ℤ) : Prop :=
  (∀ a : Grade, ¬ (hasGrade s a ∧ hasGrade t a) → integralIndicator m c a = 0) ∧
  (∀ a b : Grade, a ≤ b → hasGrade s a → hasGrade t b → integralIndicator m c a = integralIndicator m c b)

instance (s t m : ℕ) (c : ℤ) : Decidable (IntegralCell s t m c) :=
  inferInstanceAs (Decidable ((∀ a : Grade, ¬ (hasGrade s a ∧ hasGrade t a) → integralIndicator m c a = 0) ∧
    (∀ a b : Grade, a ≤ b → hasGrade s a → hasGrade t b → integralIndicator m c a = integralIndicator m c b)))

def cell (s t m : ℕ) (c : ℤ) (hs : ConvexMask s) (ht : ConvexMask t)
    (h : IntegralCell s t m c) : (maskSupport s hs).module k ⟶ (maskSupport t ht).module k :=
  coordinateMap _ _ (fun a => (integralIndicator m c a : k))
    ⟨fun a ha => by simp [h.1 a ha],
      fun a b hab ha hb => congrArg (fun z : ℤ => (z : k)) (h.2 a b hab ha hb)⟩

theorem coordinate_cell (s t m : ℕ) (c : ℤ) (hs : ConvexMask s) (ht : ConvexMask t)
    (h : IntegralCell s t m c) :
    coordinate (maskSupport s hs) (maskSupport t ht) (cell (k := k) s t m c hs ht h) =
      fun a => (integralIndicator m c a : k) := coordinate_coordinateMap _ _ _ _

theorem mono_of_app_linear_injective {P : Type} [PartialOrder P] (S T : ConvexSupport P)
    (f : S.module k ⟶ T.module k) (h : ∀ a, Function.Injective (appLinear S T f a)) : Mono f := by
  constructor
  intro Z x y he
  apply NatTrans.ext
  funext a
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact h a (congrArg (fun g : Z ⟶ T.module k => (g.app a).hom z) he)

theorem mono_cell_of_source_mask (s t : ℕ) (c : ℤ) (hs : ConvexMask s) (ht : ConvexMask t)
    (h : IntegralCell s t s c) (hc : (c : k) ≠ 0) : Mono (cell (k := k) s t s c hs ht h) := by
  let S := maskSupport s hs
  let T := maskSupport t ht
  let f : S.module k ⟶ T.module k := cell s t s c hs ht h
  have app_inj (a : Grade) : Function.Injective (appLinear S T f a) := by
    intro x y hxy
    apply Subtype.ext
    by_cases ha : hasGrade s a
    · have hcoeff : coordinate S T f a = (c : k) := by
        change coordinate (maskSupport s hs) (maskSupport t ht) (cell s t s c hs ht h) a = _
        simp only [coordinate_cell, integralIndicator, ite_eq_left ha]
      apply mul_left_cancel₀ hc
      calc
        (c : k) * x.val = (appLinear S T f a x).val := by rw [coordinate_app, hcoeff]
        _ = (appLinear S T f a y).val := congrArg Subtype.val hxy
        _ = (c : k) * y.val := by rw [coordinate_app, hcoeff]
    · exact (S.value_coe_eq_zero ha x).trans (S.value_coe_eq_zero ha y).symm
  exact mono_of_app_linear_injective S T f app_inj


def s38 : Spread Grade := maskSpread 38 (by decide) (by decide)

def s46 : Spread Grade := maskSpread 46 (by decide) (by decide)

def s54 : Spread Grade := maskSpread 54 (by decide) (by decide)

def s62 : Spread Grade := maskSpread 62 (by decide) (by decide)

def s100 : Spread Grade := maskSpread 100 (by decide) (by decide)

def s102 : Spread Grade := maskSpread 102 (by decide) (by decide)

def s108 : Spread Grade := maskSpread 108 (by decide) (by decide)

def s110 : Spread Grade := maskSpread 110 (by decide) (by decide)

def s116 : Spread Grade := maskSpread 116 (by decide) (by decide)

def s118 : Spread Grade := maskSpread 118 (by decide) (by decide)

def s124 : Spread Grade := maskSpread 124 (by decide) (by decide)

def s126 : Spread Grade := maskSpread 126 (by decide) (by decide)

def spreads0 : Fin 1 → Spread Grade := ![ s54 ]

def family0 (i : Fin 1) : PMod Grade k := (spreads0 i).module k

abbrev term0 : PMod Grade k := s54.module k

def spreads1 : Fin 3 → Spread Grade := ![ s118, s38, s62 ]

def family1 (i : Fin 3) : PMod Grade k := (spreads1 i).module k

abbrev term1 : PMod Grade k := ⨁ (family1 (k := k))

def spreads2 : Fin 4 → Spread Grade := ![ s102, s126, s46, s116 ]

def family2 (i : Fin 4) : PMod Grade k := (spreads2 i).module k

abbrev term2 : PMod Grade k := ⨁ (family2 (k := k))

def spreads3 : Fin 3 → Spread Grade := ![ s110, s100, s124 ]

def family3 (i : Fin 3) : PMod Grade k := (spreads3 i).module k

abbrev term3 : PMod Grade k := ⨁ (family3 (k := k))

def spreads4 : Fin 1 → Spread Grade := ![ s108 ]

def family4 (i : Fin 1) : PMod Grade k := (spreads4 i).module k

abbrev term4 : PMod Grade k := s108.module k

def cell1_0_0 : s118.module k ⟶ s54.module k :=
  cell 118 54 54 (1) (by decide) (by decide) (by decide)

abbrev column1_0 : s118.module k ⟶ term0 := cell1_0_0

def cell1_0_1 : s38.module k ⟶ s54.module k :=
  cell 38 54 38 (1) (by decide) (by decide) (by decide)

abbrev column1_1 : s38.module k ⟶ term0 := cell1_0_1

def cell1_0_2 : s62.module k ⟶ s54.module k :=
  cell 62 54 54 (1) (by decide) (by decide) (by decide)

abbrev column1_2 : s62.module k ⟶ term0 := cell1_0_2

def d1 : term1 (k := k) ⟶ term0 (k := k) := by
  apply biproduct.desc (f := family1 (k := k))
  intro i
  refine Fin.cases column1_0 ?_ i
  intro i
  refine Fin.cases column1_1 ?_ i
  intro i
  refine Fin.cases column1_2 ?_ i
  intro i
  exact Fin.elim0 i

def cell2_0_0 : s102.module k ⟶ s118.module k :=
  cell 102 118 102 (-1) (by decide) (by decide) (by decide)

def cell2_1_0 : s102.module k ⟶ s38.module k :=
  cell 102 38 38 (1) (by decide) (by decide) (by decide)

def cell2_2_0 : s102.module k ⟶ s62.module k :=
  cell 102 62 0 (0) (by decide) (by decide) (by decide)

def column2_0 : s102.module k ⟶ term1 := by
  apply biproduct.lift (f := family1 (k := k))
  intro i
  refine Fin.cases cell2_0_0 ?_ i
  intro i
  refine Fin.cases cell2_1_0 ?_ i
  intro i
  refine Fin.cases cell2_2_0 ?_ i
  intro i
  exact Fin.elim0 i

def cell2_0_1 : s126.module k ⟶ s118.module k :=
  cell 126 118 118 (-1) (by decide) (by decide) (by decide)

def cell2_1_1 : s126.module k ⟶ s38.module k :=
  cell 126 38 0 (0) (by decide) (by decide) (by decide)

def cell2_2_1 : s126.module k ⟶ s62.module k :=
  cell 126 62 62 (1) (by decide) (by decide) (by decide)

def column2_1 : s126.module k ⟶ term1 := by
  apply biproduct.lift (f := family1 (k := k))
  intro i
  refine Fin.cases cell2_0_1 ?_ i
  intro i
  refine Fin.cases cell2_1_1 ?_ i
  intro i
  refine Fin.cases cell2_2_1 ?_ i
  intro i
  exact Fin.elim0 i

def cell2_0_2 : s46.module k ⟶ s118.module k :=
  cell 46 118 0 (0) (by decide) (by decide) (by decide)

def cell2_1_2 : s46.module k ⟶ s38.module k :=
  cell 46 38 38 (-1) (by decide) (by decide) (by decide)

def cell2_2_2 : s46.module k ⟶ s62.module k :=
  cell 46 62 46 (1) (by decide) (by decide) (by decide)

def column2_2 : s46.module k ⟶ term1 := by
  apply biproduct.lift (f := family1 (k := k))
  intro i
  refine Fin.cases cell2_0_2 ?_ i
  intro i
  refine Fin.cases cell2_1_2 ?_ i
  intro i
  refine Fin.cases cell2_2_2 ?_ i
  intro i
  exact Fin.elim0 i

def cell2_0_3 : s116.module k ⟶ s118.module k :=
  cell 116 118 116 (-1) (by decide) (by decide) (by decide)

def cell2_1_3 : s116.module k ⟶ s38.module k :=
  cell 116 38 4 (1) (by decide) (by decide) (by decide)

def cell2_2_3 : s116.module k ⟶ s62.module k :=
  cell 116 62 48 (1) (by decide) (by decide) (by decide)

def column2_3 : s116.module k ⟶ term1 := by
  apply biproduct.lift (f := family1 (k := k))
  intro i
  refine Fin.cases cell2_0_3 ?_ i
  intro i
  refine Fin.cases cell2_1_3 ?_ i
  intro i
  refine Fin.cases cell2_2_3 ?_ i
  intro i
  exact Fin.elim0 i

def d2 : term2 (k := k) ⟶ term1 (k := k) := by
  apply biproduct.desc (f := family2 (k := k))
  intro i
  refine Fin.cases column2_0 ?_ i
  intro i
  refine Fin.cases column2_1 ?_ i
  intro i
  refine Fin.cases column2_2 ?_ i
  intro i
  refine Fin.cases column2_3 ?_ i
  intro i
  exact Fin.elim0 i

def cell3_0_0 : s110.module k ⟶ s102.module k :=
  cell 110 102 102 (1) (by decide) (by decide) (by decide)

def cell3_1_0 : s110.module k ⟶ s126.module k :=
  cell 110 126 110 (-1) (by decide) (by decide) (by decide)

def cell3_2_0 : s110.module k ⟶ s46.module k :=
  cell 110 46 46 (1) (by decide) (by decide) (by decide)

def cell3_3_0 : s110.module k ⟶ s116.module k :=
  cell 110 116 0 (0) (by decide) (by decide) (by decide)

def column3_0 : s110.module k ⟶ term2 := by
  apply biproduct.lift (f := family2 (k := k))
  intro i
  refine Fin.cases cell3_0_0 ?_ i
  intro i
  refine Fin.cases cell3_1_0 ?_ i
  intro i
  refine Fin.cases cell3_2_0 ?_ i
  intro i
  refine Fin.cases cell3_3_0 ?_ i
  intro i
  exact Fin.elim0 i

def cell3_0_1 : s100.module k ⟶ s102.module k :=
  cell 100 102 100 (-1) (by decide) (by decide) (by decide)

def cell3_1_1 : s100.module k ⟶ s126.module k :=
  cell 100 126 0 (0) (by decide) (by decide) (by decide)

def cell3_2_1 : s100.module k ⟶ s46.module k :=
  cell 100 46 32 (-1) (by decide) (by decide) (by decide)

def cell3_3_1 : s100.module k ⟶ s116.module k :=
  cell 100 116 100 (1) (by decide) (by decide) (by decide)

def column3_1 : s100.module k ⟶ term2 := by
  apply biproduct.lift (f := family2 (k := k))
  intro i
  refine Fin.cases cell3_0_1 ?_ i
  intro i
  refine Fin.cases cell3_1_1 ?_ i
  intro i
  refine Fin.cases cell3_2_1 ?_ i
  intro i
  refine Fin.cases cell3_3_1 ?_ i
  intro i
  exact Fin.elim0 i

def cell3_0_2 : s124.module k ⟶ s102.module k :=
  cell 124 102 0 (0) (by decide) (by decide) (by decide)

def cell3_1_2 : s124.module k ⟶ s126.module k :=
  cell 124 126 124 (-1) (by decide) (by decide) (by decide)

def cell3_2_2 : s124.module k ⟶ s46.module k :=
  cell 124 46 12 (1) (by decide) (by decide) (by decide)

def cell3_3_2 : s124.module k ⟶ s116.module k :=
  cell 124 116 116 (1) (by decide) (by decide) (by decide)

def column3_2 : s124.module k ⟶ term2 := by
  apply biproduct.lift (f := family2 (k := k))
  intro i
  refine Fin.cases cell3_0_2 ?_ i
  intro i
  refine Fin.cases cell3_1_2 ?_ i
  intro i
  refine Fin.cases cell3_2_2 ?_ i
  intro i
  refine Fin.cases cell3_3_2 ?_ i
  intro i
  exact Fin.elim0 i

def d3 : term3 (k := k) ⟶ term2 (k := k) := by
  apply biproduct.desc (f := family3 (k := k))
  intro i
  refine Fin.cases column3_0 ?_ i
  intro i
  refine Fin.cases column3_1 ?_ i
  intro i
  refine Fin.cases column3_2 ?_ i
  intro i
  exact Fin.elim0 i

def cell4_0_0 : s108.module k ⟶ s110.module k :=
  cell 108 110 108 (-1) (by decide) (by decide) (by decide)

def cell4_1_0 : s108.module k ⟶ s100.module k :=
  cell 108 100 100 (-1) (by decide) (by decide) (by decide)

def cell4_2_0 : s108.module k ⟶ s124.module k :=
  cell 108 124 108 (1) (by decide) (by decide) (by decide)

def column4_0 : s108.module k ⟶ term3 := by
  apply biproduct.lift (f := family3 (k := k))
  intro i
  refine Fin.cases cell4_0_0 ?_ i
  intro i
  refine Fin.cases cell4_1_0 ?_ i
  intro i
  refine Fin.cases cell4_2_0 ?_ i
  intro i
  exact Fin.elim0 i

abbrev d4 : term4 (k := k) ⟶ term3 (k := k) := column4_0 (k := k)

theorem lower_d4_nonsplit : ¬ ∃ r : term3 (k := k) ⟶ term4, d4 ≫ r = 𝟙 term4 :=
  widthFour_nonsplit d4

theorem lower_d4_mono : Mono (d4 (k := k)) := by
  have hπ : d4 ≫ biproduct.π (family3 (k := k)) 0 = cell4_0_0 (k := k) := by
    unfold d4 column4_0
    rw [biproduct.lift_π]
    rfl
  have hm : Mono (cell4_0_0 (k := k)) := mono_cell_of_source_mask 108 110 (-1) _ _ _ (by norm_num)
  let _ : Mono (d4 ≫ biproduct.π (family3 (k := k)) 0) := hπ.symm ▸ hm
  exact mono_of_mono d4 (biproduct.π (family3 (k := k)) 0)

end P2506_01828.LadderCertificate.WidthFour

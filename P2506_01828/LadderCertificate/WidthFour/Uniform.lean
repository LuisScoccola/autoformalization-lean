import P2506_01828.LadderCertificate.WidthFour.CellLaws

open CategoryTheory CategoryTheory.Limits P2208_00300 P2410_22242 P2506_01828

noncomputable section

namespace P2506_01828.LadderCertificate.WidthFour

variable {k : Type} [Field k]

local instance uniformFiniteBiproducts : HasFiniteBiproducts (PMod Grade k) := HasFiniteBiproducts.of_hasFiniteProducts

def singletonIso (W : Fin 1 → PMod Grade k) : (⨁ W) ≅ W 0 where
  hom := biproduct.π W 0
  inv := biproduct.ι W 0
  hom_inv_id := by
    apply biproduct.hom_ext
    intro i
    have e : i = 0 := Subsingleton.elim _ _
    subst i
    simp only [Category.assoc, biproduct.ι_π_self, Category.comp_id, Category.id_comp]
  inv_hom_id := biproduct.ι_π_self W 0

abbrev one0 : (⨁ (family0 (k := k))) ≅ term0 := singletonIso (family0 (k := k))
abbrev one4 : (⨁ (family4 (k := k))) ≅ term4 := singletonIso (family4 (k := k))

abbrev d1b : term1 (k := k) ⟶ ⨁ (family0 (k := k)) := d1 ≫ one0.inv
abbrev d4b : (⨁ (family4 (k := k))) ⟶ term3 (k := k) := one4.hom ≫ d4

theorem coord_d1b (j : Fin 3) (i : Fin 1) (x : Grade) :
    coordinate (support1 j) (support0 i)
      (biproduct.ι (family1 (k := k)) j ≫ d1b ≫ biproduct.π (family0 (k := k)) i) x =
      (intCoefficients1 j i x : k) := by
  have e : i = 0 := Subsingleton.elim _ _
  subst i
  have h : biproduct.ι (family1 (k := k)) j ≫ d1b ≫ biproduct.π (family0 (k := k)) 0 =
      biproduct.ι (family1 (k := k)) j ≫ d1 := by
    change biproduct.ι (family1 (k := k)) j ≫ (d1 ≫ one0.inv) ≫ one0.hom = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (congrArg (fun f => coordinate (support1 j) (support0 0) f x) h).trans (coord_d1 j x)

theorem coord_d4b (j : Fin 1) (i : Fin 3) (x : Grade) :
    coordinate (support4 j) (support3 i)
      (biproduct.ι (family4 (k := k)) j ≫ d4b ≫ biproduct.π (family3 (k := k)) i) x =
      (intCoefficients4 j i x : k) := by
  have e : j = 0 := Subsingleton.elim _ _
  subst j
  have h : biproduct.ι (family4 (k := k)) 0 ≫ d4b ≫ biproduct.π (family3 (k := k)) i =
      d4 ≫ biproduct.π (family3 (k := k)) i := by
    change one4.inv ≫ (one4.hom ≫ d4) ≫ biproduct.π (family3 (k := k)) i = _
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact (congrArg (fun f => coordinate (support4 0) (support3 i) f x) h).trans (coord_d4 i x)

theorem exact3_of_uniform (U : ConvexSupport Grade)
    (h : Function.Exact (fun x : U.module k ⟶ ⨁ (family4 (k := k)) => x ≫ d4b)
      (fun y : U.module k ⟶ term3 => y ≫ d3)) :
    Function.Exact (fun x : U.module k ⟶ term4 => x ≫ d4)
      (fun y : U.module k ⟶ term3 => y ≫ d3) := by
  intro y
  rw [h y]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f ≫ one4.hom, by simpa only [Category.assoc] using hf⟩
  · rintro ⟨f, hf⟩
    refine ⟨f ≫ one4.inv, ?_⟩
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using hf

theorem exact1_of_uniform (U : ConvexSupport Grade)
    (h : Function.Exact (fun x : U.module k ⟶ term2 => x ≫ d2)
      (fun y : U.module k ⟶ term1 => y ≫ d1b)) :
    Function.Exact (fun x : U.module k ⟶ term2 => x ≫ d2)
      (fun y : U.module k ⟶ term1 => y ≫ d1) := by
  intro y
  have hzero : y ≫ d1b = 0 ↔ y ≫ d1 = 0 := by
    constructor
    · intro hz
      apply (cancel_mono one0.inv).mp
      simpa only [zero_comp, Category.assoc] using hz
    · intro hz
      change y ≫ (d1 ≫ one0.inv) = 0
      rw [← Category.assoc, hz, zero_comp]
  exact hzero.symm.trans (h y)

theorem surj1_of_uniform (U : ConvexSupport Grade)
    (h : Function.Surjective (fun y : U.module k ⟶ term1 => y ≫ d1b)) :
    Function.Surjective (fun y : U.module k ⟶ term1 => y ≫ d1) := by
  intro y
  obtain ⟨f, hf⟩ := h (y ≫ one0.inv)
  exact ⟨f, (cancel_mono one0.inv).mp (by simpa only [Category.assoc] using hf)⟩

end P2506_01828.LadderCertificate.WidthFour

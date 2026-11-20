import P2506_01828.LadderCertificate.WidthFour.Labels
import P2506_01828.LadderCertificate.WidthFour.Census
import P2506_01828.LadderCertificate.WidthFour.Uniform
import P2506_01828.LadderCertificate.WidthFour.ExactTest
import P2506_01828.LadderCertificate.WidthFour.SigmaContraction

open CategoryTheory CategoryTheory.Limits P2208_00300 P2410_22242 P2506_01828 Matrix
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

local instance {k : Type} [Field k] :
    HasFiniteBiproducts (PMod P2506_01828.LadderCertificate.WidthFour.Grade k) :=
  HasFiniteBiproducts.of_hasFiniteProducts

namespace P2506_01828.LadderCertificate.WidthFour.Test34

def U : ConvexSupport Grade := maskSupport 34 (by decide)

def data38 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (2, 0), (2, 0), (3, 0), (0, 1), (1, 0), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 0, 0, 0, 2, 0, 0] (gradeIndex a)

theorem valid38 : ValidateLabels 34 38 data38 := by decide

def basis38 := checkedLabels (s := 34) (t := 38) (by decide) (by decide) data38 valid38

def data46 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (2, 0), (2, 0), (1, 0), (0, 1), (1, 0), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 0, 2, 0, 2, 0, 0] (gradeIndex a)

theorem valid46 : ValidateLabels 34 46 data46 := by decide

def basis46 := checkedLabels (s := 34) (t := 46) (by decide) (by decide) data46 valid46

def data54 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (2, 0), (2, 0), (3, 0), (0, 1), (1, 0), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 0, 0, 0, 2, 0, 0] (gradeIndex a)

theorem valid54 : ValidateLabels 34 54 data54 := by decide

def basis54 := checkedLabels (s := 34) (t := 54) (by decide) (by decide) data54 valid54

def data62 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (2, 0), (2, 0), (1, 0), (0, 1), (1, 0), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 0, 2, 0, 2, 0, 0] (gradeIndex a)

theorem valid62 : ValidateLabels 34 62 data62 := by decide

def basis62 := checkedLabels (s := 34) (t := 62) (by decide) (by decide) data62 valid62

def data100 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (1, 0), (1, 0), (3, 0), (0, 1), (1, 0), (1, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 1, 0, 0, 1, 1, 0] (gradeIndex a)

theorem valid100 : ValidateLabels 34 100 data100 := by decide

def basis100 := checkedLabels (s := 34) (t := 100) (by decide) (by decide) data100 valid100

def data102 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (2, 0), (2, 0), (3, 0), (0, 1), (1, 0), (1, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 0, 0, 0, 2, 2, 0] (gradeIndex a)

theorem valid102 : ValidateLabels 34 102 data102 := by decide

def basis102 := checkedLabels (s := 34) (t := 102) (by decide) (by decide) data102 valid102

def data108 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (1, 0), (1, 0), (1, 0), (0, 1), (1, 0), (1, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 1, 1, 0, 1, 1, 0] (gradeIndex a)

theorem valid108 : ValidateLabels 34 108 data108 := by decide

def basis108 := checkedLabels (s := 34) (t := 108) (by decide) (by decide) data108 valid108

def data110 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (2, 0), (2, 0), (1, 0), (0, 1), (1, 0), (1, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 0, 2, 0, 2, 2, 0] (gradeIndex a)

theorem valid110 : ValidateLabels 34 110 data110 := by decide

def basis110 := checkedLabels (s := 34) (t := 110) (by decide) (by decide) data110 valid110

def data116 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (1, 0), (1, 0), (3, 0), (0, 1), (1, 0), (1, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 1, 0, 0, 1, 1, 0] (gradeIndex a)

theorem valid116 : ValidateLabels 34 116 data116 := by decide

def basis116 := checkedLabels (s := 34) (t := 116) (by decide) (by decide) data116 valid116

def data118 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (2, 0), (2, 0), (3, 0), (0, 1), (1, 0), (1, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 0, 0, 0, 2, 2, 0] (gradeIndex a)

theorem valid118 : ValidateLabels 34 118 data118 := by decide

def basis118 := checkedLabels (s := 34) (t := 118) (by decide) (by decide) data118 valid118

def data124 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (1, 0), (1, 0), (1, 0), (0, 1), (1, 0), (1, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 1, 1, 0, 1, 1, 0] (gradeIndex a)

theorem valid124 : ValidateLabels 34 124 data124 := by decide

def basis124 := checkedLabels (s := 34) (t := 124) (by decide) (by decide) data124 valid124

def data126 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (2, 0), (2, 0), (1, 0), (0, 1), (1, 0), (1, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 0, 2, 0, 2, 2, 0] (gradeIndex a)

theorem valid126 : ValidateLabels 34 126 data126 := by decide

def basis126 := checkedLabels (s := 34) (t := 126) (by decide) (by decide) data126 valid126

abbrev I0 (i : Fin 1) : Type := Fin (![0] i)

def L0 (i : Fin 1) : ComponentLabels U (support0 i) (I0 i) := by
  refine Fin.cases basis54 ?_ i
  intro i
  exact Fin.elim0 i

def idx0 (a : Sigma I0) : ℕ := (![0] a.1) + a.2.val

noncomputable def b0 {k : Type} [Field k] := sumCoordinates (k := k) U support0 I0 L0

abbrev I1 (i : Fin 3) : Type := Fin (![0, 0, 0] i)

def L1 (i : Fin 3) : ComponentLabels U (support1 i) (I1 i) := by
  refine Fin.cases basis118 ?_ i
  intro i
  refine Fin.cases basis38 ?_ i
  intro i
  refine Fin.cases basis62 ?_ i
  intro i
  exact Fin.elim0 i

def idx1 (a : Sigma I1) : ℕ := (![0, 0, 0] a.1) + a.2.val

noncomputable def b1 {k : Type} [Field k] := sumCoordinates (k := k) U support1 I1 L1

def z1 : Matrix (Sigma I0) (Sigma I1) ℤ :=
  coefficientMatrix support1 support0 I1 I0 L1 L0 intCoefficients1

theorem coord1 {k : Type} [Field k] (f : U.module k ⟶ term1) :
    b0 (f ≫ d1b) = (z1.map (Int.castRingHom k)).mulVecLin (b1 f) :=
  sumCoordinates_mulVec U support1 support0 I1 I0 L1 L0
    intCoefficients1 d1b coord_d1b f

abbrev I2 (i : Fin 4) : Type := Fin (![0, 0, 0, 0] i)

def L2 (i : Fin 4) : ComponentLabels U (support2 i) (I2 i) := by
  refine Fin.cases basis102 ?_ i
  intro i
  refine Fin.cases basis126 ?_ i
  intro i
  refine Fin.cases basis46 ?_ i
  intro i
  refine Fin.cases basis116 ?_ i
  intro i
  exact Fin.elim0 i

def idx2 (a : Sigma I2) : ℕ := (![0, 0, 0, 0] a.1) + a.2.val

noncomputable def b2 {k : Type} [Field k] := sumCoordinates (k := k) U support2 I2 L2

def z2 : Matrix (Sigma I1) (Sigma I2) ℤ :=
  coefficientMatrix support2 support1 I2 I1 L2 L1 intCoefficients2

theorem coord2 {k : Type} [Field k] (f : U.module k ⟶ term2) :
    b1 (f ≫ d2) = (z2.map (Int.castRingHom k)).mulVecLin (b2 f) :=
  sumCoordinates_mulVec U support2 support1 I2 I1 L2 L1
    intCoefficients2 d2 coord_d2 f

abbrev I3 (i : Fin 3) : Type := Fin (![0, 0, 0] i)

def L3 (i : Fin 3) : ComponentLabels U (support3 i) (I3 i) := by
  refine Fin.cases basis110 ?_ i
  intro i
  refine Fin.cases basis100 ?_ i
  intro i
  refine Fin.cases basis124 ?_ i
  intro i
  exact Fin.elim0 i

def idx3 (a : Sigma I3) : ℕ := (![0, 0, 0] a.1) + a.2.val

noncomputable def b3 {k : Type} [Field k] := sumCoordinates (k := k) U support3 I3 L3

def z3 : Matrix (Sigma I2) (Sigma I3) ℤ :=
  coefficientMatrix support3 support2 I3 I2 L3 L2 intCoefficients3

theorem coord3 {k : Type} [Field k] (f : U.module k ⟶ term3) :
    b2 (f ≫ d3) = (z3.map (Int.castRingHom k)).mulVecLin (b3 f) :=
  sumCoordinates_mulVec U support3 support2 I3 I2 L3 L2
    intCoefficients3 d3 coord_d3 f

abbrev I4 (i : Fin 1) : Type := Fin (![0] i)

def L4 (i : Fin 1) : ComponentLabels U (support4 i) (I4 i) := by
  refine Fin.cases basis108 ?_ i
  intro i
  exact Fin.elim0 i

def idx4 (a : Sigma I4) : ℕ := (![0] a.1) + a.2.val

noncomputable def b4 {k : Type} [Field k] := sumCoordinates (k := k) U support4 I4 L4

def z4 : Matrix (Sigma I3) (Sigma I4) ℤ :=
  coefficientMatrix support4 support3 I4 I3 L4 L3 intCoefficients4

theorem coord4 {k : Type} [Field k] (f : U.module k ⟶ ⨁ (family4 (k := k))) :
    b3 (f ≫ d4b) = (z4.map (Int.castRingHom k)).mulVecLin (b4 f) :=
  sumCoordinates_mulVec U support4 support3 I4 I3 L4 L3
    intCoefficients4 d4b coord_d4b f

def J1 : Matrix (Sigma I1) (Sigma I0) ℤ :=
  fun a b => ((#[] : Array (Array ℤ))[idx1 a]!)[idx0 b]!

def J2 : Matrix (Sigma I2) (Sigma I1) ℤ :=
  fun a b => ((#[] : Array (Array ℤ))[idx2 a]!)[idx1 b]!

def J3 : Matrix (Sigma I3) (Sigma I2) ℤ :=
  fun a b => ((#[] : Array (Array ℤ))[idx3 a]!)[idx2 b]!

def J4 : Matrix (Sigma I4) (Sigma I3) ℤ :=
  fun a b => ((#[] : Array (Array ℤ))[idx4 a]!)[idx3 b]!

theorem zero1 : z1 * z2 = 0 := by decide

theorem id1 : z2 * J2 + J1 * z1 = 1 := by decide

theorem zero2 : z2 * z3 = 0 := by decide

theorem id2 : z3 * J3 + J2 * z2 = 1 := by decide

theorem zero3 : z3 * z4 = 0 := by decide

theorem id3 : z4 * J4 + J3 * z3 = 1 := by decide

theorem exactTest {k : Type} [Field k] : ExactMaskTest (k := k) U where
  at3 := exact3_of_uniform U
    (hom_sigma_exact_of_contraction b4 b3 b2 d4b d3 z3 z4 J3 J4 coord3 coord4 zero3 id3)
  at2 := hom_sigma_exact_of_contraction b3 b2 b1 d3 d2 z2 z3 J2 J3 coord2 coord3 zero2 id2
  at1 := exact1_of_uniform U
    (hom_sigma_exact_of_contraction b2 b1 b0 d2 d1b z1 z2 J1 J2 coord1 coord2 zero1 id1)

theorem aug_id : z1 * J1 = 1 := by decide

theorem surj {k : Type} [Field k] :
    Function.Surjective (fun f : U.module k ⟶ term1 => f ≫ d1) :=
  surj1_of_uniform U (hom_sigma_surj_of_section b1 b0 d1b z1 J1 coord1 aug_id)

end P2506_01828.LadderCertificate.WidthFour.Test34

namespace P2506_01828.LadderCertificate.WidthFour.Test38

def U : ConvexSupport Grade := maskSupport 38 (by decide)

def data38 : LabelData 1 where
  index a := ![none, some 0, some 0, none, none, some 0, none, none] (gradeIndex a)
  representative i := ![(1, 0)] i
  next a := ![(0, 0), (1, 0), (1, 0), (3, 0), (0, 1), (1, 0), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 1, 0, 0, 1, 0, 0] (gradeIndex a)

theorem valid38 : ValidateLabels 38 38 data38 := by decide

def basis38 := checkedLabels (s := 38) (t := 38) (by decide) (by decide) data38 valid38

def data46 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (3, 0), (3, 0), (3, 0), (0, 1), (1, 0), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 1, 0, 0, 2, 0, 0] (gradeIndex a)

theorem valid46 : ValidateLabels 38 46 data46 := by decide

def basis46 := checkedLabels (s := 38) (t := 46) (by decide) (by decide) data46 valid46

def data54 : LabelData 1 where
  index a := ![none, some 0, some 0, none, none, some 0, none, none] (gradeIndex a)
  representative i := ![(1, 0)] i
  next a := ![(0, 0), (1, 0), (1, 0), (3, 0), (0, 1), (1, 0), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 1, 0, 0, 1, 0, 0] (gradeIndex a)

theorem valid54 : ValidateLabels 38 54 data54 := by decide

def basis54 := checkedLabels (s := 38) (t := 54) (by decide) (by decide) data54 valid54

def data62 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (3, 0), (3, 0), (3, 0), (0, 1), (1, 0), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 1, 0, 0, 2, 0, 0] (gradeIndex a)

theorem valid62 : ValidateLabels 38 62 data62 := by decide

def basis62 := checkedLabels (s := 38) (t := 62) (by decide) (by decide) data62 valid62

def data100 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (1, 0), (1, 0), (3, 0), (0, 1), (1, 0), (1, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 1, 0, 0, 1, 1, 0] (gradeIndex a)

theorem valid100 : ValidateLabels 38 100 data100 := by decide

def basis100 := checkedLabels (s := 38) (t := 100) (by decide) (by decide) data100 valid100

def data102 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (2, 1), (2, 1), (3, 0), (0, 1), (2, 1), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 1, 0, 0, 1, 0, 0] (gradeIndex a)

theorem valid102 : ValidateLabels 38 102 data102 := by decide

def basis102 := checkedLabels (s := 38) (t := 102) (by decide) (by decide) data102 valid102

def data108 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (1, 0), (1, 0), (1, 0), (0, 1), (1, 0), (1, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 1, 1, 0, 1, 1, 0] (gradeIndex a)

theorem valid108 : ValidateLabels 38 108 data108 := by decide

def basis108 := checkedLabels (s := 38) (t := 108) (by decide) (by decide) data108 valid108

def data110 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (3, 0), (3, 0), (3, 0), (0, 1), (1, 0), (1, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 1, 0, 0, 2, 2, 0] (gradeIndex a)

theorem valid110 : ValidateLabels 38 110 data110 := by decide

def basis110 := checkedLabels (s := 38) (t := 110) (by decide) (by decide) data110 valid110

def data116 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (1, 0), (1, 0), (3, 0), (0, 1), (1, 0), (1, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 1, 0, 0, 1, 1, 0] (gradeIndex a)

theorem valid116 : ValidateLabels 38 116 data116 := by decide

def basis116 := checkedLabels (s := 38) (t := 116) (by decide) (by decide) data116 valid116

def data118 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (2, 1), (2, 1), (3, 0), (0, 1), (2, 1), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 1, 0, 0, 1, 0, 0] (gradeIndex a)

theorem valid118 : ValidateLabels 38 118 data118 := by decide

def basis118 := checkedLabels (s := 38) (t := 118) (by decide) (by decide) data118 valid118

def data124 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (1, 0), (1, 0), (1, 0), (0, 1), (1, 0), (1, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 1, 1, 0, 1, 1, 0] (gradeIndex a)

theorem valid124 : ValidateLabels 38 124 data124 := by decide

def basis124 := checkedLabels (s := 38) (t := 124) (by decide) (by decide) data124 valid124

def data126 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (3, 0), (3, 0), (3, 0), (0, 1), (1, 0), (1, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 1, 0, 0, 2, 2, 0] (gradeIndex a)

theorem valid126 : ValidateLabels 38 126 data126 := by decide

def basis126 := checkedLabels (s := 38) (t := 126) (by decide) (by decide) data126 valid126

abbrev I0 (i : Fin 1) : Type := Fin (![1] i)

def L0 (i : Fin 1) : ComponentLabels U (support0 i) (I0 i) := by
  refine Fin.cases basis54 ?_ i
  intro i
  exact Fin.elim0 i

def idx0 (a : Sigma I0) : ℕ := (![0] a.1) + a.2.val

noncomputable def b0 {k : Type} [Field k] := sumCoordinates (k := k) U support0 I0 L0

abbrev I1 (i : Fin 3) : Type := Fin (![0, 1, 0] i)

def L1 (i : Fin 3) : ComponentLabels U (support1 i) (I1 i) := by
  refine Fin.cases basis118 ?_ i
  intro i
  refine Fin.cases basis38 ?_ i
  intro i
  refine Fin.cases basis62 ?_ i
  intro i
  exact Fin.elim0 i

def idx1 (a : Sigma I1) : ℕ := (![0, 0, 1] a.1) + a.2.val

noncomputable def b1 {k : Type} [Field k] := sumCoordinates (k := k) U support1 I1 L1

def z1 : Matrix (Sigma I0) (Sigma I1) ℤ :=
  coefficientMatrix support1 support0 I1 I0 L1 L0 intCoefficients1

theorem coord1 {k : Type} [Field k] (f : U.module k ⟶ term1) :
    b0 (f ≫ d1b) = (z1.map (Int.castRingHom k)).mulVecLin (b1 f) :=
  sumCoordinates_mulVec U support1 support0 I1 I0 L1 L0
    intCoefficients1 d1b coord_d1b f

abbrev I2 (i : Fin 4) : Type := Fin (![0, 0, 0, 0] i)

def L2 (i : Fin 4) : ComponentLabels U (support2 i) (I2 i) := by
  refine Fin.cases basis102 ?_ i
  intro i
  refine Fin.cases basis126 ?_ i
  intro i
  refine Fin.cases basis46 ?_ i
  intro i
  refine Fin.cases basis116 ?_ i
  intro i
  exact Fin.elim0 i

def idx2 (a : Sigma I2) : ℕ := (![0, 0, 0, 0] a.1) + a.2.val

noncomputable def b2 {k : Type} [Field k] := sumCoordinates (k := k) U support2 I2 L2

def z2 : Matrix (Sigma I1) (Sigma I2) ℤ :=
  coefficientMatrix support2 support1 I2 I1 L2 L1 intCoefficients2

theorem coord2 {k : Type} [Field k] (f : U.module k ⟶ term2) :
    b1 (f ≫ d2) = (z2.map (Int.castRingHom k)).mulVecLin (b2 f) :=
  sumCoordinates_mulVec U support2 support1 I2 I1 L2 L1
    intCoefficients2 d2 coord_d2 f

abbrev I3 (i : Fin 3) : Type := Fin (![0, 0, 0] i)

def L3 (i : Fin 3) : ComponentLabels U (support3 i) (I3 i) := by
  refine Fin.cases basis110 ?_ i
  intro i
  refine Fin.cases basis100 ?_ i
  intro i
  refine Fin.cases basis124 ?_ i
  intro i
  exact Fin.elim0 i

def idx3 (a : Sigma I3) : ℕ := (![0, 0, 0] a.1) + a.2.val

noncomputable def b3 {k : Type} [Field k] := sumCoordinates (k := k) U support3 I3 L3

def z3 : Matrix (Sigma I2) (Sigma I3) ℤ :=
  coefficientMatrix support3 support2 I3 I2 L3 L2 intCoefficients3

theorem coord3 {k : Type} [Field k] (f : U.module k ⟶ term3) :
    b2 (f ≫ d3) = (z3.map (Int.castRingHom k)).mulVecLin (b3 f) :=
  sumCoordinates_mulVec U support3 support2 I3 I2 L3 L2
    intCoefficients3 d3 coord_d3 f

abbrev I4 (i : Fin 1) : Type := Fin (![0] i)

def L4 (i : Fin 1) : ComponentLabels U (support4 i) (I4 i) := by
  refine Fin.cases basis108 ?_ i
  intro i
  exact Fin.elim0 i

def idx4 (a : Sigma I4) : ℕ := (![0] a.1) + a.2.val

noncomputable def b4 {k : Type} [Field k] := sumCoordinates (k := k) U support4 I4 L4

def z4 : Matrix (Sigma I3) (Sigma I4) ℤ :=
  coefficientMatrix support4 support3 I4 I3 L4 L3 intCoefficients4

theorem coord4 {k : Type} [Field k] (f : U.module k ⟶ ⨁ (family4 (k := k))) :
    b3 (f ≫ d4b) = (z4.map (Int.castRingHom k)).mulVecLin (b4 f) :=
  sumCoordinates_mulVec U support4 support3 I4 I3 L4 L3
    intCoefficients4 d4b coord_d4b f

def J1 : Matrix (Sigma I1) (Sigma I0) ℤ :=
  fun a b => ((#[#[1]] : Array (Array ℤ))[idx1 a]!)[idx0 b]!

def J2 : Matrix (Sigma I2) (Sigma I1) ℤ :=
  fun a b => ((#[] : Array (Array ℤ))[idx2 a]!)[idx1 b]!

def J3 : Matrix (Sigma I3) (Sigma I2) ℤ :=
  fun a b => ((#[] : Array (Array ℤ))[idx3 a]!)[idx2 b]!

def J4 : Matrix (Sigma I4) (Sigma I3) ℤ :=
  fun a b => ((#[] : Array (Array ℤ))[idx4 a]!)[idx3 b]!

theorem zero1 : z1 * z2 = 0 := by decide

theorem id1 : z2 * J2 + J1 * z1 = 1 := by decide

theorem zero2 : z2 * z3 = 0 := by decide

theorem id2 : z3 * J3 + J2 * z2 = 1 := by decide

theorem zero3 : z3 * z4 = 0 := by decide

theorem id3 : z4 * J4 + J3 * z3 = 1 := by decide

theorem exactTest {k : Type} [Field k] : ExactMaskTest (k := k) U where
  at3 := exact3_of_uniform U
    (hom_sigma_exact_of_contraction b4 b3 b2 d4b d3 z3 z4 J3 J4 coord3 coord4 zero3 id3)
  at2 := hom_sigma_exact_of_contraction b3 b2 b1 d3 d2 z2 z3 J2 J3 coord2 coord3 zero2 id2
  at1 := exact1_of_uniform U
    (hom_sigma_exact_of_contraction b2 b1 b0 d2 d1b z1 z2 J1 J2 coord1 coord2 zero1 id1)

theorem aug_id : z1 * J1 = 1 := by decide

theorem surj {k : Type} [Field k] :
    Function.Surjective (fun f : U.module k ⟶ term1 => f ≫ d1) :=
  surj1_of_uniform U (hom_sigma_surj_of_section b1 b0 d1b z1 J1 coord1 aug_id)

end P2506_01828.LadderCertificate.WidthFour.Test38

namespace P2506_01828.LadderCertificate.WidthFour.Test46

def U : ConvexSupport Grade := maskSupport 46 (by decide)

def data38 : LabelData 1 where
  index a := ![none, some 0, some 0, none, none, some 0, none, none] (gradeIndex a)
  representative i := ![(1, 0)] i
  next a := ![(0, 0), (1, 0), (1, 0), (3, 0), (0, 1), (1, 0), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 1, 0, 0, 1, 0, 0] (gradeIndex a)

theorem valid38 : ValidateLabels 46 38 data38 := by decide

def basis38 := checkedLabels (s := 46) (t := 38) (by decide) (by decide) data38 valid38

def data46 : LabelData 1 where
  index a := ![none, some 0, some 0, some 0, none, some 0, none, none] (gradeIndex a)
  representative i := ![(1, 0)] i
  next a := ![(0, 0), (1, 0), (1, 0), (1, 0), (0, 1), (1, 0), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 1, 1, 0, 1, 0, 0] (gradeIndex a)

theorem valid46 : ValidateLabels 46 46 data46 := by decide

def basis46 := checkedLabels (s := 46) (t := 46) (by decide) (by decide) data46 valid46

def data54 : LabelData 1 where
  index a := ![none, some 0, some 0, none, none, some 0, none, none] (gradeIndex a)
  representative i := ![(1, 0)] i
  next a := ![(0, 0), (1, 0), (1, 0), (3, 0), (0, 1), (1, 0), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 1, 0, 0, 1, 0, 0] (gradeIndex a)

theorem valid54 : ValidateLabels 46 54 data54 := by decide

def basis54 := checkedLabels (s := 46) (t := 54) (by decide) (by decide) data54 valid54

def data62 : LabelData 1 where
  index a := ![none, some 0, some 0, some 0, none, some 0, none, none] (gradeIndex a)
  representative i := ![(1, 0)] i
  next a := ![(0, 0), (1, 0), (1, 0), (1, 0), (0, 1), (1, 0), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 1, 1, 0, 1, 0, 0] (gradeIndex a)

theorem valid62 : ValidateLabels 46 62 data62 := by decide

def basis62 := checkedLabels (s := 46) (t := 62) (by decide) (by decide) data62 valid62

def data100 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (1, 0), (1, 0), (3, 0), (0, 1), (1, 0), (1, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 1, 0, 0, 1, 1, 0] (gradeIndex a)

theorem valid100 : ValidateLabels 46 100 data100 := by decide

def basis100 := checkedLabels (s := 46) (t := 100) (by decide) (by decide) data100 valid100

def data102 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (2, 1), (2, 1), (3, 0), (0, 1), (2, 1), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 1, 0, 0, 1, 0, 0] (gradeIndex a)

theorem valid102 : ValidateLabels 46 102 data102 := by decide

def basis102 := checkedLabels (s := 46) (t := 102) (by decide) (by decide) data102 valid102

def data108 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (1, 0), (1, 0), (1, 0), (0, 1), (1, 0), (1, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 1, 1, 0, 1, 1, 0] (gradeIndex a)

theorem valid108 : ValidateLabels 46 108 data108 := by decide

def basis108 := checkedLabels (s := 46) (t := 108) (by decide) (by decide) data108 valid108

def data110 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (2, 1), (2, 1), (1, 0), (0, 1), (2, 1), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 1, 2, 0, 1, 0, 0] (gradeIndex a)

theorem valid110 : ValidateLabels 46 110 data110 := by decide

def basis110 := checkedLabels (s := 46) (t := 110) (by decide) (by decide) data110 valid110

def data116 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (1, 0), (1, 0), (3, 0), (0, 1), (1, 0), (1, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 1, 0, 0, 1, 1, 0] (gradeIndex a)

theorem valid116 : ValidateLabels 46 116 data116 := by decide

def basis116 := checkedLabels (s := 46) (t := 116) (by decide) (by decide) data116 valid116

def data118 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (2, 1), (2, 1), (3, 0), (0, 1), (2, 1), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 1, 0, 0, 1, 0, 0] (gradeIndex a)

theorem valid118 : ValidateLabels 46 118 data118 := by decide

def basis118 := checkedLabels (s := 46) (t := 118) (by decide) (by decide) data118 valid118

def data124 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (1, 0), (1, 0), (1, 0), (0, 1), (1, 0), (1, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 1, 1, 0, 1, 1, 0] (gradeIndex a)

theorem valid124 : ValidateLabels 46 124 data124 := by decide

def basis124 := checkedLabels (s := 46) (t := 124) (by decide) (by decide) data124 valid124

def data126 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (2, 1), (2, 1), (1, 0), (0, 1), (2, 1), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 1, 2, 0, 1, 0, 0] (gradeIndex a)

theorem valid126 : ValidateLabels 46 126 data126 := by decide

def basis126 := checkedLabels (s := 46) (t := 126) (by decide) (by decide) data126 valid126

abbrev I0 (i : Fin 1) : Type := Fin (![1] i)

def L0 (i : Fin 1) : ComponentLabels U (support0 i) (I0 i) := by
  refine Fin.cases basis54 ?_ i
  intro i
  exact Fin.elim0 i

def idx0 (a : Sigma I0) : ℕ := (![0] a.1) + a.2.val

noncomputable def b0 {k : Type} [Field k] := sumCoordinates (k := k) U support0 I0 L0

abbrev I1 (i : Fin 3) : Type := Fin (![0, 1, 1] i)

def L1 (i : Fin 3) : ComponentLabels U (support1 i) (I1 i) := by
  refine Fin.cases basis118 ?_ i
  intro i
  refine Fin.cases basis38 ?_ i
  intro i
  refine Fin.cases basis62 ?_ i
  intro i
  exact Fin.elim0 i

def idx1 (a : Sigma I1) : ℕ := (![0, 0, 1] a.1) + a.2.val

noncomputable def b1 {k : Type} [Field k] := sumCoordinates (k := k) U support1 I1 L1

def z1 : Matrix (Sigma I0) (Sigma I1) ℤ :=
  coefficientMatrix support1 support0 I1 I0 L1 L0 intCoefficients1

theorem coord1 {k : Type} [Field k] (f : U.module k ⟶ term1) :
    b0 (f ≫ d1b) = (z1.map (Int.castRingHom k)).mulVecLin (b1 f) :=
  sumCoordinates_mulVec U support1 support0 I1 I0 L1 L0
    intCoefficients1 d1b coord_d1b f

abbrev I2 (i : Fin 4) : Type := Fin (![0, 0, 1, 0] i)

def L2 (i : Fin 4) : ComponentLabels U (support2 i) (I2 i) := by
  refine Fin.cases basis102 ?_ i
  intro i
  refine Fin.cases basis126 ?_ i
  intro i
  refine Fin.cases basis46 ?_ i
  intro i
  refine Fin.cases basis116 ?_ i
  intro i
  exact Fin.elim0 i

def idx2 (a : Sigma I2) : ℕ := (![0, 0, 0, 1] a.1) + a.2.val

noncomputable def b2 {k : Type} [Field k] := sumCoordinates (k := k) U support2 I2 L2

def z2 : Matrix (Sigma I1) (Sigma I2) ℤ :=
  coefficientMatrix support2 support1 I2 I1 L2 L1 intCoefficients2

theorem coord2 {k : Type} [Field k] (f : U.module k ⟶ term2) :
    b1 (f ≫ d2) = (z2.map (Int.castRingHom k)).mulVecLin (b2 f) :=
  sumCoordinates_mulVec U support2 support1 I2 I1 L2 L1
    intCoefficients2 d2 coord_d2 f

abbrev I3 (i : Fin 3) : Type := Fin (![0, 0, 0] i)

def L3 (i : Fin 3) : ComponentLabels U (support3 i) (I3 i) := by
  refine Fin.cases basis110 ?_ i
  intro i
  refine Fin.cases basis100 ?_ i
  intro i
  refine Fin.cases basis124 ?_ i
  intro i
  exact Fin.elim0 i

def idx3 (a : Sigma I3) : ℕ := (![0, 0, 0] a.1) + a.2.val

noncomputable def b3 {k : Type} [Field k] := sumCoordinates (k := k) U support3 I3 L3

def z3 : Matrix (Sigma I2) (Sigma I3) ℤ :=
  coefficientMatrix support3 support2 I3 I2 L3 L2 intCoefficients3

theorem coord3 {k : Type} [Field k] (f : U.module k ⟶ term3) :
    b2 (f ≫ d3) = (z3.map (Int.castRingHom k)).mulVecLin (b3 f) :=
  sumCoordinates_mulVec U support3 support2 I3 I2 L3 L2
    intCoefficients3 d3 coord_d3 f

abbrev I4 (i : Fin 1) : Type := Fin (![0] i)

def L4 (i : Fin 1) : ComponentLabels U (support4 i) (I4 i) := by
  refine Fin.cases basis108 ?_ i
  intro i
  exact Fin.elim0 i

def idx4 (a : Sigma I4) : ℕ := (![0] a.1) + a.2.val

noncomputable def b4 {k : Type} [Field k] := sumCoordinates (k := k) U support4 I4 L4

def z4 : Matrix (Sigma I3) (Sigma I4) ℤ :=
  coefficientMatrix support4 support3 I4 I3 L4 L3 intCoefficients4

theorem coord4 {k : Type} [Field k] (f : U.module k ⟶ ⨁ (family4 (k := k))) :
    b3 (f ≫ d4b) = (z4.map (Int.castRingHom k)).mulVecLin (b4 f) :=
  sumCoordinates_mulVec U support4 support3 I4 I3 L4 L3
    intCoefficients4 d4b coord_d4b f

def J1 : Matrix (Sigma I1) (Sigma I0) ℤ :=
  fun a b => ((#[#[1], #[0]] : Array (Array ℤ))[idx1 a]!)[idx0 b]!

def J2 : Matrix (Sigma I2) (Sigma I1) ℤ :=
  fun a b => ((#[#[0, 1]] : Array (Array ℤ))[idx2 a]!)[idx1 b]!

def J3 : Matrix (Sigma I3) (Sigma I2) ℤ :=
  fun a b => ((#[] : Array (Array ℤ))[idx3 a]!)[idx2 b]!

def J4 : Matrix (Sigma I4) (Sigma I3) ℤ :=
  fun a b => ((#[] : Array (Array ℤ))[idx4 a]!)[idx3 b]!

theorem zero1 : z1 * z2 = 0 := by decide

theorem id1 : z2 * J2 + J1 * z1 = 1 := by decide

theorem zero2 : z2 * z3 = 0 := by decide

theorem id2 : z3 * J3 + J2 * z2 = 1 := by decide

theorem zero3 : z3 * z4 = 0 := by decide

theorem id3 : z4 * J4 + J3 * z3 = 1 := by decide

theorem exactTest {k : Type} [Field k] : ExactMaskTest (k := k) U where
  at3 := exact3_of_uniform U
    (hom_sigma_exact_of_contraction b4 b3 b2 d4b d3 z3 z4 J3 J4 coord3 coord4 zero3 id3)
  at2 := hom_sigma_exact_of_contraction b3 b2 b1 d3 d2 z2 z3 J2 J3 coord2 coord3 zero2 id2
  at1 := exact1_of_uniform U
    (hom_sigma_exact_of_contraction b2 b1 b0 d2 d1b z1 z2 J1 J2 coord1 coord2 zero1 id1)

theorem aug_id : z1 * J1 = 1 := by decide

theorem surj {k : Type} [Field k] :
    Function.Surjective (fun f : U.module k ⟶ term1 => f ≫ d1) :=
  surj1_of_uniform U (hom_sigma_surj_of_section b1 b0 d1b z1 J1 coord1 aug_id)

end P2506_01828.LadderCertificate.WidthFour.Test46

namespace P2506_01828.LadderCertificate.WidthFour.Test48

def U : ConvexSupport Grade := maskSupport 48 (by decide)

def data38 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (1, 0), (2, 0), (3, 0), (0, 1), (0, 1), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 0, 0, 0, 1, 0, 0] (gradeIndex a)

theorem valid38 : ValidateLabels 48 38 data38 := by decide

def basis38 := checkedLabels (s := 48) (t := 38) (by decide) (by decide) data38 valid38

def data46 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (1, 0), (2, 0), (3, 0), (0, 1), (0, 1), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 0, 0, 0, 1, 0, 0] (gradeIndex a)

theorem valid46 : ValidateLabels 48 46 data46 := by decide

def basis46 := checkedLabels (s := 48) (t := 46) (by decide) (by decide) data46 valid46

def data54 : LabelData 1 where
  index a := ![none, none, none, none, some 0, some 0, none, none] (gradeIndex a)
  representative i := ![(0, 1)] i
  next a := ![(0, 0), (1, 0), (2, 0), (3, 0), (0, 1), (0, 1), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 0, 0, 0, 1, 0, 0] (gradeIndex a)

theorem valid54 : ValidateLabels 48 54 data54 := by decide

def basis54 := checkedLabels (s := 48) (t := 54) (by decide) (by decide) data54 valid54

def data62 : LabelData 1 where
  index a := ![none, none, none, none, some 0, some 0, none, none] (gradeIndex a)
  representative i := ![(0, 1)] i
  next a := ![(0, 0), (1, 0), (2, 0), (3, 0), (0, 1), (0, 1), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 0, 0, 0, 1, 0, 0] (gradeIndex a)

theorem valid62 : ValidateLabels 48 62 data62 := by decide

def basis62 := checkedLabels (s := 48) (t := 62) (by decide) (by decide) data62 valid62

def data100 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (1, 0), (2, 0), (3, 0), (0, 1), (0, 1), (0, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 0, 0, 0, 1, 1, 0] (gradeIndex a)

theorem valid100 : ValidateLabels 48 100 data100 := by decide

def basis100 := checkedLabels (s := 48) (t := 100) (by decide) (by decide) data100 valid100

def data102 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (1, 0), (2, 0), (3, 0), (0, 1), (0, 1), (0, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 0, 0, 0, 1, 1, 0] (gradeIndex a)

theorem valid102 : ValidateLabels 48 102 data102 := by decide

def basis102 := checkedLabels (s := 48) (t := 102) (by decide) (by decide) data102 valid102

def data108 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (1, 0), (2, 0), (3, 0), (0, 1), (0, 1), (0, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 0, 0, 0, 1, 1, 0] (gradeIndex a)

theorem valid108 : ValidateLabels 48 108 data108 := by decide

def basis108 := checkedLabels (s := 48) (t := 108) (by decide) (by decide) data108 valid108

def data110 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (1, 0), (2, 0), (3, 0), (0, 1), (0, 1), (0, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 0, 0, 0, 1, 1, 0] (gradeIndex a)

theorem valid110 : ValidateLabels 48 110 data110 := by decide

def basis110 := checkedLabels (s := 48) (t := 110) (by decide) (by decide) data110 valid110

def data116 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (1, 0), (2, 0), (3, 0), (2, 1), (2, 1), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 0, 0, 1, 1, 0, 0] (gradeIndex a)

theorem valid116 : ValidateLabels 48 116 data116 := by decide

def basis116 := checkedLabels (s := 48) (t := 116) (by decide) (by decide) data116 valid116

def data118 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (1, 0), (2, 0), (3, 0), (2, 1), (2, 1), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 0, 0, 1, 1, 0, 0] (gradeIndex a)

theorem valid118 : ValidateLabels 48 118 data118 := by decide

def basis118 := checkedLabels (s := 48) (t := 118) (by decide) (by decide) data118 valid118

def data124 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (1, 0), (2, 0), (3, 0), (2, 1), (2, 1), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 0, 0, 1, 1, 0, 0] (gradeIndex a)

theorem valid124 : ValidateLabels 48 124 data124 := by decide

def basis124 := checkedLabels (s := 48) (t := 124) (by decide) (by decide) data124 valid124

def data126 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (1, 0), (2, 0), (3, 0), (2, 1), (2, 1), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 0, 0, 1, 1, 0, 0] (gradeIndex a)

theorem valid126 : ValidateLabels 48 126 data126 := by decide

def basis126 := checkedLabels (s := 48) (t := 126) (by decide) (by decide) data126 valid126

abbrev I0 (i : Fin 1) : Type := Fin (![1] i)

def L0 (i : Fin 1) : ComponentLabels U (support0 i) (I0 i) := by
  refine Fin.cases basis54 ?_ i
  intro i
  exact Fin.elim0 i

def idx0 (a : Sigma I0) : ℕ := (![0] a.1) + a.2.val

noncomputable def b0 {k : Type} [Field k] := sumCoordinates (k := k) U support0 I0 L0

abbrev I1 (i : Fin 3) : Type := Fin (![0, 0, 1] i)

def L1 (i : Fin 3) : ComponentLabels U (support1 i) (I1 i) := by
  refine Fin.cases basis118 ?_ i
  intro i
  refine Fin.cases basis38 ?_ i
  intro i
  refine Fin.cases basis62 ?_ i
  intro i
  exact Fin.elim0 i

def idx1 (a : Sigma I1) : ℕ := (![0, 0, 0] a.1) + a.2.val

noncomputable def b1 {k : Type} [Field k] := sumCoordinates (k := k) U support1 I1 L1

def z1 : Matrix (Sigma I0) (Sigma I1) ℤ :=
  coefficientMatrix support1 support0 I1 I0 L1 L0 intCoefficients1

theorem coord1 {k : Type} [Field k] (f : U.module k ⟶ term1) :
    b0 (f ≫ d1b) = (z1.map (Int.castRingHom k)).mulVecLin (b1 f) :=
  sumCoordinates_mulVec U support1 support0 I1 I0 L1 L0
    intCoefficients1 d1b coord_d1b f

abbrev I2 (i : Fin 4) : Type := Fin (![0, 0, 0, 0] i)

def L2 (i : Fin 4) : ComponentLabels U (support2 i) (I2 i) := by
  refine Fin.cases basis102 ?_ i
  intro i
  refine Fin.cases basis126 ?_ i
  intro i
  refine Fin.cases basis46 ?_ i
  intro i
  refine Fin.cases basis116 ?_ i
  intro i
  exact Fin.elim0 i

def idx2 (a : Sigma I2) : ℕ := (![0, 0, 0, 0] a.1) + a.2.val

noncomputable def b2 {k : Type} [Field k] := sumCoordinates (k := k) U support2 I2 L2

def z2 : Matrix (Sigma I1) (Sigma I2) ℤ :=
  coefficientMatrix support2 support1 I2 I1 L2 L1 intCoefficients2

theorem coord2 {k : Type} [Field k] (f : U.module k ⟶ term2) :
    b1 (f ≫ d2) = (z2.map (Int.castRingHom k)).mulVecLin (b2 f) :=
  sumCoordinates_mulVec U support2 support1 I2 I1 L2 L1
    intCoefficients2 d2 coord_d2 f

abbrev I3 (i : Fin 3) : Type := Fin (![0, 0, 0] i)

def L3 (i : Fin 3) : ComponentLabels U (support3 i) (I3 i) := by
  refine Fin.cases basis110 ?_ i
  intro i
  refine Fin.cases basis100 ?_ i
  intro i
  refine Fin.cases basis124 ?_ i
  intro i
  exact Fin.elim0 i

def idx3 (a : Sigma I3) : ℕ := (![0, 0, 0] a.1) + a.2.val

noncomputable def b3 {k : Type} [Field k] := sumCoordinates (k := k) U support3 I3 L3

def z3 : Matrix (Sigma I2) (Sigma I3) ℤ :=
  coefficientMatrix support3 support2 I3 I2 L3 L2 intCoefficients3

theorem coord3 {k : Type} [Field k] (f : U.module k ⟶ term3) :
    b2 (f ≫ d3) = (z3.map (Int.castRingHom k)).mulVecLin (b3 f) :=
  sumCoordinates_mulVec U support3 support2 I3 I2 L3 L2
    intCoefficients3 d3 coord_d3 f

abbrev I4 (i : Fin 1) : Type := Fin (![0] i)

def L4 (i : Fin 1) : ComponentLabels U (support4 i) (I4 i) := by
  refine Fin.cases basis108 ?_ i
  intro i
  exact Fin.elim0 i

def idx4 (a : Sigma I4) : ℕ := (![0] a.1) + a.2.val

noncomputable def b4 {k : Type} [Field k] := sumCoordinates (k := k) U support4 I4 L4

def z4 : Matrix (Sigma I3) (Sigma I4) ℤ :=
  coefficientMatrix support4 support3 I4 I3 L4 L3 intCoefficients4

theorem coord4 {k : Type} [Field k] (f : U.module k ⟶ ⨁ (family4 (k := k))) :
    b3 (f ≫ d4b) = (z4.map (Int.castRingHom k)).mulVecLin (b4 f) :=
  sumCoordinates_mulVec U support4 support3 I4 I3 L4 L3
    intCoefficients4 d4b coord_d4b f

def J1 : Matrix (Sigma I1) (Sigma I0) ℤ :=
  fun a b => ((#[#[1]] : Array (Array ℤ))[idx1 a]!)[idx0 b]!

def J2 : Matrix (Sigma I2) (Sigma I1) ℤ :=
  fun a b => ((#[] : Array (Array ℤ))[idx2 a]!)[idx1 b]!

def J3 : Matrix (Sigma I3) (Sigma I2) ℤ :=
  fun a b => ((#[] : Array (Array ℤ))[idx3 a]!)[idx2 b]!

def J4 : Matrix (Sigma I4) (Sigma I3) ℤ :=
  fun a b => ((#[] : Array (Array ℤ))[idx4 a]!)[idx3 b]!

theorem zero1 : z1 * z2 = 0 := by decide

theorem id1 : z2 * J2 + J1 * z1 = 1 := by decide

theorem zero2 : z2 * z3 = 0 := by decide

theorem id2 : z3 * J3 + J2 * z2 = 1 := by decide

theorem zero3 : z3 * z4 = 0 := by decide

theorem id3 : z4 * J4 + J3 * z3 = 1 := by decide

theorem exactTest {k : Type} [Field k] : ExactMaskTest (k := k) U where
  at3 := exact3_of_uniform U
    (hom_sigma_exact_of_contraction b4 b3 b2 d4b d3 z3 z4 J3 J4 coord3 coord4 zero3 id3)
  at2 := hom_sigma_exact_of_contraction b3 b2 b1 d3 d2 z2 z3 J2 J3 coord2 coord3 zero2 id2
  at1 := exact1_of_uniform U
    (hom_sigma_exact_of_contraction b2 b1 b0 d2 d1b z1 z2 J1 J2 coord1 coord2 zero1 id1)

theorem aug_id : z1 * J1 = 1 := by decide

theorem surj {k : Type} [Field k] :
    Function.Surjective (fun f : U.module k ⟶ term1 => f ≫ d1) :=
  surj1_of_uniform U (hom_sigma_surj_of_section b1 b0 d1b z1 J1 coord1 aug_id)

end P2506_01828.LadderCertificate.WidthFour.Test48

namespace P2506_01828.LadderCertificate.WidthFour.Test50

def U : ConvexSupport Grade := maskSupport 50 (by decide)

def data38 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (2, 0), (2, 0), (3, 0), (1, 1), (1, 0), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 0, 0, 3, 2, 0, 0] (gradeIndex a)

theorem valid38 : ValidateLabels 50 38 data38 := by decide

def basis38 := checkedLabels (s := 50) (t := 38) (by decide) (by decide) data38 valid38

def data46 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (2, 0), (2, 0), (1, 0), (1, 1), (1, 0), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 0, 2, 3, 2, 0, 0] (gradeIndex a)

theorem valid46 : ValidateLabels 50 46 data46 := by decide

def basis46 := checkedLabels (s := 50) (t := 46) (by decide) (by decide) data46 valid46

def data54 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (2, 0), (2, 0), (3, 0), (1, 1), (1, 0), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 0, 0, 3, 2, 0, 0] (gradeIndex a)

theorem valid54 : ValidateLabels 50 54 data54 := by decide

def basis54 := checkedLabels (s := 50) (t := 54) (by decide) (by decide) data54 valid54

def data62 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (2, 0), (2, 0), (1, 0), (1, 1), (1, 0), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 0, 2, 3, 2, 0, 0] (gradeIndex a)

theorem valid62 : ValidateLabels 50 62 data62 := by decide

def basis62 := checkedLabels (s := 50) (t := 62) (by decide) (by decide) data62 valid62

def data100 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (1, 0), (1, 0), (3, 0), (1, 1), (1, 0), (1, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 1, 0, 2, 1, 1, 0] (gradeIndex a)

theorem valid100 : ValidateLabels 50 100 data100 := by decide

def basis100 := checkedLabels (s := 50) (t := 100) (by decide) (by decide) data100 valid100

def data102 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (2, 0), (2, 0), (3, 0), (1, 1), (1, 0), (1, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 0, 0, 3, 2, 2, 0] (gradeIndex a)

theorem valid102 : ValidateLabels 50 102 data102 := by decide

def basis102 := checkedLabels (s := 50) (t := 102) (by decide) (by decide) data102 valid102

def data108 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (1, 0), (1, 0), (1, 0), (1, 1), (1, 0), (1, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 1, 1, 2, 1, 1, 0] (gradeIndex a)

theorem valid108 : ValidateLabels 50 108 data108 := by decide

def basis108 := checkedLabels (s := 50) (t := 108) (by decide) (by decide) data108 valid108

def data110 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (2, 0), (2, 0), (1, 0), (1, 1), (1, 0), (1, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 0, 2, 3, 2, 2, 0] (gradeIndex a)

theorem valid110 : ValidateLabels 50 110 data110 := by decide

def basis110 := checkedLabels (s := 50) (t := 110) (by decide) (by decide) data110 valid110

def data116 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (1, 0), (1, 0), (3, 0), (1, 1), (1, 0), (1, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 1, 0, 2, 1, 1, 0] (gradeIndex a)

theorem valid116 : ValidateLabels 50 116 data116 := by decide

def basis116 := checkedLabels (s := 50) (t := 116) (by decide) (by decide) data116 valid116

def data118 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (2, 0), (2, 0), (3, 0), (1, 1), (1, 0), (1, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 0, 0, 3, 2, 2, 0] (gradeIndex a)

theorem valid118 : ValidateLabels 50 118 data118 := by decide

def basis118 := checkedLabels (s := 50) (t := 118) (by decide) (by decide) data118 valid118

def data124 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (1, 0), (1, 0), (1, 0), (1, 1), (1, 0), (1, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 1, 1, 2, 1, 1, 0] (gradeIndex a)

theorem valid124 : ValidateLabels 50 124 data124 := by decide

def basis124 := checkedLabels (s := 50) (t := 124) (by decide) (by decide) data124 valid124

def data126 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (2, 0), (2, 0), (1, 0), (1, 1), (1, 0), (1, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 0, 2, 3, 2, 2, 0] (gradeIndex a)

theorem valid126 : ValidateLabels 50 126 data126 := by decide

def basis126 := checkedLabels (s := 50) (t := 126) (by decide) (by decide) data126 valid126

abbrev I0 (i : Fin 1) : Type := Fin (![0] i)

def L0 (i : Fin 1) : ComponentLabels U (support0 i) (I0 i) := by
  refine Fin.cases basis54 ?_ i
  intro i
  exact Fin.elim0 i

def idx0 (a : Sigma I0) : ℕ := (![0] a.1) + a.2.val

noncomputable def b0 {k : Type} [Field k] := sumCoordinates (k := k) U support0 I0 L0

abbrev I1 (i : Fin 3) : Type := Fin (![0, 0, 0] i)

def L1 (i : Fin 3) : ComponentLabels U (support1 i) (I1 i) := by
  refine Fin.cases basis118 ?_ i
  intro i
  refine Fin.cases basis38 ?_ i
  intro i
  refine Fin.cases basis62 ?_ i
  intro i
  exact Fin.elim0 i

def idx1 (a : Sigma I1) : ℕ := (![0, 0, 0] a.1) + a.2.val

noncomputable def b1 {k : Type} [Field k] := sumCoordinates (k := k) U support1 I1 L1

def z1 : Matrix (Sigma I0) (Sigma I1) ℤ :=
  coefficientMatrix support1 support0 I1 I0 L1 L0 intCoefficients1

theorem coord1 {k : Type} [Field k] (f : U.module k ⟶ term1) :
    b0 (f ≫ d1b) = (z1.map (Int.castRingHom k)).mulVecLin (b1 f) :=
  sumCoordinates_mulVec U support1 support0 I1 I0 L1 L0
    intCoefficients1 d1b coord_d1b f

abbrev I2 (i : Fin 4) : Type := Fin (![0, 0, 0, 0] i)

def L2 (i : Fin 4) : ComponentLabels U (support2 i) (I2 i) := by
  refine Fin.cases basis102 ?_ i
  intro i
  refine Fin.cases basis126 ?_ i
  intro i
  refine Fin.cases basis46 ?_ i
  intro i
  refine Fin.cases basis116 ?_ i
  intro i
  exact Fin.elim0 i

def idx2 (a : Sigma I2) : ℕ := (![0, 0, 0, 0] a.1) + a.2.val

noncomputable def b2 {k : Type} [Field k] := sumCoordinates (k := k) U support2 I2 L2

def z2 : Matrix (Sigma I1) (Sigma I2) ℤ :=
  coefficientMatrix support2 support1 I2 I1 L2 L1 intCoefficients2

theorem coord2 {k : Type} [Field k] (f : U.module k ⟶ term2) :
    b1 (f ≫ d2) = (z2.map (Int.castRingHom k)).mulVecLin (b2 f) :=
  sumCoordinates_mulVec U support2 support1 I2 I1 L2 L1
    intCoefficients2 d2 coord_d2 f

abbrev I3 (i : Fin 3) : Type := Fin (![0, 0, 0] i)

def L3 (i : Fin 3) : ComponentLabels U (support3 i) (I3 i) := by
  refine Fin.cases basis110 ?_ i
  intro i
  refine Fin.cases basis100 ?_ i
  intro i
  refine Fin.cases basis124 ?_ i
  intro i
  exact Fin.elim0 i

def idx3 (a : Sigma I3) : ℕ := (![0, 0, 0] a.1) + a.2.val

noncomputable def b3 {k : Type} [Field k] := sumCoordinates (k := k) U support3 I3 L3

def z3 : Matrix (Sigma I2) (Sigma I3) ℤ :=
  coefficientMatrix support3 support2 I3 I2 L3 L2 intCoefficients3

theorem coord3 {k : Type} [Field k] (f : U.module k ⟶ term3) :
    b2 (f ≫ d3) = (z3.map (Int.castRingHom k)).mulVecLin (b3 f) :=
  sumCoordinates_mulVec U support3 support2 I3 I2 L3 L2
    intCoefficients3 d3 coord_d3 f

abbrev I4 (i : Fin 1) : Type := Fin (![0] i)

def L4 (i : Fin 1) : ComponentLabels U (support4 i) (I4 i) := by
  refine Fin.cases basis108 ?_ i
  intro i
  exact Fin.elim0 i

def idx4 (a : Sigma I4) : ℕ := (![0] a.1) + a.2.val

noncomputable def b4 {k : Type} [Field k] := sumCoordinates (k := k) U support4 I4 L4

def z4 : Matrix (Sigma I3) (Sigma I4) ℤ :=
  coefficientMatrix support4 support3 I4 I3 L4 L3 intCoefficients4

theorem coord4 {k : Type} [Field k] (f : U.module k ⟶ ⨁ (family4 (k := k))) :
    b3 (f ≫ d4b) = (z4.map (Int.castRingHom k)).mulVecLin (b4 f) :=
  sumCoordinates_mulVec U support4 support3 I4 I3 L4 L3
    intCoefficients4 d4b coord_d4b f

def J1 : Matrix (Sigma I1) (Sigma I0) ℤ :=
  fun a b => ((#[] : Array (Array ℤ))[idx1 a]!)[idx0 b]!

def J2 : Matrix (Sigma I2) (Sigma I1) ℤ :=
  fun a b => ((#[] : Array (Array ℤ))[idx2 a]!)[idx1 b]!

def J3 : Matrix (Sigma I3) (Sigma I2) ℤ :=
  fun a b => ((#[] : Array (Array ℤ))[idx3 a]!)[idx2 b]!

def J4 : Matrix (Sigma I4) (Sigma I3) ℤ :=
  fun a b => ((#[] : Array (Array ℤ))[idx4 a]!)[idx3 b]!

theorem zero1 : z1 * z2 = 0 := by decide

theorem id1 : z2 * J2 + J1 * z1 = 1 := by decide

theorem zero2 : z2 * z3 = 0 := by decide

theorem id2 : z3 * J3 + J2 * z2 = 1 := by decide

theorem zero3 : z3 * z4 = 0 := by decide

theorem id3 : z4 * J4 + J3 * z3 = 1 := by decide

theorem exactTest {k : Type} [Field k] : ExactMaskTest (k := k) U where
  at3 := exact3_of_uniform U
    (hom_sigma_exact_of_contraction b4 b3 b2 d4b d3 z3 z4 J3 J4 coord3 coord4 zero3 id3)
  at2 := hom_sigma_exact_of_contraction b3 b2 b1 d3 d2 z2 z3 J2 J3 coord2 coord3 zero2 id2
  at1 := exact1_of_uniform U
    (hom_sigma_exact_of_contraction b2 b1 b0 d2 d1b z1 z2 J1 J2 coord1 coord2 zero1 id1)

theorem aug_id : z1 * J1 = 1 := by decide

theorem surj {k : Type} [Field k] :
    Function.Surjective (fun f : U.module k ⟶ term1 => f ≫ d1) :=
  surj1_of_uniform U (hom_sigma_surj_of_section b1 b0 d1b z1 J1 coord1 aug_id)

end P2506_01828.LadderCertificate.WidthFour.Test50

namespace P2506_01828.LadderCertificate.WidthFour.Test51

def U : ConvexSupport Grade := maskSupport 51 (by decide)

def data38 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (0, 0), (0, 0), (3, 0), (1, 1), (0, 0), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 1, 0, 2, 1, 0, 0] (gradeIndex a)

theorem valid38 : ValidateLabels 51 38 data38 := by decide

def basis38 := checkedLabels (s := 51) (t := 38) (by decide) (by decide) data38 valid38

def data46 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (0, 0), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 1, 1, 2, 1, 0, 0] (gradeIndex a)

theorem valid46 : ValidateLabels 51 46 data46 := by decide

def basis46 := checkedLabels (s := 51) (t := 46) (by decide) (by decide) data46 valid46

def data54 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (0, 0), (0, 0), (3, 0), (0, 0), (0, 0), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 1, 0, 1, 1, 0, 0] (gradeIndex a)

theorem valid54 : ValidateLabels 51 54 data54 := by decide

def basis54 := checkedLabels (s := 51) (t := 54) (by decide) (by decide) data54 valid54

def data62 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 1, 1, 1, 1, 0, 0] (gradeIndex a)

theorem valid62 : ValidateLabels 51 62 data62 := by decide

def basis62 := checkedLabels (s := 51) (t := 62) (by decide) (by decide) data62 valid62

def data100 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (2, 0), (0, 0), (3, 0), (1, 1), (0, 0), (0, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 2, 1, 0, 2, 1, 1, 0] (gradeIndex a)

theorem valid100 : ValidateLabels 51 100 data100 := by decide

def basis100 := checkedLabels (s := 51) (t := 100) (by decide) (by decide) data100 valid100

def data102 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (0, 0), (0, 0), (3, 0), (1, 1), (0, 0), (0, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 1, 0, 2, 1, 1, 0] (gradeIndex a)

theorem valid102 : ValidateLabels 51 102 data102 := by decide

def basis102 := checkedLabels (s := 51) (t := 102) (by decide) (by decide) data102 valid102

def data108 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (2, 0), (0, 0), (0, 0), (1, 1), (0, 0), (0, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 2, 1, 1, 2, 1, 1, 0] (gradeIndex a)

theorem valid108 : ValidateLabels 51 108 data108 := by decide

def basis108 := checkedLabels (s := 51) (t := 108) (by decide) (by decide) data108 valid108

def data110 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (0, 0), (0, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 1, 1, 2, 1, 1, 0] (gradeIndex a)

theorem valid110 : ValidateLabels 51 110 data110 := by decide

def basis110 := checkedLabels (s := 51) (t := 110) (by decide) (by decide) data110 valid110

def data116 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (2, 0), (0, 0), (3, 0), (0, 0), (0, 0), (0, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 2, 1, 0, 1, 1, 1, 0] (gradeIndex a)

theorem valid116 : ValidateLabels 51 116 data116 := by decide

def basis116 := checkedLabels (s := 51) (t := 116) (by decide) (by decide) data116 valid116

def data118 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (0, 0), (0, 0), (3, 0), (0, 0), (0, 0), (0, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 1, 0, 1, 1, 1, 0] (gradeIndex a)

theorem valid118 : ValidateLabels 51 118 data118 := by decide

def basis118 := checkedLabels (s := 51) (t := 118) (by decide) (by decide) data118 valid118

def data124 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 2, 1, 1, 1, 1, 1, 0] (gradeIndex a)

theorem valid124 : ValidateLabels 51 124 data124 := by decide

def basis124 := checkedLabels (s := 51) (t := 124) (by decide) (by decide) data124 valid124

def data126 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 1, 1, 1, 1, 1, 0] (gradeIndex a)

theorem valid126 : ValidateLabels 51 126 data126 := by decide

def basis126 := checkedLabels (s := 51) (t := 126) (by decide) (by decide) data126 valid126

abbrev I0 (i : Fin 1) : Type := Fin (![0] i)

def L0 (i : Fin 1) : ComponentLabels U (support0 i) (I0 i) := by
  refine Fin.cases basis54 ?_ i
  intro i
  exact Fin.elim0 i

def idx0 (a : Sigma I0) : ℕ := (![0] a.1) + a.2.val

noncomputable def b0 {k : Type} [Field k] := sumCoordinates (k := k) U support0 I0 L0

abbrev I1 (i : Fin 3) : Type := Fin (![0, 0, 0] i)

def L1 (i : Fin 3) : ComponentLabels U (support1 i) (I1 i) := by
  refine Fin.cases basis118 ?_ i
  intro i
  refine Fin.cases basis38 ?_ i
  intro i
  refine Fin.cases basis62 ?_ i
  intro i
  exact Fin.elim0 i

def idx1 (a : Sigma I1) : ℕ := (![0, 0, 0] a.1) + a.2.val

noncomputable def b1 {k : Type} [Field k] := sumCoordinates (k := k) U support1 I1 L1

def z1 : Matrix (Sigma I0) (Sigma I1) ℤ :=
  coefficientMatrix support1 support0 I1 I0 L1 L0 intCoefficients1

theorem coord1 {k : Type} [Field k] (f : U.module k ⟶ term1) :
    b0 (f ≫ d1b) = (z1.map (Int.castRingHom k)).mulVecLin (b1 f) :=
  sumCoordinates_mulVec U support1 support0 I1 I0 L1 L0
    intCoefficients1 d1b coord_d1b f

abbrev I2 (i : Fin 4) : Type := Fin (![0, 0, 0, 0] i)

def L2 (i : Fin 4) : ComponentLabels U (support2 i) (I2 i) := by
  refine Fin.cases basis102 ?_ i
  intro i
  refine Fin.cases basis126 ?_ i
  intro i
  refine Fin.cases basis46 ?_ i
  intro i
  refine Fin.cases basis116 ?_ i
  intro i
  exact Fin.elim0 i

def idx2 (a : Sigma I2) : ℕ := (![0, 0, 0, 0] a.1) + a.2.val

noncomputable def b2 {k : Type} [Field k] := sumCoordinates (k := k) U support2 I2 L2

def z2 : Matrix (Sigma I1) (Sigma I2) ℤ :=
  coefficientMatrix support2 support1 I2 I1 L2 L1 intCoefficients2

theorem coord2 {k : Type} [Field k] (f : U.module k ⟶ term2) :
    b1 (f ≫ d2) = (z2.map (Int.castRingHom k)).mulVecLin (b2 f) :=
  sumCoordinates_mulVec U support2 support1 I2 I1 L2 L1
    intCoefficients2 d2 coord_d2 f

abbrev I3 (i : Fin 3) : Type := Fin (![0, 0, 0] i)

def L3 (i : Fin 3) : ComponentLabels U (support3 i) (I3 i) := by
  refine Fin.cases basis110 ?_ i
  intro i
  refine Fin.cases basis100 ?_ i
  intro i
  refine Fin.cases basis124 ?_ i
  intro i
  exact Fin.elim0 i

def idx3 (a : Sigma I3) : ℕ := (![0, 0, 0] a.1) + a.2.val

noncomputable def b3 {k : Type} [Field k] := sumCoordinates (k := k) U support3 I3 L3

def z3 : Matrix (Sigma I2) (Sigma I3) ℤ :=
  coefficientMatrix support3 support2 I3 I2 L3 L2 intCoefficients3

theorem coord3 {k : Type} [Field k] (f : U.module k ⟶ term3) :
    b2 (f ≫ d3) = (z3.map (Int.castRingHom k)).mulVecLin (b3 f) :=
  sumCoordinates_mulVec U support3 support2 I3 I2 L3 L2
    intCoefficients3 d3 coord_d3 f

abbrev I4 (i : Fin 1) : Type := Fin (![0] i)

def L4 (i : Fin 1) : ComponentLabels U (support4 i) (I4 i) := by
  refine Fin.cases basis108 ?_ i
  intro i
  exact Fin.elim0 i

def idx4 (a : Sigma I4) : ℕ := (![0] a.1) + a.2.val

noncomputable def b4 {k : Type} [Field k] := sumCoordinates (k := k) U support4 I4 L4

def z4 : Matrix (Sigma I3) (Sigma I4) ℤ :=
  coefficientMatrix support4 support3 I4 I3 L4 L3 intCoefficients4

theorem coord4 {k : Type} [Field k] (f : U.module k ⟶ ⨁ (family4 (k := k))) :
    b3 (f ≫ d4b) = (z4.map (Int.castRingHom k)).mulVecLin (b4 f) :=
  sumCoordinates_mulVec U support4 support3 I4 I3 L4 L3
    intCoefficients4 d4b coord_d4b f

def J1 : Matrix (Sigma I1) (Sigma I0) ℤ :=
  fun a b => ((#[] : Array (Array ℤ))[idx1 a]!)[idx0 b]!

def J2 : Matrix (Sigma I2) (Sigma I1) ℤ :=
  fun a b => ((#[] : Array (Array ℤ))[idx2 a]!)[idx1 b]!

def J3 : Matrix (Sigma I3) (Sigma I2) ℤ :=
  fun a b => ((#[] : Array (Array ℤ))[idx3 a]!)[idx2 b]!

def J4 : Matrix (Sigma I4) (Sigma I3) ℤ :=
  fun a b => ((#[] : Array (Array ℤ))[idx4 a]!)[idx3 b]!

theorem zero1 : z1 * z2 = 0 := by decide

theorem id1 : z2 * J2 + J1 * z1 = 1 := by decide

theorem zero2 : z2 * z3 = 0 := by decide

theorem id2 : z3 * J3 + J2 * z2 = 1 := by decide

theorem zero3 : z3 * z4 = 0 := by decide

theorem id3 : z4 * J4 + J3 * z3 = 1 := by decide

theorem exactTest {k : Type} [Field k] : ExactMaskTest (k := k) U where
  at3 := exact3_of_uniform U
    (hom_sigma_exact_of_contraction b4 b3 b2 d4b d3 z3 z4 J3 J4 coord3 coord4 zero3 id3)
  at2 := hom_sigma_exact_of_contraction b3 b2 b1 d3 d2 z2 z3 J2 J3 coord2 coord3 zero2 id2
  at1 := exact1_of_uniform U
    (hom_sigma_exact_of_contraction b2 b1 b0 d2 d1b z1 z2 J1 J2 coord1 coord2 zero1 id1)

theorem aug_id : z1 * J1 = 1 := by decide

theorem surj {k : Type} [Field k] :
    Function.Surjective (fun f : U.module k ⟶ term1 => f ≫ d1) :=
  surj1_of_uniform U (hom_sigma_surj_of_section b1 b0 d1b z1 J1 coord1 aug_id)

end P2506_01828.LadderCertificate.WidthFour.Test51

namespace P2506_01828.LadderCertificate.WidthFour.Test54

def U : ConvexSupport Grade := maskSupport 54 (by decide)

def data38 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (1, 1), (1, 0), (3, 0), (0, 1), (0, 1), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 2, 3, 0, 0, 1, 0, 0] (gradeIndex a)

theorem valid38 : ValidateLabels 54 38 data38 := by decide

def basis38 := checkedLabels (s := 54) (t := 38) (by decide) (by decide) data38 valid38

def data46 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (3, 0), (3, 0), (3, 0), (1, 1), (1, 0), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 1, 0, 3, 2, 0, 0] (gradeIndex a)

theorem valid46 : ValidateLabels 54 46 data46 := by decide

def basis46 := checkedLabels (s := 54) (t := 46) (by decide) (by decide) data46 valid46

def data54 : LabelData 1 where
  index a := ![none, some 0, some 0, none, some 0, some 0, none, none] (gradeIndex a)
  representative i := ![(1, 0)] i
  next a := ![(0, 0), (1, 0), (1, 0), (3, 0), (1, 1), (1, 0), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 1, 0, 2, 1, 0, 0] (gradeIndex a)

theorem valid54 : ValidateLabels 54 54 data54 := by decide

def basis54 := checkedLabels (s := 54) (t := 54) (by decide) (by decide) data54 valid54

def data62 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (3, 0), (3, 0), (3, 0), (1, 1), (1, 0), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 1, 0, 3, 2, 0, 0] (gradeIndex a)

theorem valid62 : ValidateLabels 54 62 data62 := by decide

def basis62 := checkedLabels (s := 54) (t := 62) (by decide) (by decide) data62 valid62

def data100 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (1, 0), (1, 0), (3, 0), (1, 1), (1, 0), (1, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 1, 0, 2, 1, 1, 0] (gradeIndex a)

theorem valid100 : ValidateLabels 54 100 data100 := by decide

def basis100 := checkedLabels (s := 54) (t := 100) (by decide) (by decide) data100 valid100

def data102 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (1, 1), (2, 1), (3, 0), (0, 1), (0, 1), (0, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 2, 2, 0, 0, 1, 1, 0] (gradeIndex a)

theorem valid102 : ValidateLabels 54 102 data102 := by decide

def basis102 := checkedLabels (s := 54) (t := 102) (by decide) (by decide) data102 valid102

def data108 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (1, 0), (1, 0), (1, 0), (1, 1), (1, 0), (1, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 1, 1, 2, 1, 1, 0] (gradeIndex a)

theorem valid108 : ValidateLabels 54 108 data108 := by decide

def basis108 := checkedLabels (s := 54) (t := 108) (by decide) (by decide) data108 valid108

def data110 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (3, 0), (3, 0), (3, 0), (1, 1), (1, 0), (1, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 1, 0, 3, 2, 2, 0] (gradeIndex a)

theorem valid110 : ValidateLabels 54 110 data110 := by decide

def basis110 := checkedLabels (s := 54) (t := 110) (by decide) (by decide) data110 valid110

def data116 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (1, 0), (1, 0), (3, 0), (1, 1), (1, 0), (1, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 1, 0, 2, 1, 1, 0] (gradeIndex a)

theorem valid116 : ValidateLabels 54 116 data116 := by decide

def basis116 := checkedLabels (s := 54) (t := 116) (by decide) (by decide) data116 valid116

def data118 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (2, 1), (2, 1), (3, 0), (2, 1), (2, 1), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 1, 0, 1, 1, 0, 0] (gradeIndex a)

theorem valid118 : ValidateLabels 54 118 data118 := by decide

def basis118 := checkedLabels (s := 54) (t := 118) (by decide) (by decide) data118 valid118

def data124 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (1, 0), (1, 0), (1, 0), (1, 1), (1, 0), (1, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 0, 1, 1, 2, 1, 1, 0] (gradeIndex a)

theorem valid124 : ValidateLabels 54 124 data124 := by decide

def basis124 := checkedLabels (s := 54) (t := 124) (by decide) (by decide) data124 valid124

def data126 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (3, 0), (3, 0), (3, 0), (1, 1), (1, 0), (1, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 1, 0, 3, 2, 2, 0] (gradeIndex a)

theorem valid126 : ValidateLabels 54 126 data126 := by decide

def basis126 := checkedLabels (s := 54) (t := 126) (by decide) (by decide) data126 valid126

abbrev I0 (i : Fin 1) : Type := Fin (![1] i)

def L0 (i : Fin 1) : ComponentLabels U (support0 i) (I0 i) := by
  refine Fin.cases basis54 ?_ i
  intro i
  exact Fin.elim0 i

def idx0 (a : Sigma I0) : ℕ := (![0] a.1) + a.2.val

noncomputable def b0 {k : Type} [Field k] := sumCoordinates (k := k) U support0 I0 L0

abbrev I1 (i : Fin 3) : Type := Fin (![0, 0, 0] i)

def L1 (i : Fin 3) : ComponentLabels U (support1 i) (I1 i) := by
  refine Fin.cases basis118 ?_ i
  intro i
  refine Fin.cases basis38 ?_ i
  intro i
  refine Fin.cases basis62 ?_ i
  intro i
  exact Fin.elim0 i

def idx1 (a : Sigma I1) : ℕ := (![0, 0, 0] a.1) + a.2.val

noncomputable def b1 {k : Type} [Field k] := sumCoordinates (k := k) U support1 I1 L1

def z1 : Matrix (Sigma I0) (Sigma I1) ℤ :=
  coefficientMatrix support1 support0 I1 I0 L1 L0 intCoefficients1

theorem coord1 {k : Type} [Field k] (f : U.module k ⟶ term1) :
    b0 (f ≫ d1b) = (z1.map (Int.castRingHom k)).mulVecLin (b1 f) :=
  sumCoordinates_mulVec U support1 support0 I1 I0 L1 L0
    intCoefficients1 d1b coord_d1b f

abbrev I2 (i : Fin 4) : Type := Fin (![0, 0, 0, 0] i)

def L2 (i : Fin 4) : ComponentLabels U (support2 i) (I2 i) := by
  refine Fin.cases basis102 ?_ i
  intro i
  refine Fin.cases basis126 ?_ i
  intro i
  refine Fin.cases basis46 ?_ i
  intro i
  refine Fin.cases basis116 ?_ i
  intro i
  exact Fin.elim0 i

def idx2 (a : Sigma I2) : ℕ := (![0, 0, 0, 0] a.1) + a.2.val

noncomputable def b2 {k : Type} [Field k] := sumCoordinates (k := k) U support2 I2 L2

def z2 : Matrix (Sigma I1) (Sigma I2) ℤ :=
  coefficientMatrix support2 support1 I2 I1 L2 L1 intCoefficients2

theorem coord2 {k : Type} [Field k] (f : U.module k ⟶ term2) :
    b1 (f ≫ d2) = (z2.map (Int.castRingHom k)).mulVecLin (b2 f) :=
  sumCoordinates_mulVec U support2 support1 I2 I1 L2 L1
    intCoefficients2 d2 coord_d2 f

abbrev I3 (i : Fin 3) : Type := Fin (![0, 0, 0] i)

def L3 (i : Fin 3) : ComponentLabels U (support3 i) (I3 i) := by
  refine Fin.cases basis110 ?_ i
  intro i
  refine Fin.cases basis100 ?_ i
  intro i
  refine Fin.cases basis124 ?_ i
  intro i
  exact Fin.elim0 i

def idx3 (a : Sigma I3) : ℕ := (![0, 0, 0] a.1) + a.2.val

noncomputable def b3 {k : Type} [Field k] := sumCoordinates (k := k) U support3 I3 L3

def z3 : Matrix (Sigma I2) (Sigma I3) ℤ :=
  coefficientMatrix support3 support2 I3 I2 L3 L2 intCoefficients3

theorem coord3 {k : Type} [Field k] (f : U.module k ⟶ term3) :
    b2 (f ≫ d3) = (z3.map (Int.castRingHom k)).mulVecLin (b3 f) :=
  sumCoordinates_mulVec U support3 support2 I3 I2 L3 L2
    intCoefficients3 d3 coord_d3 f

abbrev I4 (i : Fin 1) : Type := Fin (![0] i)

def L4 (i : Fin 1) : ComponentLabels U (support4 i) (I4 i) := by
  refine Fin.cases basis108 ?_ i
  intro i
  exact Fin.elim0 i

def idx4 (a : Sigma I4) : ℕ := (![0] a.1) + a.2.val

noncomputable def b4 {k : Type} [Field k] := sumCoordinates (k := k) U support4 I4 L4

def z4 : Matrix (Sigma I3) (Sigma I4) ℤ :=
  coefficientMatrix support4 support3 I4 I3 L4 L3 intCoefficients4

theorem coord4 {k : Type} [Field k] (f : U.module k ⟶ ⨁ (family4 (k := k))) :
    b3 (f ≫ d4b) = (z4.map (Int.castRingHom k)).mulVecLin (b4 f) :=
  sumCoordinates_mulVec U support4 support3 I4 I3 L4 L3
    intCoefficients4 d4b coord_d4b f

def J1 : Matrix (Sigma I1) (Sigma I0) ℤ :=
  fun a b => ((#[] : Array (Array ℤ))[idx1 a]!)[idx0 b]!

def J2 : Matrix (Sigma I2) (Sigma I1) ℤ :=
  fun a b => ((#[] : Array (Array ℤ))[idx2 a]!)[idx1 b]!

def J3 : Matrix (Sigma I3) (Sigma I2) ℤ :=
  fun a b => ((#[] : Array (Array ℤ))[idx3 a]!)[idx2 b]!

def J4 : Matrix (Sigma I4) (Sigma I3) ℤ :=
  fun a b => ((#[] : Array (Array ℤ))[idx4 a]!)[idx3 b]!

theorem zero1 : z1 * z2 = 0 := by decide

theorem id1 : z2 * J2 + J1 * z1 = 1 := by decide

theorem zero2 : z2 * z3 = 0 := by decide

theorem id2 : z3 * J3 + J2 * z2 = 1 := by decide

theorem zero3 : z3 * z4 = 0 := by decide

theorem id3 : z4 * J4 + J3 * z3 = 1 := by decide

theorem exactTest {k : Type} [Field k] : ExactMaskTest (k := k) U where
  at3 := exact3_of_uniform U
    (hom_sigma_exact_of_contraction b4 b3 b2 d4b d3 z3 z4 J3 J4 coord3 coord4 zero3 id3)
  at2 := hom_sigma_exact_of_contraction b3 b2 b1 d3 d2 z2 z3 J2 J3 coord2 coord3 zero2 id2
  at1 := exact1_of_uniform U
    (hom_sigma_exact_of_contraction b2 b1 b0 d2 d1b z1 z2 J1 J2 coord1 coord2 zero1 id1)

theorem diagonal {k : Type} [Field k] (f : term0 (k := k) ⟶ term1) : f ≫ d1 = 0 := by
  suffices hf : f = 0 by simp [hf]
  apply (b1 (k := k)).injective
  funext a
  obtain ⟨j, i⟩ := a
  fin_cases j <;> exact Fin.elim0 i

end P2506_01828.LadderCertificate.WidthFour.Test54

namespace P2506_01828.LadderCertificate.WidthFour.Test55

def U : ConvexSupport Grade := maskSupport 55 (by decide)

def data38 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (0, 0), (0, 0), (3, 0), (1, 1), (0, 0), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 1, 0, 2, 1, 0, 0] (gradeIndex a)

theorem valid38 : ValidateLabels 55 38 data38 := by decide

def basis38 := checkedLabels (s := 55) (t := 38) (by decide) (by decide) data38 valid38

def data46 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (0, 0), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 1, 1, 2, 1, 0, 0] (gradeIndex a)

theorem valid46 : ValidateLabels 55 46 data46 := by decide

def basis46 := checkedLabels (s := 55) (t := 46) (by decide) (by decide) data46 valid46

def data54 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (0, 0), (0, 0), (3, 0), (0, 0), (0, 0), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 1, 0, 1, 1, 0, 0] (gradeIndex a)

theorem valid54 : ValidateLabels 55 54 data54 := by decide

def basis54 := checkedLabels (s := 55) (t := 54) (by decide) (by decide) data54 valid54

def data62 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 1), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 1, 1, 1, 1, 0, 0] (gradeIndex a)

theorem valid62 : ValidateLabels 55 62 data62 := by decide

def basis62 := checkedLabels (s := 55) (t := 62) (by decide) (by decide) data62 valid62

def data100 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (2, 0), (0, 0), (3, 0), (1, 1), (0, 0), (0, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 2, 1, 0, 2, 1, 1, 0] (gradeIndex a)

theorem valid100 : ValidateLabels 55 100 data100 := by decide

def basis100 := checkedLabels (s := 55) (t := 100) (by decide) (by decide) data100 valid100

def data102 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (0, 0), (0, 0), (3, 0), (1, 1), (0, 0), (0, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 1, 0, 2, 1, 1, 0] (gradeIndex a)

theorem valid102 : ValidateLabels 55 102 data102 := by decide

def basis102 := checkedLabels (s := 55) (t := 102) (by decide) (by decide) data102 valid102

def data108 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (2, 0), (0, 0), (0, 0), (1, 1), (0, 0), (0, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 2, 1, 1, 2, 1, 1, 0] (gradeIndex a)

theorem valid108 : ValidateLabels 55 108 data108 := by decide

def basis108 := checkedLabels (s := 55) (t := 108) (by decide) (by decide) data108 valid108

def data110 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (0, 0), (0, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 1, 1, 2, 1, 1, 0] (gradeIndex a)

theorem valid110 : ValidateLabels 55 110 data110 := by decide

def basis110 := checkedLabels (s := 55) (t := 110) (by decide) (by decide) data110 valid110

def data116 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (2, 0), (0, 0), (3, 0), (0, 0), (0, 0), (0, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 2, 1, 0, 1, 1, 1, 0] (gradeIndex a)

theorem valid116 : ValidateLabels 55 116 data116 := by decide

def basis116 := checkedLabels (s := 55) (t := 116) (by decide) (by decide) data116 valid116

def data118 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (0, 0), (0, 0), (3, 0), (0, 0), (0, 0), (0, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 1, 0, 1, 1, 1, 0] (gradeIndex a)

theorem valid118 : ValidateLabels 55 118 data118 := by decide

def basis118 := checkedLabels (s := 55) (t := 118) (by decide) (by decide) data118 valid118

def data124 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 2, 1, 1, 1, 1, 1, 0] (gradeIndex a)

theorem valid124 : ValidateLabels 55 124 data124 := by decide

def basis124 := checkedLabels (s := 55) (t := 124) (by decide) (by decide) data124 valid124

def data126 : LabelData 0 where
  index a := ![none, none, none, none, none, none, none, none] (gradeIndex a)
  representative i := Fin.elim0 i
  next a := ![(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 1)] (gradeIndex a)
  depth a := ![0, 1, 1, 1, 1, 1, 1, 0] (gradeIndex a)

theorem valid126 : ValidateLabels 55 126 data126 := by decide

def basis126 := checkedLabels (s := 55) (t := 126) (by decide) (by decide) data126 valid126

abbrev I0 (i : Fin 1) : Type := Fin (![0] i)

def L0 (i : Fin 1) : ComponentLabels U (support0 i) (I0 i) := by
  refine Fin.cases basis54 ?_ i
  intro i
  exact Fin.elim0 i

def idx0 (a : Sigma I0) : ℕ := (![0] a.1) + a.2.val

noncomputable def b0 {k : Type} [Field k] := sumCoordinates (k := k) U support0 I0 L0

abbrev I1 (i : Fin 3) : Type := Fin (![0, 0, 0] i)

def L1 (i : Fin 3) : ComponentLabels U (support1 i) (I1 i) := by
  refine Fin.cases basis118 ?_ i
  intro i
  refine Fin.cases basis38 ?_ i
  intro i
  refine Fin.cases basis62 ?_ i
  intro i
  exact Fin.elim0 i

def idx1 (a : Sigma I1) : ℕ := (![0, 0, 0] a.1) + a.2.val

noncomputable def b1 {k : Type} [Field k] := sumCoordinates (k := k) U support1 I1 L1

def z1 : Matrix (Sigma I0) (Sigma I1) ℤ :=
  coefficientMatrix support1 support0 I1 I0 L1 L0 intCoefficients1

theorem coord1 {k : Type} [Field k] (f : U.module k ⟶ term1) :
    b0 (f ≫ d1b) = (z1.map (Int.castRingHom k)).mulVecLin (b1 f) :=
  sumCoordinates_mulVec U support1 support0 I1 I0 L1 L0
    intCoefficients1 d1b coord_d1b f

abbrev I2 (i : Fin 4) : Type := Fin (![0, 0, 0, 0] i)

def L2 (i : Fin 4) : ComponentLabels U (support2 i) (I2 i) := by
  refine Fin.cases basis102 ?_ i
  intro i
  refine Fin.cases basis126 ?_ i
  intro i
  refine Fin.cases basis46 ?_ i
  intro i
  refine Fin.cases basis116 ?_ i
  intro i
  exact Fin.elim0 i

def idx2 (a : Sigma I2) : ℕ := (![0, 0, 0, 0] a.1) + a.2.val

noncomputable def b2 {k : Type} [Field k] := sumCoordinates (k := k) U support2 I2 L2

def z2 : Matrix (Sigma I1) (Sigma I2) ℤ :=
  coefficientMatrix support2 support1 I2 I1 L2 L1 intCoefficients2

theorem coord2 {k : Type} [Field k] (f : U.module k ⟶ term2) :
    b1 (f ≫ d2) = (z2.map (Int.castRingHom k)).mulVecLin (b2 f) :=
  sumCoordinates_mulVec U support2 support1 I2 I1 L2 L1
    intCoefficients2 d2 coord_d2 f

abbrev I3 (i : Fin 3) : Type := Fin (![0, 0, 0] i)

def L3 (i : Fin 3) : ComponentLabels U (support3 i) (I3 i) := by
  refine Fin.cases basis110 ?_ i
  intro i
  refine Fin.cases basis100 ?_ i
  intro i
  refine Fin.cases basis124 ?_ i
  intro i
  exact Fin.elim0 i

def idx3 (a : Sigma I3) : ℕ := (![0, 0, 0] a.1) + a.2.val

noncomputable def b3 {k : Type} [Field k] := sumCoordinates (k := k) U support3 I3 L3

def z3 : Matrix (Sigma I2) (Sigma I3) ℤ :=
  coefficientMatrix support3 support2 I3 I2 L3 L2 intCoefficients3

theorem coord3 {k : Type} [Field k] (f : U.module k ⟶ term3) :
    b2 (f ≫ d3) = (z3.map (Int.castRingHom k)).mulVecLin (b3 f) :=
  sumCoordinates_mulVec U support3 support2 I3 I2 L3 L2
    intCoefficients3 d3 coord_d3 f

abbrev I4 (i : Fin 1) : Type := Fin (![0] i)

def L4 (i : Fin 1) : ComponentLabels U (support4 i) (I4 i) := by
  refine Fin.cases basis108 ?_ i
  intro i
  exact Fin.elim0 i

def idx4 (a : Sigma I4) : ℕ := (![0] a.1) + a.2.val

noncomputable def b4 {k : Type} [Field k] := sumCoordinates (k := k) U support4 I4 L4

def z4 : Matrix (Sigma I3) (Sigma I4) ℤ :=
  coefficientMatrix support4 support3 I4 I3 L4 L3 intCoefficients4

theorem coord4 {k : Type} [Field k] (f : U.module k ⟶ ⨁ (family4 (k := k))) :
    b3 (f ≫ d4b) = (z4.map (Int.castRingHom k)).mulVecLin (b4 f) :=
  sumCoordinates_mulVec U support4 support3 I4 I3 L4 L3
    intCoefficients4 d4b coord_d4b f

def J1 : Matrix (Sigma I1) (Sigma I0) ℤ :=
  fun a b => ((#[] : Array (Array ℤ))[idx1 a]!)[idx0 b]!

def J2 : Matrix (Sigma I2) (Sigma I1) ℤ :=
  fun a b => ((#[] : Array (Array ℤ))[idx2 a]!)[idx1 b]!

def J3 : Matrix (Sigma I3) (Sigma I2) ℤ :=
  fun a b => ((#[] : Array (Array ℤ))[idx3 a]!)[idx2 b]!

def J4 : Matrix (Sigma I4) (Sigma I3) ℤ :=
  fun a b => ((#[] : Array (Array ℤ))[idx4 a]!)[idx3 b]!

theorem zero1 : z1 * z2 = 0 := by decide

theorem id1 : z2 * J2 + J1 * z1 = 1 := by decide

theorem zero2 : z2 * z3 = 0 := by decide

theorem id2 : z3 * J3 + J2 * z2 = 1 := by decide

theorem zero3 : z3 * z4 = 0 := by decide

theorem id3 : z4 * J4 + J3 * z3 = 1 := by decide

theorem exactTest {k : Type} [Field k] : ExactMaskTest (k := k) U where
  at3 := exact3_of_uniform U
    (hom_sigma_exact_of_contraction b4 b3 b2 d4b d3 z3 z4 J3 J4 coord3 coord4 zero3 id3)
  at2 := hom_sigma_exact_of_contraction b3 b2 b1 d3 d2 z2 z3 J2 J3 coord2 coord3 zero2 id2
  at1 := exact1_of_uniform U
    (hom_sigma_exact_of_contraction b2 b1 b0 d2 d1b z1 z2 J1 J2 coord1 coord2 zero1 id1)

theorem aug_id : z1 * J1 = 1 := by decide

theorem surj {k : Type} [Field k] :
    Function.Surjective (fun f : U.module k ⟶ term1 => f ≫ d1) :=
  surj1_of_uniform U (hom_sigma_surj_of_section b1 b0 d1b z1 J1 coord1 aug_id)

end P2506_01828.LadderCertificate.WidthFour.Test55

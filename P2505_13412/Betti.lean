import P2505_13412.EndCurves

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300 P2506_01828
open scoped Classical BigOperators ZeroObject ENat

noncomputable section

namespace P2505_13412

variable {k : Type} [Field k]

def southwest (p : Grade2) : Grade2 := p - xyGrade
def southeast (p : Grade2) : Grade2 := p - yGrade
def northwest (p : Grade2) : Grade2 := p - xGrade

abbrev southwestFiber (M : Rep2 k) (p : Grade2) := M.obj (southwest p)
abbrev southeastFiber (M : Rep2 k) (p : Grade2) := M.obj (southeast p)
abbrev northwestFiber (M : Rep2 k) (p : Grade2) := M.obj (northwest p)

theorem southwest_le_southeast (p : Grade2) : southwest p ≤ southeast p := by
  change p.1 - 1 ≤ p.1 - 0 ∧ p.2 - 1 ≤ p.2 - 1
  omega

theorem southwest_le_northwest (p : Grade2) : southwest p ≤ northwest p := by
  change p.1 - 1 ≤ p.1 - 1 ∧ p.2 - 1 ≤ p.2 - 0
  omega

def koszulD2 (M : Rep2 k) (p : Grade2) :
    southwestFiber M p →ₗ[k] (northwestFiber M p × southeastFiber M p) :=
  (M.map (homOfLE (southwest_le_northwest p))).hom.prod
    (-(M.map (homOfLE (southwest_le_southeast p))).hom)

def koszulD1 (M : Rep2 k) (p : Grade2) :
    (northwestFiber M p × southeastFiber M p) →ₗ[k] M.obj p :=
  (xMap M).app p |>.hom.coprod ((yMap M).app p).hom

/-- Lemma 5.2, pp. 23–24. The commuting square supplies the Koszul relation. -/
theorem koszulD1_comp_D2 (M : Rep2 k) (p : Grade2) :
    (koszulD1 M p).comp (koszulD2 M p) = 0 := by
  sorry

def koszulH1 (M : Rep2 k) (p : Grade2) :
    Submodule k (LinearMap.ker (koszulD1 M p)) :=
  (koszulD2 M p).range.comap (koszulD1 M p).ker.subtype

/-- Lemma 5.2, pp. 23–24. Grade-wise Betti numbers come from the local Koszul homology. -/
def koszulBetti (M : Rep2 k) (i : ℕ) (p : Grade2) : ℕ :=
  match i with
  | 0 => Module.finrank k (M.obj p ⧸ (koszulD1 M p).range)
  | 1 => Module.finrank k ((koszulD1 M p).ker ⧸ koszulH1 M p)
  | 2 => Module.finrank k (koszulD2 M p).ker
  | _ + 3 => 0

/-- Section 2.4, p. 11. Local Koszul homology computes the generator multiplicities of a minimal free resolution. -/
theorem koszul_eq_minimal_generators (M : Rep2 k) (C : Resolution M) (n i : ℕ) (hC : C.IsMinRes n) (hi : i ≤ n)
    (p : Grade2) : koszulBetti M i p = fiberCard (C.g i) p := by
  sorry

abbrev UnitSquare := Fin 2 × Fin 2

scoped instance : SmallCategory UnitSquare := Preorder.smallCategory UnitSquare

def localSquare (p : Grade2) : UnitSquare →o Grade2 where
  toFun q := (p.1 - 1 + (q.1.val : ℤ), p.2 - 1 + (q.2.val : ℤ))
  monotone' := by
    intro a b h
    change p.1 - 1 + (a.1.val : ℤ) ≤ p.1 - 1 + (b.1.val : ℤ) ∧
      p.2 - 1 + (a.2.val : ℤ) ≤ p.2 - 1 + (b.2.val : ℤ)
    exact ⟨add_le_add_right (Int.ofNat_le.mpr h.1) _, add_le_add_right (Int.ofNat_le.mpr h.2) _⟩

inductive SquareKind
  | a | b | c | d | e | f | g | h | i | j | k
  deriving DecidableEq

def SquareKind.vertices (J : SquareKind) : Finset UnitSquare :=
  match J with
  | .a => {(0, 0)}
  | .b => {(1, 0)}
  | .c => {(0, 1)}
  | .d => {(1, 1)}
  | .e => {(0, 0), (0, 1)}
  | .f => {(0, 0), (1, 0)}
  | .g => {(0, 1), (1, 1)}
  | .h => {(1, 0), (1, 1)}
  | .i => {(0, 0), (1, 0), (0, 1)}
  | .j => {(1, 1), (1, 0), (0, 1)}
  | .k => Finset.univ

/-- Lemma 5.1, p. 23. Each listed support is convex in the square. -/
theorem SquareKind.convex (J : SquareKind) :
    ∀ a b c : UnitSquare, a ∈ J.vertices → c ∈ J.vertices → a ≤ b → b ≤ c → b ∈ J.vertices := by
  sorry

def SquareKind.rep (J : SquareKind) (k : Type) [Field k] : PMod UnitSquare k :=
  (⟨(↑J.vertices : Set UnitSquare), fun {_ _ _} => J.convex _ _ _⟩ : ConvexSupport UnitSquare).module k

def squareSum (k : Type) [Field k] (m : SquareKind → ℕ) : PMod UnitSquare k :=
  ∐ fun j : Σ J : SquareKind, Fin (m J) => j.1.rep k

/-- Lemma 5.1, p. 23. Every pointwise finite square is a unique sum of the eleven types. -/
theorem lemma5_1 (M : PMod UnitSquare k) (hM : PFD M) :
    ∃! m : SquareKind → ℕ, Nonempty (M ≅ squareSum k m) := by
  sorry

/-- Lemma 5.2, pp. 23–24. Koszul multiplicities are sums of the indicated local square types. -/
theorem lemma5_2 (M : Rep2 k) (hM : PFD M) (p : Grade2) (m : SquareKind → ℕ)
    (e : (localSquare p).monotone.functor ⋙ M ≅ squareSum k m) :
    koszulBetti M 0 p = m .d ∧ koszulBetti M 1 p = m .i + m .j + m .b + m .c ∧
      koszulBetti M 2 p = m .a := by
  sorry

/-- Lemma 5.2, p. 24. **Gap (error).** The equalizer counts more than type j. Use the intersection of the incoming images modulo the diagonal image. -/
theorem square_j_multiplicity (M : Rep2 k) (hM : PFD M) (p : Grade2) (m : SquareKind → ℕ)
    (e : (localSquare p).monotone.functor ⋙ M ≅ squareSum k m) :
    m .j = Module.finrank k (((xMap M).app p).hom.range ⊓ ((yMap M).app p).hom.range : Submodule k (M.obj p)) -
      Module.finrank k (((xyMap M).app p).hom.range) := by
  sorry

/-- Definition 3, pp. 5–6. Map the shifted vertical kernel into the shifted horizontal cokernel. -/
def topLeftMap (M : Rep2 k) : deathY M ⟶ shiftBack yGrade (birthX M) :=
  kernel.ι (yMap M) ≫ Functor.whiskerLeft _ (cokernel.π (xMap M))

/-- Definition 3, pp. 5–6. Exchange the coordinate directions for the bottom-right dot. -/
def bottomRightMap (M : Rep2 k) : deathX M ⟶ shiftBack xGrade (birthY M) :=
  kernel.ι (xMap M) ≫ Functor.whiskerLeft _ (cokernel.π (yMap M))

def topLeft (M : Rep2 k) : Rep2 k := image (topLeftMap M)
def bottomRight (M : Rep2 k) : Rep2 k := image (bottomRightMap M)

def DotRepresentation (M : Rep2 k) : Prop :=
  ∀ ⦃p q⦄ (hpq : p < q), M.map (homOfLE hpq.le) = 0

/-- Definition 3, pp. 5–6. The two images are dot representations. -/
theorem dots_are_dots (M : Rep2 k) : DotRepresentation (topLeft M) ∧
    DotRepresentation (bottomRight M) := by
  sorry

inductive CornerKind
  | convex | innerConvex | concave | innerConcave
  deriving DecidableEq

/-- Definition 5.3, p. 24. Corner tests use only the two neighboring grades in each direction. -/
def SpreadCurve.HasCorner (C : SpreadCurve) (kind : CornerKind) (p : Grade2) : Prop :=
  let S := C.toSpread.set
  p ∈ S ∧ match kind with
  | .convex => p - xGrade ∉ S ∧ p - yGrade ∉ S
  | .innerConvex => p + xGrade ∈ S ∧ p + yGrade ∈ S
  | .concave => p + xGrade ∉ S ∧ p + yGrade ∉ S
  | .innerConcave => p - xGrade ∈ S ∧ p - yGrade ∈ S

def CurveFamily.cornerCount (D : CurveFamily) (kind : CornerKind) (p : Grade2) : ℕ :=
  Nat.card {i : D.Index // (D.curve i).HasCorner kind p}

/-- Lemma 5.5, pp. 24–25. **Gap (typo).** The death square is translated by one diagonal step. -/
theorem lemma5_5 (M : Rep2 k) (hM : PFD M) (p : Grade2) (m b d : SquareKind → ℕ)
    (eM : (localSquare p).monotone.functor ⋙ M ≅ squareSum k m)
    (eB : (localSquare p).monotone.functor ⋙ birthXY M ≅ squareSum k b)
    (eD : (localSquare (p + xyGrade)).monotone.functor ⋙ deathXY M ≅ squareSum k d) :
    b .d = m .d ∧ b .j = m .j ∧ d .i = m .i ∧ d .a = m .a := by
  sorry

structure EndCurveBetti (M : Rep2 k) (hM : PFD M) : Prop where
  zero : ∀ p, koszulBetti M 0 p = (birthCurves M hM).cornerCount .convex p
  one : ∀ p, koszulBetti M 1 p =
    (deathCurves M hM).cornerCount .innerConvex p +
    (birthCurves M hM).cornerCount .innerConcave p +
    Module.finrank k ((topLeft M).obj p) + Module.finrank k ((bottomRight M).obj p)
  two : ∀ p, koszulBetti M 2 p = (deathCurves M hM).cornerCount .concave p
  dotTop : Nonempty (topLeft M ≅ topLeft (birthXY M))
  dotBottom : Nonempty (bottomRight M ≅ bottomRight (birthXY M))

/-- Theorem D, pp. 6 and 25. The curve corners and the two dot representations determine Betti tables. -/
theorem theoremD (M : Rep2 k) (hM : PFD M) : EndCurveBetti M hM := by
  sorry

def totalKoszulBetti (M : Rep2 k) (i : ℕ) : ℕ∞ :=
  ENat.card {q : Grade2 × ℕ // q.2 < koszulBetti M i q.1}

/-- Lemma B.7, p. 39. A quotient cannot increase the minimal number of generators. -/
theorem lemmaB_7 {M N : Rep2 k} (hM : FinitelyGenerated M) (f : M ⟶ N) [Epi f] :
    totalKoszulBetti N 0 ≤ totalKoszulBetti M 0 := by
  sorry

/-- Lemma B.8, p. 39. The kernel of a map of finite free modules needs at most as many generators as its domain. -/
theorem lemmaB_8 {p q : ℕ} (a : Fin p → Grade2) (b : Fin q → Grade2)
    (f : free k (Fin p) a ⟶ free k (Fin q) b) :
    FinitelyGenerated (kernel f) ∧ totalKoszulBetti (kernel f) 0 ≤ p := by
  sorry

/-- Corollary E, pp. 6 and 25–26. Each birth curve of a finitely generated module has a convex corner. -/
theorem corollaryE (M : Rep2 k) (hM : PFD M) (hfg : FinitelyGenerated M) :
    extendedCount M hM ≤ totalKoszulBetti M 0 := by
  sorry

end P2505_13412

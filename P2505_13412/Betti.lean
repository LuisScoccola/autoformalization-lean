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
  ext v
  change (M.map (homOfLE (sub_le_self p xGrade_nonneg))).hom
      ((M.map (homOfLE (southwest_le_northwest p))).hom v) +
    (M.map (homOfLE (sub_le_self p yGrade_nonneg))).hom
      (-(M.map (homOfLE (southwest_le_southeast p))).hom v) = 0
  erw [map_neg, ← sub_eq_add_neg]
  apply sub_eq_zero.mpr
  have h : M.map (homOfLE (southwest_le_northwest p)) ≫ (xMap M).app p =
      M.map (homOfLE (southwest_le_southeast p)) ≫ (yMap M).app p := by
    change M.map (homOfLE (southwest_le_northwest p)) ≫
        M.map (homOfLE (sub_le_self p xGrade_nonneg)) =
      M.map (homOfLE (southwest_le_southeast p)) ≫ M.map (homOfLE (sub_le_self p yGrade_nonneg))
    erw [← M.map_comp, ← M.map_comp]
    exact congrArg M.map (Subsingleton.elim _ _)
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) v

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
  cases J <;> decide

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

private theorem dot_image (M : Rep2 k) (a b : Grade2) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hstep : ∀ ⦃p q : Grade2⦄, p < q → p + a ≤ q ∨ p + b ≤ q) :
    DotRepresentation (image (kernel.ι (incoming M b hb) ≫
      Functor.whiskerLeft _ (cokernel.π (incoming M a ha)))) := by
  let A := incoming M a ha
  let B := incoming M b hb
  let C := cokernel A
  let ψ : kernel B ⟶ shiftBack b C := kernel.ι B ≫ Functor.whiskerLeft _ (cokernel.π A)
  change DotRepresentation (image ψ)
  intro p q hpq
  let r : p ⟶ q := homOfLE hpq.le
  let s : p - b ⟶ q - b := homOfLE (sub_le_sub_right hpq.le b)
  have hψ : ψ.app p ≫ (shiftBack b C).map r = 0 := by
    change ((kernel.ι B).app p ≫ (cokernel.π A).app (p - b)) ≫ C.map s = 0
    erw [Category.assoc, ← (cokernel.π A).naturality s]
    rcases hstep hpq with h | h
    · have hs : p - b ≤ q - b - a := le_sub_iff_add_le.mpr (by
        simpa only [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using sub_le_sub_right h b)
      have hm : M.map s = M.map (homOfLE hs) ≫ A.app (q - b) := by
        change M.map s = M.map (homOfLE hs) ≫ M.map (homOfLE (sub_le_self (q - b) ha))
        rw [← M.map_comp]
        exact congrArg M.map (Subsingleton.elim _ _)
      have hz : A.app (q - b) ≫ (cokernel.π A).app (q - b) = 0 :=
        NatTrans.congr_app (cokernel.condition A) _
      erw [hm, Category.assoc, hz, comp_zero]
    · have hs : p ≤ q - b := le_sub_iff_add_le.mpr h
      have hm : M.map s = B.app p ≫ M.map (homOfLE hs) := by
        change M.map s = M.map (homOfLE (sub_le_self p hb)) ≫ M.map (homOfLE hs)
        rw [← M.map_comp]
        exact congrArg M.map (Subsingleton.elim _ _)
      have hz : (kernel.ι B).app p ≫ B.app p = 0 := NatTrans.congr_app (kernel.condition B) _
      erw [hm, ← Category.assoc, ← Category.assoc, hz, zero_comp, zero_comp]
  have hf (t : Grade2) : (factorThruImage ψ).app t ≫ (image.ι ψ).app t = ψ.app t :=
    NatTrans.congr_app (image.fac ψ) t
  change (image ψ).map r = 0
  apply (cancel_mono ((image.ι ψ).app q)).mp
  apply (cancel_epi ((factorThruImage ψ).app p)).mp
  rw [zero_comp, comp_zero, (image.ι ψ).naturality r, ← Category.assoc, hf]
  exact hψ

/-- Definition 3, pp. 5–6. The two images are dot representations. -/
theorem dots_are_dots (M : Rep2 k) : DotRepresentation (topLeft M) ∧
    DotRepresentation (bottomRight M) := by
  have hstep ⦃p q : Grade2⦄ (h : p < q) : p + xGrade ≤ q ∨ p + yGrade ≤ q := by
    have hl := h.le
    have hn := h.ne
    change p.1 ≤ q.1 ∧ p.2 ≤ q.2 at hl
    change (p.1 + 1 ≤ q.1 ∧ p.2 + 0 ≤ q.2) ∨ (p.1 + 0 ≤ q.1 ∧ p.2 + 1 ≤ q.2)
    by_contra! hn'
    apply hn
    ext <;> omega
  exact ⟨dot_image M xGrade yGrade xGrade_nonneg yGrade_nonneg hstep,
    dot_image M yGrade xGrade yGrade_nonneg xGrade_nonneg (by intro p q h; exact (hstep h).symm)⟩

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
  obtain ⟨g, a, π, hπ⟩ := hM
  let : Epi π := hπ
  have hp (p : Grade2) : koszulBetti N 0 p ≤ koszulBetti M 0 p := by
    change Module.finrank k (N.obj p ⧸ (koszulD1 N p).range) ≤
      Module.finrank k (M.obj p ⧸ (koszulD1 M p).range)
    let : Module.Finite k ((free k (Fin g) a).obj p) :=
      inferInstanceAs (Module.Finite k (Finsupp.supported k k {i | a i ≤ p}))
    let : Module.Finite k (M.obj p) := Module.Finite.of_surjective (π.app p).hom
      ((ModuleCat.epi_iff_surjective (π.app p)).mp inferInstance)
    have hr : (koszulD1 M p).range ≤ (koszulD1 N p).range.comap (f.app p).hom := by
      rintro _ ⟨⟨u, v⟩, rfl⟩
      refine ⟨⟨(f.app (northwest p)).hom u, (f.app (southeast p)).hom v⟩, ?_⟩
      change (N.map (homOfLE (sub_le_self p xGrade_nonneg))).hom
          ((f.app (northwest p)).hom u) +
        (N.map (homOfLE (sub_le_self p yGrade_nonneg))).hom
          ((f.app (southeast p)).hom v) =
        (f.app p).hom ((M.map (homOfLE (sub_le_self p xGrade_nonneg))).hom u +
          (M.map (homOfLE (sub_le_self p yGrade_nonneg))).hom v)
      erw [map_add, naturality_apply, naturality_apply]
      rfl
    let F := (koszulD1 M p).range.mapQ (koszulD1 N p).range (f.app p).hom hr
    apply LinearMap.finrank_le_finrank_of_surjective (f := F)
    intro v
    obtain ⟨w, rfl⟩ := (koszulD1 N p).range.mkQ_surjective v
    obtain ⟨u, hu⟩ := (ModuleCat.epi_iff_surjective (f.app p)).mp inferInstance w
    exact ⟨(koszulD1 M p).range.mkQ u, by
      change (koszulD1 N p).range.mkQ ((f.app p).hom u) = (koszulD1 N p).range.mkQ w
      rw [show (f.app p).hom u = w from hu]⟩
  let F : {q : Grade2 × ℕ // q.2 < koszulBetti N 0 q.1} →
      {q : Grade2 × ℕ // q.2 < koszulBetti M 0 q.1} :=
    fun q => ⟨q.1, q.2.trans_le (hp q.1.1)⟩
  exact ENat.card_le_card_of_injective (f := F) fun _ _ h =>
    Subtype.ext (show _ from congrArg (fun q => q.1) h)

/-- Lemma B.8, p. 39. The kernel of a map of finite free modules needs at most as many generators as its domain. -/
theorem lemmaB_8 {p q : ℕ} (a : Fin p → Grade2) (b : Fin q → Grade2)
    (f : free k (Fin p) a ⟶ free k (Fin q) b) :
    FinitelyGenerated (kernel f) ∧ totalKoszulBetti (kernel f) 0 ≤ p := by
  sorry

private theorem convex_corner_of_lowerBound (C : SpreadCurve) (b : Grade2)
    (hb : ∀ q ∈ C.toSpread.set, b ≤ q) : ∃ p, C.HasCorner .convex p := by
  let S := (fun q : Grade2 => q.1 + q.2) '' C.toSpread.set
  have hS : BddBelow S := ⟨b.1 + b.2, by
    rintro _ ⟨q, hq, rfl⟩
    exact add_le_add (hb q hq).1 (hb q hq).2⟩
  obtain ⟨p, hp, he⟩ := Int.csInf_mem (C.toSpread.connected.1.image _) hS
  refine ⟨p, hp, ?_, ?_⟩
  · intro h
    have hl : sInf S ≤ (p - xGrade).1 + (p - xGrade).2 := csInf_le hS ⟨_, h, rfl⟩
    change p.1 + p.2 = sInf S at he
    change sInf S ≤ p.1 - 1 + (p.2 - 0) at hl
    omega
  · intro h
    have hl : sInf S ≤ (p - yGrade).1 + (p - yGrade).2 := csInf_le hS ⟨_, h, rfl⟩
    change p.1 + p.2 = sInf S at he
    change sInf S ≤ p.1 - 0 + (p.2 - 1) at hl
    omega

/-- Corollary E, pp. 6 and 25–26. Each birth curve of a finitely generated module has a convex corner. -/
theorem corollaryE (M : Rep2 k) (hM : PFD M) (hfg : FinitelyGenerated M) :
    extendedCount M hM ≤ totalKoszulBetti M 0 := by
  let D := (corollary3_5 M hM).1.1.choose
  let E := D.toCurveFamily
  have hlf : E.LocallyFinite := (corollary3_5 M hM).1.1.choose_spec
  have hbet (p : Grade2) : koszulBetti M 0 p = E.cornerCount .convex p :=
    (theoremD M hM).zero p
  obtain ⟨g, a, π, hπ⟩ := hfg
  let : Epi π := hπ
  obtain ⟨b, hb⟩ := Finite.bddBelow_range a
  let R (i : E.Index) := (E.curve i).module k
  let ρ (i : E.Index) : E.module k ⟶ R i :=
    Sigma.desc fun j => if hj : j = i then eqToHom (congrArg R hj) else 0
  have corner (i : E.Index) : ∃ p, (E.curve i).HasCorner .convex p := by
    apply convex_corner_of_lowerBound _ b
    intro p hp
    by_contra hn
    have hρ : Sigma.ι R i ≫ ρ i = 𝟙 (R i) := by
      dsimp only [ρ]
      erw [Sigma.ι_comp_desc]
      simp only [dite_eq_left rfl, eqToHom_refl]
      rfl
    let F : free k (Fin g) a ⟶ R i := ((π ≫ cokernel.π (xyMap M)) ≫ D.iso.hom) ≫ ρ i
    let : Epi F := epi_comp' (epi_comp' (epi_comp' hπ inferInstance)
      (epi_of_epi_fac D.iso.inv_hom_id)) (epi_of_epi_fac hρ)
    let U := (E.curve i).toSpread.toConvexSupport
    let x : U.value k p := ⟨1, by simp [ConvexSupport.value, show p ∈ U.set from hp]⟩
    obtain ⟨w, hw⟩ := (ModuleCat.epi_iff_surjective (F.app p)).mp inferInstance
      (show (R i).obj p from x)
    have hw0 : w = 0 := by
      apply Subtype.ext
      apply Finsupp.ext
      intro j
      by_contra hj
      apply hn (le_trans (hb ⟨j, rfl⟩) ?_)
      exact (Finsupp.mem_supported k w.val).mp w.property (Finsupp.mem_support_iff.mpr hj)
    have hx : x = 0 := by
      rw [hw0, map_zero] at hw
      exact hw.symm
    exact one_ne_zero (congrArg Subtype.val hx)
  let I (p : Grade2) := {i : E.Index // (E.curve i).HasCorner .convex p}
  let η (p : Grade2) : I p ≃ Fin (koszulBetti M 0 p) := by
    let : Finite {i : E.Index // p ∈ (E.curve i).toSpread.set} := hlf p
    let : Finite (I p) := Finite.of_injective
      (fun i : I p => (⟨i.1, i.2.1⟩ : {i : E.Index // p ∈ (E.curve i).toSpread.set}))
      (fun _ _ h => Subtype.ext (congrArg (fun j => j.1) h))
    let : Fintype (I p) := Fintype.ofFinite _
    exact Fintype.equivFinOfCardEq (by rw [hbet, CurveFamily.cornerCount, Nat.card_eq_fintype_card])
  let F : (Σ p : Grade2, I p) → {q : Grade2 × ℕ // q.2 < koszulBetti M 0 q.1} :=
    fun t => ⟨(t.1, (η t.1 t.2).val), (η t.1 t.2).isLt⟩
  have hF : Function.Injective F := by
    rintro ⟨p, i⟩ ⟨q, j⟩ h
    have h' := congrArg (fun t => t.1) h
    have hpq : p = q := congrArg Prod.fst h'
    subst q
    have hij : i = j := (η p).injective (Fin.ext (congrArg Prod.snd h'))
    cases hij
    rfl
  let G : E.Index → Σ p : Grade2, I p :=
    fun i => ⟨(corner i).choose, i, (corner i).choose_spec⟩
  have hG : Function.Injective G := fun _ _ h => congrArg (fun t => t.2.1) h
  exact ENat.card_le_card_of_injective (hF.comp hG)

end P2505_13412

import P2112_11901.Bottleneck
import P2112_11901.PresentationDistance

open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

def wassersteinPower (p : ℝ) (B C : Barcode n) : ℝ≥0∞ :=
  ⨅ e : B.ToType ≃ C.ToType,
    ((∑ i : B, ∑ j, (nndist (barcodeGrade i j) (barcodeGrade (e i) j) : ℝ≥0∞) ^ p) ^ (1 / p))

def signedWassersteinPower (p : ℝ≥0∞) (B C : SignedBarcode n) : ℝ≥0∞ :=
  if p = ⊤ then signedBottleneck B C
  else wassersteinPower p.toReal (B.positive + C.negative) (C.positive + B.negative)

def Labels.costPower {rows cols : ℕ} (p : ℝ≥0∞) (f g : Labels n rows cols) : ℝ≥0∞ :=
  if p = ⊤ then (Finset.univ.sup fun i => nndist (f.all i) (g.all i) : ℝ≥0)
  else (∑ i, ∑ j, (nndist (f.all i j) (g.all i j) : ℝ≥0∞) ^ p.toReal) ^ (1 / p.toReal)

def rawPresentationDistPower (p : ℝ≥0∞) (M N : PM n k) : ℝ≥0∞ :=
  ⨅ (rows : ℕ) (cols : ℕ) (A : Matrix (Fin rows) (Fin cols) k)
    (f : Labels n rows cols) (g : Labels n rows cols) (_ : f.Presents A M) (_ : g.Presents A N), f.costPower p g

def presentationDistPower (p : ℝ≥0∞) (M N : PM n k) : ℝ≥0∞ :=
  ⨆ (d : PM n k → PM n k → ℝ≥0∞) (_ : IsExtendedPseudodistance d)
    (_ : ∀ X Y, d X Y ≤ rawPresentationDistPower p X Y), d M N

/-- Question 9.1, p. 22. The proposition asked about by the source, not an asserted theorem. -/
def Question9_1 (n : ℕ) (k : Type) [Field k] (p : ℝ≥0∞) (_hp : 1 ≤ p) : Prop :=
  ∃ c : ℝ≥0, ∀ M N : PM n k, FinitelyPresented M → FinitelyPresented N →
    signedWassersteinPower p (bettiBarcode M) (bettiBarcode N) ≤
      (c : ℝ≥0∞) * presentationDistPower p M N

private theorem power_one (B C : SignedBarcode n) :
    signedWassersteinPower 1 B C = signedWasserstein B C := by
  simp [signedWassersteinPower, signedWasserstein, wassersteinPower, wasserstein, l1,
    ENNReal.ofNNReal_finsetSum]

private theorem power_self {p : ℝ} (hp : 0 < p) (B : Barcode n) :
    wassersteinPower p B B = 0 := by
  refine le_antisymm ((iInf_le _ (Equiv.refl _)).trans ?_) zero_le
  simp [ENNReal.zero_rpow_of_pos, hp]

private theorem power_single_grade {x : Grade n} (i : ({x} : Barcode n)) :
    barcodeGrade i = x :=
  Multiset.mem_singleton.mp (Multiset.coe_mem (x := i))

private theorem power_single {p : ℝ} (x y : Grade n) :
    wassersteinPower p {x} {y} =
      (∑ j, (nndist (x j) (y j) : ℝ≥0∞) ^ p) ^ (1 / p) := by
  have hcard (z : Grade n) : Fintype.card ({z} : Barcode n).ToType = 1 := by
    simp [Multiset.card_coe]
  let e := Fintype.equivOfCardEq ((hcard x).trans (hcard y).symm)
  have he (e : ({x} : Barcode n).ToType ≃ ({y} : Barcode n).ToType) :
      (∑ i : ({x} : Barcode n), ∑ j, (nndist (barcodeGrade i j)
        (barcodeGrade (e i) j) : ℝ≥0∞) ^ p) = ∑ j, (nndist (x j) (y j) : ℝ≥0∞) ^ p := by
    simp [power_single_grade, hcard]
  unfold wassersteinPower
  simp_rw [he]
  exact le_antisymm (iInf_le _ e) (le_iInf fun _ => le_rfl)

private theorem bottleneck_single (x y : Grade n) :
    bottleneck {x} {y} = (nndist x y : ℝ≥0∞) := by
  obtain ⟨i, j, hd⟩ := bottleneck_eq_edge_cost ({x} : Barcode n) {y} (by simp) (by simp)
  simpa only [power_single_grade] using hd

private theorem power_cons_grade (x y : Grade n) (i : Option ({y} : Barcode n).ToType) :
    barcodeGrade ((Multiset.consEquiv (m := ({y} : Barcode n)) (v := x)).symm i) =
      i.elim x (fun _ => y) := by
  cases i with
  | none => rfl
  | some j => exact power_single_grade j

private theorem powerPair (a b c d : Grade n) :
    ∃ e : (a ::ₘ ({b} : Barcode n)).ToType ≃ (c ::ₘ ({d} : Barcode n)).ToType,
      (∀ i, (barcodeGrade i, barcodeGrade (e i)) =
        (Multiset.consEquiv (v := a) i).elim (a, c) (fun _ => (b, d))) ∧
      ∀ F : Grade n → Grade n → ℝ≥0∞,
        (∑ i, F (barcodeGrade i) (barcodeGrade (e i))) = F a c + F b d := by
  let f : ({b} : Barcode n).ToType ≃ ({d} : Barcode n).ToType :=
    Fintype.equivOfCardEq (by simp [Multiset.card_coe])
  let u := Multiset.consEquiv (m := ({b} : Barcode n)) (v := a)
  let v := Multiset.consEquiv (m := ({d} : Barcode n)) (v := c)
  let e := u.trans (f.optionCongr.trans v.symm)
  have he (i : Option ({b} : Barcode n).ToType) :
      (barcodeGrade (u.symm i), barcodeGrade (e (u.symm i))) =
        i.elim (a, c) (fun _ => (b, d)) := by
    change (barcodeGrade (u.symm i), barcodeGrade (v.symm (f.optionCongr (u (u.symm i))))) = _
    rw [Equiv.apply_symm_apply]
    cases i <;> simp only [u, v, Equiv.optionCongr_apply, Option.map_none, Option.map_some,
      power_cons_grade, Option.elim_none, Option.elim_some]
  refine ⟨e, ?_, fun F => ?_⟩
  · intro j
    obtain ⟨i, rfl⟩ := u.symm.surjective j
    simpa only [← show u = Multiset.consEquiv (v := a) from rfl, Equiv.apply_symm_apply] using he i
  · calc
      _ = ∑ i : Option ({b} : Barcode n).ToType, i.elim (F a c) (fun _ => F b d) :=
        (Fintype.sum_equiv u.symm (fun i => i.elim (F a c) (fun _ => F b d))
          (fun j => F (barcodeGrade j) (barcodeGrade (e j))) (by
            intro i
            have hh := congrArg (fun z : Grade n × Grade n => F z.1 z.2) (he i)
            cases i <;> exact hh.symm)).symm
      _ = _ := by simp [Fintype.sum_option, Multiset.card_coe]

private theorem powerEdge_single (i : Fin n) (x y p : ℝ) (hp : 0 < p) :
    (∑ j, (nndist ((Pi.single i x : Grade n) j) ((Pi.single i y : Grade n) j) : ℝ≥0∞) ^ p) =
      (nndist x y : ℝ≥0∞) ^ p := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji, ENNReal.zero_rpow_of_pos hp]
  · simp

private theorem nndist_grade_single (i : Fin n) (x y : ℝ) :
    nndist (Pi.single i x : Grade n) (Pi.single i y : Grade n) = nndist x y := by
  refine le_antisymm (nndist_pi_le_iff.mpr fun j => ?_) ?_
  · by_cases h : j = i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne h]
  · simpa using nndist_le_pi_nndist (Pi.single i x : Grade n) (Pi.single i y : Grade n) i

/-- Section 9, p. 22. For positive dimension the signed `p`-cost satisfies the triangle
inequality exactly for `p = 1`. Results used: Proposition 6.2 and the two-step chain
with locations zero, one, and two in a single coordinate. -/
theorem signedWassersteinPower_triangle_iff (hn : 1 ≤ n) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    HasTriangle (signedWassersteinPower (n := n) p) ↔ p = 1 := by
  constructor
  · intro ht
    by_contra hne
    let i : Fin n := ⟨0, by omega⟩
    let a : Grade n := Pi.single i 0
    let b : Grade n := Pi.single i 1
    let c : Grade n := Pi.single i 2
    let X : SignedBarcode n := ⟨{a}, 0⟩
    let Y : SignedBarcode n := ⟨a ::ₘ {b}, {b}⟩
    let Z : SignedBarcode n := ⟨{c}, 0⟩
    have hb : ({c} : Barcode n) + {b} = b ::ₘ {c} := by
      rw [add_comm, ← Multiset.cons_zero, Multiset.cons_add, zero_add]
    have ha : ({a} : Barcode n) + {b} = a ::ₘ {b} := by
      rw [← Multiset.cons_zero, Multiset.cons_add, zero_add]
    have h01 : nndist (0 : ℝ) 1 = 1 := by
      apply NNReal.eq
      norm_num [coe_nndist, Real.dist_eq]
    have h12 : nndist (1 : ℝ) 2 = 1 := by
      apply NNReal.eq
      norm_num [coe_nndist, Real.dist_eq]
    have h02 : nndist (0 : ℝ) 2 = 2 := by
      apply NNReal.eq
      norm_num [coe_nndist, Real.dist_eq]
    obtain ⟨e, he, hsum⟩ := powerPair a b b c
    have ht := ht X Y Z
    by_cases htop : p = ⊤
    · have hXY : signedBottleneck X Y = 0 := by
        simp only [signedBottleneck, X, Y, add_zero, ha]
        refine le_antisymm ?_ zero_le
        exact (bottleneck_le_iff_bijectionWithin _ _ 0).mpr ⟨Equiv.refl _, by simp⟩
      have hXZ : signedBottleneck X Z = 2 := by
        simp only [signedBottleneck, X, Z, add_zero]
        rw [bottleneck_single a c]
        change (nndist (Pi.single i 0 : Grade n) (Pi.single i 2 : Grade n) : ℝ≥0∞) = 2
        rw [nndist_grade_single, h02]
        norm_num
      have hYZ : signedBottleneck Y Z ≤ 1 := by
        simp only [signedBottleneck, Y, Z, add_zero, hb]
        refine (bottleneck_le_iff_bijectionWithin _ _ 1).mpr ⟨e, fun j => ?_⟩
        have hj := congrArg (fun z : Grade n × Grade n => nndist z.1 z.2) (he j)
        cases hm : Multiset.consEquiv (v := a) j with
        | none =>
          simp only [hm, Option.elim_none] at hj
          exact (hj.trans ((nndist_grade_single i 0 1).trans h01)).le
        | some _ =>
          simp only [hm, Option.elim_some] at hj
          exact (hj.trans ((nndist_grade_single i 1 2).trans h12)).le
      simp only [signedWassersteinPower, htop, ↓reduceIte, hXY, hXZ, zero_add] at ht
      exact (not_le_of_gt (by norm_num : (1 : ℝ≥0∞) < 2)) (ht.trans hYZ)
    · have hp' : 1 < p.toReal := by
        rw [← ENNReal.toReal_one]
        exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).mpr
          (lt_of_le_of_ne hp (Ne.symm hne))
      have hpos : 0 < p.toReal := zero_lt_one.trans hp'
      have hXY : wassersteinPower p.toReal (X.positive + Y.negative) (Y.positive + X.negative) = 0 := by
        simpa only [X, Y, add_zero, ha] using power_self hpos (a ::ₘ {b})
      have hXZ : wassersteinPower p.toReal (X.positive + Z.negative) (Z.positive + X.negative) = 2 := by
        simp only [X, Z, add_zero]
        rw [power_single (p := p.toReal) a c]
        simp only [a, c, powerEdge_single i 0 2 p.toReal hpos, h02, ENNReal.coe_ofNat,
          one_div, ENNReal.rpow_rpow_inv hpos.ne']
      have hYZ : wassersteinPower p.toReal (Y.positive + Z.negative) (Z.positive + Y.negative) ≤
          (2 : ℝ≥0∞) ^ (1 / p.toReal) := by
        simp only [Y, Z, add_zero, hb]
        unfold wassersteinPower
        refine (iInf_le _ e).trans ?_
        rw [hsum (fun x y => ∑ j, (nndist (x j) (y j) : ℝ≥0∞) ^ p.toReal)]
        simp only [a, b, c, powerEdge_single i 0 1 p.toReal hpos,
          powerEdge_single i 1 2 p.toReal hpos, h01, h12, ENNReal.coe_one,
          ENNReal.one_rpow, one_add_one_eq_two, le_rfl]
      simp only [signedWassersteinPower, htop, ↓reduceIte, hXY, hXZ, zero_add] at ht
      apply (not_le_of_gt ?_) (ht.trans hYZ)
      simpa only [ENNReal.rpow_one] using ENNReal.rpow_lt_rpow_of_exponent_lt
        (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num) ((div_lt_one hpos).mpr hp')
  · rintro rfl B C D
    simpa only [power_one] using proposition6_2_pseudodistance (n := n) |>.2 B C D

private theorem wassersteinPower_le_of_bijectionWithin {p : ℝ} (hp : 0 < p)
    {B C : Barcode n} {ε : ℝ≥0} (h : BijectionWithin B C ε) :
    wassersteinPower p B C ≤ ((n * B.card : ℕ) : ℝ≥0∞) ^ (1 / p) * ε := by
  obtain ⟨e, he⟩ := h
  have hb (i : B) (j : Fin n) :
      (nndist (barcodeGrade i j) (barcodeGrade (e i) j) : ℝ≥0∞) ^ p ≤ (ε : ℝ≥0∞) ^ p :=
    ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.mpr
      ((nndist_le_pi_nndist (barcodeGrade i) (barcodeGrade (e i)) j).trans (he i))) hp.le
  refine (iInf_le _ e).trans ?_
  calc
    _ ≤ (∑ _ : B, ∑ _ : Fin n, (ε : ℝ≥0∞) ^ p) ^ (1 / p) :=
      ENNReal.rpow_le_rpow (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hb i j)
        (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Multiset.card_coe,
        nsmul_eq_mul]
      rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_comm B.card n,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div,
        ENNReal.rpow_rpow_inv hp.ne']

/-- Section 9, p. 23. For equal-size crossed barcodes, the power cost is bounded by the
bottleneck cost times `(n K)^(1/p)`. Results used: the pointwise norm comparison. -/
theorem powerCost_le_bottleneck {p : ℝ} (hp : 1 ≤ p) (B C : SignedBarcode n)
    (h : (B.positive + C.negative).card = (C.positive + B.negative).card) :
    signedWassersteinPower (ENNReal.ofReal p) B C ≤
      ((n * (B.positive + C.negative).card : ℕ) : ℝ≥0∞) ^ (1 / p) * signedBottleneck B C := by
  have hp' : 0 < p := lt_of_lt_of_le zero_lt_one hp
  unfold signedWassersteinPower signedBottleneck
  rw [ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp'.le]
  generalize B.positive + C.negative = U at h ⊢
  generalize C.positive + B.negative = V at h ⊢
  by_cases hu : U.card = 0
  · have hv : V.card = 0 := h.symm.trans hu
    have hU := Multiset.card_eq_zero.mp hu
    have hV := Multiset.card_eq_zero.mp hv
    subst U
    subst V
    have hz : BijectionWithin (0 : Barcode n) 0 0 := by
      refine ⟨Equiv.refl _, fun i => ?_⟩
      simp
    exact (wassersteinPower_le_of_bijectionWithin hp' hz).trans (by simp)
  · obtain ⟨i, j, hd⟩ := bottleneck_eq_edge_cost U V h (Nat.pos_of_ne_zero hu)
    rw [hd]
    exact wassersteinPower_le_of_bijectionWithin hp'
      ((bottleneck_le_iff_bijectionWithin _ _ _).mp hd.le)

/-- Section 9, p. 23. **Gap (error).** The printed comparison lacks the coordinate
factor `n^(1/p)`. Two opposite corners of the unit square refute it at `p = 1`. -/
theorem powerCost_printed_factor_counterexample :
    ∃ B C : SignedBarcode 2, (B.positive + C.negative).card = 1 ∧
      (C.positive + B.negative).card = 1 ∧ signedBottleneck B C = 1 ∧
      signedWassersteinPower 1 B C = 2 := by
  let a : Grade 2 := fun _ => 0
  let b : Grade 2 := fun _ => 1
  have hd : nndist (0 : ℝ) 1 = 1 := by
    apply NNReal.eq
    norm_num [coe_nndist, Real.dist_eq]
  refine ⟨⟨{a}, 0⟩, ⟨{b}, 0⟩, by simp, by simp, ?_, ?_⟩
  · simp only [signedBottleneck, add_zero, bottleneck_single, ← ENNReal.coe_one]
    congr 1
    refine le_antisymm (nndist_pi_le_iff.mpr fun _ => hd.le) ?_
    exact hd.ge.trans (nndist_le_pi_nndist a b 0)
  · rw [signedWassersteinPower, ite_eq_right ENNReal.one_ne_top, ENNReal.toReal_one]
    simp only [add_zero]
    rw [power_single (p := 1) a b]
    simp only [Fin.sum_univ_two, a, b, hd, ENNReal.coe_one, one_add_one_eq_two, div_one,
      ENNReal.rpow_one]

open CategoryTheory P2410_22242 in
private theorem power_free_shift {I : Type} {g h : I → Grade n} {a : Grade n}
    (hg : ∀ i, h i ≤ g i + a) :
    ∃ φ : free k I g ⟶ shift a (free k I h), ∀ r x, ((φ.app r).hom x).val = x.val := by
  let φ : free k I g ⟶ shift a (free k I h) :=
    { app := fun r => ModuleCat.ofHom (Submodule.inclusion (Finsupp.supported_mono
        (fun i (hi : g i ≤ r) => (hg i).trans (add_le_add_left hi a))))
      naturality := by intros; ext x; exact Subtype.ext rfl }
  exact ⟨φ, fun _ _ => rfl⟩

open CategoryTheory P2410_22242 in
private theorem power_relation_commutes {r c : ℕ} (A : Matrix (Fin r) (Fin c) k)
    (f g : Labels n r c) (hf : f.Homogeneous A) (hg : g.Homogeneous A) {a : Grade n}
    {φ : free k (Fin r) f.row ⟶ shift a (free k (Fin r) g.row)}
    {ψ : free k (Fin c) f.col ⟶ shift a (free k (Fin c) g.col)}
    (hφ : ∀ x y, ((φ.app x).hom y).val = y.val) (hψ : ∀ x y, ((ψ.app x).hom y).val = y.val)
    (hc : ∀ j, g.col j ≤ f.col j + a) :
    f.relation A hf ≫ φ = ψ ≫ shiftMap a (g.relation A hg) := by
  apply free_hom_ext
  intro j
  apply Subtype.ext
  change ((φ.app (f.col j)).hom (((f.relation A hf).app (f.col j)).hom (gen _ f.col j))).val =
    (((g.relation A hg).app (f.col j + a)).hom ((ψ.app (f.col j)).hom (gen _ f.col j))).val
  have hj : (ψ.app (f.col j)).hom (gen _ f.col j) =
      ((free k _ g.col).map (homOfLE (hc j))).hom (gen _ g.col j) :=
    Subtype.ext (hψ _ _)
  rw [hj, app_map_gen (g.relation A hg) j (hc j), hφ]
  change (((f.relation A hf).app (f.col j)).hom (gen _ f.col j)).val =
    (((g.relation A hg).app (g.col j)).hom (gen _ g.col j)).val
  let v : Fin c → Fin r →₀ k := fun m => Finsupp.equivFunOnFinite.symm (fun i => A i m)
  have hval (u : Labels n r c) (hu : u.Homogeneous A) :
      (((u.relation A hu).app (u.col j)).hom (gen _ u.col j)).val = v j :=
    congrArg Subtype.val (freeDesc_gen (free k _ u.row) u.col
      (fun m => ⟨v m, freeMap_mem u.row u.col v (u.column_supported A hu) m⟩) j)
  rw [hval f hf, hval g hg]

open CategoryTheory in
private theorem power_naturality {U V : PM n k} (q : U ⟶ V) {r s : Grade n}
    (m : r ⟶ s) (x : U.obj r) :
    (q.app s).hom ((U.map m).hom x) = (V.map m).hom ((q.app r).hom x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (q.naturality m)) x

open CategoryTheory P2410_22242 in
private theorem power_desc {U V W : PM n k} (q : U ⟶ V) (hq : IsSurj q) (t : U ⟶ W)
    (h : ∀ r, LinearMap.ker (q.app r).hom ≤ LinearMap.ker (t.app r).hom) :
    ∃ u : V ⟶ W, ∀ r x, (u.app r).hom ((q.app r).hom x) = (t.app r).hom x := by
  let app (r : Grade n) : V.obj r ⟶ W.obj r := ModuleCat.ofHom
    (((q.app r).hom.liftOfSurjective (hq r)) ⟨(t.app r).hom, h r⟩)
  have he (r : Grade n) (x : U.obj r) :
      (app r).hom ((q.app r).hom x) = (t.app r).hom x :=
    LinearMap.equivOfSurjective_apply (hq r) (h r)
  refine ⟨⟨app, ?_⟩, he⟩
  intro r s m
  ext y
  obtain ⟨x, rfl⟩ := hq r y
  change (app s).hom ((V.map m).hom ((q.app r).hom x)) =
    (W.map m).hom ((app r).hom ((q.app r).hom x))
  rw [← power_naturality q, he, he, power_naturality t]

open CategoryTheory P2410_22242 in
private theorem power_free_desc {r c : ℕ} {M N : PM n k} {A : Matrix (Fin r) (Fin c) k}
    {f g : Labels n r c} (hf : f.Homogeneous A) (hg : g.Homogeneous A)
    {q : free k (Fin r) f.row ⟶ M} {s : free k (Fin r) g.row ⟶ N}
    (hq : IsSurj q) (eq : ExactAt (f.relation A hf) q) (es : ExactAt (g.relation A hg) s)
    {a : Grade n} (hr : ∀ i, g.row i ≤ f.row i + a) (hc : ∀ j, g.col j ≤ f.col j + a) :
    ∃ (u : M ⟶ shift a N) (φ : free k (Fin r) f.row ⟶ shift a (free k (Fin r) g.row)),
      (∀ x y, ((φ.app x).hom y).val = y.val) ∧ ∀ x y,
        (u.app x).hom ((q.app x).hom y) = (s.app (x + a)).hom ((φ.app x).hom y) := by
  obtain ⟨φ, hφ⟩ := power_free_shift (k := k) hr
  obtain ⟨ψ, hψ⟩ := power_free_shift (k := k) hc
  obtain ⟨u, hu⟩ := power_desc q hq (φ ≫ shiftMap a s) (by
    intro x y hy
    rw [← eq x] at hy
    obtain ⟨z, rfl⟩ := hy
    have hh := power_relation_commutes A f g hf hg hφ hψ hc
    have he := LinearMap.congr_fun (congrArg
      (fun t : free k (Fin c) f.col ⟶ shift a (free k (Fin r) g.row) => (t.app x).hom) hh) z
    change (φ.app x).hom (((f.relation A hf).app x).hom z) =
      ((g.relation A hg).app (x + a)).hom ((ψ.app x).hom z) at he
    rw [LinearMap.mem_ker]
    change (s.app (x + a)).hom ((φ.app x).hom (((f.relation A hf).app x).hom z)) = 0
    rw [he, ← LinearMap.mem_ker, ← es (x + a)]
    exact ⟨_, rfl⟩)
  exact ⟨u, φ, hφ, hu⟩

open CategoryTheory P2410_22242 in
private theorem power_presentation_interleaved {r c : ℕ} {M N : PM n k}
    {A : Matrix (Fin r) (Fin c) k} {f g : Labels n r c} (hf : f.Presents A M) (hg : g.Presents A N)
    {ε : ℝ≥0} (h : ∀ i, nndist (f.all i) (g.all i) ≤ ε) : Interleaved M N ε := by
  let a := diagonal n ε
  have ha : 0 ≤ a := fun _ => NNReal.coe_nonneg ε
  have hgrade {x y : Grade n} (hxy : nndist x y ≤ ε) : y ≤ x + a := by
    intro j
    have hj : |x j - y j| ≤ (ε : ℝ) := by
      simpa only [coe_nndist, Real.dist_eq] using
        NNReal.coe_le_coe.mpr ((nndist_le_pi_nndist x y j).trans hxy)
    change y j ≤ x j + (ε : ℝ)
    linarith [(abs_le.mp hj).1]
  have hr (i : Fin r) : g.row i ≤ f.row i + a := hgrade (h (Sum.inl i))
  have hc (j : Fin c) : g.col j ≤ f.col j + a := hgrade (h (Sum.inr j))
  have hr' (i : Fin r) : f.row i ≤ g.row i + a := hgrade
    (by simpa only [Labels.all, Sum.elim_inl, nndist_comm] using h (Sum.inl i))
  have hc' (j : Fin c) : f.col j ≤ g.col j + a := hgrade
    (by simpa only [Labels.all, Sum.elim_inr, nndist_comm] using h (Sum.inr j))
  obtain ⟨hf, q, hq, eq⟩ := hf
  obtain ⟨hg, s, hs, es⟩ := hg
  obtain ⟨u, φ, hφ, hu⟩ := power_free_desc hf hg hq eq es hr hc
  obtain ⟨v, ψ, hψ, hv⟩ := power_free_desc hg hf hs es eq hr' hc'
  have hround {U V : PM n k} {b d : Fin r → Grade n} {π : free k (Fin r) b ⟶ U}
      {σ : free k (Fin r) d ⟶ V} (hπ : IsSurj π)
      {α : U ⟶ shift a V} {β : V ⟶ shift a U}
      {fwd : free k (Fin r) b ⟶ shift a (free k (Fin r) d)}
      {bwd : free k (Fin r) d ⟶ shift a (free k (Fin r) b)}
      (hfwd : ∀ x y, ((fwd.app x).hom y).val = y.val)
      (hbwd : ∀ x y, ((bwd.app x).hom y).val = y.val)
      (hα : ∀ x y, (α.app x).hom ((π.app x).hom y) = (σ.app (x + a)).hom ((fwd.app x).hom y))
      (hβ : ∀ x y, (β.app x).hom ((σ.app x).hom y) = (π.app (x + a)).hom ((bwd.app x).hom y))
      (x : Grade n) (hx : x ≤ x + a + a) :
      α.app x ≫ β.app (x + a) = step U hx := by
    ext z
    obtain ⟨y, rfl⟩ := hπ x z
    change (β.app (x + a)).hom ((α.app x).hom ((π.app x).hom y)) =
      (U.map (homOfLE hx)).hom ((π.app x).hom y)
    have h1 := congrArg (β.app (x + a)).hom (hα x y)
    have h2 := hβ (x + a) ((fwd.app x).hom y)
    have h3 : (bwd.app (x + a)).hom ((fwd.app x).hom y) =
        ((free k (Fin r) b).map (homOfLE hx)).hom y :=
      Subtype.ext ((hbwd _ _).trans (hfwd _ _))
    exact h1.trans (h2.trans ((congrArg (π.app (x + a + a)).hom h3).trans
      (power_naturality π (homOfLE hx) y)))
  exact ⟨⟨ha, ha, u, v, fun x => hround hq hφ hψ hu hv x _,
    fun x => hround hs hψ hφ hv hu x _⟩⟩

private theorem power_interleavingDist_le {M N : PM n k} {ε : ℝ≥0}
    (h : Interleaved M N ε) : interleavingDist M N ≤ ε :=
  iInf_le_of_le ε (iInf_le _ h)

open CategoryTheory in
private theorem power_interleavingDist_pseudo :
    IsExtendedPseudodistance (interleavingDist (n := n) (k := k)) := by
  refine ⟨⟨?_, ?_⟩, interleavingDist_triangle⟩
  · intro M
    apply le_antisymm _ zero_le
    rw [← ENNReal.coe_zero]
    apply power_interleavingDist_le
    let a := diagonal n 0
    have ha : 0 ≤ a := fun _ => le_rfl
    have hx (x : Grade n) : x ≤ x + a := le_add_of_nonneg_right ha
    have hcomp (x : Grade n) : (shiftUnit M ha).app x ≫ (shiftUnit M ha).app (x + a) =
        step M ((hx x).trans (hx (x + a))) := by
      change M.map (homOfLE (hx x)) ≫ M.map (homOfLE (hx (x + a))) = _
      rw [← M.map_comp]
      rfl
    exact ⟨⟨ha, ha, shiftUnit M ha, shiftUnit M ha, hcomp, hcomp⟩⟩
  · have hs (M N : PM n k) : interleavingDist M N ≤ interleavingDist N M := by
      refine le_iInf fun ε => le_iInf fun ⟨u⟩ => ?_
      exact power_interleavingDist_le
        ⟨⟨u.nonnegRight, u.nonnegLeft, u.backward, u.forward,
          u.backward_forward, u.forward_backward⟩⟩
    exact fun M N => le_antisymm (hs M N) (hs N M)

private theorem power_sup_le_costPower {r c : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (f g : Labels n r c) :
    ((Finset.univ.sup fun i => nndist (f.all i) (g.all i) : ℝ≥0) : ℝ≥0∞) ≤ f.costPower p g := by
  by_cases ht : p = ⊤
  · rw [Labels.costPower, ite_eq_left ht]
  · have hp' : 0 < p.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hp)) ht
    rw [Labels.costPower, ite_eq_right ht, one_div]
    apply (ENNReal.le_rpow_inv_iff hp').mpr
    let S := ∑ i, ∑ j, (nndist (f.all i j) (g.all i j) : ℝ≥0∞) ^ p.toReal
    change _ ^ p.toReal ≤ S
    by_cases hem : IsEmpty (Fin r ⊕ Fin c)
    · let _ := hem
      simp [S, ENNReal.zero_rpow_of_pos hp']
    · let _ : Nonempty (Fin r ⊕ Fin c) := not_isEmpty_iff.mp hem
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i => nndist (f.all i) (g.all i))
      rw [hi]
      apply le_trans _ (Finset.single_le_sum
        (f := fun i => ∑ j, (nndist (f.all i j) (g.all i j) : ℝ≥0∞) ^ p.toReal)
        (fun _ _ => zero_le) (Finset.mem_univ i))
      by_cases hn : IsEmpty (Fin n)
      · let _ := hn
        have hz : nndist (f.all i) (g.all i) = 0 := by
          rw [nndist_eq_zero]
          exact funext fun j => isEmptyElim j
        simp [hz, ENNReal.zero_rpow_of_pos hp']
      · let _ : Nonempty (Fin n) := not_isEmpty_iff.mp hn
        obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          (fun j => nndist (f.all i j) (g.all i j))
        have hj' : nndist (f.all i) (g.all i) = nndist (f.all i j) (g.all i j) := by
          refine le_antisymm (nndist_pi_le_iff.mpr fun d => ?_) (nndist_le_pi_nndist _ _ j)
          rw [← hj]
          exact Finset.le_sup (f := fun j => nndist (f.all i j) (g.all i j)) (Finset.mem_univ d)
        rw [hj']
        exact Finset.single_le_sum
          (f := fun j => (nndist (f.all i j) (g.all i j) : ℝ≥0∞) ^ p.toReal)
          (fun _ _ => zero_le) (Finset.mem_univ j)

/-- Section 9, p. 23. Source: arXiv:2106.13589, Theorem 1.7(i) and Proposition 3.5.
The ordinary interleaving distance is a lower bound for each presentation distance. -/
theorem interleavingDist_le_presentationDistPower {p : ℝ≥0∞} (hp : 1 ≤ p)
    {M N : PM n k} (hM : FinitelyPresented M) (hN : FinitelyPresented N) :
    interleavingDist M N ≤ presentationDistPower p M N := by
  clear hM hN
  have hd : ∀ U V : PM n k, interleavingDist U V ≤ rawPresentationDistPower p U V := by
    intro U V
    refine le_iInf fun r => le_iInf fun c => le_iInf fun A => le_iInf fun f => le_iInf fun g =>
      le_iInf fun hf => le_iInf fun hg => ?_
    let ε := Finset.univ.sup fun i => nndist (f.all i) (g.all i)
    have he (i : Fin r ⊕ Fin c) : nndist (f.all i) (g.all i) ≤ ε :=
      Finset.le_sup (f := fun j => nndist (f.all j) (g.all j)) (Finset.mem_univ i)
    exact (power_interleavingDist_le (power_presentation_interleaved hf hg he)).trans
      (power_sup_le_costPower hp f g)
  exact le_iSup_of_le interleavingDist (le_iSup_of_le power_interleavingDist_pseudo
    (le_iSup (fun _ : ∀ U V, interleavingDist U V ≤ rawPresentationDistPower p U V =>
      interleavingDist M N) hd))

/-- Section 9, p. 23. The corrected module-dependent bound for finite `p`.
Results used: the norm comparison, Theorem 1.1, and the interleaving lower bound on
presentation distance from arXiv:2106.13589. -/
theorem powerCost_module_bound {p : ℝ} (hp : 1 ≤ p) (hn : 2 ≤ n) {M N : PM n k}
    (hM : FinitelyPresented M) (hN : FinitelyPresented N)
    (h : ((bettiBarcode M).positive + (bettiBarcode N).negative).card =
      ((bettiBarcode N).positive + (bettiBarcode M).negative).card) :
    signedWassersteinPower (ENNReal.ofReal p) (bettiBarcode M) (bettiBarcode N) ≤
      ((n * ((bettiBarcode M).positive + (bettiBarcode N).negative).card : ℕ) : ℝ≥0∞) ^
        (1 / p) * ((n ^ 2 - 1 : ℕ) : ℝ≥0∞) * presentationDistPower (ENNReal.ofReal p) M N := by
  have hp' : 1 ≤ ENNReal.ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal hp
  rw [mul_assoc]
  refine (powerCost_le_bottleneck hp _ _ h).trans (mul_le_mul_right ?_ _)
  exact (theorem1_1 hn hM hN).trans
    (mul_le_mul_right (interleavingDist_le_presentationDistPower hp' hM hN) _)

/-- Section 9, p. 23. Bounding the number of summands in both resolutions gives a uniform
constant. Results used: the module-dependent bound and monotonicity of positive powers. -/
theorem powerCost_uniform_bound {p : ℝ} (hp : 1 ≤ p) (hn : 2 ≤ n) {M N : PM n k}
    (hM : FinitelyPresented M) (hN : FinitelyPresented N) (K : ℕ)
    (hK : ∀ X ∈ ({M, N} : Set (PM n k)),
      (bettiBarcode X).positive.card + (bettiBarcode X).negative.card ≤ K)
    (h : ((bettiBarcode M).positive + (bettiBarcode N).negative).card =
      ((bettiBarcode N).positive + (bettiBarcode M).negative).card) :
    signedWassersteinPower (ENNReal.ofReal p) (bettiBarcode M) (bettiBarcode N) ≤
      ((2 * n * K : ℕ) : ℝ≥0∞) ^ (1 / p) * ((n ^ 2 - 1 : ℕ) : ℝ≥0∞) *
        presentationDistPower (ENNReal.ofReal p) M N := by
  have hKM := hK M (by simp)
  have hKN := hK N (by simp)
  have hc : ((bettiBarcode M).positive + (bettiBarcode N).negative).card ≤ 2 * K := by
    rw [Multiset.card_add]
    omega
  have hb : n * ((bettiBarcode M).positive + (bettiBarcode N).negative).card ≤ 2 * n * K := by
    simpa only [Nat.mul_left_comm n 2, Nat.mul_assoc] using Nat.mul_le_mul_left n hc
  refine (powerCost_module_bound hp hn hM hN h).trans ?_
  gcongr

end P2112_11901

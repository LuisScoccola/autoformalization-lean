import P2505_13412.Counts

open CategoryTheory CategoryTheory.Limits P2208_00300 P2506_01828
open scoped Classical

noncomputable section

namespace P2505_13412

variable {k : Type} [Field k]

private theorem indicatorDim {P : Type} [PartialOrder P] (U : ConvexSupport P) (p : P) :
    (Module.finrank k ((U.module k).obj p) : ℤ) = if p ∈ U.set then 1 else 0 := by
  change (Module.finrank k (U.value k p) : ℤ) = _
  by_cases hp : p ∈ U.set
  · rw [show U.value k p = ⊤ from ite_eq_left hp, finrank_top, Module.finrank_self, ite_eq_left hp]; rfl
  · rw [show U.value k p = ⊥ from ite_eq_right hp, finrank_bot, ite_eq_right hp]; rfl

private theorem indicatorRank {P : Type} [PartialOrder P] (U : ConvexSupport P) {p q : P}
    (hpq : p ≤ q) : rankAt (U.module k) hpq = if p ∈ U.set ∧ q ∈ U.set then 1 else 0 := by
  by_cases hq : q ∈ U.set
  · have hi : Function.Injective (U.map (k := k) (homOfLE hpq)).hom := by
      intro a b hab
      apply Subtype.ext
      simpa only [U.map_coe, ite_eq_left hq] using congrArg (fun v : U.value k q => (v : k)) hab
    change (Module.finrank k ((U.map (k := k) (homOfLE hpq)).hom.range) : ℤ) = _
    rw [LinearMap.finrank_range_of_inj hi]
    exact (indicatorDim U p).trans (by simp only [hq, and_true])
  · have hz : U.map (k := k) (homOfLE hpq) = 0 := by simp [ConvexSupport.map, hq]
    change (Module.finrank k ((U.map (k := k) (homOfLE hpq)).hom.range) : ℤ) = _
    rw [hz]
    simp [hq]

private theorem supportOfDimension {P : Type} [PartialOrder P] {M : P2410_22242.PMod P k} (hM : PFD M)
    {T : Set P} (h : ∀ p, (Module.finrank k (M.obj p) : ℤ) = if p ∈ T then 1 else 0) :
    repSupport M = T := by
  ext p
  let := hM p
  change ¬ IsZero (M.obj p) ↔ p ∈ T
  rw [ModuleCat.isZero_iff_subsingleton, ← Module.finrank_eq_zero_iff_of_free k (M.obj p)]
  rw [← Int.natCast_eq_zero, h]
  by_cases hp : p ∈ T <;> simp [hp]

private theorem indicatorPFD {P : Type} [PartialOrder P] (U : ConvexSupport P) : PFD (U.module k) :=
  fun p => inferInstanceAs (Module.Finite k (U.value k p))

private theorem xyImageDimension (M : Rep2 k) (p : Grade2) :
    (Module.finrank k ((image (xyMap M)).obj p) : ℤ) = rankAt M (sub_le_self p xyGrade_nonneg) := by
  let E := (evaluation Grade2 (ModuleCat k)).obj p
  let e := (PreservesImage.iso E (xyMap M)).symm ≪≫ ModuleCat.imageIsoRange ((xyMap M).app p)
  exact congrArg (fun n : ℕ => (n : ℤ)) e.toLinearEquiv.finrank_eq

private theorem finiteRepOfSupport {P : Type} [PartialOrder P] {M : P2410_22242.PMod P k} (hM : PFD M)
    (T : Finset P) (hT : repSupport M = T) : ∃ h : FiniteRep M, h.2.toFinset = T := by
  have h : FiniteRep M := ⟨hM, hT.symm ▸ T.finite_toSet⟩
  exact ⟨h, Finset.coe_injective (h.2.coe_toFinset.trans hT)⟩

def nonmonotoneSupport : ConvexSupport Grade2 where
  set := {p | 0 ≤ p.1 ∧ p.1 ≤ 2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 2 ∧ 1 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ 3}
  convex := by
    rintro a b c ⟨ha₁, _, ha₂, _, ha₃, _⟩ ⟨_, hc₁, _, hc₂, _, hc₃⟩ hab hbc
    exact ⟨ha₁.trans hab.1, hbc.1.trans hc₁, ha₂.trans hab.2, hbc.2.trans hc₂,
      ha₃.trans (add_le_add hab.1 hab.2), (add_le_add hbc.1 hbc.2).trans hc₃⟩

/-- Figure 9, p. 33. The image of the diagonal map is a subrepresentation with two components. -/
theorem figure9 (k : Type) [Field k] :
    let M := nonmonotoneSupport.module k
    let N := image (xyMap M)
    ∃ (hM : FiniteRep M) (hN : FiniteRep N), count2 M hM = 1 ∧ count2 N hN = 2 := by
  dsimp only
  let M := nonmonotoneSupport.module k
  let N := image (xyMap M)
  let T : Finset Grade2 := {(0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)}
  let V : Finset Grade2 := {(1, 2), (2, 1)}
  have hT : nonmonotoneSupport.set = (T : Set Grade2) := by
    ext ⟨x, y⟩
    simp only [T, nonmonotoneSupport, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    omega
  have hV (p : Grade2) : (p - xyGrade ∈ nonmonotoneSupport.set ∧ p ∈ nonmonotoneSupport.set) ↔
      p ∈ (V : Set Grade2) := by
    rcases p with ⟨x, y⟩
    simp only [V, Finset.mem_coe, nonmonotoneSupport, Set.mem_ofPred_eq, xyGrade, Prod.fst_sub, Prod.snd_sub,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  have hMP : PFD M := indicatorPFD nonmonotoneSupport
  have hNP : PFD N := by
    intro p
    let := hMP p
    exact Module.Finite.of_injective ((image.ι (xyMap M)).app p).hom
      ((ModuleCat.mono_iff_injective _).mp inferInstance)
  have hDimN (p : Grade2) : (Module.finrank k (N.obj p) : ℤ) =
      @ite ℤ (p ∈ (V : Set Grade2)) (Classical.propDecidable _) 1 0 := by
    change (Module.finrank k ((image (xyMap M)).obj p) : ℤ) = _
    rw [xyImageDimension, indicatorRank]
    exact @if_congr ℤ _ (p ∈ (V : Set Grade2)) _ (Classical.propDecidable _) 1 0 1 0 (hV p) rfl rfl
  have hNs := supportOfDimension hNP hDimN
  obtain ⟨hM, hMT⟩ := finiteRepOfSupport hMP T ((supportOfDimension hMP (indicatorDim nonmonotoneSupport)).trans hT)
  obtain ⟨hN, hNV⟩ := finiteRepOfSupport hNP V hNs
  have hRankN (d : Grade2) (hd : 0 ≤ d) (ha : d ≠ 0) (p : Grade2) (hp : p ∈ V) :
      rankAt N (sub_le_self p hd) = 0 := by
    have hz : IsZero (N.obj (p - d)) := by
      apply Classical.not_not.mp
      change p - d ∉ repSupport N
      rw [hNs]
      rcases p with ⟨x, y⟩
      rcases d with ⟨a, b⟩
      change (x - a, y - b) ∉ (V : Set Grade2)
      simp only [V, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp ⊢
      change 0 ≤ a ∧ 0 ≤ b at hd
      change (a, b) ≠ (0, 0) at ha
      rw [ne_eq, Prod.mk.injEq] at ha
      omega
    unfold rankAt
    rw [hz.eq_of_src (N.map _) 0, ModuleCat.hom_zero, LinearMap.range_zero, finrank_bot] <;> rfl
  refine ⟨hM, hN, ?_, ?_⟩
  · have hMem {p : Grade2} (hp : p ∈ T) : p ∈ nonmonotoneSupport.set := hT.symm ▸
      (show p ∈ (T : Set Grade2) from hp)
    have hD : totalDimension M hM = ∑ _p ∈ T, (1 : ℤ) := by
      rw [totalDimension, hMT]
      exact Finset.sum_congr rfl fun p hp => (indicatorDim nonmonotoneSupport p).trans (ite_eq_left (hMem hp))
    have hR (d : Grade2) (hd : 0 ≤ d) : totalIncomingRank M hM (· - d) (fun p => sub_le_self p hd) =
        ∑ p ∈ T, if p - d ∈ T then 1 else 0 := by
      rw [totalIncomingRank, hMT]
      apply Finset.sum_congr rfl
      intro p hp
      change rankAt (nonmonotoneSupport.module k) _ = _
      rw [indicatorRank]
      apply if_congr _ rfl rfl
      rw [and_iff_left (hMem hp), hT]
      exact Finset.mem_coe
    have hCalc : (∑ _p ∈ T, (1 : ℤ)) - (∑ p ∈ T, if p - xGrade ∈ T then 1 else 0) -
        (∑ p ∈ T, if p - yGrade ∈ T then 1 else 0) +
        (∑ p ∈ T, if p - xyGrade ∈ T then 1 else 0) = 1 := by
      dsimp only [T, xGrade, yGrade, xyGrade]
      decide +kernel
    change count2 M hM = 1
    rw [count2, hD, hR xGrade xGrade_nonneg, hR yGrade yGrade_nonneg, hR xyGrade xyGrade_nonneg]
    exact hCalc
  · have hIncoming (d : Grade2) (hd : 0 ≤ d) (ha : d ≠ 0) :
        totalIncomingRank N hN (· - d) (fun p => sub_le_self p hd) = 0 := by
      rw [totalIncomingRank, hNV]
      exact Finset.sum_eq_zero fun p hp => hRankN d hd ha p hp
    have hD : totalDimension N hN = ∑ _p ∈ V, (1 : ℤ) := by
      rw [totalDimension, hNV]
      exact Finset.sum_congr rfl fun p hp => (hDimN p).trans (ite_eq_left (show p ∈ (V : Set Grade2) from hp))
    change count2 N hN = 2
    simp only [count2, hIncoming xGrade xGrade_nonneg (by decide),
      hIncoming yGrade yGrade_nonneg (by decide), hIncoming xyGrade xyGrade_nonneg (by decide),
      sub_zero, add_zero, hD]
    dsimp only [V]
    decide

def coordinateSum3 (p : IntGrid 3) : ℤ := p 0 + p 1 + p 2

def omittedGrade3 : IntGrid 3 := ![2, 1, 0]

def negativeCountSupport : Set (IntGrid 3) :=
  {p | (∀ j, 0 ≤ p j ∧ p j ≤ 2) ∧ (coordinateSum3 p = 2 ∨ coordinateSum3 p = 3) ∧ p ≠ omittedGrade3}

/-- Section 7.5 and Figure 10, p. 33. A two-layer connected spread has negative cubical count. -/
theorem figure10 (k : Type) [Field k] :
    ∃ S : Spread (IntGrid 3), S.set = negativeCountSupport ∧
      ∃ h : FiniteRep (S.module k), countInclusionExclusion (S.module k) h = -1 := by
  let : DecidableEq (IntGrid 3) := Fintype.decidablePiFintype
  let T : Finset (IntGrid 3) :=
    {![1, 1, 1], ![0, 1, 1], ![1, 0, 1], ![1, 1, 0], ![0, 1, 2], ![0, 2, 1],
      ![1, 0, 2], ![2, 0, 1], ![1, 2, 0], ![0, 0, 2], ![0, 2, 0], ![2, 0, 0]}
  have hT : negativeCountSupport = (T : Set (IntGrid 3)) := by
    ext p
    change ((∀ i, 0 ≤ p i ∧ p i ≤ 2) ∧ (coordinateSum3 p = 2 ∨ coordinateSum3 p = 3) ∧
      p ≠ omittedGrade3) ↔ p ∈ T
    constructor
    · rintro ⟨hb, hs, ho⟩
      have h (i : Fin 3) : p i = 0 ∨ p i = 1 ∨ p i = 2 := by have := hb i; omega
      have he : p = ![p 0, p 1, p 2] := by funext i; fin_cases i <;> rfl
      rcases h 0 with h0 | h0 | h0 <;> rcases h 1 with h1 | h1 | h1 <;>
        rcases h 2 with h2 | h2 | h2 <;> rw [h0, h1, h2] at he <;> subst p
      all_goals
        first
        | dsimp only [T]; decide
        | exfalso; revert hs; unfold coordinateSum3; decide
        | exact (ho rfl).elim
    · simp only [T, Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        unfold coordinateSum3 omittedGrade3 <;> decide
  let U : ConvexSupport (IntGrid 3) := ⟨negativeCountSupport, by
    rintro a b c ⟨ha, hsa, _⟩ ⟨hc, hsc, hco⟩ hab hbc
    have hs (x y : IntGrid 3) (hxy : x ≤ y) : coordinateSum3 x ≤ coordinateSum3 y :=
      add_le_add (add_le_add (hxy 0) (hxy 1)) (hxy 2)
    refine ⟨fun i => ⟨(ha i).1.trans (hab i), (hbc i).trans (hc i).2⟩,
      by have := hs a b hab; have := hs b c hbc; omega, ?_⟩
    intro hbo
    apply hco
    have ht : coordinateSum3 b = 3 := (congrArg coordinateSum3 hbo).trans (by decide)
    have h0 : b 0 ≤ c 0 := hbc 0
    have h1 : b 1 ≤ c 1 := hbc 1
    have h2 : b 2 ≤ c 2 := hbc 2
    unfold coordinateSum3 at ht hsc
    have he0 : c 0 = b 0 := by omega
    have he1 : c 1 = b 1 := by omega
    have he2 : c 2 = b 2 := by omega
    have he : c = b := by
      funext i
      fin_cases i
      · exact he0
      · exact he1
      · exact he2
    exact he.trans hbo⟩
  have hConn : ConnectedSupport negativeCountSupport := by
    let R (p q : negativeCountSupport) :=
      (p : IntGrid 3) ≤ (q : IntGrid 3) ∨ (q : IntGrid 3) ≤ (p : IntGrid 3)
    let : Std.Symm R := ⟨fun _ _ => Or.symm⟩
    let v (p : IntGrid 3) (hp : p ∈ T) : negativeCountSupport :=
      ⟨p, hT.symm ▸ (show p ∈ (T : Set (IntGrid 3)) from hp)⟩
    let r := v ![1, 1, 1] (by dsimp only [T]; decide)
    have base : Relation.ReflTransGen R r r := .refl
    have step {p : negativeCountSupport} (hp : Relation.ReflTransGen R r p)
        (q : IntGrid 3) (hq : q ∈ T) (he : (p : IntGrid 3) ≤ q ∨ q ≤ (p : IntGrid 3)) :
        Relation.ReflTransGen R r (v q hq) := hp.tail he
    have d011 := step base ![0, 1, 1] (by dsimp only [T]; decide)
      (Or.inr (show (![0, 1, 1] : IntGrid 3) ≤ ![1, 1, 1] by intro i; fin_cases i <;> decide))
    have d101 := step base ![1, 0, 1] (by dsimp only [T]; decide)
      (Or.inr (show (![1, 0, 1] : IntGrid 3) ≤ ![1, 1, 1] by intro i; fin_cases i <;> decide))
    have d110 := step base ![1, 1, 0] (by dsimp only [T]; decide)
      (Or.inr (show (![1, 1, 0] : IntGrid 3) ≤ ![1, 1, 1] by intro i; fin_cases i <;> decide))
    have d012 := step d011 ![0, 1, 2] (by dsimp only [T]; decide)
      (Or.inl (show (![0, 1, 1] : IntGrid 3) ≤ ![0, 1, 2] by intro i; fin_cases i <;> decide))
    have d021 := step d011 ![0, 2, 1] (by dsimp only [T]; decide)
      (Or.inl (show (![0, 1, 1] : IntGrid 3) ≤ ![0, 2, 1] by intro i; fin_cases i <;> decide))
    have d102 := step d101 ![1, 0, 2] (by dsimp only [T]; decide)
      (Or.inl (show (![1, 0, 1] : IntGrid 3) ≤ ![1, 0, 2] by intro i; fin_cases i <;> decide))
    have d201 := step d101 ![2, 0, 1] (by dsimp only [T]; decide)
      (Or.inl (show (![1, 0, 1] : IntGrid 3) ≤ ![2, 0, 1] by intro i; fin_cases i <;> decide))
    have d120 := step d110 ![1, 2, 0] (by dsimp only [T]; decide)
      (Or.inl (show (![1, 1, 0] : IntGrid 3) ≤ ![1, 2, 0] by intro i; fin_cases i <;> decide))
    have d002 := step d012 ![0, 0, 2] (by dsimp only [T]; decide)
      (Or.inr (show (![0, 0, 2] : IntGrid 3) ≤ ![0, 1, 2] by intro i; fin_cases i <;> decide))
    have d020 := step d021 ![0, 2, 0] (by dsimp only [T]; decide)
      (Or.inr (show (![0, 2, 0] : IntGrid 3) ≤ ![0, 2, 1] by intro i; fin_cases i <;> decide))
    have d200 := step d201 ![2, 0, 0] (by dsimp only [T]; decide)
      (Or.inr (show (![2, 0, 0] : IntGrid 3) ≤ ![2, 0, 1] by intro i; fin_cases i <;> decide))
    have reach (p : negativeCountSupport) : Relation.ReflTransGen R r p := by
      rcases p with ⟨p, hp⟩
      have h : p ∈ T := show p ∈ (T : Set (IntGrid 3)) from hT ▸ hp
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      all_goals assumption
    exact ⟨⟨r.val, r.property⟩, fun p q => (symm (reach p)).trans (reach q)⟩
  let S : Spread (IntGrid 3) := ⟨U, hConn⟩
  obtain ⟨h, hTable⟩ := finiteRepOfSupport (k := k) (indicatorPFD U) T
    ((supportOfDimension (indicatorPFD U) (indicatorDim U)).trans hT)
  have hCalc : (∑ D ∈ (Finset.univ : Finset (Fin 3)).powerset, (-1 : ℤ) ^ D.card *
      ∑ p ∈ T, if p - cubeStep D ∈ T then (1 : ℤ) else 0) = -1 := by
    dsimp only [T, cubeStep]
    decide
  refine ⟨S, rfl, h, ?_⟩
  rw [countInclusionExclusion]
  refine (Finset.sum_congr rfl fun D _ => congrArg (fun x : ℤ => (-1 : ℤ) ^ D.card * x) ?_).trans hCalc
  rw [totalIncomingRank, hTable]
  apply Finset.sum_congr rfl
  intro p hp
  change rankAt (U.module k) _ = _
  rw [indicatorRank]
  apply if_congr _ rfl rfl
  change (_ ∈ negativeCountSupport ∧ p ∈ negativeCountSupport) ↔ _
  rw [hT, and_iff_left (show p ∈ (T : Set (IntGrid 3)) from hp)]
  exact Finset.mem_coe

end P2505_13412

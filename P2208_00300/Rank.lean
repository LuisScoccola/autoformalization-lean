import P2208_00300.Intervals
import Persistence.Relative

open CategoryTheory CategoryTheory.Limits P2112_11901 P2410_22242
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2208_00300

variable {n : ℕ} {k : Type} [Field k]

/-- Section 2.10, p. 8. The rank invariant is the rank on each comparable pair of grades. -/
def rankAt {P : Type} [Preorder P] (M : PMod P k) {a b : P} (hab : a ≤ b) : ℤ :=
  Module.finrank k (LinearMap.range (M.map (homOfLE hab)).hom)

def intervalRank (I : GradeInterval n) {a b : Grade n} (_ : a ≤ b) : ℤ :=
  if a ∈ I.support ∧ b ∈ I.support then 1 else 0

def SignedIntervalBarcode.rank (B : SignedIntervalBarcode n) {a b : Grade n} (hab : a ≤ b) : ℤ :=
  (B.positive.map (fun I => intervalRank I hab)).sum -
    (B.negative.map (fun I => intervalRank I hab)).sum

def SignedIntervalBarcode.DecomposesRank (B : SignedIntervalBarcode n) (M : PM n k) : Prop :=
  ∀ ⦃a b⦄ (hab : a ≤ b), B.rank hab = rankAt M hab

/-- Sections 2.10 and 2.14, pp. 8–10. On comparable pairs, an interval contributes either zero or one. -/
theorem interval_rank_eq (I : GradeInterval n) {a b : Grade n} (hab : a ≤ b) :
    rankAt (intervalModule k I) hab = intervalRank I hab := by
  change (Module.finrank k (LinearMap.range (intervalMap (k := k) I (homOfLE hab)).hom) : ℤ) = _
  by_cases hb : b ∈ I.support
  · by_cases ha : a ∈ I.support
    · have hr : LinearMap.range (intervalMap (k := k) I (homOfLE hab)).hom = ⊤ := by
        apply LinearMap.range_eq_top.mpr
        intro y
        refine ⟨⟨y.val, ?_⟩, ?_⟩
        · simp [intervalValue, ha]
        · apply Subtype.ext
          simp [intervalMap, hb]
      have hd : Module.finrank k (intervalValue k I b) = 1 := by
        rw [intervalValue, ite_eq_left hb, finrank_top, CommSemiring.finrank_self]
      rw [hr, finrank_top, hd]
      simp [intervalRank, ha, hb]
    · have hzero : (intervalMap (k := k) I (homOfLE hab)).hom = 0 := by
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        have hbot : intervalValue k I a ≤ (⊥ : Submodule k k) := by
          unfold intervalValue
          rw [ite_eq_right ha]
        have hx : x.val = 0 := (Submodule.mem_bot k).mp (hbot x.property)
        have hi : intervalMap (k := k) I (homOfLE hab) = _ := dite_eq_left hb
        rw [hi]
        exact hx
      simp [hzero, intervalRank, ha]
  · have hzero : intervalMap (k := k) I (homOfLE hab) = 0 := dite_eq_right hb
    simp [hzero, intervalRank, hb]

private theorem rank_weighted_count {α : Type} (S : Finset α) (A : Multiset α)
    (hA : ∀ x ∈ A, x ∈ S) (f : α → ℤ) :
    (A.map f).sum = ∑ i : S, (A.count i.val : ℤ) * f i.val := by
  classical
  induction A using Multiset.induction_on with
  | empty => simp
  | @cons x A ih =>
    have hx : x ∈ S := hA _ (Multiset.mem_cons_self _ _)
    have hA' : ∀ y ∈ A, y ∈ S := fun y hy => hA _ (Multiset.mem_cons_of_mem hy)
    let x' : S := ⟨x, hx⟩
    have hsingle : (∑ i : S, if i = x' then f x else 0) = f x := by simp
    rw [Multiset.map_cons, Multiset.sum_cons, ih hA', ← hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hei : i = x'
    · subst i
      simp [x', Int.add_mul, add_comm]
    · have hne : (i : α) ≠ x := fun h => hei (Subtype.ext h)
      simp [hei, hne]

private theorem rank_barcode_ext {B C : SignedIntervalBarcode n} (hB : B.Disjoint) (hC : C.Disjoint)
    (hc : ∀ I, (B.positive.count I : ℤ) - B.negative.count I =
      (C.positive.count I : ℤ) - C.negative.count I) : B = C := by
  classical
  have h (D : SignedIntervalBarcode n) (hD : D.Disjoint) (I : GradeInterval n) :
      D.positive.count I = 0 ∨ D.negative.count I = 0 := by
    by_cases hp : I ∈ D.positive
    · exact Or.inr (Multiset.count_eq_zero_of_notMem (hD _ hp))
    · exact Or.inl (Multiset.count_eq_zero_of_notMem hp)
  have hp : B.positive = C.positive := by
    apply Multiset.ext.mpr
    intro I
    have e := hc I
    rcases h B hB I with p | p <;> rcases h C hC I with q | q <;> omega
  have hn : B.negative = C.negative := by
    apply Multiset.ext.mpr
    intro I
    have e := hc I
    rw [hp] at e
    omega
  cases B
  cases C
  simp_all

private theorem rank_signed_independent {B C : SignedIntervalBarcode n} (hB : B.Disjoint)
    (hC : C.Disjoint) (S : Finset (GradeInterval n))
    (hmem : ∀ I ∈ B.positive + B.negative + (C.positive + C.negative), I ∈ S)
    (hr : ∀ ⦃a b⦄ (hab : a ≤ b), B.rank hab = C.rank hab)
    (hind : ∀ c : S → ℤ, (∀ ⦃a b⦄ (hab : a ≤ b), ∑ I : S, c I * intervalRank I.val hab = 0) →
      ∀ I, c I = 0) : B = C := by
  classical
  let c (I : S) : ℤ := (B.positive.count I.val : ℤ) - B.negative.count I.val -
      ((C.positive.count I.val : ℤ) - C.negative.count I.val)
  have b₁ (I) (h : I ∈ B.positive) : I ∈ S := hmem I (by simp [h])
  have b₂ (I) (h : I ∈ B.negative) : I ∈ S := hmem I (by simp [h])
  have c₁ (I) (h : I ∈ C.positive) : I ∈ S := hmem I (by simp [h])
  have c₂ (I) (h : I ∈ C.negative) : I ∈ S := hmem I (by simp [h])
  have hc : ∀ I, c I = 0 := by
    apply hind
    intro a b hab
    have e := hr hab
    unfold SignedIntervalBarcode.rank at e
    rw [rank_weighted_count S B.positive b₁, rank_weighted_count S B.negative b₂,
      rank_weighted_count S C.positive c₁, rank_weighted_count S C.negative c₂] at e
    simp only [c, sub_mul, Finset.sum_sub_distrib]
    omega
  apply rank_barcode_ext hB hC
  intro I
  by_cases hI : I ∈ S
  · have e := hc ⟨I, hI⟩
    dsimp [c] at e
    omega
  · have h₁ : I ∉ B.positive := fun h => hI (b₁ I h)
    have h₂ : I ∉ B.negative := fun h => hI (b₂ I h)
    have h₃ : I ∉ C.positive := fun h => hI (c₁ I h)
    have h₄ : I ∉ C.negative := fun h => hI (c₂ I h)
    simp [Multiset.count_eq_zero_of_notMem h₁, Multiset.count_eq_zero_of_notMem h₂,
      Multiset.count_eq_zero_of_notMem h₃, Multiset.count_eq_zero_of_notMem h₄]

private theorem rank_triangular_zero {α : Type} [Fintype α] (r : α → α → Prop)
    (hw : WellFounded r) (K : α → α → ℤ) (c : α → ℤ) (hd : ∀ i, K i i = 1)
    (ht : ∀ i j, K i j ≠ 0 → j = i ∨ r j i) (hc : ∀ i, ∑ j, c j * K i j = 0) :
    ∀ i, c i = 0 := by
  classical
  intro i
  induction i using hw.induction with
  | _ i ih =>
    have e := hc i
    rw [Finset.sum_eq_single i, hd, mul_one] at e
    · exact e
    · intro j _ hji
      by_cases hK : K i j = 0
      · rw [hK, mul_zero]
      · rw [ih j ((ht i j hK).resolve_left hji), zero_mul]
    · simp

private theorem rectangle_rank_indicator (R : OpenRectangle n) {a b : Grade n} (hab : a ≤ b) :
    intervalRank R.interval hab = if R.birth ≤ a ∧ ∀ j, (b j : WithTop ℝ) < R.death j then 1 else 0 := by
  unfold intervalRank
  congr 1
  apply propext
  constructor
  · exact fun h => ⟨h.1.1, h.2.2⟩
  · exact fun h => ⟨⟨h.1, fun j => (WithTop.coe_le_coe.mpr (hab j)).trans_lt (h.2 j)⟩,
      ⟨h.1.trans hab, h.2⟩⟩

private theorem hook_rank_indicator (H : Hook (Grade n)) {a b : Grade n} (hab : a ≤ b) :
    intervalRank H.interval hab = if H.birth ≤ a ∧ ¬ H.death ≤ (b : WithTop (Grade n)) then 1 else 0 := by
  unfold intervalRank
  congr 1
  apply propext
  constructor
  · exact fun h => ⟨h.1.1, h.2.2⟩
  · exact fun h => ⟨⟨h.1, fun ha => h.2 (ha.trans (WithTop.coe_le_coe.mpr hab))⟩,
      ⟨h.1.trans hab, h.2⟩⟩

private theorem rectangle_rank_endpoints {R Q : OpenRectangle n} (ha : R.birth = Q.birth)
    (hb : R.death = Q.death) : R.interval = Q.interval := by
  cases R
  cases Q
  cases ha
  cases hb
  rfl

private theorem hook_rank_endpoints {R Q : Hook (Grade n)} (ha : R.birth = Q.birth)
    (hb : R.death = Q.death) : R.interval = Q.interval := by
  cases R
  cases Q
  cases ha
  cases hb
  rfl

private theorem rectangle_rank_independent (S : Finset (GradeInterval n))
    (R : S → OpenRectangle n) (hR : ∀ I, (R I).interval = I.val) (c : S → ℤ)
    (hc : ∀ ⦃a b⦄ (hab : a ≤ b), ∑ I : S, c I * intervalRank I.val hab = 0) :
    ∀ I, c I = 0 := by
  classical
  have sample (I : S) (j : Fin n) : ∃ x : ℝ, (R I).birth j ≤ x ∧
      ∀ J : S, (x : WithTop ℝ) < (R J).death j ↔ (R I).death j ≤ (R J).death j := by
    let A := insert ((R I).birth j : WithTop ℝ)
      ((Finset.univ.image fun J : S => (R J).death j).filter (· < (R I).death j))
    have ha : ((R I).birth j : WithTop ℝ) ∈ A := Finset.mem_insert_self _ _
    let hA : A.Nonempty := ⟨_, ha⟩
    have hm : A.max' hA < (R I).death j := by
      apply (Finset.max'_lt_iff _ _).mpr
      intro y hy
      rcases Finset.mem_insert.mp hy with hy | hy
      · rw [hy]
        exact (R I).birth_lt_death j
      · exact (Finset.mem_filter.mp hy).2
    obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hm)
    refine ⟨x, WithTop.coe_le_coe.mp (hx ▸ Finset.le_max' A _ ha), fun J => ?_⟩
    rw [hx]
    refine ⟨fun h => le_of_not_gt fun hlt => ?_, fun h => hm.trans_le h⟩
    exact h.not_ge (Finset.le_max' A _ (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ J), hlt⟩)))
  choose b hb he using sample
  let q (I : S) : Grade n × (Fin n → WithTop ℝ)ᵒᵈ := ⟨(R I).birth, (R I).death⟩
  let : Preorder S := Preorder.lift q
  let b' (I : S) : Grade n := b I
  have hb' (I : S) : (R I).birth ≤ b' I := hb I
  let w (I J : S) : ℤ := intervalRank J.val (hb' I)
  have hw (I J : S) : w I J = if q J ≤ q I then 1 else 0 := by
    change intervalRank J.val (hb' I) = _
    rw [← hR J, rectangle_rank_indicator]
    congr 1
    exact propext (and_congr_right (fun _ => forall_congr' (he I · J)))
  refine rank_triangular_zero (· < ·) (Finite.to_wellFoundedLT (α := S)) w c
    (fun I => by simp [hw]) ?_ (fun I => hc (hb' I))
  intro I J hj
  have h : q J ≤ q I := by
    by_contra hn
    exact hj (by simp [hw, hn])
  by_cases e : q J = q I
  · left
    apply Subtype.ext
    rw [← hR J, ← hR I]
    exact rectangle_rank_endpoints (congrArg Prod.fst e) (congrArg Prod.snd e)
  · exact Or.inr (lt_of_le_of_ne h e)

private theorem hook_rank_independent (S : Finset (GradeInterval n))
    (H : S → Hook (Grade n)) (hH : ∀ I, (H I).interval = I.val) (c : S → ℤ)
    (hc : ∀ ⦃a b⦄ (hab : a ≤ b), ∑ I : S, c I * intervalRank I.val hab = 0) :
    ∀ I, c I = 0 := by
  classical
  let q (I : S) : Grade n ×ₗ WithTop (Grade n) := toLex ((H I).birth, (H I).death)
  let : Preorder S := Preorder.lift q
  have ht (I J : S) (ha : (H J).birth ≤ (H I).birth)
      (hb : (H J).birth = (H I).birth → (H J).death ≤ (H I).death) : J = I ∨ J < I := by
    have h : q J ≤ q I := Prod.Lex.toLex_le_toLex'.mpr ⟨ha, hb⟩
    by_cases h' : q J = q I
    · left
      apply Subtype.ext
      rw [← hH J, ← hH I]
      exact hook_rank_endpoints (congrArg (fun x => (ofLex x).1) h')
        (congrArg (fun x => (ofLex x).2) h')
    · exact Or.inr (lt_of_le_of_ne h h')
  have eval (a b : Grade n) (hab : a ≤ b) (J : S) : intervalRank J.val hab =
      if (H J).birth ≤ a ∧ ¬ (H J).death ≤ (b : WithTop (Grade n)) then 1 else 0 := by
    rw [← hH J, hook_rank_indicator]
  have row (I : S) : ∃ w : S → ℤ, w I = 1 ∧
      (∀ J, w J ≠ 0 → J = I ∨ J < I) ∧ ∑ J, c J * w J = 0 := by
    let ha : (H I).birth ≤ (H I).birth := le_rfl
    by_cases hI : (H I).death = ⊤
    · let w (J : S) := intervalRank J.val ha
      refine ⟨w, ?_, ?_, hc ha⟩
      · simp [w, eval, hI]
      · intro J hj
        apply ht I J _ (fun _ => hI ▸ le_top)
        by_contra h
        exact hj (by simp [w, eval, h])
    · obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hI
      have hab : (H I).birth ≤ b := WithTop.coe_le_coe.mp (hb ▸ (H I).birth_lt_death.le)
      let w (J : S) := intervalRank J.val (le_rfl : (H I).birth ≤ (H I).birth) - intervalRank J.val hab
      have hw (J : S) : w J =
          (if (H J).birth ≤ (H I).birth ∧ ¬ (H J).death ≤ ((H I).birth : WithTop (Grade n)) then 1 else 0) -
          (if (H J).birth ≤ (H I).birth ∧ ¬ (H J).death ≤ (b : WithTop (Grade n)) then 1 else 0) := by
        simp only [w, eval]
      refine ⟨w, ?_, ?_, ?_⟩
      · simp [hw, (H I).birth_lt_death.not_ge, hb]
      · intro J hj
        apply ht I J
        · by_contra h
          exact hj (by simp [hw, h])
        · intro h
          by_contra h'
          have h₁ : ¬ (H J).death ≤ ((H I).birth : WithTop (Grade n)) := fun hle =>
            h' (hb ▸ hle.trans (WithTop.coe_le_coe.mpr hab))
          have h₂ : ¬ (H J).death ≤ (b : WithTop (Grade n)) := hb ▸ h'
          exact hj (by simp [hw, h, h₁, h₂])
      · simp only [w, mul_sub, Finset.sum_sub_distrib, hc, sub_self]
  choose w hd he hs using row
  exact rank_triangular_zero (· < ·) (Finite.to_wellFoundedLT (α := S)) w c hd he hs

private theorem rank_finite_zeta {α : Type} [Fintype α] [PartialOrder α] (f : α → ℤ) :
    ∃ c : α → ℤ, ∀ i, f i = ∑ j, if j ≤ i then c j else 0 := by
  classical
  let hw : WellFounded (fun x y : α => x < y) := Finite.to_wellFoundedLT (α := α)
  let F (i : α) (rec : ∀ j, j < i → ℤ) := f i - ∑ j : α, if h : j < i then rec j h else 0
  let c : α → ℤ := hw.fix F
  refine ⟨c, fun i => ?_⟩
  have e : c i = f i - ∑ j : α, if j < i then c j else 0 := hw.fix_eq F i
  have h : (∑ j : α, if j ≤ i then c j else 0) =
      c i + ∑ j : α, if j < i then c j else 0 := by
    have esingle : (∑ j : α, if j = i then c i else 0) = c i := by simp
    conv_rhs => rw [← esingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases ej : j = i
    · subst j
      simp
    · have hj : j < i ↔ j ≤ i := ⟨le_of_lt, fun h => lt_of_le_of_ne h ej⟩
      simp [ej, hj]
  omega

private theorem rank_free_step_bijective {I : Type} (d : I → Grade n) {a b : Grade n}
    (hab : a ≤ b) (h : ∀ i, d i ≤ b → d i ≤ a) :
    Function.Bijective ((free k I d).map (homOfLE hab)).hom := by
  refine ⟨fun x y hxy => Subtype.ext (congrArg (fun z => z.val) hxy), fun y => ?_⟩
  have hs : {i | d i ≤ b} ⊆ {i | d i ≤ a} := fun i hi => h i hi
  exact ⟨⟨y.val, Finsupp.supported_mono hs y.property⟩, rfl⟩

private theorem rank_presentation_step_bijective {M : PM n k} (A : Presentation M) {a b : Grade n}
    (hab : a ≤ b) (hg : ∀ i, A.genGrade i ≤ b → A.genGrade i ≤ a)
    (hr : ∀ i, A.relGrade i ≤ b → A.relGrade i ≤ a) :
    Function.Bijective (M.map (homOfLE hab)).hom := by
  have hgen := rank_free_step_bijective (k := k) A.genGrade hab hg
  have hrel := rank_free_step_bijective (k := k) A.relGrade hab hr
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy⟩ := A.surjective a x
    have hm : ((free k (Fin A.generators) A.genGrade).map (homOfLE hab)).hom y ∈
        LinearMap.range (A.relation.app b).hom := by
      rw [A.exact b, LinearMap.mem_ker, naturality_apply A.quotient, hy]
      exact hx
    obtain ⟨z, hz⟩ := hm
    obtain ⟨w, hw⟩ := hrel.2 z
    have e : (A.relation.app a).hom w = y := hgen.1 (by
      rw [← naturality_apply A.relation, hw, hz])
    have hy' : y ∈ LinearMap.ker (A.quotient.app a).hom :=
      A.exact a ▸ LinearMap.mem_range.mpr ⟨w, e⟩
    exact hy.symm.trans (LinearMap.mem_ker.mp hy')
  · intro x
    obtain ⟨y, hy⟩ := A.surjective b x
    obtain ⟨z, hz⟩ := hgen.2 y
    exact ⟨(A.quotient.app a).hom z, by rw [← naturality_apply A.quotient, hz, hy]⟩

private theorem rank_grid_floor (S : Fin n → Finset ℝ) {a : Grade n}
    (ha : ∃ x : ∀ j, ↥(S j), (show Grade n from fun j => (x j).val) ≤ a) :
    ∃ x : ∀ j, ↥(S j), (show Grade n from fun j => (x j).val) ≤ a ∧
      ∀ j (t : ℝ), t ∈ S j → t ≤ a j → t ≤ (x j).val := by
  classical
  obtain ⟨z, hz⟩ := ha
  let T (j : Fin n) := (S j).filter (· ≤ a j)
  let hT (j : Fin n) : (T j).Nonempty := ⟨(z j).val, Finset.mem_filter.mpr ⟨(z j).property, hz j⟩⟩
  have he (j : Fin n) := Finset.mem_filter.mp (Finset.max'_mem (T j) (hT j))
  exact ⟨fun j => ⟨(T j).max' (hT j), (he j).1⟩, fun j => (he j).2,
    fun j t ht hta => Finset.le_max' (T j) _ (Finset.mem_filter.mpr ⟨ht, hta⟩)⟩

private theorem rank_grid_presentation {M : PM n k} (A : Presentation M) (S : Fin n → Finset ℝ)
    (hg : ∀ i j, A.genGrade i j ∈ S j) (hr : ∀ i j, A.relGrade i j ∈ S j) :
    (∀ (a b : Grade n) (hab : a ≤ b),
      (¬ ∃ x : ∀ j, ↥(S j), (show Grade n from fun j => (x j).val) ≤ a) → rankAt M hab = 0) ∧
    (∀ (a b : Grade n) (hab : a ≤ b) (x y : ∀ j, ↥(S j)) (hxy : x ≤ y)
      (_ha : (show Grade n from fun j => (x j).val) ≤ a) (_hb : (show Grade n from fun j => (y j).val) ≤ b),
      (∀ z : ∀ j, ↥(S j), (show Grade n from fun j => (z j).val) ≤ a → z ≤ x) →
      (∀ z : ∀ j, ↥(S j), (show Grade n from fun j => (z j).val) ≤ b → z ≤ y) →
      rankAt M hab = rankAt M (show (show Grade n from fun j => (x j).val) ≤
        (show Grade n from fun j => (y j).val) from fun j => hxy j)) := by
  constructor
  · intro a b hab h
    have hfree : Subsingleton ((free k (Fin A.generators) A.genGrade).obj a) := by
      refine ⟨fun x y => Subtype.ext (Finsupp.ext fun i => ?_)⟩
      have hi : ¬ A.genGrade i ≤ a := fun h' => h ⟨fun j => ⟨A.genGrade i j, hg i j⟩, h'⟩
      exact (((Finsupp.mem_supported' k x.val).mp x.property) i hi).trans
        ((((Finsupp.mem_supported' k y.val).mp y.property) i hi).symm)
    have hsub := (A.surjective a).subsingleton
    have he : (M.map (homOfLE hab)).hom = 0 := by
      apply LinearMap.ext
      intro x
      rw [hsub.elim x 0, map_zero, LinearMap.zero_apply]
    simp [rankAt, he]
  · intro a b hab x y hxy ha hb hxa hyb
    let p : Grade n := fun j => (x j).val
    let q : Grade n := fun j => (y j).val
    have hpq : p ≤ q := fun j => hxy j
    change p ≤ a at ha
    change q ≤ b at hb
    change rankAt M hab = rankAt M hpq
    have ea := rank_presentation_step_bijective A ha
      (fun i hi j => hxa (fun t => ⟨A.genGrade i t, hg i t⟩) hi j)
      (fun i hi j => hxa (fun t => ⟨A.relGrade i t, hr i t⟩) hi j)
    have eb := rank_presentation_step_bijective A hb
      (fun i hi j => hyb (fun t => ⟨A.genGrade i t, hg i t⟩) hi j)
      (fun i hi j => hyb (fun t => ⟨A.relGrade i t, hr i t⟩) hi j)
    let E := LinearEquiv.ofBijective (M.map (homOfLE hb)).hom eb
    have e : (M.map (homOfLE hab)).hom.comp (M.map (homOfLE ha)).hom =
        (M.map (homOfLE hb)).hom.comp (M.map (homOfLE hpq)).hom := by
      rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, ← M.map_comp, ← M.map_comp]
      congr 2
    unfold rankAt
    congr 1
    rw [← LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr ea.2), e,
      LinearMap.range_comp]
    exact E.finrank_map_eq _

private theorem rank_make_signed {ι : Type} [Fintype ι] (J : ι → GradeInterval n) (c : ι → ℤ) :
    ∃ B : SignedIntervalBarcode n, B.Disjoint ∧
      (∀ I ∈ B.positive + B.negative, ∃ i, J i = I) ∧
      ∀ ⦃a b⦄ (hab : a ≤ b), B.rank hab = ∑ i, c i * intervalRank (J i) hab := by
  classical
  let A : IntervalBarcode n := ∑ i, Multiset.replicate (c i).toNat (J i)
  let C : IntervalBarcode n := ∑ i, Multiset.replicate (-c i).toNat (J i)
  let B : SignedIntervalBarcode n := ⟨A - C, C - A⟩
  refine ⟨B, ?_, ?_, ?_⟩
  · intro I hp hn
    have p := Multiset.count_pos.mpr hp
    have q := Multiset.count_pos.mpr hn
    change 0 < (A - C).count I at p
    change 0 < (C - A).count I at q
    rw [Multiset.count_sub] at p q
    omega
  · intro I hI
    change I ∈ A - C + (C - A) at hI
    have h' : I ∈ A ∨ I ∈ C := by
      rcases Multiset.mem_add.mp hI with h | h
      · exact Or.inl (Multiset.mem_of_le (Multiset.sub_le_self _ _) h)
      · exact Or.inr (Multiset.mem_of_le (Multiset.sub_le_self _ _) h)
    rcases h' with h | h
    · obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp h
      exact ⟨i, (Multiset.mem_replicate.mp hi).2.symm⟩
    · obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp h
      exact ⟨i, (Multiset.mem_replicate.mp hi).2.symm⟩
  · intro a b hab
    let F : IntervalBarcode n →+ ℤ :=
      ⟨⟨fun D => (D.map (fun I => intervalRank I hab)).sum, by simp⟩,
        fun X Y => by simp⟩
    have h (d : ι → ℕ) : F (∑ i, Multiset.replicate (d i) (J i)) =
        ∑ i, (d i : ℤ) * intervalRank (J i) hab := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ((Multiset.replicate (d i) (J i)).map (fun I => intervalRank I hab)).sum = _
      rw [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
    have e : A - C + C = C - A + A := by
      apply Multiset.ext.mpr
      intro I
      simp only [Multiset.count_add, Multiset.count_sub]
      omega
    have ef := congrArg F e
    simp only [map_add] at ef
    change F (A - C) - F (C - A) = _
    have eA : F A = _ := h (fun i => (c i).toNat)
    have eC : F C = _ := h (fun i => (-c i).toNat)
    have e' : (∑ i, c i * intervalRank (J i) hab) = F A - F C := by
      rw [eA, eC, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← sub_mul, show ((c i).toNat : ℤ) - ((-c i).toNat : ℤ) = c i by omega]
    omega

private theorem rank_grid_upper (S : Finset ℝ) (s : ℝ) :
    ∃ d : WithTop ℝ, (s : WithTop ℝ) < d ∧
      ∀ t : ℝ, (t : WithTop ℝ) < d ↔ ∀ z ∈ S, z ≤ t → z ≤ s := by
  classical
  let T := S.filter (s < ·)
  by_cases hT : T.Nonempty
  · let d := T.min' hT
    have hd := Finset.mem_filter.mp (Finset.min'_mem T hT)
    refine ⟨(d : WithTop ℝ), WithTop.coe_lt_coe.mpr hd.2, fun t => ?_⟩
    rw [WithTop.coe_lt_coe]
    refine ⟨fun ht z hz hzt => le_of_not_gt fun hsz => ?_, fun ht => lt_of_not_ge fun hdt => ?_⟩
    · exact ht.not_ge ((Finset.min'_le T _ (Finset.mem_filter.mpr ⟨hz, hsz⟩)).trans hzt)
    · exact hd.2.not_ge (ht d hd.1 hdt)
  · refine ⟨⊤, WithTop.coe_lt_top _, fun t => ⟨fun _ z hz _ => le_of_not_gt fun h => ?_,
      fun _ => WithTop.coe_lt_top _⟩⟩
    exact hT ⟨z, Finset.mem_filter.mpr ⟨hz, h⟩⟩

private theorem rank_decompositions_exist {M : PM n k} (hM : FinitelyPresented M) :
    (∃ B : SignedIntervalBarcode n, B.Disjoint ∧ B.IsRectangle ∧ B.DecomposesRank M) ∧
    (∃ B : SignedIntervalBarcode n, B.Disjoint ∧ B.IsHook ∧ B.DecomposesRank M) := by
  classical
  obtain ⟨A⟩ := hM
  let S (j : Fin n) : Finset ℝ := insert 0
    ((Finset.univ.image fun i => A.genGrade i j) ∪ (Finset.univ.image fun i => A.relGrade i j))
  have hgen (i : Fin A.generators) (j : Fin n) : A.genGrade i j ∈ S j :=
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hrel (i : Fin A.relations) (j : Fin n) : A.relGrade i j ∈ S j :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  obtain ⟨hz, hcompress⟩ := rank_grid_presentation A S hgen hrel
  let X := ∀ j, ↥(S j)
  let g (x : X) : Grade n := fun j => (x j).val
  let Flo (a : Grade n) (x : X) : Prop := ∀ j t, t ∈ S j → t ≤ a j → t ≤ (x j).val
  have htest (a : Grade n) (x : X) (hx : g x ≤ a) (hfa : Flo a x) (z : X) :
      g z ≤ a ↔ z ≤ x :=
    ⟨fun h j => hfa j _ (z j).property (h j),
      fun h j => (show (z j).val ≤ (x j).val from h j).trans (hx j)⟩
  have assemble {ι : Type} [Fintype ι] (J : ι → GradeInterval n) (c : ι → ℤ) (P : GradeInterval n → Prop)
      (hP : ∀ i, P (J i)) (u : ι → X) (hbirth : ∀ i a, a ∈ (J i).support → g (u i) ≤ a)
      (hstable : ∀ i a x, g x ≤ a → Flo a x → (a ∈ (J i).support ↔ g x ∈ (J i).support))
      (hgrid : ∀ (x y : X) (hxy : x ≤ y),
        ∑ i, c i * intervalRank (J i) (show g x ≤ g y from fun j => hxy j) =
          rankAt M (show g x ≤ g y from fun j => hxy j)) :
      ∃ B : SignedIntervalBarcode n, B.Disjoint ∧
        (∀ I ∈ B.positive + B.negative, P I) ∧ B.DecomposesRank M := by
    obtain ⟨B, hB, hmem, hsum⟩ := rank_make_signed J c
    refine ⟨B, hB, fun I hI => ?_, fun a b hab => ?_⟩
    · obtain ⟨i, rfl⟩ := hmem I hI
      exact hP i
    · rw [hsum hab]
      by_cases ha : ∃ x : X, g x ≤ a
      · obtain ⟨x, hxa, hfx⟩ := rank_grid_floor S ha
        have hb : ∃ y : X, g y ≤ b := ⟨x, hxa.trans hab⟩
        obtain ⟨y, hyb, hfy⟩ := rank_grid_floor S hb
        have hxy : x ≤ y := (htest b y hyb hfy x).mp (hxa.trans hab)
        rw [hcompress a b hab x y hxy hxa hyb
          (fun z hz' => (htest a x hxa hfx z).mp hz') (fun z hz' => (htest b y hyb hfy z).mp hz'),
          ← hgrid x y hxy]
        refine Finset.sum_congr rfl fun i _ => congrArg (fun z => c i * z) ?_
        exact if_congr ((hstable i a x hxa hfx).and (hstable i b y hyb hfy)) rfl rfl
      · rw [hz a b hab ha]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hi : a ∉ (J i).support := fun h => ha ⟨u i, hbirth i a h⟩
        simp [intervalRank, hi]
  constructor
  · let Q := {p : X × Xᵒᵈ // p.1 ≤ (show X from p.2)}
    let f (p : Q) : ℤ := rankAt M (show g p.val.1 ≤ g p.val.2 from fun j => p.property j)
    obtain ⟨c, hc⟩ := rank_finite_zeta f
    choose d hd he using fun (j : Fin n) (s : ℝ) => rank_grid_upper (S j) s
    let R (p : Q) : OpenRectangle n :=
      ⟨g p.val.1, fun j => d j (p.val.2 j).val, fun j => by
        have h₁ : g p.val.1 j ≤ (p.val.2 j).val := p.property j
        exact (WithTop.coe_le_coe.mpr h₁).trans_lt (hd j _)⟩
    have hupper (a : Grade n) (x : X) (hxa : g x ≤ a) (hfx : Flo a x) (p : Q) :
        (∀ j, (a j : WithTop ℝ) < (R p).death j) ↔ x ≤ (show X from p.val.2) := by
      constructor
      · intro H j
        exact (he j _ _).mp (H j) _ (x j).property (hxa j)
      · intro H j
        exact (he j _ _).mpr fun t ht hta => (hfx j t ht hta).trans (H j)
    have hm (a : Grade n) (x : X) (hxa : g x ≤ a) (hfx : Flo a x) (p : Q) :
        a ∈ (R p).support ↔ p.val.1 ≤ x ∧ x ≤ (show X from p.val.2) :=
      (htest a x hxa hfx p.val.1).and (hupper a x hxa hfx p)
    have hfl (x : X) : Flo (g x) x := fun _ _ _ h => h
    refine assemble (fun p => (R p).interval) c (fun J => ∃ R : OpenRectangle n, R.interval = J)
      (fun p => ⟨R p, rfl⟩) (fun p => p.val.1) (fun _ _ h => h.1) ?_ ?_
    · intro p a x hxa hfx
      exact (hm a x hxa hfx p).trans (hm (g x) x le_rfl (hfl x) p).symm
    · intro x y hxy
      let q : Q := ⟨(x, y), hxy⟩
      change (∑ p : Q, c p * intervalRank (R p).interval _) = f q
      rw [hc q]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [rectangle_rank_indicator]
      have e : (R p).birth ≤ g x ∧ (∀ j, ((g y) j : WithTop ℝ) < (R p).death j) ↔ p ≤ q :=
        (htest (g x) x le_rfl (hfl x) p.val.1).and (hupper (g y) y le_rfl (hfl y) p)
      simp [e, mul_ite]
  · let Q := {p : X × X // p.1 ≤ p.2}
    let f (p : Q) : ℤ := rankAt M (show g p.val.1 ≤ g p.val.2 from fun j => p.property j)
    obtain ⟨c, hc⟩ := rank_finite_zeta f
    let U (p : Q) : Hook (Grade n) := ⟨g p.val.1, ⊤, WithTop.coe_lt_top _⟩
    have hlt (p : Q) (h : p.val.1 < p.val.2) : (g p.val.1 : WithTop (Grade n)) < (g p.val.2 : Grade n) :=
      WithTop.coe_lt_coe.mpr (lt_iff_le_not_ge.mpr ⟨fun j => h.le j, fun h' => h.not_ge h'⟩)
    let V (p : Q) : Hook (Grade n) :=
      if h : p.val.1 < p.val.2 then ⟨g p.val.1, g p.val.2, hlt p h⟩ else U p
    let H : Q ⊕ Q → Hook (Grade n) := Sum.elim U V
    let w : Q ⊕ Q → ℤ := Sum.elim c (fun p => if p.val.1 < p.val.2 then -c p else 0)
    let u : Q ⊕ Q → X := Sum.elim (fun p => p.val.1) (fun p => p.val.1)
    have hu (i : Q ⊕ Q) : (H i).birth = g (u i) := by
      cases i with
      | inl p => rfl
      | inr p => by_cases h : p.val.1 < p.val.2 <;> simp [H, u, V, U, h]
    have hb (i : Q ⊕ Q) : (H i).death = ⊤ ∨ ∃ y : X, (H i).death = (g y : WithTop (Grade n)) := by
      cases i with
      | inl p => exact Or.inl rfl
      | inr p =>
        by_cases h : p.val.1 < p.val.2
        · exact Or.inr ⟨p.val.2, by simp [H, V, h]⟩
        · exact Or.inl (by simp [H, V, U, h])
    refine assemble (fun i => (H i).interval) w (fun J => ∃ H : Hook (Grade n), H.interval = J)
      (fun i => ⟨H i, rfl⟩) u (fun i _ h => hu i ▸ h.1) ?_ ?_
    · intro i a x hxa hfx
      have e : (H i).birth ≤ a ↔ (H i).birth ≤ g x := by
        rw [hu]
        exact htest a x hxa hfx (u i)
      change ( (H i).birth ≤ a ∧ ¬ (H i).death ≤ (a : WithTop (Grade n)) ) ↔
        ( (H i).birth ≤ g x ∧ ¬ (H i).death ≤ (g x : WithTop (Grade n)) )
      apply e.and
      rcases hb i with h | ⟨y, h⟩
      · simp [h]
      · rw [h, WithTop.coe_le_coe, WithTop.coe_le_coe]
        exact not_congr ((htest a x hxa hfx y).trans
          (htest (g x) x le_rfl (fun _ _ _ h' => h') y).symm)
    · intro x y hxy
      let q : Q := ⟨(x, y), hxy⟩
      change (∑ i : Q ⊕ Q, w i * intervalRank (H i).interval _) = f q
      rw [hc q, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [w, H, Sum.elim_inl, Sum.elim_inr]
      have e : p ≤ q ↔ p.val.1 ≤ x ∧ p.val.2 ≤ y := Iff.rfl
      have hU : intervalRank (U p).interval (show g x ≤ g y from fun j => hxy j) =
          if p.val.1 ≤ x then 1 else 0 := by
        rw [hook_rank_indicator]
        simp only [U, WithTop.not_top_le_coe, not_false_eq_true, and_true]
        exact if_congr (show g p.val.1 ≤ g x ↔ p.val.1 ≤ x from Iff.rfl) rfl rfl
      rw [hU]
      by_cases h : p.val.1 < p.val.2
      · have hV : intervalRank (V p).interval (show g x ≤ g y from fun j => hxy j) =
            if p.val.1 ≤ x ∧ ¬ p.val.2 ≤ y then 1 else 0 := by
          rw [hook_rank_indicator]
          simp only [V, dite_eq_left h, WithTop.coe_le_coe]
          exact if_congr (show g p.val.1 ≤ g x ∧ ¬ g p.val.2 ≤ g y ↔
            p.val.1 ≤ x ∧ ¬ p.val.2 ≤ y from Iff.rfl) rfl rfl
        rw [hV]
        by_cases ha : p.val.1 ≤ x <;> by_cases hb' : p.val.2 ≤ y <;> simp [h, e, ha, hb']
      · have hy : p.val.2 ≤ p.val.1 := by
          by_contra hy
          exact h (lt_of_le_not_ge p.property hy)
        have heq : p.val.1 = p.val.2 := le_antisymm p.property hy
        by_cases ha : p.val.1 ≤ x
        · simp [e, ha, ← heq, ha.trans hxy]
        · simp [h, e, ha]

/-- Theorem 2.3, pp. 8–9, citing [BOO21, Corollary 5.6]. Rectangle rank decomposition. -/
theorem theorem2_3_rectangles {M : PM n k} (hM : FinitelyPresented M) :
    ∃! B : SignedIntervalBarcode n, B.Disjoint ∧ B.IsRectangle ∧ B.DecomposesRank M := by
  classical
  obtain ⟨B, hB, hR, hr⟩ := (rank_decompositions_exist hM).1
  refine ⟨B, ⟨hB, hR, hr⟩, ?_⟩
  rintro C ⟨hC, hC', hc⟩
  let S := (C.positive + C.negative + (B.positive + B.negative)).toFinset
  have hmem : ∀ I ∈ C.positive + C.negative + (B.positive + B.negative), I ∈ S :=
    fun _ h => Multiset.mem_toFinset.mpr h
  have hx (I : S) : ∃ R : OpenRectangle n, R.interval = I.val := by
    rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp I.property) with h | h
    · exact hC' _ h
    · exact hR _ h
  choose R hR' using hx
  apply rank_signed_independent hC hB S hmem
  · intro a b hab
    exact (hc hab).trans (hr hab).symm
  · exact rectangle_rank_independent S R hR'

/-- Theorem 2.3, pp. 8–9, citing [BOO21, Corollary 5.6]. Hook rank decomposition. -/
theorem theorem2_3_hooks {M : PM n k} (hM : FinitelyPresented M) :
    ∃! B : SignedIntervalBarcode n, B.Disjoint ∧ B.IsHook ∧ B.DecomposesRank M := by
  classical
  obtain ⟨B, hB, hH, hr⟩ := (rank_decompositions_exist hM).2
  refine ⟨B, ⟨hB, hH, hr⟩, ?_⟩
  rintro C ⟨hC, hC', hc⟩
  let S := (C.positive + C.negative + (B.positive + B.negative)).toFinset
  have hmem : ∀ I ∈ C.positive + C.negative + (B.positive + B.negative), I ∈ S :=
    fun _ h => Multiset.mem_toFinset.mpr h
  have hx (I : S) : ∃ H : Hook (Grade n), H.interval = I.val := by
    rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp I.property) with h | h
    · exact hC' _ h
    · exact hH _ h
  choose H hH' using hx
  apply rank_signed_independent hC hB S hmem
  · intro a b hab
    exact (hc hab).trans (hr hab).symm
  · exact hook_rank_independent S H hH'

def rectangleRankBarcode {M : PM n k} (hM : FinitelyPresented M) : SignedIntervalBarcode n :=
  Classical.choose (theorem2_3_rectangles hM)

def hookRankBarcode {M : PM n k} (hM : FinitelyPresented M) : SignedIntervalBarcode n :=
  Classical.choose (theorem2_3_hooks hM)

/-- Section 2.14, p. 10. A rank exact sequence is short exact and its ranks add. -/
def RankExact {P : Type} [Preorder P] (S : ShortComplex (PMod P k)) : Prop :=
  S.ShortExact ∧ ∀ ⦃a b⦄ (hab : a ≤ b), rankAt S.X₂ hab = rankAt S.X₁ hab + rankAt S.X₃ hab

/-- Proposition 2.9, p. 11. The alternating shifted sums are interleaved. Results used:
the relative persistent Schanuel argument from arXiv:2112.11901. -/
theorem proposition2_9 {E : RelativeStructure n k} (hE : E.ShiftExact)
    {M N : PM n k} (P : RelativeResolution E M) (Q : RelativeResolution E N)
    {d : ℕ} (hP : P.LengthLE d) (hQ : Q.LengthLE d) {ε : ℝ≥0} (h : Interleaved M N ε) :
    Interleaved (relativeAlternatingSum P Q d ε) (relativeAlternatingSum Q P d ε) ε :=
  relative_proposition1_2 hE P Q hP hQ h

end P2208_00300

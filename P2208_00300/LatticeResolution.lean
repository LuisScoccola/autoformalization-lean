import P2208_00300.FiniteExact

open CategoryTheory CategoryTheory.Limits P2410_22242
open scoped Classical ENat

noncomputable section

namespace P2208_00300

variable {P : Type} [Lattice P] {k : Type} [Field k]

def generatedUpset {m : ℕ} (f : Fin m → P) : ConvexSupport P :=
  upsetSupport {p | ∃ i, f i ≤ p} (fun _ _ h ⟨i, hi⟩ => ⟨i, hi.trans h⟩)

abbrev Faces (m j : ℕ) := {A : Finset (Fin m) // A.card = j + 1}

def faceGrade {m j : ℕ} (f : Fin m → P) (A : Faces m j) : P :=
  A.val.sup' (Finset.card_pos.mp (A.property.trans_gt (Nat.zero_lt_succ j))) f

structure UpsetResolution {m : ℕ} (f : Fin m → P) where
  augmentation : free k (Faces m 0) (faceGrade f) ⟶ (generatedUpset f).module k
  differential : ∀ j, free k (Faces m (j + 1)) (faceGrade f) ⟶ free k (Faces m j) (faceGrade f)
  surjective : IsSurj augmentation
  exactAugmentation : ∀ r, LinearMap.range ((differential 0).app r).hom =
    LinearMap.ker (augmentation.app r).hom
  exactDifferential : ∀ j r, LinearMap.range ((differential (j + 1)).app r).hom =
    LinearMap.ker ((differential j).app r).hom
  boundary : ∀ j r (x : (free k (Faces m (j + 1)) (faceGrade f)).obj r) A,
    (((differential j).app r).hom x).val A =
      ∑ B : Faces m (j + 1), ∑ i ∈ B.val, if B.val.erase i = A.val then
        (-1 : k) ^ (A.val.filter fun a => a < i).card * x.val B else 0
  augment : ∀ r (x : (free k (Faces m 0) (faceGrade f)).obj r),
    Subtype.val ((augmentation.app r).hom x) = ∑ A, x.val A

private theorem simplexSigns {m : ℕ} (A : Finset (Fin m)) {i j : Fin m}
    (hi : i ∉ A) (hj : j ∉ A) (hij : i ≠ j) :
    (-1 : k) ^ (A.filter (· < i)).card * (-1) ^ ((insert i A).filter (· < j)).card =
      -((-1 : k) ^ (A.filter (· < j)).card * (-1) ^ ((insert j A).filter (· < i)).card) := by
  rcases lt_or_gt_of_ne hij with h | h
  · have hn : i ∉ A.filter (· < j) := fun hm => hi (Finset.mem_filter.mp hm).1
    rw [Finset.filter_insert, ite_eq_left h, Finset.card_insert_of_notMem hn,
      Finset.filter_insert, ite_eq_right (not_lt_of_ge h.le), pow_succ]
    ring
  · have hn : j ∉ A.filter (· < i) := fun hm => hj (Finset.mem_filter.mp hm).1
    rw [Finset.filter_insert, ite_eq_right (not_lt_of_ge h.le),
      Finset.filter_insert, ite_eq_left h, Finset.card_insert_of_notMem hn, pow_succ]
    ring

private theorem simplexOperators (k : Type) [Field k] (m : ℕ) :
    ∃ (D : (Finset (Fin m) → k) → Finset (Fin m) → k)
      (H : Fin m → (Finset (Fin m) → k) → Finset (Fin m) → k),
      (∀ x A, D x A = ∑ i : Fin m, if i ∈ A then 0 else
        (-1 : k) ^ (A.filter (· < i)).card * x (insert i A)) ∧
      (∀ t x A, H t x A = if t ∈ A then (-1 : k) ^ (A.filter (· < t)).card * x (A.erase t) else 0) ∧
      (∀ x A, D (D x) A = 0) ∧
      ∀ t x A, D (H t x) A + H t (D x) A = x A := by
  let s (A : Finset (Fin m)) (i : Fin m) := (-1 : k) ^ (A.filter (· < i)).card
  let D (x : Finset (Fin m) → k) (A : Finset (Fin m)) :=
    ∑ i : Fin m, if i ∈ A then 0 else s A i * x (insert i A)
  let H (t : Fin m) (x : Finset (Fin m) → k) (A : Finset (Fin m)) :=
    if t ∈ A then s A t * x (A.erase t) else 0
  have hiSign (A : Finset (Fin m)) (t : Fin m) : s (insert t A) t = s A t := by
    dsimp only [s]
    rw [Finset.filter_insert, ite_eq_right (lt_irrefl t)]
  have hsq (A : Finset (Fin m)) (t : Fin m) : s A t * s A t = 1 := by
    dsimp only [s]
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  refine ⟨D, H, fun _ _ => rfl, fun _ _ _ => rfl, ?_, ?_⟩
  · intro x A
    let term (p : Fin m × Fin m) : k :=
      if p.1 ∈ A then 0 else if p.2 ∈ insert p.1 A then 0 else
        s A p.1 * s (insert p.1 A) p.2 * x (insert p.2 (insert p.1 A))
    have hd : D (D x) A = ∑ p, term p := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ A
      · simp [term, hi]
      · simp only [ite_eq_right hi, D, Finset.mul_sum, term]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j ∈ insert i A <;> simp [hj, mul_assoc]
    rw [hd]
    refine Finset.sum_ninvolution Prod.swap ?_ ?_ (fun _ => Finset.mem_univ _) (fun _ => rfl)
    · rintro ⟨i, j⟩
      by_cases hi : i ∈ A
      · simp [term, hi]
      by_cases hj : j ∈ A
      · simp [term, hj]
      by_cases hij : i = j
      · subst j
        simp [term]
      have hji' : j ∉ insert i A := by simp [Ne.symm hij, hj]
      have hij' : i ∉ insert j A := by simp [hij, hi]
      have hs : s A i * s (insert i A) j = -(s A j * s (insert j A) i) :=
        simplexSigns A hi hj hij
      simp only [term, Prod.swap, ite_eq_right hi, ite_eq_right hj,
        ite_eq_right hji', ite_eq_right hij']
      rw [hs, Finset.insert_comm j i, neg_mul, neg_add_cancel]
    · rintro ⟨i, j⟩ hn he
      have h : j = i := congrArg Prod.fst he
      subst j
      exact hn (by simp [term])
  · intro t x A
    by_cases ht : t ∈ A
    · let B := A.erase t
      have hB : t ∉ B := Finset.notMem_erase _ _
      have hA : insert t B = A := Finset.insert_erase ht
      have hH : H t (D x) A = ∑ i : Fin m, s A t *
          (if i ∈ B then 0 else s B i * x (insert i B)) := by
        change (if t ∈ A then s A t * D x B else 0) = _
        rw [ite_eq_left ht]
        exact Finset.mul_sum _ _ _
      change (∑ i : Fin m, if i ∈ A then 0 else s A i * H t x (insert i A)) +
        H t (D x) A = x A
      rw [hH, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_single t ?_ ?_ |>.trans ?_
      · intro i _ hit
        have hib : i ∈ B ↔ i ∈ A := by simp [B, hit]
        by_cases hi : i ∈ A
        · simp [hi, hib.mpr hi]
        · have hiB : i ∉ B := fun h => hi (hib.mp h)
          have ht' : t ∈ insert i A := Finset.mem_insert_of_mem ht
          have hErase : (insert i A).erase t = insert i B := Finset.erase_insert_of_ne hit
          have hs : s B t * s A i = -(s B i * s (insert i B) t) := by
            rw [← hA]
            exact simplexSigns B hB hiB hit.symm
          have hst : s A t = s B t := hA ▸ hiSign B t
          have hst' : s (insert i A) t = s (insert i B) t := by
            rw [← hA, Finset.insert_comm i t, hiSign]
          have hc : s A i * s (insert i B) t = -(s B t * s B i) := by
            calc
              _ = (s B t * s B t) * (s A i * s (insert i B) t) := by rw [hsq, one_mul]
              _ = s B t * (s B t * s A i) * s (insert i B) t := by ring
              _ = -(s B t * s B i) * (s (insert i B) t * s (insert i B) t) := by rw [hs]; ring
              _ = _ := by rw [hsq, mul_one]
          simp only [H, ite_eq_right hi, ite_eq_right hiB, ite_eq_left ht', hErase, hst, hst', ← mul_assoc, hc]
          ring
      · intro h
        exact (h (Finset.mem_univ t)).elim
      · simp only [ite_eq_left ht, ite_eq_right hB, zero_add, hA, ← mul_assoc]
        rw [← hA, hiSign, hsq, one_mul, hA]
    · have hH : H t (D x) A = 0 := ite_eq_right ht
      change (∑ i : Fin m, if i ∈ A then 0 else s A i * H t x (insert i A)) +
        H t (D x) A = x A
      rw [hH, add_zero]
      refine Finset.sum_eq_single t ?_ ?_ |>.trans ?_
      · intro i _ hit
        have hti : t ∉ insert i A := by simp [hit.symm, ht]
        simp [H, hti]
      · intro h
        exact (h (Finset.mem_univ t)).elim
      · simp only [ite_eq_right ht, H, Finset.mem_insert_self, ite_true,
          Finset.erase_insert ht, hiSign, ← mul_assoc, hsq, one_mul]

private theorem faceGrade_le_iff {m j : ℕ} (f : Fin m → P) (A : Faces m j) (r : P) :
    faceGrade f A ≤ r ↔ ∀ i ∈ A.val, f i ≤ r := Finset.sup'_le_iff _ _

private theorem freeCoordinates {I : Type} [Fintype I] (g : I → P) (r : P) :
    ∀ (v : I → k), (∀ i, ¬ g i ≤ r → v i = 0) →
      ∃ x : (free k I g).obj r, ∀ i, x.val i = v i := by
  intro v hv
  let w : I →₀ k := Finsupp.equivFunOnFinite.symm v
  refine ⟨⟨w, ?_⟩, fun _ => rfl⟩
  exact (Finsupp.mem_supported' k w).2 hv

private theorem simplexBoundary {m j : ℕ} (v : Faces m (j + 1) → k) (A : Faces m j) :
    (∑ i : Fin m, if hi : i ∈ A.val then 0 else
      (-1 : k) ^ (A.val.filter (· < i)).card *
        v ⟨insert i A.val, by rw [Finset.card_insert_of_notMem hi, A.property]⟩) =
    ∑ B : Faces m (j + 1), ∑ i ∈ B.val, if B.val.erase i = A.val then
      (-1 : k) ^ (A.val.filter (· < i)).card * v B else 0 := by
  have hs (B : Faces m (j + 1)) :
      (∑ i ∈ B.val, if B.val.erase i = A.val then
        (-1 : k) ^ (A.val.filter (· < i)).card * v B else 0) =
      ∑ i : Fin m, if i ∈ B.val ∧ B.val.erase i = A.val then
        (-1 : k) ^ (A.val.filter (· < i)).card * v B else 0 := by
    have hF : Finset.univ.filter (· ∈ B.val) = B.val := by ext i; simp
    conv_lhs => enter [1]; rw [← hF]
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by
      by_cases hi : i ∈ B.val <;> by_cases hEq : B.val.erase i = A.val <;> simp [hi, hEq]
  simp_rw [hs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · symm
    apply Finset.sum_eq_zero
    intro B _
    have h : ¬ (i ∈ B.val ∧ B.val.erase i = A.val) := fun ⟨_, h⟩ =>
      Finset.notMem_erase i B.val (h ▸ hi)
    exact ite_eq_right h
  · let B : Faces m (j + 1) := ⟨insert i A.val, by rw [Finset.card_insert_of_notMem hi, A.property]⟩
    symm
    rw [Finset.sum_eq_single B]
    · rw [ite_eq_left ⟨Finset.mem_insert_self _ _, Finset.erase_insert hi⟩]
    · intro C _ hCB
      refine ite_eq_right fun ⟨hmem, he⟩ => hCB (Subtype.ext ?_)
      change C.val = insert i A.val
      rw [← he, Finset.insert_erase hmem]
    · exact fun h => (h (Finset.mem_univ B)).elim

/-- Proposition 5.1, pp. 16–17. The subset resolution evaluates at each point to the
augmented chain complex of the simplex on the active generators. -/
theorem proposition5_1 {m : ℕ} (f : Fin m → P) : Nonempty (UpsetResolution (k := k) f) := by
  obtain ⟨D, H, hD, hH, hhD, hhH⟩ := simplexOperators k m
  let F (j : ℕ) := free k (Faces m j) (faceGrade f)
  let U := generatedUpset f
  let E (j : ℕ) {r : P} (x : (F j).obj r) (A : Finset (Fin m)) : k :=
    if h : A.card = j + 1 then x.val ⟨A, h⟩ else 0
  have hE {j : ℕ} {r : P} (x : (F j).obj r) (A : Faces m j) : E j x A.val = x.val A :=
    dite_eq_left A.property
  have hzero {j : ℕ} {r : P} (x : (F j).obj r) (A : Finset (Fin m))
      (h : ¬ ∀ i ∈ A, f i ≤ r) : E j x A = 0 := by
    unfold E
    split_ifs with hc
    · exact (Finsupp.mem_supported' k x.val).1 x.property ⟨A, hc⟩
        (fun hh => h ((faceGrade_le_iff f _ _).1 hh))
    · rfl
  have hext {j : ℕ} {r : P} {x y : (F j).obj r} (h : ∀ A : Faces m j, x.val A = y.val A) : x = y :=
    Subtype.ext (Finsupp.ext h)
  have hsame {j : ℕ} {r : P} (x : (F j).obj r) (v : Finset (Fin m) → k)
      (hc : ∀ A, A.card ≠ j + 1 → v A = 0) (h : ∀ A : Faces m j, x.val A = v A.val) : E j x = v := by
    funext A
    by_cases hA : A.card = j + 1
    · exact (hE x ⟨A, hA⟩).trans (h ⟨A, hA⟩)
    · exact (dite_eq_right hA).trans (hc A hA).symm
  have hdcard (j : ℕ) {r : P} (x : (F (j + 1)).obj r) (A : Finset (Fin m))
      (hA : A.card ≠ j + 1) : D (E (j + 1) x) A = 0 := by
    rw [hD]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ A
    · exact ite_eq_left hi
    · rw [ite_eq_right hi]
      have hc : (insert i A).card ≠ j + 1 + 1 := by
        rw [Finset.card_insert_of_notMem hi]; omega
      simp [E, hc]
  have hdsupp (j : ℕ) {r : P} (x : (F (j + 1)).obj r) (A : Faces m j)
      (hA : ¬ faceGrade f A ≤ r) : D (E (j + 1) x) A.val = 0 := by
    rw [hD]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ A.val
    · exact ite_eq_left hi
    · rw [ite_eq_right hi, hzero _ _ (fun h => hA ((faceGrade_le_iff f A r).2
          (fun a ha => h a (Finset.mem_insert_of_mem ha)))), mul_zero]
  have hdex (j : ℕ) (r : P) (x : (F (j + 1)).obj r) :=
    freeCoordinates (k := k) (faceGrade (j := j) f) r (fun A => D (E (j + 1) x) A.val) (hdsupp j x)
  let dval (j : ℕ) (r : P) (x : (F (j + 1)).obj r) := (hdex j r x).choose
  have hdval (j : ℕ) (r : P) (x : (F (j + 1)).obj r) (A : Faces m j) :
      (dval j r x).val A = D (E (j + 1) x) A.val := (hdex j r x).choose_spec A
  have hdE (j : ℕ) (r : P) (x : (F (j + 1)).obj r) : E j (dval j r x) = D (E (j + 1) x) :=
    hsame _ _ (hdcard j x) (hdval j r x)
  have hEa {j : ℕ} {r : P} (x y : (F j).obj r) (A : Finset (Fin m)) :
      E j (x + y) A = E j x A + E j y A := by
    unfold E
    split_ifs
    · rfl
    · exact (zero_add _).symm
  have hEs {j : ℕ} {r : P} (c : k) (x : (F j).obj r) (A : Finset (Fin m)) :
      E j (c • x) A = c * E j x A := by
    unfold E
    split_ifs
    · rfl
    · exact (mul_zero _).symm
  have hDa (x y : Finset (Fin m) → k) (A : Finset (Fin m)) :
      D (fun B => x B + y B) A = D x A + D y A := by
    simp only [hD, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp [mul_add]
  have hDs (c : k) (x : Finset (Fin m) → k) (A : Finset (Fin m)) :
      D (fun B => c * x B) A = c * D x A := by
    simp only [hD, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp [mul_left_comm]
  let d (j : ℕ) : F (j + 1) ⟶ F j :=
    { app := fun r => ModuleCat.ofHom
        { toFun := dval j r
          map_add' := by
            intro x y
            apply hext
            intro A
            exact (hdval j r (x + y) A).trans <|
              (congrArg (fun z => D z A.val) (funext (hEa x y))).trans <|
              (hDa _ _ _).trans (congrArg₂ (· + ·) (hdval j r x A).symm (hdval j r y A).symm)
          map_smul' := by
            intro c x
            apply hext
            intro A
            exact (hdval j r (c • x) A).trans <|
              (congrArg (fun z => D z A.val) (funext (hEs c x))).trans <|
              (hDs _ _ _).trans (congrArg (c * ·) (hdval j r x A).symm) }
      naturality := by
        intro r s w
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        apply hext
        intro A
        change (dval j s ((F (j + 1)).map w |>.hom x)).val A = (dval j r x).val A
        have h : E (j + 1) ((F (j + 1)).map w |>.hom x) = E (j + 1) x := by
          funext B
          unfold E
          split_ifs <;> rfl
        simp only [hdval, h] }
  let aSum {r : P} (x : (F 0).obj r) : k := ∑ A : Faces m 0, x.val A
  have aZero {r : P} (x : (F 0).obj r) (h : r ∉ U.set) : aSum x = 0 := by
    apply Finset.sum_eq_zero
    intro A _
    rw [← hE x A]
    apply hzero
    intro hA
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [A.property]; decide : 0 < A.val.card)
    exact h ⟨i, hA i hi⟩
  have haMem {r : P} (x : (F 0).obj r) : aSum x ∈ U.value k r := by
    rw [ConvexSupport.value]
    split_ifs with h
    · exact Submodule.mem_top
    · exact (Submodule.mem_bot _).2 (aZero x h)
  let aVal {r : P} (x : (F 0).obj r) : (U.module k).obj r := ⟨aSum x, haMem x⟩
  let a : F 0 ⟶ U.module k :=
    { app := fun r => ModuleCat.ofHom
        { toFun := aVal
          map_add' := by
            intro x y
            apply Subtype.ext
            change (∑ A : Faces m 0, (x.val A + y.val A)) = _
            exact Finset.sum_add_distrib
          map_smul' := by
            intro c x
            apply Subtype.ext
            change (∑ A : Faces m 0, c * x.val A) = c * aSum x
            exact (Finset.mul_sum _ _ _).symm }
      naturality := by
        intro r s w
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change aSum x = ((U.map (k := k) w).hom (aVal x)).val
        by_cases hs : s ∈ U.set
        · rw [ConvexSupport.map, dite_eq_left hs]
          rfl
        · rw [ConvexSupport.map, dite_eq_right hs]
          exact aZero x (fun ⟨i, hi⟩ => hs ⟨i, hi.trans (leOfHom w)⟩) }
  have haE {r : P} (x : (F 0).obj r) : D (E 0 x) ∅ = aSum x := by
    let S (i : Fin m) : Faces m 0 := ⟨{i}, Finset.card_singleton i⟩
    have hS : Function.Bijective S := by
      constructor
      · intro i j h
        exact Finset.singleton_inj.1 (congrArg Subtype.val h)
      · intro A
        obtain ⟨i, hi⟩ := Finset.card_eq_one.1 A.property
        exact ⟨i, Subtype.ext hi.symm⟩
    rw [hD]
    simp only [Finset.notMem_empty, ite_false, Finset.filter_empty, Finset.card_empty, pow_zero, one_mul]
    exact Fintype.sum_bijective S hS _ _ (fun i => hE x (S i))
  have hda {r : P} (x : (F 0).obj r) (h : aSum x = 0) : D (E 0 x) = 0 := by
    funext A
    by_cases ha : A = ∅
    · subst A
      exact (haE x).trans h
    · rw [hD]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i ∈ A
      · exact ite_eq_left hi
      · have hc : (insert i A).card ≠ 0 + 1 := by
          rw [Finset.card_insert_of_notMem hi]
          have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ha)
          omega
        rw [ite_eq_right hi]
        change _ * (if h : (insert i A).card = 0 + 1 then x.val ⟨_, h⟩ else 0) = 0
        rw [dite_eq_right hc, mul_zero]
  have hcontract (j : ℕ) (r : P) (x : (F j).obj r) (t : Fin m) (ht : f t ≤ r)
      (hx : D (E j x) = 0) : ∃ y : (F (j + 1)).obj r, dval j r y = x := by
    have hs (A : Finset (Fin m)) (hA : ¬ ∀ i ∈ A, f i ≤ r) : H t (E j x) A = 0 := by
      rw [hH]
      by_cases ha : t ∈ A
      · rw [ite_eq_left ha, hzero _ _ ?_, mul_zero]
        intro he
        apply hA
        intro i hi
        by_cases hit : i = t
        · simpa [hit] using ht
        · exact he i (Finset.mem_erase.mpr ⟨hit, hi⟩)
      · exact ite_eq_right ha
    have hc (A : Finset (Fin m)) (hA : A.card ≠ j + 1 + 1) : H t (E j x) A = 0 := by
      rw [hH]
      by_cases ha : t ∈ A
      · have hn : (A.erase t).card ≠ j + 1 := by
          rw [Finset.card_erase_of_mem ha]; omega
        rw [ite_eq_left ha]
        change _ * (if h : (A.erase t).card = j + 1 then x.val ⟨_, h⟩ else 0) = 0
        rw [dite_eq_right hn, mul_zero]
      · exact ite_eq_right ha
    obtain ⟨y, hy⟩ := freeCoordinates (k := k) (faceGrade (j := j + 1) f) r
      (fun A => H t (E j x) A.val) (fun A hA => hs A.val (fun hh => hA ((faceGrade_le_iff f A r).2 hh)))
    refine ⟨y, hext fun A => ?_⟩
    rw [hdval, hsame y _ hc hy, ← hE x A, ← hhH t (E j x) A.val, hx, hH]
    simp
  have hzF {j : ℕ} {r : P} (hr : r ∉ U.set) (x : (F j).obj r) : x = 0 := by
    apply hext
    intro A
    rw [← hE x A]
    apply hzero
    intro hA
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (A.property.trans_gt (Nat.zero_lt_succ j))
    exact hr ⟨i, hA i hi⟩
  refine ⟨⟨a, d, ?_, ?_, ?_, ?_, fun _ _ => rfl⟩⟩
  · intro r z
    by_cases hr : r ∈ U.set
    · obtain ⟨t, ht⟩ := hr
      let A : Faces m 0 := ⟨{t}, Finset.card_singleton t⟩
      have hA : faceGrade f A ≤ r := (faceGrade_le_iff f A r).2 (by simpa [A] using ht)
      let x : (F 0).obj r := ⟨Finsupp.single A z.val, Finsupp.single_mem_supported _ _ hA⟩
      refine ⟨x, Subtype.ext ?_⟩
      change (∑ B : Faces m 0, Finsupp.single A z.val B) = z.val
      rw [Finset.sum_eq_single A]
      · exact Finsupp.single_eq_same
      · exact fun B _ hBA => Finsupp.single_eq_of_ne hBA
      · exact fun h => (h (Finset.mem_univ A)).elim
    · refine ⟨0, Subtype.ext ?_⟩
      have h : U.value k r ≤ ⊥ := by rw [ConvexSupport.value, ite_eq_right hr]
      exact (aZero 0 hr).trans ((Submodule.mem_bot _).1 (h z.property)).symm
  · intro r
    ext x
    change (∃ y, dval 0 r y = x) ↔ aVal x = 0
    constructor
    · rintro ⟨y, rfl⟩
      apply Subtype.ext
      change aSum (dval 0 r y) = 0
      rw [← haE, hdE, hhD]
    · intro hx
      by_cases hr : r ∈ U.set
      · obtain ⟨t, ht⟩ := hr
        exact hcontract 0 r x t ht (hda x (congrArg Subtype.val hx))
      · exact ⟨0, (hzF hr _).trans (hzF hr x).symm⟩
  · intro j r
    ext x
    change (∃ y, dval (j + 1) r y = x) ↔ dval j r x = 0
    constructor
    · rintro ⟨y, rfl⟩
      apply hext
      intro A
      rw [hdval, hdE, hhD]
      rfl
    · intro hx
      by_cases hr : r ∈ U.set
      · obtain ⟨t, ht⟩ := hr
        apply hcontract (j + 1) r x t ht
        rw [← hdE, hx]
        funext A
        unfold E
        split_ifs <;> rfl
      · exact ⟨0, (hzF hr _).trans (hzF hr x).symm⟩
  · intro j r x A
    change (dval j r x).val A = _
    rw [hdval, hD]
    refine Eq.trans ?_ (simplexBoundary (fun B => x.val B) A)
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with hi
    · rfl
    · rw [hE x (⟨insert i A.val, by rw [Finset.card_insert_of_notMem hi, A.property]⟩ : Faces m (j + 1))]

private theorem kernelAppExact {A B : PMod P k} (d : A ⟶ B) (r : P) :
    Function.Injective ((kernel.ι d).app r).hom ∧
      LinearMap.range ((kernel.ι d).app r).hom = LinearMap.ker (d.app r).hom := by
  let E := (evaluation P (ModuleCat.{0} k)).obj r
  let i := PreservesKernel.iso E d
  let e := i ≪≫ ModuleCat.kernelIsoKer (d.app r)
  have h : (kernel.ι d).app r = e.hom ≫ ModuleCat.ofHom (LinearMap.ker (d.app r).hom).subtype := by
    dsimp only [e]
    rw [Iso.trans_hom, Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype]
    have hi := PreservesKernel.iso_inv_ι E d
    change i.inv ≫ (kernel.ι d).app r = kernel.ι (d.app r) at hi
    rw [← hi, Iso.hom_inv_id_assoc]
  have hx (x : (kernel d).obj r) : ((kernel.ι d).app r).hom x = (e.hom.hom x).val :=
    congrArg (fun z => z.hom x) h
  constructor
  · intro x y he
    exact e.toLinearEquiv.injective (Subtype.ext ((hx x).symm.trans (he.trans (hx y))))
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      rw [hx]
      exact (e.hom.hom y).property
    · intro hmem
      refine ⟨e.inv.hom ⟨x, hmem⟩, ?_⟩
      rw [hx]
      exact congrArg Subtype.val (e.toLinearEquiv.apply_symm_apply ⟨x, hmem⟩)

private theorem augmentedResolution (E : ExactClass P k) (F : ℕ → PMod P k) (M : PMod P k)
    (a : F 0 ⟶ M) (d : ∀ j, F (j + 1) ⟶ F j)
    (ha : IsSurj a)
    (he0 : ∀ r, LinearMap.range ((d 0).app r).hom = LinearMap.ker (a.app r).hom)
    (hes : ∀ j r, LinearMap.range ((d (j + 1)).app r).hom = LinearMap.ker ((d j).app r).hom)
    (hp : ∀ j, E.Projective (F j)) (hF : ∀ j, PFD (F j)) (hM : PFD M)
    (hex : ∀ j (S : ShortComplex (PMod P k)), finiteOrdinaryExact S →
      (∃ p : F (j + 1) ⟶ S.X₁, IsSurj p) → E S) :
    ∃ R : FiniteRelativeResolution E M, R.term = F := by
  let T : ℕ → PMod P k := fun j => match j with | 0 => M | j + 1 => F j
  let t : ∀ j, F j ⟶ T j := fun j => match j with | 0 => a | j + 1 => d j
  have he' (j : ℕ) (r : P) : LinearMap.range ((d j).app r).hom =
      LinearMap.ker ((t j).app r).hom := by
    cases j with
    | zero => exact he0 r
    | succ j => exact hes j r
  have ht (j : ℕ) : d j ≫ t j = 0 := by
    apply NatTrans.ext
    funext r
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (t j |>.app r |>.hom) ((d j |>.app r |>.hom) x) = 0
    have hh : ((d j).app r).hom x ∈ LinearMap.range ((d j).app r).hom := ⟨x, rfl⟩
    rw [he' j r] at hh
    exact hh
  let Y : ℕ → PMod P k := fun j => match j with | 0 => M | j + 1 => kernel (t j)
  let p : ∀ j, F j ⟶ Y j := fun j => match j with
    | 0 => a
    | j + 1 => kernel.lift (t j) (d j) (ht j)
  let i (j : ℕ) : Y (j + 1) ⟶ F j := kernel.ι (t j)
  have hi (j : ℕ) : p (j + 1) ≫ i j = t (j + 1) := kernel.lift_ι _ _ _
  have hz (j : ℕ) : i j ≫ p j = 0 := by
    cases j with
    | zero => exact kernel.condition _
    | succ j =>
      apply (cancel_mono (i j)).mp
      rw [Category.assoc, hi, zero_comp]
      exact kernel.condition _
  have hsur (j : ℕ) : IsSurj (p j) := by
    cases j with
    | zero => exact ha
    | succ j =>
      intro r y
      have hy : ((i j).app r).hom y ∈ LinearMap.ker ((t j).app r).hom := by
        rw [← (kernelAppExact (t j) r).2]
        exact ⟨y, rfl⟩
      rw [← he' j r] at hy
      obtain ⟨x, hx⟩ := hy
      exact ⟨x, (kernelAppExact (t j) r).1 ((comp_eq_apply (hi j) r x).trans hx)⟩
  have hpY (j : ℕ) : PFD (Y j) := by
    cases j with
    | zero => exact hM
    | succ j =>
      intro r
      let _ : Module.Finite k ((F j).obj r) := hF j r
      exact Module.Finite.of_injective ((i j).app r).hom (kernelAppExact (t j) r).1
  refine ⟨⟨F, Y, Iso.refl M, i, p, hz, ?_, hp⟩, rfl⟩
  intro j
  let S := ShortComplex.mk (i j) (p j) (hz j)
  apply hex j S _ ⟨p (j + 1), hsur (j + 1)⟩
  refine ⟨hpY (j + 1), hF j, hpY j, ?_⟩
  have : Epi (p j) := (NatTrans.epi_iff_epi_app _).2 fun r =>
    (ModuleCat.epi_iff_surjective _).2 (hsur j r)
  have : Mono (i j) := inferInstanceAs (Mono (kernel.ι (t j)))
  have hx : S.Exact := by
    apply ShortComplex.exact_of_f_is_kernel
    refine KernelFork.IsLimit.ofι' (i j) (hz j) ?_
    intro W s hs
    have ht' : s ≫ t j = 0 := by
      cases j with
      | zero => exact hs
      | succ j => rw [← hi j, ← Category.assoc, hs, zero_comp]
    exact ⟨kernel.lift (t j) s ht', kernel.lift_ι _ _ _⟩
  exact ⟨hx⟩

private theorem ordinaryResolution (F : ℕ → PMod P k) (M : PMod P k)
    (a : F 0 ⟶ M) (d : ∀ j, F (j + 1) ⟶ F j)
    (ha : IsSurj a)
    (he0 : ∀ r, LinearMap.range ((d 0).app r).hom = LinearMap.ker (a.app r).hom)
    (hes : ∀ j r, LinearMap.range ((d (j + 1)).app r).hom = LinearMap.ker ((d j).app r).hom)
    (hp : ∀ j, finiteOrdinaryExact.Projective (F j)) (hM : PFD M) :
    ∃ R : FiniteRelativeResolution finiteOrdinaryExact M, R.term = F :=
  augmentedResolution finiteOrdinaryExact F M a d ha he0 hes hp (fun j => (hp j).1) hM
    (fun _ _ h _ => h)

private theorem freeProjective {I : Type} (g : I → P) :
    CategoryTheory.Projective (free k I g) := by
  refine ⟨fun f e _ => lemma2_4 e (fun r => ?_) g f⟩
  have h := (NatTrans.epi_iff_epi_app e).mp (inferInstance : Epi e) r
  exact (ModuleCat.epi_iff_surjective _).mp h

private theorem ordinaryFreeProjective {I : Type} [Finite I] (g : I → P) :
    finiteOrdinaryExact.Projective (free k I g) := by
  have hp : PFD (free k I g) := fun r =>
    inferInstanceAs (Module.Finite k (Finsupp.supported k k {i | g i ≤ r}))
  refine ⟨hp, fun S hS f => ?_⟩
  have := freeProjective (k := k) g
  have := hS.2.2.2.epi_g
  exact CategoryTheory.Projective.factors f S.g

private theorem resolutionBound [Finite P] {M : PMod P k}
    (R : FiniteRelativeResolution finiteOrdinaryExact M) (n : ℕ) (hn : R.LengthLE n) :
    HasProjectiveDimensionLT M (n + 1) := by
  have hp (j : ℕ) : CategoryTheory.Projective (R.term j) := by
    obtain ⟨i, g, ⟨e⟩⟩ := (lemma2_4_projective (R.projective j).1).mp (R.projective j)
    exact CategoryTheory.Projective.of_iso e.symm (freeProjective g)
  have hb (j : ℕ) (h : IsZero (R.term j)) : IsZero (R.syzygy j) := by
    have hh := (R.exact j).2.2.2.epi_g
    change Epi (R.quotient j) at hh
    apply (IsZero.iff_id_eq_zero _).mpr
    exact (cancel_epi (R.quotient j)).mp (h.eq_of_src _ _)
  have hi (d j : ℕ) (h : j + d = n + 1) : HasProjectiveDimensionLT (R.syzygy j) d := by
    induction d generalizing j with
    | zero =>
      apply (hasProjectiveDimensionLT_zero_iff_isZero _).mpr
      exact hb j (hn j (by omega))
    | succ d ih =>
      have hs := (R.exact j).2.2.2
      have h₁ := ih (j + 1) (by omega)
      have := hp j
      have h₂ := hasProjectiveDimensionLT_of_ge (R.term j) 1 (d + 1) (by omega)
      exact hs.hasProjectiveDimensionLT_X₃ d h₁ h₂
  have := hi (n + 1) 0 (by omega)
  exact hasProjectiveDimensionLT_of_iso R.start _

private theorem shortestOrdinary [Finite P] {M : PMod P k}
    (R : FiniteRelativeResolution finiteOrdinaryExact M) (n : ℕ)
    (hn : R.LengthLE n)
    (ht : ∀ j, j + 1 = n → (∀ f : R.term j ⟶ R.term n, f = 0) ∧ ¬ IsZero (R.term n)) :
    finiteRelativeDim finiteOrdinaryExact M = (n : ℕ∞) := by
  have hu : finiteRelativeDim finiteOrdinaryExact M ≤ (n : ℕ∞) :=
    iInf_le_of_le n (iInf_le _ ⟨R, hn⟩)
  apply le_antisymm hu
  apply le_iInf
  intro d
  apply le_iInf
  rintro ⟨T, hT⟩
  by_contra hnd
  have hd : d < n := by simpa only [not_le, ENat.natCast_lt_natCast] using hnd
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hd' := resolutionBound T d hT
  have hl : HasProjectiveDimensionLT M (j + 1) :=
    hasProjectiveDimensionLT_of_ge M (d + 1) (j + 1) (by omega)
  have hsy (i l : ℕ) (h : i + l = j) : HasProjectiveDimensionLT (R.syzygy i) (l + 1) := by
    induction i generalizing l with
    | zero =>
      obtain rfl : l = j := by omega
      exact hasProjectiveDimensionLT_of_iso R.start.symm _
    | succ i ih =>
      have hs := (R.exact i).2.2.2
      have := ih (l + 1) (by omega)
      have hp : CategoryTheory.Projective (R.term i) := by
        obtain ⟨m, g, ⟨e⟩⟩ := (lemma2_4_projective (R.projective i).1).mp (R.projective i)
        exact CategoryTheory.Projective.of_iso e.symm (freeProjective g)
      exact hs.hasProjectiveDimensionLT_X₁ (l + 1)
        (hasProjectiveDimensionLT_of_ge (R.term i) 1 (l + 1) (by omega)) inferInstance
  have : CategoryTheory.Projective (R.syzygy j) := projective_iff_hasProjectiveDimensionLT_one.mpr
    (hsy j 0 (by omega))
  let S := ShortComplex.mk (R.inclusion j) (R.quotient j) (R.zero j)
  have hs : S.ShortExact := (R.exact j).2.2.2
  let s := hs.splittingOfProjective
  have hz : IsZero (R.syzygy (j + 2)) := by
    have h := (R.exact (j + 2)).2.2.2.epi_g
    change Epi (R.quotient (j + 2)) at h
    apply (IsZero.iff_id_eq_zero _).mpr
    exact (cancel_epi (R.quotient (j + 2))).mp ((hn _ (by omega)).eq_of_src _ _)
  have hq : IsIso (R.quotient (j + 1)) :=
    ((R.exact (j + 1)).2.2.2.isIso_g_iff).mpr hz
  let e := asIso (R.quotient (j + 1))
  have hzero : s.r ≫ e.inv = 0 := (ht j rfl).1 _
  have hr : e.hom ≫ R.inclusion j ≫ s.r ≫ e.inv = 𝟙 _ := by
    rw [← Category.assoc (R.inclusion j), show R.inclusion j ≫ s.r = 𝟙 _ from s.f_r]
    simp [e]
  rw [hzero, comp_zero] at hr
  exact (ht j rfl).2 ((IsZero.iff_id_eq_zero _).mpr hr.symm)

private theorem freeFacesZero {m j : ℕ} (f : Fin m → P) (h : m < j + 1) :
    IsZero (free k (Faces m j) (faceGrade f)) := by
  have : IsEmpty (Faces m j) := ⟨fun A => by
    have hb := Finset.card_le_univ A.val
    rw [A.property, Fintype.card_fin] at hb
    omega⟩
  apply (Functor.isZero_iff _).mpr
  intro r
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact ⟨fun x y => Subtype.ext (Finsupp.ext fun A => isEmptyElim A)⟩

private theorem freeTopFace {m : ℕ} (hm : 0 < m) (f : Fin m → P) :
    (¬ IsZero (free k (Faces m (m - 1)) (faceGrade f))) ∧
    (∀ {I : Type} (g : I → P),
      (∀ i, g i < Finset.univ.sup' (Finset.card_pos.mp (by simpa using hm)) f) →
      ∀ u : free k I g ⟶ free k (Faces m (m - 1)) (faceGrade f), u = 0) := by
  let A : Faces m (m - 1) := ⟨Finset.univ, by simp; omega⟩
  have hu (B : Faces m (m - 1)) : B = A := by
    apply Subtype.ext
    apply Finset.eq_univ_of_card
    rw [B.property, Fintype.card_fin]
    omega
  constructor
  · intro hz
    have hh := (Functor.isZero_iff _).mp hz (faceGrade f A)
    have hs := ModuleCat.isZero_iff_subsingleton.mp hh
    have h := hs.elim (gen (Faces m (m - 1)) (faceGrade f) A) 0
    have h' := congrArg (fun x : (free k (Faces m (m - 1)) (faceGrade f)).obj (faceGrade f A) => x.val A) h
    exact one_ne_zero (Finsupp.single_eq_same.symm.trans h')
  · intro I g hg u
    apply free_hom_ext
    intro i
    have z : (u.app (g i)).hom (gen I g i) = 0 := by
      apply Subtype.ext
      apply Finsupp.ext
      intro B
      have hb : ¬ faceGrade f B ≤ g i := by
        rw [hu B]
        exact not_le_of_gt (hg i)
      exact (Finsupp.mem_supported' k _).mp ((u.app (g i)).hom (gen I g i)).property B hb
    exact z

/-- Proposition 5.1, p. 17. Distinct top join makes the subset resolution shortest. -/
theorem proposition5_1_shortest [Finite P] {m : ℕ} (hm : 0 < m) (f : Fin m → P)
    (h : ∀ A : Finset (Fin m), A.Nonempty → A ≠ Finset.univ →
      ∀ hA, A.sup' hA f < Finset.univ.sup' (Finset.card_pos.mp (by simpa using hm)) f) :
    finiteRelativeDim finiteOrdinaryExact ((generatedUpset f).module k) = (m - 1 : ℕ) := by
  obtain ⟨T⟩ := proposition5_1 (k := k) f
  have hU : PFD ((generatedUpset f).module k) := fun r =>
    inferInstanceAs (Module.Finite k ((generatedUpset f).value k r))
  obtain ⟨R, hR⟩ := ordinaryResolution (fun j => free k (Faces m j) (faceGrade f))
    _ T.augmentation T.differential T.surjective
    T.exactAugmentation T.exactDifferential (fun _ => ordinaryFreeProjective (faceGrade f)) hU
  apply shortestOrdinary R (m - 1)
  · intro j hj
    rw [hR]
    exact freeFacesZero f (by omega)
  · intro j hj
    rw [hR]
    obtain ⟨hz, hhom⟩ := freeTopFace (k := k) hm f
    refine ⟨hhom (faceGrade f) ?_, hz⟩
    intro A
    apply h A.val (Finset.card_pos.mp (by rw [A.property]; omega))
    intro he
    have hc := congrArg Finset.card he
    rw [A.property, Finset.card_univ, Fintype.card_fin] at hc
    omega

/-- Notation 5.2, p. 17. Minimal elements outside the principal downset. -/
def downsetObstructions (a : P) : Set P :=
  {b | ¬ b ≤ a ∧ ∀ c, c < b → c ≤ a}

def upperCovers (a : P) : Set P := {b | a ⋖ b}

def finiteSet [Finite P] (S : Set P) : Finset P := (Set.toFinite S).toFinset

private theorem downsetTaylor [Finite P] [OrderBot P] (a : P) :
    let S := downsetObstructions a
    let m := S.ncard
    ∃ (e : Fin m ≃ S) (T : FiniteRelativeResolution finiteOrdinaryExact (rectangleTo k a)),
      T.term = (fun j => match j with
        | 0 => proj k (⊥ : P)
        | j + 1 => free k (Faces m j) (faceGrade (fun i => (e i).val))) := by
  let S := downsetObstructions a
  let m := S.ncard
  have hm : Nat.card S = m := Nat.card_coe_set_eq _
  let e : Fin m ≃ S := (Finite.equivFinOfCardEq hm).symm
  let f (i : Fin m) := (e i).val
  let U := generatedUpset f
  have hU (r : P) : r ∈ U.set ↔ ¬ r ≤ a := by
    constructor
    · rintro ⟨i, hi⟩ hra
      exact (e i).property.1 (hi.trans hra)
    · intro hr
      obtain ⟨b, hb, hb'⟩ := exists_minimal_le_of_wellFoundedLT (fun s : P => ¬ s ≤ a) r hr
      have hbS : b ∈ S := ⟨hb'.prop, fun c hcb => by
        by_contra hca
        exact hb'.not_lt hca hcb⟩
      obtain ⟨i, hi⟩ := e.surjective ⟨b, hbS⟩
      exact ⟨i, (congrArg Subtype.val hi).le.trans hb⟩
  obtain ⟨R⟩ := proposition5_1 (k := k) f
  let B := proj k (⊥ : P)
  let V : ConvexSupport P := downsetSupport (Set.Iic a) (fun _ _ h hi => h.trans hi)
  have hB (r : P) (x y : B.obj r) (h : x.val () = y.val ()) : x = y := by
    apply Subtype.ext
    exact Finsupp.ext fun i => by cases i; exact h
  let v (r : P) (c : k) : B.obj r := ⟨Finsupp.single () c, Finsupp.single_mem_supported _ _ bot_le⟩
  have hv (r : P) (c : k) : (v r c).val () = c := Finsupp.single_eq_same
  have hvz (r : P) : v r 0 = 0 := hB r _ _ (hv r 0)
  let u : U.module k ⟶ B := {
    app := fun r => ModuleCat.ofHom {
      toFun := fun x => v r x.val
      map_add' := by
        intro x y
        apply hB
        exact (hv r _).trans (congrArg₂ (· + ·) (hv r _) (hv r _)).symm
      map_smul' := by
        intro c x
        apply hB
        exact (hv r _).trans (congrArg (c * ·) (hv r _)).symm }
    naturality := by
      intro r s w
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply hB
      change (v s ((U.map (k := k) w).hom x).val).val () = (v r x.val).val ()
      rw [hv, hv]
      by_cases hs : s ∈ U.set
      · rw [ConvexSupport.map, dite_eq_left hs]
        rfl
      · rw [ConvexSupport.map, dite_eq_right hs]
        have hh : U.value k r ≤ ⊥ := by
          rw [ConvexSupport.value, ite_eq_right (fun h => hs ((hU s).2
            (fun hsa => (hU r).1 h ((leOfHom w).trans hsa))))]
        exact ((Submodule.mem_bot _).1 (hh x.property)).symm }
  let qval (r : P) (x : B.obj r) : V.value k r :=
    if hr : r ≤ a then ⟨x.val (), by rw [ConvexSupport.value, ite_eq_left (show r ∈ V.set from hr)]; exact Submodule.mem_top⟩ else 0
  have hqval (r : P) (x : B.obj r) : (qval r x).val = if r ≤ a then x.val () else 0 := by
    unfold qval
    split_ifs <;> rfl
  let q : B ⟶ rectangleTo k a := {
    app := fun r => ModuleCat.ofHom {
      toFun := qval r
      map_add' := by
        intro x y
        apply Subtype.ext
        have h (i j : k) : (if r ≤ a then i + j else 0) =
            (if r ≤ a then i else 0) + (if r ≤ a then j else 0) := by
          split_ifs <;> simp
        exact (hqval r (x + y)).trans ((h _ _).trans
          (congrArg₂ (· + ·) (hqval r x).symm (hqval r y).symm))
      map_smul' := by
        intro c x
        apply Subtype.ext
        have h (i : k) : (if r ≤ a then c * i else 0) = c * (if r ≤ a then i else 0) := by
          split_ifs <;> simp
        exact (hqval r (c • x)).trans ((h _).trans (congrArg (c * ·) (hqval r x).symm)) }
    naturality := by
      intro r s w
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change (qval s ((B.map w).hom x)).val = ((V.map (k := k) w).hom (qval r x)).val
      rw [hqval]
      by_cases hs : s ≤ a
      · rw [ConvexSupport.map, dite_eq_left (show s ∈ V.set from hs), ite_eq_left hs]
        change x.val () = (qval r x).val
        rw [hqval, ite_eq_left ((leOfHom w).trans hs)]
      · rw [ConvexSupport.map, dite_eq_right (show s ∉ V.set from hs), ite_eq_right hs]
        rfl }
  have hau : ∀ r, LinearMap.range ((R.augmentation ≫ u).app r).hom = LinearMap.ker (q.app r).hom := by
    intro r
    ext x
    change (∃ y, v r ((R.augmentation.app r).hom y).val = x) ↔ qval r x = 0
    constructor
    · rintro ⟨y, rfl⟩
      apply Subtype.ext
      rw [hqval, hv]
      by_cases hr : r ≤ a
      · rw [ite_eq_left hr]
        have hz : U.value k r ≤ ⊥ := by
          rw [ConvexSupport.value, ite_eq_right (fun h => (hU r).1 h hr)]
        exact (Submodule.mem_bot _).1 (hz ((R.augmentation.app r).hom y).property)
      · exact ite_eq_right hr
    · intro hx
      have hu : ∃ t : (U.module k).obj r, v r t.val = x := by
        by_cases hr : r ≤ a
        · use 0
          apply hB
          have h := congrArg Subtype.val hx
          change (qval r x).val = 0 at h
          rw [hqval, ite_eq_left hr] at h
          exact (hv r 0).trans h.symm
        · have hx' : x.val () ∈ U.value k r := by
            rw [ConvexSupport.value, ite_eq_left ((hU r).2 hr)]
            exact Submodule.mem_top
          exact ⟨⟨x.val (), hx'⟩, hB r _ _ (hv r _)⟩
      obtain ⟨t, ht⟩ := hu
      obtain ⟨y, rfl⟩ := R.surjective r t
      exact ⟨y, ht⟩
  have hq : IsSurj q := by
    intro r y
    by_cases hr : r ≤ a
    · refine ⟨v r y.val, Subtype.ext ?_⟩
      change (qval r (v r y.val)).val = y.val
      rw [hqval, ite_eq_left hr, hv]
    · refine ⟨0, Subtype.ext ?_⟩
      have hz : V.value k r ≤ ⊥ := by rw [ConvexSupport.value, ite_eq_right (show r ∉ V.set from hr)]
      change (qval r 0).val = y.val
      rw [hqval, ite_eq_right hr]
      exact ((Submodule.mem_bot _).1 (hz y.property)).symm
  let F : ℕ → PMod P k := fun j => match j with | 0 => B | j + 1 => free k (Faces m j) (faceGrade f)
  let d : ∀ j, F (j + 1) ⟶ F j := fun j => match j with
    | 0 => R.augmentation ≫ u
    | j + 1 => R.differential j
  have hp (j : ℕ) : finiteOrdinaryExact.Projective (F j) := by
    cases j with
    | zero => exact ordinaryFreeProjective (fun _ : Unit => (⊥ : P))
    | succ j => exact ordinaryFreeProjective (faceGrade f)
  have he (j : ℕ) (r : P) : LinearMap.range ((d (j + 1)).app r).hom = LinearMap.ker ((d j).app r).hom := by
    cases j with
    | zero =>
      change LinearMap.range ((R.differential 0).app r).hom =
        LinearMap.ker ((R.augmentation ≫ u).app r).hom
      rw [R.exactAugmentation]
      ext x
      change ((R.augmentation.app r).hom x = 0) ↔ v r ((R.augmentation.app r).hom x).val = 0
      constructor
      · intro h
        rw [h]
        exact hvz r
      · intro h
        apply Subtype.ext
        exact (hv r _).symm.trans (congrArg (fun z : B.obj r => z.val ()) h)
    | succ j => exact R.exactDifferential j r
  have hV : PFD (rectangleTo k a) := fun r => inferInstanceAs (Module.Finite k (V.value k r))
  obtain ⟨T, hT⟩ := ordinaryResolution F _ q d hq hau he hp hV
  exact ⟨e, T, hT⟩

private theorem downsetTaylorLength [Finite P] [OrderBot P] (a : P)
    {e : Fin (downsetObstructions a).ncard ≃ downsetObstructions a}
    {T : FiniteRelativeResolution finiteOrdinaryExact (rectangleTo k a)}
    (hT : T.term = (fun j => match j with
      | 0 => proj k (⊥ : P)
      | j + 1 => free k (Faces (downsetObstructions a).ncard j) (faceGrade (fun i => (e i).val)))) :
    T.LengthLE (downsetObstructions a).ncard := by
  intro j hj
  rw [hT]
  cases j with
  | zero => omega
  | succ j => exact freeFacesZero _ hj

/-- Corollary 5.3, p. 17. A principal downset has a projective resolution indexed by
subsets of the minimal elements of its complement. -/
theorem corollary5_3 [Finite P] [OrderBot P] (a : P) :
    finiteRelativeDim finiteOrdinaryExact (rectangleTo k a) ≤ (downsetObstructions a).ncard := by
  obtain ⟨e, T, hT⟩ := downsetTaylor (k := k) a
  exact iInf_le_of_le _ (iInf_le _ ⟨T, downsetTaylorLength a hT⟩)

/-- Corollary 5.3, p. 17. When the joins of proper subsets are smaller, the bound is attained. -/
theorem corollary5_3_sharp [Finite P] [OrderBot P] (a : P)
    (h : ∀ s : Finset P, ↑s ⊂ downsetObstructions a → s.sup id < (finiteSet (downsetObstructions a)).sup id) :
    finiteRelativeDim finiteOrdinaryExact (rectangleTo k a) = (downsetObstructions a).ncard := by
  obtain ⟨e, R, hR⟩ := downsetTaylor (k := k) a
  let S := downsetObstructions a
  let m := S.ncard
  let f (i : Fin m) := (e i).val
  change finiteRelativeDim finiteOrdinaryExact (rectangleTo k a) = (m : ℕ∞)
  by_cases hm : 0 < m
  · have htop : Finset.univ.sup' (Finset.card_pos.mp (by simpa using hm)) f = (finiteSet S).sup id := by
      have hS : Finset.univ.image f = finiteSet S := by
        ext s
        constructor
        · intro hs
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
          exact (Set.Finite.mem_toFinset _).mpr (e i).property
        · intro hs
          obtain ⟨i, hi⟩ := e.surjective ⟨s, (Set.Finite.mem_toFinset _).mp hs⟩
          exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩
      rw [Finset.sup'_eq_sup, ← hS, Finset.sup_image]
      rfl
    have hproper (A : Finset (Fin m)) (hA : A ≠ Finset.univ) : ↑(A.image f) ⊂ S := by
      apply Set.ssubset_iff_subset_ne.mpr
      refine ⟨?_, ?_⟩
      · intro s hs
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
        exact (e i).property
      · intro he
        apply hA
        apply Finset.eq_univ_of_forall
        intro i
        have hmem : f i ∈ A.image f := by
          change f i ∈ (↑(A.image f) : Set P)
          rw [he]
          exact (e i).property
        obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hmem
        obtain rfl : j = i := e.injective (Subtype.ext hji)
        exact hj
    apply shortestOrdinary R m (downsetTaylorLength a hR)
    intro j hj
    obtain ⟨hz, hhom⟩ := freeTopFace (k := k) hm f
    obtain he : m = (m - 1) + 1 := by omega
    have hRm : R.term m = free k (Faces m (m - 1)) (faceGrade f) := by
      rw [hR]
      exact congrArg (fun n : ℕ => match n with
        | 0 => proj k (⊥ : P)
        | j + 1 => free k (Faces m j) (faceGrade f)) he
    rw [hRm]
    refine ⟨?_, hz⟩
    cases j with
    | zero =>
      have hb : (⊥ : P) < (finiteSet S).sup id := by
        obtain ⟨i⟩ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
        have hnon : ¬ f i ≤ a := (e i).property.1
        have hbi : (⊥ : P) < f i := lt_of_le_of_ne bot_le (fun hbi => hnon (hbi ▸ bot_le))
        exact hbi.trans_le (Finset.le_sup (f := id) ((Set.Finite.mem_toFinset _).mpr (e i).property))
      rw [hR]
      exact hhom (fun _ : Unit => (⊥ : P)) (fun _ => htop.symm ▸ hb)
    | succ j =>
      rw [hR]
      apply hhom (faceGrade f)
      intro A
      have hA : A.val ≠ Finset.univ := by
        intro he'
        have hc := congrArg Finset.card he'
        rw [A.property, Finset.card_univ, Fintype.card_fin] at hc
        omega
      rw [htop, faceGrade, Finset.sup'_eq_sup]
      exact (Finset.sup_image A.val f id) ▸ h _ (hproper _ hA)
  · have hz : m = 0 := by omega
    apply le_antisymm
    · exact corollary5_3 (k := k) a
    · rw [hz]
      exact bot_le

/-- Lemma 5.12, p. 19. A short exact sequence is rank exact when the maps from the bottom
in its first term are all surjective. -/
theorem lemma5_12 [OrderBot P] (S : ShortComplex (PMod P k)) (hS : finiteOrdinaryExact S)
    (h : ∀ a : P, Function.Surjective (S.X₁.map (homOfLE (bot_le (a := a)))).hom) :
    RankExact S := by
  obtain ⟨_, h₂, _, hS⟩ := hS
  refine ⟨hS, ?_⟩
  intro a b hab
  let e (r : P) := (evaluation P (ModuleCat.{0} k)).obj r
  have ha := hS.map_of_exact (e a)
  have hb := hS.map_of_exact (e b)
  let A := (S.X₁.map (homOfLE hab)).hom
  let B := (S.X₂.map (homOfLE hab)).hom
  let C := (S.X₃.map (homOfLE hab)).hom
  let fa := (S.f.app a).hom
  let fb := (S.f.app b).hom
  let ga := (S.g.app a).hom
  let gb := (S.g.app b).hom
  have hfa (x : S.X₁.obj a) : B (fa x) = fb (A x) :=
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (S.f.naturality (homOfLE hab))) x).symm
  have hga (x : S.X₂.obj a) : C (ga x) = gb (B x) :=
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (S.g.naturality (homOfLE hab))) x).symm
  have hA : Function.Surjective A := by
    intro y
    obtain ⟨x, hx⟩ := h b y
    refine ⟨(S.X₁.map (homOfLE (bot_le (a := a)))).hom x, ?_⟩
    change ((S.X₁.map (homOfLE (bot_le (a := a)))) ≫ S.X₁.map (homOfLE hab)).hom x = y
    rw [← S.X₁.map_comp]
    exact hx
  let F : LinearMap.range A →ₗ[k] LinearMap.range B :=
    (fb.comp (LinearMap.range A).subtype).codRestrict _ (by
      rintro ⟨_, x, rfl⟩
      exact ⟨fa x, hfa x⟩)
  let G : LinearMap.range B →ₗ[k] LinearMap.range C :=
    (gb.comp (LinearMap.range B).subtype).codRestrict _ (by
      rintro ⟨_, x, rfl⟩
      exact ⟨ga x, hga x⟩)
  have hFb : Function.Injective fb := (ModuleCat.mono_iff_injective _).mp hb.mono_f
  have hGa : Function.Surjective ga := (ModuleCat.epi_iff_surjective _).mp ha.epi_g
  have hF : Function.Injective F := fun x y hxy => Subtype.ext (hFb (congrArg Subtype.val hxy))
  have hG : Function.Surjective G := by
    rintro ⟨_, x, rfl⟩
    obtain ⟨y, rfl⟩ := hGa x
    exact ⟨⟨B y, LinearMap.mem_range_self B y⟩, Subtype.ext (hga y).symm⟩
  have he : LinearMap.range fb = LinearMap.ker gb :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp hb.exact
  have he' : LinearMap.range F = LinearMap.ker G := by
    ext x
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, rfl⟩
      apply Subtype.ext
      change gb (fb y.val) = 0
      exact LinearMap.mem_ker.mp (he ▸ LinearMap.mem_range_self fb y.val)
    · intro hx
      have hx' : x.val ∈ LinearMap.ker gb := LinearMap.mem_ker.mpr (congrArg Subtype.val hx)
      obtain ⟨y, hy⟩ := LinearMap.mem_range.mp (he.symm ▸ hx')
      obtain ⟨z, rfl⟩ := hA y
      exact ⟨⟨A z, LinearMap.mem_range_self A z⟩, Subtype.ext hy⟩
  let _ : Module.Finite k (S.X₂.obj b) := h₂ b
  have hd := G.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hG, finrank_top, ← he', LinearMap.finrank_range_of_inj hF] at hd
  change (Module.finrank k (LinearMap.range B) : ℤ) =
    (Module.finrank k (LinearMap.range A) : ℤ) + (Module.finrank k (LinearMap.range C) : ℤ)
  rw [Nat.add_comm] at hd
  exact_mod_cast hd.symm

private theorem upsetValue_le {U V : ConvexSupport P} (h : U.set ⊆ V.set) (r : P) :
    U.value k r ≤ V.value k r := by
  by_cases hr : r ∈ U.set
  · rw [ConvexSupport.value, ConvexSupport.value, ite_eq_left hr, ite_eq_left (h hr)]
  · rw [ConvexSupport.value, ite_eq_right hr]
    exact bot_le

private theorem upsetInclusion {U V : ConvexSupport P} (hUpp : IsUpperSet U.set) (h : U.set ⊆ V.set) :
    ∃ u : U.module k ⟶ V.module k, ∀ r x, Subtype.val ((u.app r).hom x) = Subtype.val x := by
  refine ⟨{ app := fun r => ModuleCat.ofHom (Submodule.inclusion (upsetValue_le h r))
            naturality := ?_ }, fun _ _ => rfl⟩
  intro a b w
  ·
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ((U.map w).hom x : k) =
      ((V.map w).hom ((Submodule.inclusion (upsetValue_le h a)) x) : k)
    by_cases hU : b ∈ U.set
    · simp only [ConvexSupport.map, dite_eq_left hU, dite_eq_left (h hU)]
      rfl
    · by_cases hV : b ∈ V.set
      · have ha : a ∉ U.set := fun ha => hU (hUpp (leOfHom w) ha)
        have hb : U.value k a ≤ ⊥ := by rw [ConvexSupport.value, ite_eq_right ha]
        have hz : Subtype.val x = (0 : k) := (Submodule.mem_bot _).mp (hb x.property)
        rw [ConvexSupport.map, ConvexSupport.map, dite_eq_right hU, dite_eq_left hV]
        change (0 : k) = Subtype.val x
        exact hz.symm
      · simp only [ConvexSupport.map, dite_eq_right hU, dite_eq_right hV]
        rfl

private theorem freeGradeInclusion {I : Type} {f g : I → P} (h : ∀ i, g i ≤ f i) :
    ∃ v : free k I f ⟶ free k I g, ∀ r x, ((v.app r).hom x).val = x.val := by
  refine ⟨{ app := fun r => ModuleCat.ofHom (Submodule.inclusion
              (Finsupp.supported_mono (fun i (hi : f i ≤ r) => (h i).trans hi)))
            naturality := ?_ }, fun _ _ => rfl⟩
  intro a b w
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subtype.ext rfl

/-- Lemma 5.13, p. 19. Lowering generator grades gives a componentwise monomorphism
of the subset resolutions extending the inclusion of the generated upsets. -/
theorem lemma5_13 {m : ℕ} {f g : Fin m → P} (h : ∀ i, g i ≤ f i)
    (R : UpsetResolution (k := k) f) (S : UpsetResolution (k := k) g) :
    ∃ (u : (generatedUpset f).module k ⟶ (generatedUpset g).module k)
      (v : ∀ j, free k (Faces m j) (faceGrade f) ⟶ free k (Faces m j) (faceGrade g)),
      (∀ r x, Subtype.val ((u.app r).hom x) = Subtype.val x) ∧
      (∀ j r x, (((v j).app r).hom x).val = x.val) ∧
      v 0 ≫ S.augmentation = R.augmentation ≫ u ∧
      ∀ j, v (j + 1) ≫ S.differential j = R.differential j ≫ v j := by
  have hs : (generatedUpset f).set ⊆ (generatedUpset g).set :=
    fun _ ⟨i, hi⟩ => ⟨i, (h i).trans hi⟩
  have hUpp : IsUpperSet (generatedUpset f).set := fun _ _ hrs ⟨i, hi⟩ => ⟨i, hi.trans hrs⟩
  obtain ⟨u, hu⟩ := upsetInclusion (k := k) hUpp hs
  have hfg (j : ℕ) (A : Faces m j) : faceGrade g A ≤ faceGrade f A :=
    Finset.sup'_le _ _ fun i hi => (h i).trans (Finset.le_sup' f hi)
  have hv' (j : ℕ) := freeGradeInclusion (k := k) (hfg j)
  choose v hv using hv'
  refine ⟨u, v, hu, hv, ?_, ?_⟩
  · apply NatTrans.ext
    funext r
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change Subtype.val ((S.augmentation.app r).hom (((v 0).app r).hom x)) =
      Subtype.val ((u.app r).hom ((R.augmentation.app r).hom x))
    rw [hu, S.augment, R.augment, hv]
  · intro j
    apply NatTrans.ext
    funext r
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    apply Finsupp.ext
    intro A
    change (((S.differential j).app r).hom (((v (j + 1)).app r).hom x)).val A =
      (((v j).app r).hom (((R.differential j).app r).hom x)).val A
    rw [hv, S.boundary, R.boundary, hv]

def obstructionBound (P : Type) [Lattice P] [Fintype P] : ℕ :=
  Finset.univ.sup fun a : P => (downsetObstructions a).ncard

private theorem appShortExact {A B C : PMod P k} (i : A ⟶ B) (q : B ⟶ C) (z : i ≫ q = 0)
    (hi : ∀ r, Function.Injective (i.app r).hom) (hq : IsSurj q)
    (he : ∀ r, LinearMap.range (i.app r).hom = LinearMap.ker (q.app r).hom) :
    (ShortComplex.mk i q z).ShortExact := by
  let S := ShortComplex.mk i q z
  have : Mono i := (NatTrans.mono_iff_mono_app _).2 fun r => (ModuleCat.mono_iff_injective _).2 (hi r)
  have : Epi q := (NatTrans.epi_iff_epi_app _).2 fun r => (ModuleCat.epi_iff_surjective _).2 (hq r)
  refine ⟨S.exact_iff_isZero_homology.mpr ((Functor.isZero_iff _).mpr (fun r => ?_))⟩
  let E := (evaluation P (ModuleCat k)).obj r
  have h : (S.map E).Exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr (he r)
  exact ((S.map E).exact_iff_isZero_homology.mp h).of_iso (S.mapHomologyIso E).symm

private theorem biproductApp [HasFiniteBiproducts (PMod P k)] {I : Type} [Fintype I]
    (F : I → PMod P k) (r : P) :
    Function.Bijective (fun x : (⨁ F).obj r => fun i => ((biproduct.π F i).app r).hom x) := by
  have hπ (i j : I) (x : (F j).obj r) :
      ((biproduct.π F i).app r).hom (((biproduct.ι F j).app r).hom x) =
        if h : j = i then (eqToHom (congrArg F h)).app r |>.hom x else 0 := by
    have h := congrArg (fun f : F j ⟶ F i => (f.app r).hom x) (biproduct.ι_π F j i)
    by_cases he : j = i
    · rw [dite_eq_left he] at h ⊢
      exact h
    · rw [dite_eq_right he] at h ⊢
      exact h
  have ht (x : (⨁ F).obj r) : ∑ i : I, ((biproduct.ι F i).app r).hom (((biproduct.π F i).app r).hom x) = x := by
    have h := congrArg (fun f : (⨁ F) ⟶ (⨁ F) => (f.app r).hom x) (biproduct.total (f := F))
    simpa only [NatTrans.app_sum, ModuleCat.hom_sum, LinearMap.sum_apply, NatTrans.comp_app,
      ModuleCat.hom_comp, LinearMap.comp_apply, NatTrans.id_app, ModuleCat.hom_id, LinearMap.id_apply] using h
  refine ⟨?_, ?_⟩
  · intro x y h
    rw [← ht x, ← ht y]
    exact Finset.sum_congr rfl fun i _ => congrArg (((biproduct.ι F i).app r).hom) (congrFun h i)
  · intro x
    refine ⟨∑ i : I, ((biproduct.ι F i).app r).hom (x i), ?_⟩
    funext i
    change ((biproduct.π F i).app r).hom (∑ j : I, ((biproduct.ι F j).app r).hom (x j)) = x i
    rw [map_sum, Finset.sum_eq_single i]
    · rw [hπ, dite_eq_left rfl]
      rfl
    · intro j _ hji
      rw [hπ, dite_eq_right hji]
    · exact fun h => (h (Finset.mem_univ i)).elim

private theorem supportValueZero (U : ConvexSupport P) {r : P} (h : r ∉ U.set)
    (x : U.value k r) : x.val = 0 := by
  have hx : U.value k r ≤ ⊥ := by rw [ConvexSupport.value, ite_eq_right h]
  exact (Submodule.mem_bot _).mp (hx x.property)

private theorem supportMapVal (U : ConvexSupport P) {r s : P} (w : r ⟶ s)
    (x : U.value k r) : ((U.map w).hom x).val = if s ∈ U.set then x.val else 0 := by
  by_cases h : s ∈ U.set
  · rw [ConvexSupport.map, dite_eq_left h, ite_eq_left h]
    rfl
  · rw [ConvexSupport.map, dite_eq_right h, ite_eq_right h]
    rfl

private theorem freeHookQuotient [OrderBot P] [HasFiniteBiproducts (PMod P k)]
    {I : Type} [Fintype I] (g : I → P) (hg : ∀ i, ⊥ < g i)
    (u : free k I g ⟶ free k I (fun _ => (⊥ : P)))
    (hu : ∀ r x, ((u.app r).hom x).val = x.val) :
    let H (i : I) : Hook P := ⟨⊥, (g i : WithTop P), WithTop.coe_lt_coe.mpr (hg i)⟩
    let Q := ⨁ fun i => (H i).convexSupport.module k
    ∃ (q : free k I (fun _ => (⊥ : P)) ⟶ Q) (z : u ≫ q = 0),
      (ShortComplex.mk u q z).ShortExact ∧
      ∀ r : P, Function.Surjective (Q.map (homOfLE (bot_le (a := r)))).hom := by
  let H (i : I) : Hook P := ⟨⊥, (g i : WithTop P), WithTop.coe_lt_coe.mpr (hg i)⟩
  let L := free k I (fun _ => (⊥ : P))
  let F (i : I) := (H i).convexSupport.module k
  have hH (i : I) (r : P) : r ∈ (H i).convexSupport.set ↔ ¬ g i ≤ r :=
    ⟨fun h hgr => h.2 (WithTop.coe_le_coe.mpr hgr), fun h => ⟨bot_le, fun hr => h (WithTop.coe_le_coe.mp hr)⟩⟩
  let tval (i : I) (r : P) (x : L.obj r) : (H i).convexSupport.value k r :=
    if hr : g i ≤ r then 0 else ⟨x.val i, by
      rw [ConvexSupport.value, ite_eq_left ((hH i r).2 hr)]
      exact Submodule.mem_top⟩
  have htval (i : I) (r : P) (x : L.obj r) :
      (tval i r x).val = if g i ≤ r then 0 else x.val i := by
    unfold tval
    split_ifs <;> rfl
  let t (i : I) : L ⟶ F i := {
    app := fun r => ModuleCat.ofHom {
      toFun := tval i r
      map_add' := by
        intro x y
        change (L.obj r) at x y
        apply Subtype.ext
        change (tval i r (x + y)).val = (tval i r x).val + (tval i r y).val
        rw [htval, htval, htval]
        split_ifs
        · exact (add_zero _).symm
        · rfl
      map_smul' := by
        intro c x
        change (L.obj r) at x
        apply Subtype.ext
        change (tval i r (c • x)).val = c * (tval i r x).val
        rw [htval, htval]
        split_ifs
        · exact (mul_zero _).symm
        · rfl }
    naturality := by
      intro r s w
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change (tval i s ((L.map w).hom x)).val =
        (((H i).convexSupport.map (k := k) w).hom (tval i r x)).val
      rw [htval, supportMapVal, htval]
      by_cases hs : g i ≤ s
      · rw [ite_eq_left hs, ite_eq_right (fun h => (hH i s).1 h hs)]
      · rw [ite_eq_right hs, ite_eq_left ((hH i s).2 hs),
          ite_eq_right (fun hr => hs (hr.trans (leOfHom w)))]
        rfl }
  let q : L ⟶ ⨁ F := biproduct.lift t
  have hq (r : P) (x : L.obj r) (i : I) :
      (((biproduct.π F i).app r).hom ((q.app r).hom x)).val = if g i ≤ r then 0 else x.val i :=
    (congrArg (fun v : L ⟶ F i => ((v.app r).hom x).val) (biproduct.lift_π t i)).trans (htval i r x)
  have hq' (r : P) : Function.Surjective (q.app r).hom := by
    intro y
    obtain ⟨x, hx⟩ := freeCoordinates (k := k) (fun _ : I => (⊥ : P)) r
      (fun i => (((biproduct.π F i).app r).hom y).val) (fun _ hz => (hz bot_le).elim)
    refine ⟨x, (biproductApp F r).injective (funext fun i => Subtype.ext ?_)⟩
    rw [hq, hx]
    by_cases hr : g i ≤ r
    · rw [ite_eq_left hr]
      exact (supportValueZero (H i).convexSupport (fun h => (hH i r).1 h hr) _).symm
    · rw [ite_eq_right hr]
  have he (r : P) : LinearMap.range (u.app r).hom = LinearMap.ker (q.app r).hom := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      apply LinearMap.mem_ker.mpr
      apply (biproductApp F r).injective
      funext i
      apply Subtype.ext
      change (((biproduct.π F i).app r).hom ((q.app r).hom ((u.app r).hom x))).val =
        (((biproduct.π F i).app r).hom 0).val
      rw [map_zero, hq, hu]
      change (if g i ≤ r then 0 else x.val i) = 0
      by_cases hr : g i ≤ r
      · rw [ite_eq_left hr]
      · exact (ite_eq_right hr).trans ((Finsupp.mem_supported' k x.val).1 x.property i hr)
    · intro hy
      have hnot (i : I) (hr : ¬ g i ≤ r) : y.val i = 0 := by
        have hh := hq r y i
        rw [LinearMap.mem_ker.mp hy, map_zero, ite_eq_right hr] at hh
        exact hh.symm
      obtain ⟨x, hx⟩ := freeCoordinates (k := k) g r y.val hnot
      exact ⟨x, Subtype.ext (Finsupp.ext fun i => by rw [hu, hx])⟩
  have z : u ≫ q = 0 := by
    apply NatTrans.ext
    funext r
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (q.app r).hom ((u.app r).hom x) = 0
    apply LinearMap.mem_ker.mp
    rw [← he]
    exact LinearMap.mem_range_self _ x
  refine ⟨q, z, appShortExact u q z ?_ hq' he, ?_⟩
  · intro r x y h
    apply Subtype.ext
    exact ((hu r x).symm.trans (congrArg Subtype.val h)).trans (hu r y)
  · intro r y
    obtain ⟨x, rfl⟩ := hq' r y
    obtain ⟨x₀, hx₀⟩ := freeCoordinates (k := k) (fun _ : I => (⊥ : P)) ⊥ x.val
      (fun _ hz => (hz le_rfl).elim)
    have hmap : (L.map (homOfLE (bot_le (a := r)))).hom x₀ = x :=
      Subtype.ext (Finsupp.ext hx₀)
    refine ⟨(q.app ⊥).hom x₀, ?_⟩
    exact (congrArg (fun v => (v.hom x₀)) (q.naturality (homOfLE (bot_le (a := r))))).symm.trans
      (congrArg (q.app r).hom hmap)

private theorem complementQuotient {U V : ConvexSupport P} (a : P)
    (hU : ∀ r, r ∈ U.set ↔ ¬ r ≤ a) (hV : ∀ r, r ∈ V.set)
    (i : U.module k ⟶ V.module k) (hi : ∀ r x, ((i.app r).hom x).val = x.val) :
    ∃ (q : V.module k ⟶ rectangleTo k a) (z : i ≫ q = 0),
      (ShortComplex.mk i q z).ShortExact := by
  let W := downsetSupport (Set.Iic a) (fun _ _ h hi => h.trans hi)
  let t (r : P) : V.value k r →ₗ[k] k := if r ≤ a then (V.value k r).subtype else 0
  have ht (r : P) (x : V.value k r) : t r x = if r ≤ a then x.val else 0 := by
    by_cases hr : r ≤ a <;> simp [t, hr]
  let L (r : P) : V.value k r →ₗ[k] W.value k r := (t r).codRestrict _ (fun x => by
    by_cases hr : r ≤ a
    · rw [ConvexSupport.value, ite_eq_left (show r ∈ W.set from hr)]
      exact Submodule.mem_top
    · rw [ht, ite_eq_right hr]
      exact Submodule.zero_mem _)
  let q : V.module k ⟶ rectangleTo k a := {
    app := fun r => ModuleCat.ofHom (L r)
    naturality := by
      intro r s w
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      change V.value k r at x
      apply Subtype.ext
      change t s ((V.map (k := k) w).hom x) = ((W.map (k := k) w).hom (L r x)).val
      rw [ht, supportMapVal V w x, ite_eq_left (hV s), supportMapVal W w (L r x)]
      change (if s ≤ a then x.val else 0) = if s ≤ a then t r x else 0
      by_cases hs : s ≤ a
      · rw [ite_eq_left hs, ite_eq_left hs, ht, ite_eq_left ((leOfHom w).trans hs)]
      · rw [ite_eq_right hs, ite_eq_right hs] }
  have hz : i ≫ q = 0 := by
    apply NatTrans.ext
    funext r
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change U.value k r at x
    apply Subtype.ext
    change t r (show V.value k r from (i.app r).hom x) = 0
    have he := ht r (show V.value k r from (i.app r).hom x)
    rw [hi r x] at he
    rw [he]
    by_cases hr : r ≤ a
    · rw [ite_eq_left hr]
      exact supportValueZero U (fun h => (hU r).1 h hr) x
    · rw [ite_eq_right hr]
  refine ⟨q, hz, appShortExact i q hz ?_ ?_ ?_⟩
  · intro r x y h
    apply Subtype.ext
    rw [← hi r x, ← hi r y, h]
  · intro r y
    refine ⟨⟨y.val, ?_⟩, ?_⟩
    · rw [ConvexSupport.value, ite_eq_left (hV r)]
      exact Submodule.mem_top
    · apply Subtype.ext
      change t r ⟨y.val, _⟩ = y.val
      rw [ht]
      by_cases hr : r ≤ a
      · rw [ite_eq_left hr]
      · rw [ite_eq_right hr]
        exact (supportValueZero W (show r ∉ W.set from hr) y).symm
  · intro r
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact LinearMap.mem_ker.mpr (congrArg (fun f => (f.app r).hom y) hz)
    · intro hx
      change V.value k r at x
      have h : t r x = 0 := congrArg (fun y : (rectangleTo k a).obj r => y.val) (LinearMap.mem_ker.mp hx)
      refine ⟨⟨x.val, ?_⟩, Subtype.ext (hi r _)⟩
      by_cases hr : r ≤ a
      · rw [ht, ite_eq_left hr] at h
        rw [h]
        exact Submodule.zero_mem _
      · rw [ConvexSupport.value, ite_eq_left ((hU r).2 hr)]
        exact Submodule.mem_top

private theorem supportEq {U V : ConvexSupport P} (h : U.set = V.set) : U = V := by
  cases U
  cases V
  cases h
  rfl

private theorem rankResolution [OrderBot P] (F : ℕ → PMod P k) (M : PMod P k)
    (a : F 0 ⟶ M) (d : ∀ j, F (j + 1) ⟶ F j)
    (ha : IsSurj a)
    (he0 : ∀ r, LinearMap.range ((d 0).app r).hom = LinearMap.ker (a.app r).hom)
    (hes : ∀ j r, LinearMap.range ((d (j + 1)).app r).hom = LinearMap.ker ((d j).app r).hom)
    (hp : ∀ j, finiteRankExact.Projective (F j)) (hM : PFD M)
    (hD : ∀ j (r : P), Function.Surjective ((F j).map (homOfLE (bot_le (a := r)))).hom) :
    ∃ R : FiniteRelativeResolution finiteRankExact M, R.term = F := by
  apply augmentedResolution finiteRankExact F M a d ha he0 hes hp (fun j => (hp j).1) hM
  rintro j S hS ⟨p, hp'⟩
  refine ⟨hS.1, hS.2.1, hS.2.2.1, lemma5_12 S hS fun r y => ?_⟩
  obtain ⟨x, rfl⟩ := hp' r y
  obtain ⟨x₀, hx₀⟩ := hD (j + 1) r x
  refine ⟨(p.app ⊥).hom x₀, ?_⟩
  exact (congrArg (fun f => f.hom x₀) (p.naturality (homOfLE (bot_le (a := r))))).symm.trans
    (congrArg (p.app r).hom hx₀)

private theorem hookProjective (H : Hook P) : finiteRankExact.Projective (H.convexSupport.module k) := by
  refine ⟨fun r => inferInstanceAs (Module.Finite k (H.convexSupport.value k r)), ?_⟩
  intro S hS f
  exact (rankExact_iff_hook_lifting S hS.1 hS.2.1 hS.2.2.1 hS.2.2.2.1).mp hS.2.2.2 H f

private theorem biproductPFD [HasFiniteBiproducts (PMod P k)] {I : Type} [Fintype I]
    (F : I → PMod P k) (hF : ∀ i, PFD (F i)) : PFD (⨁ F) := by
  intro r
  let p : (⨁ F).obj r →ₗ[k] ∀ i, (F i).obj r := LinearMap.pi (fun i => ((biproduct.π F i).app r).hom)
  let _ : ∀ i, Module.Finite k ((F i).obj r) := fun i => hF i r
  exact Module.Finite.of_injective p (biproductApp F r).injective

private theorem rankBiproductProjective [HasFiniteBiproducts (PMod P k)] {I : Type} [Fintype I]
    (F : I → PMod P k) (hF : ∀ i, finiteRankExact.Projective (F i)) : finiteRankExact.Projective (⨁ F) := by
  refine ⟨biproductPFD F (fun i => (hF i).1), ?_⟩
  intro S hS f
  have h (i : I) := (hF i).2 S hS (biproduct.ι F i ≫ f)
  choose p hp using h
  refine ⟨biproduct.desc p, ?_⟩
  apply biproduct.hom_ext'
  intro i
  rw [biproduct.ι_desc_assoc, hp]

private theorem quotientComplex {A B Q : ℕ → PMod P k}
    (a : ∀ j, A (j + 1) ⟶ A j) (b : ∀ j, B (j + 1) ⟶ B j)
    (i : ∀ j, A j ⟶ B j) (q : ∀ j, B j ⟶ Q j)
    (hz : ∀ j, i j ≫ q j = 0)
    (hs : ∀ j, (ShortComplex.mk (i j) (q j) (hz j)).ShortExact)
    (hi : ∀ j, i (j + 1) ≫ b j = a j ≫ i j)
    (ha : IsSurj (a 0)) (hb : IsSurj (b 0))
    (hea : ∀ j r, LinearMap.range ((a (j + 1)).app r).hom = LinearMap.ker ((a j).app r).hom)
    (heb : ∀ j r, LinearMap.range ((b (j + 1)).app r).hom = LinearMap.ker ((b j).app r).hom) :
    ∃ (d : ∀ j, Q (j + 1) ⟶ Q j), IsSurj (d 0) ∧
      ∀ j r, LinearMap.range ((d (j + 1)).app r).hom = LinearMap.ker ((d j).app r).hom := by
  have hf (j : ℕ) : i (j + 1) ≫ b j ≫ q j = 0 := by
    rw [← Category.assoc, hi, Category.assoc, hz, comp_zero]
  let C (j : ℕ) := (hs (j + 1)).gIsCokernel
  let d (j : ℕ) : Q (j + 1) ⟶ Q j := (C j).desc (CokernelCofork.ofπ (b j ≫ q j) (hf j))
  have hd (j : ℕ) : q (j + 1) ≫ d j = b j ≫ q j :=
    (C j).fac (CokernelCofork.ofπ (b j ≫ q j) (hf j)) WalkingParallelPair.one
  have hs' (j : ℕ) (r : P) := (hs j).map_of_exact ((evaluation P (ModuleCat k)).obj r)
  have hI (j : ℕ) (r : P) : Function.Injective ((i j).app r).hom :=
    (ModuleCat.mono_iff_injective _).mp (hs' j r).mono_f
  have hQ (j : ℕ) : IsSurj (q j) := fun r =>
    (ModuleCat.epi_iff_surjective _).mp (hs' j r).epi_g
  have he (j : ℕ) (r : P) : LinearMap.range ((i j).app r).hom = LinearMap.ker ((q j).app r).hom :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp (hs' j r).exact
  have ci (j : ℕ) (r : P) (x : (A (j + 1)).obj r) :
      ((b j).app r).hom (((i (j + 1)).app r).hom x) = ((i j).app r).hom (((a j).app r).hom x) := by
    exact congrArg (fun f => (f.app r).hom x) (hi j)
  have cd (j : ℕ) (r : P) (x : (B (j + 1)).obj r) :
      ((d j).app r).hom (((q (j + 1)).app r).hom x) = ((q j).app r).hom (((b j).app r).hom x) := by
    exact congrArg (fun f => (f.app r).hom x) (hd j)
  have bzero (j : ℕ) (r : P) (x : (B (j + 2)).obj r) :
      ((b j).app r).hom (((b (j + 1)).app r).hom x) = 0 :=
    LinearMap.mem_ker.mp (heb j r ▸ LinearMap.mem_range_self _ x)
  refine ⟨d, ?_, ?_⟩
  · intro r x
    obtain ⟨y, rfl⟩ := hQ 0 r x
    obtain ⟨z, hz'⟩ := hb r y
    exact ⟨((q 1).app r).hom z, (cd 0 r z).trans (congrArg ((q 0).app r).hom hz')⟩
  · intro j r
    ext x
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := hQ (j + 2) r y
      rw [cd, cd, bzero, map_zero]
    · intro hx
      obtain ⟨y, rfl⟩ := hQ (j + 1) r x
      rw [cd] at hx
      have hy : ((b j).app r).hom y ∈ LinearMap.range ((i j).app r).hom :=
        (he j r).symm ▸ LinearMap.mem_ker.mpr hx
      obtain ⟨u, hu⟩ := hy
      obtain ⟨v, hv⟩ : ∃ v, ((a j).app r).hom v = u := by
        cases j with
        | zero => exact ha r u
        | succ j =>
          apply LinearMap.mem_range.mp
          rw [hea]
          apply LinearMap.mem_ker.mpr
          apply hI j r
          rw [map_zero, ← ci, hu, bzero]
      have hv' : y - ((i (j + 1)).app r).hom v ∈ LinearMap.range ((b (j + 1)).app r).hom := by
        rw [heb, LinearMap.mem_ker, map_sub, ci, hv, hu, sub_self]
      obtain ⟨z, hz'⟩ := hv'
      refine ⟨((q (j + 2)).app r).hom z, ?_⟩
      have hvzero : ((q (j + 1)).app r).hom (((i (j + 1)).app r).hom v) = 0 := by
        apply LinearMap.mem_ker.mp
        rw [← he]
        exact LinearMap.mem_range_self _ v
      rw [cd, hz', map_sub, hvzero, sub_zero]

private theorem pfdOfIsZero {A : PMod P k} (h : IsZero A) : PFD A := by
  intro r
  have : Subsingleton (A.obj r) := ModuleCat.isZero_iff_subsingleton.mp ((Functor.isZero_iff A).mp h r)
  refine ⟨⟨∅, ?_⟩⟩
  rw [Finset.coe_empty, Submodule.span_empty]
  exact Subsingleton.elim _ _

private theorem rankProjectiveLengthZero [OrderBot P] {M : PMod P k} (hM : finiteRankExact.Projective M) :
    ∃ R : FiniteRelativeResolution finiteRankExact M, R.LengthLE 0 := by
  let _ : Zero (PMod P k) := HasZeroObject.zero' (PMod P k)
  let F : ℕ → PMod P k := fun j => match j with | 0 => M | j + 1 => 0
  let d : ∀ j, F (j + 1) ⟶ F j := fun _ => 0
  have ha : IsSurj (𝟙 M) := fun r x => ⟨x, rfl⟩
  have hz (r : P) : Subsingleton ((0 : PMod P k).obj r) := ModuleCat.isZero_iff_subsingleton.mp
    ((Functor.isZero_iff (0 : PMod P k)).mp (isZero_zero _) r)
  have h0 (r : P) : LinearMap.range ((d 0).app r).hom = LinearMap.ker ((𝟙 M : M ⟶ M).app r).hom := by
    change LinearMap.range (0 : (F 1).obj r →ₗ[k] M.obj r) = LinearMap.ker (LinearMap.id : M.obj r →ₗ[k] M.obj r)
    rw [LinearMap.range_zero, LinearMap.ker_id]
  have hs (j : ℕ) (r : P) : LinearMap.range ((d (j + 1)).app r).hom = LinearMap.ker ((d j).app r).hom := by
    let _ : Subsingleton ((F (j + 1)).obj r) := hz r
    exact Subsingleton.elim _ _
  have hF (j : ℕ) : finiteRankExact.Projective (F j) := by
    cases j with
    | zero => exact hM
    | succ j =>
      have h : IsZero (F (j + 1)) := isZero_zero _
      exact ⟨pfdOfIsZero h, fun S _ f => ⟨0, h.eq_of_src _ _⟩⟩
  obtain ⟨R, hR⟩ := augmentedResolution finiteRankExact F M (𝟙 M) d ha h0 hs hF
    (fun j => (hF j).1) hM.1 (fun j S hS ⟨p, hp⟩ => by
      refine ⟨hS.1, hS.2.1, hS.2.2.1, lemma5_12 S hS ?_⟩
      intro r x
      obtain ⟨y, rfl⟩ := hp r x
      let _ : Subsingleton ((F (j + 1)).obj r) := hz r
      obtain rfl := Subsingleton.elim y 0
      exact ⟨0, by simp⟩)
  refine ⟨R, fun j hj => ?_⟩
  rw [hR]
  cases j with
  | zero => omega
  | succ j => exact isZero_zero _

private theorem rectangleRankResolution [Finite P] [OrderBot P] (a : P) :
    ∃ R : FiniteRelativeResolution finiteRankExact (rectangleTo k a), R.LengthLE ((downsetObstructions a).ncard - 1) := by
  let _ : HasFiniteBiproducts (PMod P k) := Abelian.hasFiniteBiproducts
  obtain ⟨e, _, _⟩ := downsetTaylor (k := k) a
  let m := (downsetObstructions a).ncard
  let f (i : Fin m) := (e i).val
  let g (_ : Fin m) := (⊥ : P)
  let U := generatedUpset f
  let V := generatedUpset g
  have hU (r : P) : r ∈ U.set ↔ ¬ r ≤ a := by
    constructor
    · rintro ⟨i, hi⟩ hra
      exact (e i).property.1 (hi.trans hra)
    · intro hr
      obtain ⟨b, hb, hb'⟩ := exists_minimal_le_of_wellFoundedLT (fun s : P => ¬ s ≤ a) r hr
      have hbS : b ∈ downsetObstructions a := ⟨hb'.prop, fun c hcb => by
        by_contra hca
        exact hb'.not_lt hca hcb⟩
      obtain ⟨i, hi⟩ := e.surjective ⟨b, hbS⟩
      exact ⟨i, (congrArg Subtype.val hi).le.trans hb⟩
  by_cases hm : 0 < m
  · have hV (r : P) : r ∈ V.set := ⟨⟨0, hm⟩, bot_le⟩
    obtain ⟨R⟩ := proposition5_1 (k := k) f
    obtain ⟨S⟩ := proposition5_1 (k := k) g
    obtain ⟨u, v, hu, hv, w0, ws⟩ := lemma5_13 (fun _ => bot_le) R S
    have hg (j : ℕ) (A : Faces m j) : faceGrade g A = (⊥ : P) :=
      le_antisymm (Finset.sup'_le _ _ (fun _ _ => le_rfl)) bot_le
    have hf (j : ℕ) (A : Faces m j) : (⊥ : P) < faceGrade f A := by
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < A.val.card by rw [A.property]; omega)
      have hfi : (⊥ : P) < f i := lt_of_le_of_ne bot_le (fun h => (e i).property.1
        (show f i ≤ a from h ▸ bot_le))
      exact hfi.trans_le (Finset.le_sup' f hi)
    let H (j : ℕ) (A : Faces m j) : Hook P :=
      ⟨⊥, ↑(faceGrade f A), WithTop.coe_lt_coe.mpr (hf j A)⟩
    let F (j : ℕ) := ⨁ fun A => (H j A).convexSupport.module k
    let A : ℕ → PMod P k := fun j => match j with
      | 0 => U.module k
      | j + 1 => free k (Faces m j) (faceGrade f)
    let B : ℕ → PMod P k := fun j => match j with
      | 0 => V.module k
      | j + 1 => free k (Faces m j) (faceGrade g)
    let Q : ℕ → PMod P k := fun j => match j with
      | 0 => rectangleTo k a
      | j + 1 => F j
    let dA : ∀ j, A (j + 1) ⟶ A j := fun j => match j with
      | 0 => R.augmentation
      | j + 1 => R.differential j
    let dB : ∀ j, B (j + 1) ⟶ B j := fun j => match j with
      | 0 => S.augmentation
      | j + 1 => S.differential j
    let i : ∀ j, A j ⟶ B j := fun j => match j with | 0 => u | j + 1 => v j
    obtain ⟨q0, z0, hQ0⟩ := complementQuotient a hU hV u hu
    have hQ (j : ℕ) : ∃ (q : B (j + 1) ⟶ Q (j + 1)) (z : i (j + 1) ≫ q = 0),
        (ShortComplex.mk (i (j + 1)) q z).ShortExact ∧
        ∀ r : P, Function.Surjective ((F j).map (homOfLE (bot_le (a := r)))).hom := by
      have h (j : ℕ) (l : Faces m j → P) (w : free k (Faces m j) (faceGrade f) ⟶ free k (Faces m j) l)
          (hw : ∀ r x, ((w.app r).hom x).val = x.val) (el : l = fun _ => (⊥ : P)) :
          ∃ (q : free k (Faces m j) l ⟶ F j) (z : w ≫ q = 0),
            (ShortComplex.mk w q z).ShortExact ∧
            ∀ r : P, Function.Surjective ((F j).map (homOfLE (bot_le (a := r)))).hom := by
        subst l
        exact freeHookQuotient (faceGrade f) (hf j) w hw
      exact h j _ (v j) (hv j) (funext (hg j))
    choose qs zs hS hF using hQ
    let q : ∀ j, B j ⟶ Q j := fun j => match j with | 0 => q0 | j + 1 => qs j
    have z : ∀ j, i j ≫ q j = 0 := fun j => match j with | 0 => z0 | j + 1 => zs j
    have hSq (j : ℕ) : (ShortComplex.mk (i j) (q j) (z j)).ShortExact := by
      cases j with
      | zero => exact hQ0
      | succ j => exact hS j
    have hi (j : ℕ) : i (j + 1) ≫ dB j = dA j ≫ i j := by
      cases j with
      | zero => exact w0
      | succ j => exact ws j
    have he {l : Fin m → P} (T : UpsetResolution (k := k) l) :
        ∀ j r, match j with
          | 0 => LinearMap.range ((T.differential 0).app r).hom = LinearMap.ker (T.augmentation.app r).hom
          | j + 1 => LinearMap.range ((T.differential (j + 1)).app r).hom = LinearMap.ker ((T.differential j).app r).hom := by
      intro j r
      cases j with
      | zero => exact T.exactAugmentation r
      | succ j => exact T.exactDifferential j r
    have heA (j : ℕ) (r : P) : LinearMap.range ((dA (j + 1)).app r).hom = LinearMap.ker ((dA j).app r).hom := by
      cases j with
      | zero => exact he R 0 r
      | succ j => exact he R (j + 1) r
    have heB (j : ℕ) (r : P) : LinearMap.range ((dB (j + 1)).app r).hom = LinearMap.ker ((dB j).app r).hom := by
      cases j with
      | zero => exact he S 0 r
      | succ j => exact he S (j + 1) r
    obtain ⟨dQ, hq0, hq⟩ := quotientComplex dA dB i q z hSq hi R.surjective S.surjective heA heB
    have hp (j : ℕ) : finiteRankExact.Projective (F j) :=
      rankBiproductProjective _ (fun A => hookProjective (H j A))
    have hrect : PFD (rectangleTo k a) := fun r => inferInstanceAs (Module.Finite k
      ((downsetSupport (Set.Iic a) (fun _ _ h hi => h.trans hi)).value k r))
    obtain ⟨T, hT⟩ := rankResolution F (rectangleTo k a) (dQ 0) (fun j => dQ (j + 1))
      hq0 (hq 0) (fun j => hq (j + 1)) hp hrect hF
    refine ⟨T, fun j hj => ?_⟩
    rw [hT]
    have : IsEmpty (Faces m j) := ⟨fun A => by
      have hb := Finset.card_le_univ A.val
      rw [A.property, Fintype.card_fin] at hb
      change m - 1 < j at hj
      omega⟩
    exact (IsZero.iff_id_eq_zero _).mpr (biproduct.hom_ext _ _ (fun A => isEmptyElim A))
  · let H : Hook P := ⟨⊥, ⊤, WithTop.coe_lt_top _⟩
    let W := downsetSupport (Set.Iic a) (fun _ _ h hi => h.trans hi)
    have all (r : P) : r ≤ a := by
      by_contra h
      obtain ⟨i, _⟩ := (hU r).2 h
      have hi := i.isLt
      omega
    have hs : W.set = H.convexSupport.set := by
      ext r
      exact ⟨fun _ => ⟨bot_le, fun h => not_lt_of_ge h (WithTop.coe_lt_top r)⟩, fun _ => all r⟩
    have he : W = H.convexSupport := supportEq hs
    have hM : finiteRankExact.Projective (rectangleTo k a) := by
      change finiteRankExact.Projective (W.module k)
      rw [he]
      exact hookProjective H
    obtain ⟨R, hR⟩ := rankProjectiveLengthZero hM
    exact ⟨R, fun j hj => hR j (by omega)⟩

private theorem biproductAppMap [HasFiniteBiproducts (PMod P k)] {I : Type} [Fintype I]
    {F G : I → PMod P k} (f : ∀ i, F i ⟶ G i) (r : P) (i : I) (x : (⨁ F).obj r) :
    ((biproduct.π G i).app r).hom (((biproduct.map f).app r).hom x) =
      ((f i).app r).hom (((biproduct.π F i).app r).hom x) :=
  congrArg (fun g => (g.app r).hom x) (biproduct.map_π f i)

private theorem biproductRankExact [HasFiniteBiproducts (PMod P k)] {I : Type} [Fintype I]
    (S : I → ShortComplex (PMod P k)) (hS : ∀ i, finiteRankExact (S i))
    (z : biproduct.map (fun i => (S i).f) ≫ biproduct.map (fun i => (S i).g) = 0) :
    finiteRankExact (ShortComplex.mk (biproduct.map (fun i => (S i).f)) (biproduct.map (fun i => (S i).g)) z) := by
  let A (i : I) := (S i).X₁
  let B (i : I) := (S i).X₂
  let C (i : I) := (S i).X₃
  let f (i : I) : A i ⟶ B i := (S i).f
  let g (i : I) : B i ⟶ C i := (S i).g
  let T := ShortComplex.mk (biproduct.map f) (biproduct.map g) z
  have hA := biproductPFD A (fun i => (hS i).1)
  have hB := biproductPFD B (fun i => (hS i).2.1)
  have hC := biproductPFD C (fun i => (hS i).2.2.1)
  have hS' (i : I) (r : P) := (hS i).2.2.2.1.map_of_exact ((evaluation P (ModuleCat k)).obj r)
  have hF (i : I) (r : P) : Function.Injective ((f i).app r).hom :=
    (ModuleCat.mono_iff_injective _).mp (hS' i r).mono_f
  have hG (i : I) (r : P) : Function.Surjective ((g i).app r).hom :=
    (ModuleCat.epi_iff_surjective _).mp (hS' i r).epi_g
  have he (i : I) (r : P) : LinearMap.range ((f i).app r).hom = LinearMap.ker ((g i).app r).hom :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp (hS' i r).exact
  have hT : T.ShortExact := appShortExact (biproduct.map f) (biproduct.map g) z (by
    intro r x y hxy
    apply (biproductApp A r).injective
    funext i
    apply hF i r
    exact (biproductAppMap f r i x).symm.trans
      ((congrArg ((biproduct.π B i).app r).hom hxy).trans (biproductAppMap f r i y))) (by
    intro r y
    have h (i : I) := hG i r (((biproduct.π C i).app r).hom y)
    choose x hx using h
    obtain ⟨w, hw⟩ := (biproductApp B r).surjective x
    refine ⟨w, (biproductApp C r).injective ?_⟩
    funext i
    exact (biproductAppMap g r i w).trans ((congrArg ((g i).app r).hom (congrFun hw i)).trans (hx i))) (by
    intro r
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact LinearMap.mem_ker.mpr (congrArg (fun u => (u.app r).hom x) z)
    · intro hy
      have h (i : I) : ∃ x, ((f i).app r).hom x = ((biproduct.π B i).app r).hom y := by
        apply LinearMap.mem_range.mp
        rw [he]
        apply LinearMap.mem_ker.mpr
        rw [← biproductAppMap g r i y, LinearMap.mem_ker.mp hy, map_zero]
      choose x hx using h
      obtain ⟨w, hw⟩ := (biproductApp A r).surjective x
      refine ⟨w, (biproductApp B r).injective ?_⟩
      funext i
      exact (biproductAppMap f r i w).trans ((congrArg ((f i).app r).hom (congrFun hw i)).trans (hx i)))
  refine ⟨hA, hB, hC, (rankExact_iff_hook_lifting T hA hB hC hT).mpr ?_⟩
  intro H l
  have h (i : I) := (rankExact_iff_hook_lifting (S i) (hS i).1 (hS i).2.1 (hS i).2.2.1
    (hS i).2.2.2.1).mp (hS i).2.2.2 H (l ≫ biproduct.π C i)
  choose x hx using h
  refine ⟨biproduct.lift x, biproduct.hom_ext _ _ (fun i => ?_)⟩
  change (biproduct.lift x ≫ biproduct.map g) ≫ biproduct.π C i = l ≫ biproduct.π C i
  rw [Category.assoc, biproduct.map_π, ← Category.assoc, biproduct.lift_π]
  exact hx i

private theorem biproductRankResolution [HasFiniteBiproducts (PMod P k)] {I : Type} [Fintype I]
    (M : I → PMod P k) (R : ∀ i, FiniteRelativeResolution finiteRankExact (M i)) (n : ℕ)
    (hR : ∀ i, (R i).LengthLE n) : ∃ T : FiniteRelativeResolution finiteRankExact (⨁ M), T.LengthLE n := by
  let F (j : ℕ) (i : I) := (R i).term j
  let Y (j : ℕ) (i : I) := (R i).syzygy j
  let f (j : ℕ) := biproduct.map (fun i => (R i).inclusion j)
  let g (j : ℕ) := biproduct.map (fun i => (R i).quotient j)
  have z (j : ℕ) : f j ≫ g j = 0 := by
    dsimp only [f, g]
    apply biproduct.hom_ext
    intro i
    rw [Category.assoc, zero_comp, biproduct.map_π, ← Category.assoc, biproduct.map_π,
      Category.assoc, (R i).zero, comp_zero]
  refine ⟨⟨(fun j => ⨁ F j), (fun j => ⨁ Y j), biproduct.mapIso (fun i => (R i).start), f, g, z, ?_, ?_⟩, ?_⟩
  · intro j
    exact biproductRankExact (fun i => ShortComplex.mk ((R i).inclusion j) ((R i).quotient j) ((R i).zero j))
      (fun i => (R i).exact j) (z j)
  · intro j
    exact rankBiproductProjective (F j) (fun i => (R i).projective j)
  · intro j hj
    apply (IsZero.iff_id_eq_zero _).mpr
    exact biproduct.hom_ext _ _ (fun i => (hR i j hj).eq_of_tgt _ _)

/-- Proposition 5.14, pp. 19–20. Ordinary injectives have short rank-projective resolutions. -/
theorem proposition5_14 [Fintype P] [OrderBot P] {M : PMod P k} (hM : finiteOrdinaryExact.Injective M) :
    finiteRelativeDim finiteRankExact M ≤ (obstructionBound P - 1 : ℕ) := by
  let _ : HasFiniteBiproducts (PMod P k) := Abelian.hasFiniteBiproducts
  obtain ⟨m, a, ⟨e⟩⟩ := (lemma2_4_injective hM.1).mp hM
  let F (i : Fin m) := rectangleTo k (a i)
  let n := obstructionBound P - 1
  have h (i : Fin m) := rectangleRankResolution (k := k) (a i)
  choose R hR using h
  have hRn (i : Fin m) : (R i).LengthLE n := by
    intro j hj
    have h : (downsetObstructions (a i)).ncard ≤ obstructionBound P :=
      Finset.le_sup (f := fun a => (downsetObstructions a).ncard) (Finset.mem_univ (a i))
    have hh : (downsetObstructions (a i)).ncard - 1 ≤ n := Nat.sub_le_sub_right h 1
    exact hR i j (hh.trans_lt hj)
  obtain ⟨T, hT⟩ := biproductRankResolution F R n hRn
  let U : FiniteRelativeResolution finiteRankExact M :=
    ⟨T.term, T.syzygy, T.start ≪≫ biproduct.isoCoproduct F ≪≫ e.symm, T.inclusion, T.quotient,
      T.zero, T.exact, T.projective⟩
  exact iInf_le_of_le n (iInf_le _ ⟨U, hT⟩)

private theorem pfdOfIso {A B : PMod P k} (e : A ≅ B) (h : PFD B) : PFD A := by
  intro r
  have := h r
  exact Module.Finite.of_injective (e.hom.app r).hom ((ModuleCat.mono_iff_injective _).mp inferInstance)

private theorem relativeOfProjective {A : PMod P k} (hA : PFD A) (hp : CategoryTheory.Projective A) :
    finiteOrdinaryExact.Projective A := by
  refine ⟨hA, fun S hS f => ?_⟩
  have := hS.2.2.2.epi_g
  exact hp.factors f S.g

private theorem prependOrdinary {S : ShortComplex (PMod P k)} (hS : finiteOrdinaryExact S)
    (hp : finiteOrdinaryExact.Projective S.X₂) {n : ℕ}
    (R : FiniteRelativeResolution finiteOrdinaryExact S.X₁) (hR : R.LengthLE n) :
    ∃ T : FiniteRelativeResolution finiteOrdinaryExact S.X₃, T.LengthLE (n + 1) := by
  let F : ℕ → PMod P k := fun j => match j with | 0 => S.X₂ | j + 1 => R.term j
  let Y : ℕ → PMod P k := fun j => match j with | 0 => S.X₃ | j + 1 => R.syzygy j
  let i : ∀ j, Y (j + 1) ⟶ F j := fun j => match j with
    | 0 => R.start.hom ≫ S.f
    | j + 1 => R.inclusion j
  let p : ∀ j, F j ⟶ Y j := fun j => match j with | 0 => S.g | j + 1 => R.quotient j
  have z : ∀ j, i j ≫ p j = 0 := by
    intro j
    cases j with
    | zero => change (R.start.hom ≫ S.f) ≫ S.g = 0; rw [Category.assoc, S.zero, comp_zero]
    | succ j => exact R.zero j
  refine ⟨⟨F, Y, Iso.refl _, i, p, z, ?_, ?_⟩, ?_⟩
  · intro j
    cases j with
    | zero =>
      let S' := ShortComplex.mk (i 0) (p 0) (z 0)
      have e : S' ≅ S := ShortComplex.isoMk R.start (Iso.refl _) (Iso.refl _) (by simp [S', i]) (by simp [S', p])
      exact ⟨pfdOfIso R.start hS.1, hS.2.1, hS.2.2.1, ShortComplex.shortExact_of_iso e.symm hS.2.2.2⟩
    | succ j => exact R.exact j
  · intro j
    cases j with
    | zero => exact hp
    | succ j => exact R.projective j
  · intro j hj
    cases j with
    | zero => omega
    | succ j => exact hR j (by omega)

private theorem boundedOrdinaryResolution [Finite P] {M : PMod P k} (hM : PFD M) (n : ℕ)
    (hproj : HasProjectiveDimensionLT M (n + 1)) :
    ∃ R : FiniteRelativeResolution finiteOrdinaryExact M, R.LengthLE n := by
  induction n generalizing M with
  | zero =>
    have hp := projective_iff_hasProjectiveDimensionLT_one.mpr hproj
    let _ : Zero (PMod P k) := HasZeroObject.zero' (PMod P k)
    let F : ℕ → PMod P k := fun j => match j with | 0 => M | j + 1 => 0
    let d : ∀ j, F (j + 1) ⟶ F j := fun _ => 0
    have ha : IsSurj (𝟙 M) := fun r x => ⟨x, rfl⟩
    have h0 : ∀ r, LinearMap.range ((d 0).app r).hom = LinearMap.ker ((𝟙 M : M ⟶ M).app r).hom := by
      intro r
      change LinearMap.range (0 : (F 1).obj r →ₗ[k] M.obj r) = LinearMap.ker (LinearMap.id : M.obj r →ₗ[k] M.obj r)
      rw [LinearMap.range_zero, LinearMap.ker_id]
    have hs (j : ℕ) (r : P) : LinearMap.range ((d (j + 1)).app r).hom = LinearMap.ker ((d j).app r).hom := by
      have : Subsingleton ((F (j + 1)).obj r) := ModuleCat.isZero_iff_subsingleton.mp
        ((Functor.isZero_iff (0 : PMod P k)).mp (isZero_zero _) r)
      exact Subsingleton.elim _ _
    have hF (j : ℕ) : finiteOrdinaryExact.Projective (F j) := by
      cases j with
      | zero => exact relativeOfProjective hM hp
      | succ j => exact relativeOfProjective (pfdOfIsZero (isZero_zero _)) (isZero_zero _).projective
    obtain ⟨R, hR⟩ := ordinaryResolution F M (𝟙 M) d ha h0 hs hF hM
    refine ⟨R, fun j hj => ?_⟩
    rw [hR]
    cases j with
    | zero => omega
    | succ j => exact isZero_zero _
  | succ n ih =>
    obtain ⟨_, R, _⟩ := lemma2_5_projective hM
    let S := ShortComplex.mk (R.inclusion 0) (R.quotient 0 ≫ R.start.hom) (by
      rw [← Category.assoc, R.zero, zero_comp])
    let S' := ShortComplex.mk (R.inclusion 0) (R.quotient 0) (R.zero 0)
    have hS' : finiteOrdinaryExact S' := R.exact 0
    have e : S' ≅ S := ShortComplex.isoMk (Iso.refl _) (Iso.refl _) R.start (by simp [S', S]) (by simp [S', S])
    have hS : finiteOrdinaryExact S := ⟨hS'.1, hS'.2.1, hM, ShortComplex.shortExact_of_iso e hS'.2.2.2⟩
    have hP := R.projective 0
    obtain ⟨j, g, ⟨e⟩⟩ := (lemma2_4_projective hP.1).mp hP
    have hp : CategoryTheory.Projective S.X₂ := CategoryTheory.Projective.of_iso e.symm (freeProjective g)
    have hK := (hS.2.2.2.hasProjectiveDimensionLT_X₃_iff n hp).mp hproj
    obtain ⟨T, hT⟩ := ih hS.1 hK
    exact prependOrdinary hS hP T hT

private theorem injectiveBound [Fintype P] [OrderBot P] {M : PMod P k}
    (hM : finiteOrdinaryExact.Injective M) : HasProjectiveDimensionLT M (obstructionBound P + 1) := by
  obtain ⟨m, a, ⟨e⟩⟩ := (lemma2_4_injective hM.1).mp hM
  let F (i : Fin m) := rectangleTo k (a i)
  let _ : HasFiniteBiproducts (PMod P k) := Abelian.hasFiniteBiproducts
  have hF (i : Fin m) : HasProjectiveDimensionLT (F i) (obstructionBound P + 1) := by
    obtain ⟨_, R, hR⟩ := downsetTaylor (k := k) (a i)
    have hn : (downsetObstructions (a i)).ncard ≤ obstructionBound P :=
      Finset.le_sup (f := fun a => (downsetObstructions a).ncard) (Finset.mem_univ (a i))
    have := resolutionBound R (downsetObstructions (a i)).ncard (downsetTaylorLength (a i) hR)
    exact hasProjectiveDimensionLT_of_ge (F i) ((downsetObstructions (a i)).ncard + 1) _ (by omega)
  have hB : HasProjectiveDimensionLT (⨁ F) (obstructionBound P + 1) := by
    let _ := HasExt.standard (PMod P k)
    apply (hasProjectiveDimensionLT_iff _ _).mpr
    intro i hi Y x
    let b := Abelian.Ext.biproductAddEquiv (biproduct.isBilimit F) Y i
    apply b.injective
    rw [map_zero]
    funext j
    have := hF j
    exact Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT _ _ hi
  exact hasProjectiveDimensionLT_of_iso ((biproduct.isoCoproduct F).trans e.symm) _

/-- Proposition 5.15, p. 20. The ordinary global dimension is bounded by the maximum
number of minimal elements in the complement of a principal downset. -/
theorem proposition5_15 [Fintype P] [OrderBot P] :
    finiteRelativeGlobalDim (finiteOrdinaryExact (P := P) (k := k)) ≤ obstructionBound P := by
  apply iSup_le
  intro M
  apply iSup_le
  intro hM
  obtain ⟨d, X, Y, s, f, g, z, he, hi, hz⟩ := lemma2_5_injective (M := M) hM
  let n := obstructionBound P
  have hy (j l : ℕ) (h : j + l = d + 1) : HasProjectiveDimensionLT (Y j) (n + 1) := by
    induction l generalizing j with
    | zero =>
      have hh := (he j).2.2.2.mono_f
      change Mono (f j) at hh
      have hY : IsZero (Y j) := (IsZero.iff_id_eq_zero _).mpr
        ((cancel_mono (f j)).mp ((hz j (by omega)).eq_of_tgt _ _))
      have := hY.hasProjectiveDimensionLT_zero
      exact hasProjectiveDimensionLT_of_ge _ 0 _ (by omega)
    | succ l ih =>
      have := ih (j + 1) (by omega)
      exact (he j).2.2.2.hasProjectiveDimensionLT_X₁ (n + 1) (injectiveBound (hi j))
        (hasProjectiveDimensionLT_of_ge (Y (j + 1)) (n + 1) (n + 1 + 1) (by omega))
  have := hy 0 (d + 1) (by omega)
  have hproj : HasProjectiveDimensionLT M (n + 1) := hasProjectiveDimensionLT_of_iso s _
  obtain ⟨R, hR⟩ := boundedOrdinaryResolution hM n hproj
  exact iInf_le_of_le n (iInf_le _ ⟨R, hR⟩)

end P2208_00300

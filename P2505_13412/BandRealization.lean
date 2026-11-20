import P2505_13412.BoundaryQuiver
import P2505_13412.Slices

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300 P2506_01828
open scoped Classical

noncomputable section

namespace P2505_13412.BoundQuiver

variable {Q : BoundQuiver} {k : Type} [Field k]

private theorem occurrences_map_single (O : Occurrences Q k) (a : Q.Arrow)
    (i : O.Fiber (Q.source a)) (x : O.space) :
    (O.map a).hom (Finsupp.single i x) =
      if h : ∃ j : O.Fiber (Q.target a), O.directed a i.val j.val then
        Finsupp.single h.choose (O.coefficient a i.val h.choose.val x)
      else 0 := by
  change Finsupp.lsum k (fun j : O.Fiber (Q.source a) =>
    if h : ∃ l : O.Fiber (Q.target a), O.directed a j.val l.val then
      (Finsupp.lsingle h.choose).comp (O.coefficient a j.val h.choose.val) else 0)
      (Finsupp.single i x) = _
  rw [Finsupp.lsum_single]
  split_ifs <;> rfl

private theorem occurrences_single_hit (O : Occurrences Q k) (a : Q.Arrow)
    (i : O.Fiber (Q.source a)) (j : O.Fiber (Q.target a)) (x : O.space)
    (hij : O.directed a i.val j.val)
    (hu : ∀ l : O.Fiber (Q.target a), O.directed a i.val l.val → l = j) :
    (O.map a).hom (Finsupp.single i x) = Finsupp.single j (O.coefficient a i.val j.val x) := by
  have h : ∃ l : O.Fiber (Q.target a), O.directed a i.val l.val := ⟨j, hij⟩
  exact (occurrences_map_single O a i x).trans ((dite_eq_left h).trans
    (congrArg (fun l : O.Fiber (Q.target a) => Finsupp.single l (O.coefficient a i.val l.val x))
      (hu h.choose h.choose_spec)))

private theorem occurrences_eval_miss (O : Occurrences Q k) (a : Q.Arrow)
    (j : O.Fiber (Q.target a)) (x : O.Fiber (Q.source a) →₀ O.space)
    (hm : ∀ i : O.Fiber (Q.source a), ¬ O.directed a i.val j.val) :
    Finsupp.toFun ((O.map a).hom x) j = 0 := by
  let L : (O.Fiber (Q.source a) →₀ O.space) →ₗ[k] O.space :=
    (Finsupp.lapply j).comp (O.map a).hom
  have e : L = 0 := by
    apply Finsupp.lhom_ext
    intro i y
    change Finsupp.toFun ((O.map a).hom (Finsupp.single i y)) j = 0
    by_cases h : ∃ l : O.Fiber (Q.target a), O.directed a i.val l.val
    · have hne : h.choose ≠ j := fun he => hm i (he ▸ h.choose_spec)
      exact (congrArg (fun f : O.Fiber (Q.target a) →₀ O.space => f j)
        ((occurrences_map_single O a i y).trans (dite_eq_left h))).trans
          (Finsupp.single_eq_of_ne (Ne.symm hne))
    · exact (congrArg (fun f : O.Fiber (Q.target a) →₀ O.space => f j)
        ((occurrences_map_single O a i y).trans (dite_eq_right h))).trans rfl
  exact congrArg (fun l : (O.Fiber (Q.source a) →₀ O.space) →ₗ[k] O.space => l x) e

private theorem occurrences_eval_hit (O : Occurrences Q k) (a : Q.Arrow)
    (i : O.Fiber (Q.source a)) (j : O.Fiber (Q.target a))
    (x : O.Fiber (Q.source a) →₀ O.space) (hij : O.directed a i.val j.val)
    (hr : ∀ l : O.Fiber (Q.target a), O.directed a i.val l.val → l = j)
    (hl : ∀ u : O.Fiber (Q.source a), O.directed a u.val j.val → u = i) :
    Finsupp.toFun ((O.map a).hom x) j = O.coefficient a i.val j.val (x i) := by
  let L : (O.Fiber (Q.source a) →₀ O.space) →ₗ[k] O.space :=
    (Finsupp.lapply j).comp (O.map a).hom
  let R : (O.Fiber (Q.source a) →₀ O.space) →ₗ[k] O.space :=
    (O.coefficient a i.val j.val).comp (Finsupp.lapply i)
  have e : L = R := by
    apply Finsupp.lhom_ext
    intro u y
    change Finsupp.toFun ((O.map a).hom (Finsupp.single u y)) j =
      O.coefficient a i.val j.val ((Finsupp.single u y) i)
    by_cases hui : u = i
    · subst u
      exact (congrArg (fun f : O.Fiber (Q.target a) →₀ O.space => f j)
        (occurrences_single_hit O a i j y hij hr)).trans (by simp)
    · by_cases h : ∃ l : O.Fiber (Q.target a), O.directed a u.val l.val
      · have hne : h.choose ≠ j := fun he => hui (hl u (he ▸ h.choose_spec))
        exact (congrArg (fun f : O.Fiber (Q.target a) →₀ O.space => f j)
          ((occurrences_map_single O a u y).trans (dite_eq_left h))).trans (by
            rw [Finsupp.single_eq_of_ne (Ne.symm hne), Finsupp.single_eq_of_ne (Ne.symm hui)]
            exact (map_zero (O.coefficient a i.val j.val)).symm)
      · exact (congrArg (fun f : O.Fiber (Q.target a) →₀ O.space => f j)
          ((occurrences_map_single O a u y).trans (dite_eq_right h))).trans (by
            rw [Finsupp.single_eq_of_ne (Ne.symm hui)]
            exact (map_zero (O.coefficient a i.val j.val)).symm)
  exact congrArg (fun l : (O.Fiber (Q.source a) →₀ O.space) →ₗ[k] O.space => l x) e


private theorem cycle_directed_right (W : CycleWord Q) (B : LaurentSpace k) (a : Q.Arrow)
    {i j l : Fin W.length} (hj : (W.occurrences B).directed a i j)
    (hl : (W.occurrences B).directed a i l) : j = l := by
  change (W.letter i = ⟨a, true⟩ ∧ j = W.next i) ∨
    (W.letter j = ⟨a, false⟩ ∧ i = W.next j) at hj
  change (W.letter i = ⟨a, true⟩ ∧ l = W.next i) ∨
    (W.letter l = ⟨a, false⟩ ∧ i = W.next l) at hl
  rcases hj with ⟨hif, hji⟩ | ⟨hjb, hij⟩ <;> rcases hl with ⟨hif', hli⟩ | ⟨hlb, hil⟩
  · exact hji.trans hli.symm
  · subst i
    have h : (W.letter l).Follows (W.letter (W.next l)) := W.follows l
    rw [hlb, hif] at h
    exact (h.2.1 rfl).elim
  · subst i
    have h : (W.letter j).Follows (W.letter (W.next j)) := W.follows j
    rw [hjb, hif'] at h
    exact (h.2.1 rfl).elim
  · exact add_right_cancel (show W.next j = W.next l from hij.symm.trans hil)

private theorem cycle_directed_left (W : CycleWord Q) (B : LaurentSpace k) (a : Q.Arrow)
    {i j l : Fin W.length} (hi : (W.occurrences B).directed a i j)
    (hl : (W.occurrences B).directed a l j) : i = l := by
  change (W.letter i = ⟨a, true⟩ ∧ j = W.next i) ∨
    (W.letter j = ⟨a, false⟩ ∧ i = W.next j) at hi
  change (W.letter l = ⟨a, true⟩ ∧ j = W.next l) ∨
    (W.letter j = ⟨a, false⟩ ∧ l = W.next j) at hl
  rcases hi with ⟨hif, hji⟩ | ⟨hjb, hij⟩ <;> rcases hl with ⟨hlf, hjl⟩ | ⟨hjb', hlj⟩
  · exact add_right_cancel (show W.next i = W.next l from hji.symm.trans hjl)
  · subst j
    have h : (W.letter i).Follows (W.letter (W.next i)) := W.follows i
    rw [hif, hjb'] at h
    exact (h.2.1 rfl).elim
  · subst j
    have h : (W.letter l).Follows (W.letter (W.next l)) := W.follows l
    rw [hlf, hjb] at h
    exact (h.2.1 rfl).elim
  · exact hij.trans hlj.symm

private theorem cycle_coefficient_bijective (W : CycleWord Q) (B : LaurentSpace k)
    (a : Q.Arrow) (i j : Fin W.length) :
    Function.Bijective ((W.occurrences B).coefficient a i j) := by
  change Function.Bijective (⇑(if W.letter i = ⟨a, true⟩ ∧ j = W.next i ∧ i.val + 1 = W.length
    then B.monodromy.toLinearMap else if W.letter j = ⟨a, false⟩ ∧ i = W.next j ∧ j.val + 1 = W.length
    then B.monodromy.symm.toLinearMap else LinearMap.id))
  split_ifs
  · exact B.monodromy.bijective
  · exact B.monodromy.symm.bijective
  · exact Function.bijective_id

private theorem cycle_directed_vertices (W : CycleWord Q) (A : LaurentSpace k)
    {a : Q.Arrow} {i j : Fin W.length} (h : (W.occurrences A).directed a i j) :
    W.vertex i = Q.source a ∧ W.vertex j = Q.target a := by
  change (W.letter i = ⟨a, true⟩ ∧ j = W.next i) ∨
    (W.letter j = ⟨a, false⟩ ∧ i = W.next j) at h
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact ⟨(W.start_eq i).symm.trans (congrArg Letter.start h),
      (W.finish_eq i).symm.trans (congrArg Letter.finish h)⟩
  · exact ⟨(W.finish_eq j).symm.trans (congrArg Letter.finish h),
      (W.start_eq j).symm.trans (congrArg Letter.start h)⟩

private theorem band_eval_hit (W : CycleWord Q) (A : LaurentSpace k) (a : Q.Arrow)
    (i : (W.occurrences A).Fiber (Q.source a)) (j : (W.occurrences A).Fiber (Q.target a))
    (x : (W.occurrences A).Fiber (Q.source a) →₀ A.space)
    (hij : (W.occurrences A).directed a i.val j.val) :
    Finsupp.toFun (((W.occurrences A).map a).hom x) j = (W.occurrences A).coefficient a i.val j.val (x i) :=
  occurrences_eval_hit _ a i j x hij (fun _ h => Subtype.ext (cycle_directed_right W A a h hij))
    (fun _ h => Subtype.ext (cycle_directed_left W A a h hij))

private theorem band_at_source (W : CycleWord Q) (A : LaurentSpace k) (a : Q.Arrow)
    (i : (W.occurrences A).Fiber (Q.source a)) (x : (W.occurrences A).Fiber (Q.source a) →₀ A.space)
    (hx : ((W.occurrences A).map a).hom x = 0)
    {j : Fin W.length} (hij : (W.occurrences A).directed a i.val j) : x i = 0 := by
  let J : (W.occurrences A).Fiber (Q.target a) := ⟨j, (cycle_directed_vertices W A hij).2⟩
  have h := band_eval_hit W A a i J x hij
  rw [hx] at h
  apply (cycle_coefficient_bijective W A a i.val j).1
  exact h.symm.trans (map_zero _).symm

private theorem band_into_range (W : CycleWord Q) (A : LaurentSpace k) (a : Q.Arrow)
    (x : (W.occurrences A).Fiber (Q.target a) →₀ A.space)
    (h : ∀ j : (W.occurrences A).Fiber (Q.target a),
      (¬ ∃ i : Fin W.length, (W.occurrences A).directed a i j.val) → x j = 0) :
    x ∈ (((W.occurrences A).map a).hom).range := by
  let O := W.occurrences A
  induction x using Finsupp.induction with
  | zero => exact Submodule.zero_mem _
  | single_add j y x hj hy ih =>
    have he : ∃ i : Fin W.length, O.directed a i j.val := by
      by_contra hn
      have h' := h j hn
      change (Finsupp.single j y) j + x j = 0 at h'
      rw [Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hj, add_zero] at h'
      exact hy h'
    obtain ⟨i, hi⟩ := he
    obtain ⟨z, hz⟩ := (cycle_coefficient_bijective W A a i j.val).2 y
    let I : O.Fiber (Q.source a) := ⟨i, (cycle_directed_vertices W A hi).1⟩
    have hv : (Finsupp.single j y : O.Fiber (Q.target a) →₀ O.space) ∈ (O.map a).hom.range := by
      refine ⟨Finsupp.single I z, ?_⟩
      rw [occurrences_single_hit O a I j z hi
        (fun _ hl => Subtype.ext (cycle_directed_right W A a hl hi)), hz]
    apply Submodule.add_mem _ hv
    apply ih
    intro l hl
    have hlj : l ≠ j := fun e => hl ⟨i, e ▸ hi⟩
    have h' := h l hl
    change (Finsupp.single j y) l + x l = 0 at h'
    rwa [Finsupp.single_eq_of_ne hlj, zero_add] at h'

theorem CycleWord.map_surjective_of_target (W : CycleWord Q) (A : LaurentSpace k) (a : Q.Arrow)
    (h : ∀ j : (W.occurrences A).Fiber (Q.target a),
      ∃ i : Fin W.length, (W.occurrences A).directed a i j.val) :
    Function.Surjective ((W.rep A).map a).hom := by
  intro x
  exact band_into_range W A a x fun j hj => (hj (h j)).elim

theorem CycleWord.map_injective_of_source (W : CycleWord Q) (A : LaurentSpace k) (a : Q.Arrow)
    (h : ∀ i : (W.occurrences A).Fiber (Q.source a),
      ∃ j : Fin W.length, (W.occurrences A).directed a i.val j) :
    Function.Injective ((W.rep A).map a).hom := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  change ((W.occurrences A).map a).hom x = 0 at hx
  change x = (0 : (W.occurrences A).Fiber (Q.source a) →₀ A.space)
  apply Finsupp.ext
  intro i
  obtain ⟨j, hj⟩ := h i
  exact band_at_source W A a i x hx hj

theorem CycleWord.map_exact_of_cover (W : CycleWord Q) (A : LaurentSpace k) (a b : Q.Arrow)
    (h : Q.target a = Q.source b) (hz : Q.zeroPair a b)
    (cover : ∀ i : (W.occurrences A).Fiber (Q.target a),
      (∃ j : Fin W.length, (W.occurrences A).directed a j i.val) ∨
      ∃ j : Fin W.length, (W.occurrences A).directed b i.val j) :
    Function.Exact ((W.rep A).map a).hom
      ((eqToHom (congrArg (W.rep A).obj h) ≫ (W.rep A).map b).hom) := by
  let O := W.occurrences A
  have cast_eval {v w : Q.Vertex} (he : v = w) (y : O.Fiber v →₀ O.space) (i : O.Fiber v) :
      Finsupp.toFun ((eqToHom (congrArg O.obj he)).hom y) ⟨i.val, i.property.trans he⟩ = y i := by
    subst w
    rw [eqToHom_refl]
    rfl
  intro x
  constructor
  · intro hx
    apply band_into_range W A a x
    intro i hi
    rcases cover i with hit | ⟨j, hj⟩
    · exact (hi hit).elim
    · let X := (eqToHom (congrArg O.obj h)).hom x
      let I : O.Fiber (Q.source b) := ⟨i.val, i.property.trans h⟩
      exact (cast_eval h x i).symm.trans (band_at_source W A b I X hx hj)
  · rintro ⟨y, rfl⟩
    have he := cycle_zeroPair W A a b h hz
    exact congrArg (fun f : (W.rep A).obj (Q.source a) ⟶ (W.rep A).obj (Q.target b) => f.hom y) he

end P2505_13412.BoundQuiver

namespace P2505_13412

variable {k : Type} [Field k]

private def axisMap (X : ℤ → ModuleCat k) (f : ∀ t, X t ⟶ X (t + 1)) {s t : ℤ}
    (hst : s ≤ t) : X s ⟶ X t :=
  Int.leInduction (motive := fun j _ => X s ⟶ X j) (𝟙 _) (fun j _ g => g ≫ f j) t hst

private theorem axisMap_refl (X : ℤ → ModuleCat k) (f : ∀ t, X t ⟶ X (t + 1)) (s : ℤ) :
    axisMap X f (le_refl s) = 𝟙 _ := Int.leInduction_base _ _

private theorem axisMap_succ (X : ℤ → ModuleCat k) (f : ∀ t, X t ⟶ X (t + 1)) {s t : ℤ}
    (hst : s ≤ t) : axisMap X f (show s ≤ t + 1 by omega) = axisMap X f hst ≫ f t :=
  Int.leInduction_add_one _ _ t hst

private theorem axisMap_step (X : ℤ → ModuleCat k) (f : ∀ t, X t ⟶ X (t + 1)) (s : ℤ) :
    axisMap X f (show s ≤ s + 1 by omega) = f s := by
  rw [axisMap_succ X f le_rfl, axisMap_refl, Category.id_comp]

private theorem axisMap_comp (X : ℤ → ModuleCat k) (f : ∀ t, X t ⟶ X (t + 1)) {r s t : ℤ}
    (hrs : r ≤ s) (hst : s ≤ t) : axisMap X f (hrs.trans hst) = axisMap X f hrs ≫ axisMap X f hst := by
  refine Int.leInduction (motive := fun z hsz => axisMap X f (hrs.trans hsz) =
    axisMap X f hrs ≫ axisMap X f hsz) ?_ ?_ t hst
  · rw [axisMap_refl, Category.comp_id]
  · intro z hsz ih
    rw [axisMap_succ X f (hrs.trans hsz), axisMap_succ X f hsz, ih, Category.assoc]

private theorem axisMap_natural (X Y : ℤ → ModuleCat k) (f : ∀ t, X t ⟶ X (t + 1))
    (g : ∀ t, Y t ⟶ Y (t + 1)) (a : ∀ t, X t ⟶ Y t)
    (h : ∀ t, f t ≫ a (t + 1) = a t ≫ g t) {s t : ℤ} (hst : s ≤ t) :
    axisMap X f hst ≫ a t = a s ≫ axisMap Y g hst := by
  refine Int.leInduction (motive := fun z hsz => axisMap X f hsz ≫ a z =
    a s ≫ axisMap Y g hsz) ?_ ?_ t hst
  · rw [axisMap_refl, axisMap_refl, Category.id_comp, Category.comp_id]
  · intro z hsz ih
    rw [axisMap_succ X f hsz, axisMap_succ Y g hsz, Category.assoc, h,
      ← Category.assoc, ih, Category.assoc]

private def gridH (X : Grade2 → ModuleCat k) (H : ∀ a b : ℤ, X (a,b) ⟶ X (a + 1,b))
    (b : ℤ) {a c : ℤ} (h : a ≤ c) : X (a,b) ⟶ X (c,b) :=
  axisMap (fun t => X (t,b)) (fun t => H t b) h

private def gridV (X : Grade2 → ModuleCat k) (V : ∀ a b : ℤ, X (a,b) ⟶ X (a,b + 1))
    (a : ℤ) {b d : ℤ} (h : b ≤ d) : X (a,b) ⟶ X (a,d) :=
  axisMap (fun t => X (a,t)) (V a) h

private theorem gridHV_exchange (X : Grade2 → ModuleCat k)
    (H : ∀ a b : ℤ, X (a,b) ⟶ X (a + 1,b)) (V : ∀ a b : ℤ, X (a,b) ⟶ X (a,b + 1))
    (comm : ∀ a b, H a b ≫ V (a + 1) b = V a b ≫ H a (b + 1))
    {a b c d : ℤ} (hac : a ≤ c) (hbd : b ≤ d) :
    gridH X H b hac ≫ gridV X V c hbd = gridV X V a hbd ≫ gridH X H d hac := by
  refine Int.leInduction (motive := fun z hbz => gridH X H b hac ≫ gridV X V c hbz =
    gridV X V a hbz ≫ gridH X H z hac) ?_ ?_ d hbd
  · unfold gridV
    rw [axisMap_refl, axisMap_refl, Category.id_comp, Category.comp_id]
  · intro z hbz ih
    have hsquare := axisMap_natural (fun t => X (t,z)) (fun t => X (t,z + 1))
      (fun t => H t z) (fun t => H t (z + 1)) (fun t => V t z) (fun t => comm t z) hac
    change gridH X H z hac ≫ V c z = V a z ≫ gridH X H (z + 1) hac at hsquare
    have hc : gridV X V c (Int.le_add_one hbz) = gridV X V c hbz ≫ V c z := axisMap_succ _ _ hbz
    have ha : gridV X V a (Int.le_add_one hbz) = gridV X V a hbz ≫ V a z := axisMap_succ _ _ hbz
    rw [hc, ha, ← Category.assoc, ih, Category.assoc, hsquare, Category.assoc]

private def centralGrid (X : Grade2 → ModuleCat k)
    (H : ∀ a b : ℤ, X (a,b) ⟶ X (a + 1,b)) (V : ∀ a b : ℤ, X (a,b) ⟶ X (a,b + 1))
    (comm : ∀ a b, H a b ≫ V (a + 1) b = V a b ≫ H a (b + 1)) : Rep2 k where
  obj := X
  map {p q} f := gridH X H p.2 (leOfHom f).1 ≫ gridV X V q.1 (leOfHom f).2
  map_id p := by
    change gridH X H p.2 (le_refl p.1) ≫ gridV X V p.1 (le_refl p.2) = _
    unfold gridH gridV
    rw [axisMap_refl, axisMap_refl, Category.id_comp]
  map_comp := by
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩ u v
    obtain ⟨hac,hbd⟩ := leOfHom u
    obtain ⟨hce,hdf⟩ := leOfHom v
    change gridH X H b (hac.trans hce) ≫ gridV X V e (hbd.trans hdf) =
      (gridH X H b hac ≫ gridV X V c hbd) ≫ gridH X H d hce ≫ gridV X V e hdf
    have ex := gridHV_exchange X H V comm hce hbd
    have hh : gridH X H b (hac.trans hce) = gridH X H b hac ≫ gridH X H b hce :=
      axisMap_comp _ _ hac hce
    have hv : gridV X V e (hbd.trans hdf) = gridV X V e hbd ≫ gridV X V e hdf :=
      axisMap_comp _ _ hbd hdf
    simp only [hh, hv, Category.assoc]
    rw [← Category.assoc (gridV X V c hbd), ← ex, Category.assoc]

private theorem centralGrid_ephemeral (X : Grade2 → ModuleCat k)
    (H : ∀ a b : ℤ, X (a,b) ⟶ X (a + 1,b)) (V : ∀ a b : ℤ, X (a,b) ⟶ X (a,b + 1))
    (comm : ∀ a b, H a b ≫ V (a + 1) b = V a b ≫ H a (b + 1))
    (hz : ∀ a b, H a b ≫ V (a + 1) b = 0) : Ephemeral (centralGrid X H V comm) := by
  apply NatTrans.ext
  funext p
  have h (a b : ℤ) (g : ((a,b) : Grade2) ⟶ (a + 1,b + 1)) :
      (centralGrid X H V comm).map g = 0 := by
    change gridH X H b (show a ≤ a + 1 by omega) ≫ gridV X V (a + 1) (show b ≤ b + 1 by omega) = _
    unfold gridH gridV
    rw [axisMap_step, axisMap_step]
    exact hz a b
  have hp : p - xyGrade + xyGrade = p := sub_add_cancel _ _
  have gen (q r : Grade2) (hr : q + xyGrade = r) (g : q ⟶ r) : (centralGrid X H V comm).map g = 0 := by
    subst r
    obtain ⟨a,b⟩ := q
    exact h a b g
  exact gen (p - xyGrade) p hp (homOfLE (sub_le_self p xyGrade_nonneg))

private theorem centralGrid_x (X : Grade2 → ModuleCat k)
    (H : ∀ a b : ℤ, X (a,b) ⟶ X (a + 1,b)) (V : ∀ a b : ℤ, X (a,b) ⟶ X (a,b + 1))
    (comm : ∀ a b, H a b ≫ V (a + 1) b = V a b ≫ H a (b + 1)) (p : Grade2) :
    (outgoing (centralGrid X H V comm) xGrade xGrade_nonneg).app p =
      H p.1 p.2 ≫ eqToHom (congrArg X (show (p.1 + 1,p.2) = p + xGrade by simp [xGrade, Prod.ext_iff])) := by
  obtain ⟨a,b⟩ := p
  have h (q : Grade2) (hq : q = (a+1,b)) (g : ((a,b) : Grade2) ⟶ q) :
      (centralGrid X H V comm).map g = H a b ≫ eqToHom (congrArg X hq.symm) := by
    subst q
    change gridH X H b (show a ≤ a + 1 by omega) ≫ gridV X V (a + 1) (le_refl b) = _
    unfold gridH gridV
    rw [axisMap_step, axisMap_refl, eqToHom_refl]
  exact h ((a,b) + xGrade) (by simp [xGrade])
    (homOfLE (le_add_of_nonneg_right xGrade_nonneg))

private theorem centralGrid_y (X : Grade2 → ModuleCat k)
    (H : ∀ a b : ℤ, X (a,b) ⟶ X (a + 1,b)) (V : ∀ a b : ℤ, X (a,b) ⟶ X (a,b + 1))
    (comm : ∀ a b, H a b ≫ V (a + 1) b = V a b ≫ H a (b + 1)) (p : Grade2) :
    (outgoing (centralGrid X H V comm) yGrade yGrade_nonneg).app p =
      V p.1 p.2 ≫ eqToHom (congrArg X (show (p.1,p.2 + 1) = p + yGrade by simp [yGrade, Prod.ext_iff])) := by
  obtain ⟨a,b⟩ := p
  have h (q : Grade2) (hq : q = (a,b+1)) (g : ((a,b) : Grade2) ⟶ q) :
      (centralGrid X H V comm).map g = V a b ≫ eqToHom (congrArg X hq.symm) := by
    subst q
    change gridH X H b (le_refl a) ≫ gridV X V a (show b ≤ b + 1 by omega) = _
    unfold gridH gridV
    rw [axisMap_refl, axisMap_step, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact h ((a,b) + yGrade) (by simp [yGrade])
    (homOfLE (le_add_of_nonneg_right yGrade_nonneg))


open BoundQuiver

private theorem bandZero (R : boundaryQuiver.Rep k) (a b : BoundaryArrow)
    (h : boundaryTarget a = boundarySource b) (hz : boundaryZeroPair a.2 b.2) :
    R.map a ≫ eqToHom (congrArg R.obj h) ≫ R.map b = 0 := R.zero_comp a b h hz

private def birthH (R : boundaryQuiver.Rep k) (p : Grade2) :=
  R.map (p, .dlDown) ≫ R.map (p, .downDl)
private def birthV (R : boundaryQuiver.Rep k) (p : Grade2) :=
  R.map (p, .dlLeft) ≫ R.map (p, .leftDl)
private def deathH (R : boundaryQuiver.Rep k) (p : Grade2) :=
  R.map (p, .urUp) ≫ R.map (p + xGrade, .upUr)
private def deathV (R : boundaryQuiver.Rep k) (p : Grade2) :=
  R.map (p, .urRight) ≫ R.map (p + yGrade, .rightUr)

private theorem four_zero {U V X Y Z : ModuleCat k} (a : U ⟶ V) (b : V ⟶ X)
    (c : X ⟶ Y) (d : Y ⟶ Z) (h : b ≫ eqToHom (rfl : X = X) ≫ c = 0) :
    (a ≫ b) ≫ c ≫ d = 0 := by
  simp only [eqToHom_refl, Category.id_comp] at h
  rw [Category.assoc, ← Category.assoc b, h, zero_comp, comp_zero]

private theorem birthHV (R : boundaryQuiver.Rep k) (p : Grade2) :
    birthH R p ≫ birthV R (p + xGrade) = 0 :=
  four_zero _ _ _ _ (bandZero R (p, .downDl) (p + xGrade, .dlLeft) rfl trivial)

private theorem birthVH (R : boundaryQuiver.Rep k) (p : Grade2) :
    birthV R p ≫ birthH R (p + yGrade) = 0 :=
  four_zero _ _ _ _ (bandZero R (p, .leftDl) (p + yGrade, .dlDown) rfl trivial)

private theorem deathHV (R : boundaryQuiver.Rep k) (p : Grade2) :
    deathH R p ≫ deathV R (p + xGrade) = 0 :=
  four_zero _ _ _ _ (bandZero R (p + xGrade, .upUr) (p + xGrade, .urRight) rfl trivial)

private theorem deathVH (R : boundaryQuiver.Rep k) (p : Grade2) :
    deathV R p ≫ deathH R (p + yGrade) = 0 :=
  four_zero _ _ _ _ (bandZero R (p + yGrade, .rightUr) (p + yGrade, .urUp) rfl trivial)

private theorem coordX (a b : ℤ) : ((a,b) : Grade2) + xGrade = (a + 1,b) := by simp [xGrade]
private theorem coordY (a b : ℤ) : ((a,b) : Grade2) + yGrade = (a,b + 1) := by simp [yGrade]

private theorem unit_comp_cast (X : Grade2 → ModuleCat k) (d e : Grade2)
    (f : ∀ p, X p ⟶ X (p + d)) (g : ∀ p, X p ⟶ X (p + e))
    {p q r : Grade2} (h : p + d = q) (h' : q + e = r)
    (hz : f p ≫ g (p + d) = 0) :
    (f p ≫ eqToHom (congrArg X h)) ≫ (g q ≫ eqToHom (congrArg X h')) = 0 := by
  subst q
  simp only [eqToHom_refl, Category.comp_id, ← Category.assoc, hz, zero_comp]

private def gradeGrid (X : Grade2 → ModuleCat k)
    (H : ∀ p, X p ⟶ X (p + xGrade)) (V : ∀ p, X p ⟶ X (p + yGrade))
    (hx : ∀ p, H p ≫ V (p + xGrade) = 0) (hy : ∀ p, V p ≫ H (p + yGrade) = 0) : Rep2 k :=
  centralGrid X (fun a b => H (a,b) ≫ eqToHom (congrArg X (coordX a b)))
    (fun a b => V (a,b) ≫ eqToHom (congrArg X (coordY a b))) fun a b =>
      (unit_comp_cast X xGrade yGrade H V (coordX a b) (coordY (a + 1) b) (hx (a,b))).trans
        (unit_comp_cast X yGrade xGrade V H (coordY a b) (coordX a (b + 1)) (hy (a,b))).symm

private theorem gradeGrid_ephemeral (X : Grade2 → ModuleCat k)
    (H : ∀ p, X p ⟶ X (p + xGrade)) (V : ∀ p, X p ⟶ X (p + yGrade))
    (hx : ∀ p, H p ≫ V (p + xGrade) = 0) (hy : ∀ p, V p ≫ H (p + yGrade) = 0) :
    Ephemeral (gradeGrid X H V hx hy) := by
  unfold gradeGrid
  apply centralGrid_ephemeral
  exact fun a b => unit_comp_cast X xGrade yGrade H V (coordX a b) (coordY (a + 1) b) (hx (a,b))

private theorem gradeGrid_x (X : Grade2 → ModuleCat k)
    (H : ∀ p, X p ⟶ X (p + xGrade)) (V : ∀ p, X p ⟶ X (p + yGrade))
    (hx : ∀ p, H p ≫ V (p + xGrade) = 0) (hy : ∀ p, V p ≫ H (p + yGrade) = 0) (p : Grade2) :
    (outgoing (gradeGrid X H V hx hy) xGrade xGrade_nonneg).app p = H p := by
  obtain ⟨a,b⟩ := p
  unfold gradeGrid
  rw [centralGrid_x, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

private theorem gradeGrid_y (X : Grade2 → ModuleCat k)
    (H : ∀ p, X p ⟶ X (p + xGrade)) (V : ∀ p, X p ⟶ X (p + yGrade))
    (hx : ∀ p, H p ≫ V (p + xGrade) = 0) (hy : ∀ p, V p ≫ H (p + yGrade) = 0) (p : Grade2) :
    (outgoing (gradeGrid X H V hx hy) yGrade yGrade_nonneg).app p = V p := by
  obtain ⟨a,b⟩ := p
  unfold gradeGrid
  rw [centralGrid_y, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

def bandBirth (R : boundaryQuiver.Rep k) : Rep2 k :=
  gradeGrid (fun p => R.obj (p, .dl)) (birthH R) (birthV R) (birthHV R) (birthVH R)

def bandDeath (R : boundaryQuiver.Rep k) : Rep2 k :=
  gradeGrid (fun p => R.obj (p, .ur)) (deathH R) (deathV R) (deathHV R) (deathVH R)

theorem bandBirth_ephemeral (R : boundaryQuiver.Rep k) : Ephemeral (bandBirth R) :=
  gradeGrid_ephemeral _ _ _ _ _

theorem bandDeath_ephemeral (R : boundaryQuiver.Rep k) : Ephemeral (bandDeath R) :=
  gradeGrid_ephemeral _ _ _ _ _

theorem actualBandPFD (W : CycleWord boundaryQuiver) (A : LaurentSpace k) : (W.rep A).PFD := by
  intro v
  let _ : Module.Finite k A.space := A.finite
  let _ : Finite ((W.occurrences A).Fiber v) := by
    change Finite {i : Fin W.length // W.vertex i = v}
    infer_instance
  change Module.Finite k ((W.occurrences A).Fiber v →₀ A.space)
  infer_instance

theorem bandBirth_x (R : boundaryQuiver.Rep k) (p : Grade2) :
    (outgoing (bandBirth R) xGrade xGrade_nonneg).app p =
      R.map (p, .dlDown) ≫ R.map (p, .downDl) := gradeGrid_x _ _ _ _ _ p

theorem bandBirth_y (R : boundaryQuiver.Rep k) (p : Grade2) :
    (outgoing (bandBirth R) yGrade yGrade_nonneg).app p =
      R.map (p, .dlLeft) ≫ R.map (p, .leftDl) := gradeGrid_y _ _ _ _ _ p

theorem bandDeath_x (R : boundaryQuiver.Rep k) (p : Grade2) :
    (outgoing (bandDeath R) xGrade xGrade_nonneg).app p =
      R.map (p, .urUp) ≫ R.map (p + xGrade, .upUr) := gradeGrid_x _ _ _ _ _ p

theorem bandDeath_y (R : boundaryQuiver.Rep k) (p : Grade2) :
    (outgoing (bandDeath R) yGrade yGrade_nonneg).app p =
      R.map (p, .urRight) ≫ R.map (p + yGrade, .rightUr) := gradeGrid_y _ _ _ _ _ p

end P2505_13412

namespace P2505_13412

open BoundQuiver

variable {k : Type} [Field k]

private abbrev portQuiver : BoundQuiver :=
  ⟨BoundaryCorner, BoundaryEdge, fun e => (boundarySource (0,e)).2,
    fun e => (boundaryTarget (0,e)).2, boundaryZeroPair⟩

private def portLetter (a : Letter boundaryQuiver) : Letter portQuiver := ⟨a.arrow.2, a.forward⟩

private theorem port_start (a : Letter boundaryQuiver) : (portLetter a).start = a.start.2 := by
  rcases a with ⟨⟨p,e⟩, b⟩
  cases e <;> cases b <;> rfl

private theorem port_finish (a : Letter boundaryQuiver) : (portLetter a).finish = a.finish.2 := by
  rcases a with ⟨⟨p,e⟩, b⟩
  cases e <;> cases b <;> rfl

private theorem port_follows {a b : Letter boundaryQuiver} (h : a.Follows b) :
    (portLetter a).Follows (portLetter b) := by
  refine ⟨by rw [port_finish, port_start, h.1], ?_, h.2.2⟩
  intro he
  apply h.2.1
  obtain ⟨⟨p,e⟩,u⟩ := a
  obtain ⟨⟨q,f⟩,v⟩ := b
  have hef : f = e := congrArg Letter.arrow he
  subst f
  have huv : v = !u := congrArg Letter.forward he
  subst v
  have hpq := congrArg Prod.fst h.1
  have eq : p = q := by
    cases e <;> cases u <;>
      simp [Letter.start, Letter.finish, boundaryQuiver] at hpq <;>
      first | exact hpq | exact add_right_cancel hpq
  subst q
  rfl

private def inPort : BoundaryCorner → Bool → Option BoundaryEdge
  | .dl, false => some .downDl
  | .dl, true => some .leftDl
  | .ur, false => some .upUr
  | .ur, true => some .rightUr
  | .left, _ => some .dlLeft
  | .down, _ => some .dlDown
  | _, _ => none

private def outPort : BoundaryCorner → Bool → Option BoundaryEdge
  | .dl, false => some .dlLeft
  | .dl, true => some .dlDown
  | .ur, false => some .urRight
  | .ur, true => some .urUp
  | .up, _ => some .upUr
  | .right, _ => some .rightUr
  | _, _ => none

private theorem port_table (a b : Letter portQuiver) (h : a.Follows b) (s : Bool) :
    (a.forward = true ∧ inPort a.finish s = some a.arrow) ∨
    (a.forward = false ∧ outPort a.finish s = some a.arrow) ∨
    (b.forward = false ∧ inPort a.finish s = some b.arrow) ∨
    (b.forward = true ∧ outPort a.finish s = some b.arrow) := by
  obtain ⟨e,u⟩ := a
  obtain ⟨f,v⟩ := b
  cases e <;> cases u <;> cases f <;> cases v <;>
    simp [Letter.Follows, Letter.start, Letter.finish, Letter.reverse, portQuiver, boundarySource, boundaryTarget, boundaryZeroPair] at h <;>
    cases s <;> simp [Letter.finish, portQuiver, boundarySource, boundaryTarget, inPort, outPort]

private theorem band_ports (W : CycleWord boundaryQuiver) (A : LaurentSpace k)
    (i : Fin W.length) (s : Bool) :
    (∃ a : BoundaryArrow, inPort (W.vertex i).2 s = some a.2 ∧
      ∃ j, (W.occurrences A).directed a j i) ∨
    (∃ b : BoundaryArrow, outPort (W.vertex i).2 s = some b.2 ∧
      ∃ j, (W.occurrences A).directed b i j) := by
  let _ : NeZero W.length := ⟨Nat.ne_of_gt W.positive⟩
  let j : Fin W.length := i - ⟨1 % W.length, Nat.mod_lt 1 W.positive⟩
  have hj : W.next j = i := sub_add_cancel _ _
  have hj' : (W.letter j).Follows (W.letter i) := by
    have h : (W.letter j).Follows (W.letter (W.next j)) := W.follows j
    exact hj ▸ h
  have hv : (portLetter (W.letter j)).finish = (W.vertex i).2 := by
    rw [port_finish, W.finish_eq]
    exact congrArg (fun j => (W.vertex j).2) hj
  have ht := port_table _ _ (port_follows hj') s
  rw [hv] at ht
  rcases ht with ⟨hb, he⟩ | ⟨hb, he⟩ | ⟨hb, he⟩ | ⟨hb, he⟩
  · exact Or.inl ⟨(W.letter j).arrow, he, j, Or.inl ⟨congrArg (Letter.mk _) hb, hj.symm⟩⟩
  · exact Or.inr ⟨(W.letter j).arrow, he, j, Or.inr ⟨congrArg (Letter.mk _) hb, hj.symm⟩⟩
  · exact Or.inl ⟨(W.letter i).arrow, he, W.next i, Or.inr ⟨congrArg (Letter.mk _) hb, rfl⟩⟩
  · exact Or.inr ⟨(W.letter i).arrow, he, W.next i, Or.inl ⟨congrArg (Letter.mk _) hb, rfl⟩⟩

private theorem band_ends (W : CycleWord boundaryQuiver) (A : LaurentSpace k)
    {a : BoundaryArrow} {i j : Fin W.length} (h : (W.occurrences A).directed a i j) :
    W.vertex i = boundarySource a ∧ W.vertex j = boundaryTarget a := by
  change (W.letter i = ⟨a, true⟩ ∧ j = W.next i) ∨
    (W.letter j = ⟨a, false⟩ ∧ i = W.next j) at h
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact ⟨(W.start_eq i).symm.trans (congrArg Letter.start h),
      (W.finish_eq i).symm.trans (congrArg Letter.finish h)⟩
  · exact ⟨(W.finish_eq j).symm.trans (congrArg Letter.finish h),
      (W.start_eq j).symm.trans (congrArg Letter.start h)⟩

private theorem band_sourceEdge_inj {a b : BoundaryArrow} (h : boundarySource a = boundarySource b)
    (he : a.2 = b.2) : a = b := by
  obtain ⟨p,e⟩ := a
  obtain ⟨q,f⟩ := b
  change e = f at he
  subst f
  have hp := congrArg Prod.fst h
  cases e <;> exact congrArg (fun r => (r, _)) hp

private theorem band_targetEdge_inj {a b : BoundaryArrow} (h : boundaryTarget a = boundaryTarget b)
    (he : a.2 = b.2) : a = b := by
  obtain ⟨p,e⟩ := a
  obtain ⟨q,f⟩ := b
  change e = f at he
  subst f
  have hp := congrArg Prod.fst h
  cases e <;> first
    | exact congrArg (fun r => (r, _)) hp
    | exact congrArg (fun r => (r, _)) (add_right_cancel hp)

private theorem band_ports_at (W : CycleWord boundaryQuiver) (A : LaurentSpace k)
    {i : Fin W.length} {p : Grade2} {c : BoundaryCorner} (hi : W.vertex i = (p,c)) (s : Bool) :
    (∃ a : BoundaryArrow, inPort c s = some a.2 ∧ ∃ j, (W.occurrences A).directed a j i) ∨
    (∃ b : BoundaryArrow, outPort c s = some b.2 ∧ ∃ j, (W.occurrences A).directed b i j) := by
  simpa only [hi] using band_ports W A i s

private theorem band_port_in (W : CycleWord boundaryQuiver) (A : LaurentSpace k)
    {i : Fin W.length} (a b : BoundaryArrow) {p : Grade2} {c : BoundaryCorner} {s : Bool}
    (hi : W.vertex i = (p,c)) (ha : boundaryTarget a = (p,c))
    (hp : inPort c s = some a.2) (he : inPort c s = some b.2)
    (h : ∃ j, (W.occurrences A).directed b j i) : ∃ j, (W.occurrences A).directed a j i := by
  obtain ⟨j, hj⟩ := h
  have eq := band_targetEdge_inj (((band_ends W A hj).2.symm.trans hi).trans ha.symm)
    (Option.some.inj (he.symm.trans hp))
  exact ⟨j, eq ▸ hj⟩

private theorem band_port_out (W : CycleWord boundaryQuiver) (A : LaurentSpace k)
    {i : Fin W.length} (a b : BoundaryArrow) {p : Grade2} {c : BoundaryCorner} {s : Bool}
    (hi : W.vertex i = (p,c)) (ha : boundarySource a = (p,c))
    (hp : outPort c s = some a.2) (he : outPort c s = some b.2)
    (h : ∃ j, (W.occurrences A).directed b i j) : ∃ j, (W.occurrences A).directed a i j := by
  obtain ⟨j, hj⟩ := h
  have eq := band_sourceEdge_inj (((band_ends W A hj).1.symm.trans hi).trans ha.symm)
    (Option.some.inj (he.symm.trans hp))
  exact ⟨j, eq ▸ hj⟩

private theorem band_cover_in (W : CycleWord boundaryQuiver) (A : LaurentSpace k)
    (a : BoundaryArrow) {p : Grade2} {c : BoundaryCorner} {s : Bool}
    (ha : boundaryTarget a = (p,c)) (hp : inPort c s = some a.2) (hn : outPort c s = none)
    (i : (W.occurrences A).Fiber (boundaryTarget a)) : ∃ j, (W.occurrences A).directed a j i.val := by
  have hi : W.vertex i.val = (p,c) := i.property.trans ha
  rcases band_ports_at W A hi s with ⟨b, hb, h⟩ | ⟨b, hb, _⟩
  · exact band_port_in W A a b hi ha hp hb h
  · rw [hn] at hb
    cases hb

private theorem band_cover_out (W : CycleWord boundaryQuiver) (A : LaurentSpace k)
    (a : BoundaryArrow) {p : Grade2} {c : BoundaryCorner} {s : Bool}
    (ha : boundarySource a = (p,c)) (hp : outPort c s = some a.2) (hn : inPort c s = none)
    (i : (W.occurrences A).Fiber (boundarySource a)) : ∃ j, (W.occurrences A).directed a i.val j := by
  have hi : W.vertex i.val = (p,c) := i.property.trans ha
  rcases band_ports_at W A hi s with ⟨b, hb, _⟩ | ⟨b, hb, h⟩
  · rw [hn] at hb
    cases hb
  · exact band_port_out W A a b hi ha hp hb h

private theorem band_cover_pair (W : CycleWord boundaryQuiver) (A : LaurentSpace k)
    (a b : BoundaryArrow) {p : Grade2} {c : BoundaryCorner} {s : Bool}
    (ha : boundaryTarget a = (p,c)) (hb : boundarySource b = (p,c))
    (hp : inPort c s = some a.2) (hq : outPort c s = some b.2)
    (i : (W.occurrences A).Fiber (boundaryTarget a)) :
    (∃ j, (W.occurrences A).directed a j i.val) ∨ ∃ j, (W.occurrences A).directed b i.val j := by
  have hi : W.vertex i.val = (p,c) := i.property.trans ha
  rcases band_ports_at W A hi s with ⟨e, he, h⟩ | ⟨e, he, h⟩
  · exact Or.inl (band_port_in W A a e hi ha hp he h)
  · exact Or.inr (band_port_out W A b e hi hb hq he h)

theorem bandCoverLeft (W : CycleWord boundaryQuiver) (A : LaurentSpace k) (p : Grade2)
    (i : (W.occurrences A).Fiber (boundaryTarget (p, .dlLeft))) :
    ∃ j, (W.occurrences A).directed (p, .dlLeft) j i.val :=
  band_cover_in W A (p, .dlLeft) (s := false) rfl rfl rfl i

theorem bandCoverDown (W : CycleWord boundaryQuiver) (A : LaurentSpace k) (p : Grade2)
    (i : (W.occurrences A).Fiber (boundaryTarget (p, .dlDown))) :
    ∃ j, (W.occurrences A).directed (p, .dlDown) j i.val :=
  band_cover_in W A (p, .dlDown) (s := false) rfl rfl rfl i

theorem bandCoverUp (W : CycleWord boundaryQuiver) (A : LaurentSpace k) (p : Grade2)
    (i : (W.occurrences A).Fiber (boundarySource (p, .upUr))) :
    ∃ j, (W.occurrences A).directed (p, .upUr) i.val j :=
  band_cover_out W A (p, .upUr) (s := false) rfl rfl rfl i

theorem bandCoverRight (W : CycleWord boundaryQuiver) (A : LaurentSpace k) (p : Grade2)
    (i : (W.occurrences A).Fiber (boundarySource (p, .rightUr))) :
    ∃ j, (W.occurrences A).directed (p, .rightUr) i.val j :=
  band_cover_out W A (p, .rightUr) (s := false) rfl rfl rfl i

theorem bandCoverBirthX (W : CycleWord boundaryQuiver) (A : LaurentSpace k) (p : Grade2)
    (i : (W.occurrences A).Fiber (boundaryTarget ((p - xGrade), .downDl))) :
    (∃ j, (W.occurrences A).directed ((p - xGrade), .downDl) j i.val) ∨
    ∃ j, (W.occurrences A).directed (p, .dlLeft) i.val j :=
  band_cover_pair W A ((p - xGrade), .downDl) (p, .dlLeft) (s := false) (congrArg (fun q => (q, BoundaryCorner.dl)) (sub_add_cancel p xGrade)) rfl rfl rfl i

theorem bandCoverBirthY (W : CycleWord boundaryQuiver) (A : LaurentSpace k) (p : Grade2)
    (i : (W.occurrences A).Fiber (boundaryTarget ((p - yGrade), .leftDl))) :
    (∃ j, (W.occurrences A).directed ((p - yGrade), .leftDl) j i.val) ∨
    ∃ j, (W.occurrences A).directed (p, .dlDown) i.val j :=
  band_cover_pair W A ((p - yGrade), .leftDl) (p, .dlDown) (s := true) (congrArg (fun q => (q, BoundaryCorner.dl)) (sub_add_cancel p yGrade)) rfl rfl rfl i

theorem bandCoverDeathX (W : CycleWord boundaryQuiver) (A : LaurentSpace k) (p : Grade2)
    (i : (W.occurrences A).Fiber (boundaryTarget (p, .rightUr))) :
    (∃ j, (W.occurrences A).directed (p, .rightUr) j i.val) ∨
    ∃ j, (W.occurrences A).directed (p, .urUp) i.val j :=
  band_cover_pair W A (p, .rightUr) (p, .urUp) (s := true) rfl rfl rfl rfl i

theorem bandCoverDeathY (W : CycleWord boundaryQuiver) (A : LaurentSpace k) (p : Grade2)
    (i : (W.occurrences A).Fiber (boundaryTarget (p, .upUr))) :
    (∃ j, (W.occurrences A).directed (p, .upUr) j i.val) ∨
    ∃ j, (W.occurrences A).directed (p, .urRight) i.val j :=
  band_cover_pair W A (p, .upUr) (p, .urRight) (s := false) rfl rfl rfl rfl i

end P2505_13412

namespace P2505_13412

open BoundQuiver

variable {k : Type} [Field k]

private def quotientComparison (M : Rep2 k) (d : Grade2) (hd : 0 ≤ d) (p : Grade2)
    {X : ModuleCat k} (g : M.obj p ⟶ X) (he : Function.Exact ((incoming M d hd).app p).hom g.hom)
    (hs : Function.Surjective g.hom) : (cokernel (incoming M d hd)).obj p ≅ X :=
  let ev := (evaluation Grade2 (ModuleCat k)).obj p
  let h := isColimitOfHasCokernelOfPreservesColimit ev (incoming M d hd)
  h.coconePointUniqueUpToIso (ModuleCat.isColimitCokernelCofork _ g he hs)

private theorem quotientComparison_π (M : Rep2 k) (d : Grade2) (hd : 0 ≤ d) (p : Grade2)
    {X : ModuleCat k} (g : M.obj p ⟶ X) (he : Function.Exact ((incoming M d hd).app p).hom g.hom)
    (hs : Function.Surjective g.hom) :
    (cokernel.π (incoming M d hd)).app p ≫ (quotientComparison M d hd p g he hs).hom = g := by
  let ev := (evaluation Grade2 (ModuleCat k)).obj p
  let h := isColimitOfHasCokernelOfPreservesColimit ev (incoming M d hd)
  exact h.comp_coconePointUniqueUpToIso_hom (ModuleCat.isColimitCokernelCofork _ g he hs)
    WalkingParallelPair.one

private def kernelComparison (M : Rep2 k) (d : Grade2) (hd : 0 ≤ d) (p : Grade2)
    {X : ModuleCat k} (f : X ⟶ M.obj p) (he : Function.Exact f.hom ((outgoing M d hd).app p).hom)
    (hi : Function.Injective f.hom) : (kernel (outgoing M d hd)).obj p ≅ X :=
  let ev := (evaluation Grade2 (ModuleCat k)).obj p
  let h := isLimitOfHasKernelOfPreservesLimit ev (outgoing M d hd)
  h.conePointUniqueUpToIso (ModuleCat.isLimitKernelFork f _ he hi)

private theorem kernelComparison_ι (M : Rep2 k) (d : Grade2) (hd : 0 ≤ d) (p : Grade2)
    {X : ModuleCat k} (f : X ⟶ M.obj p) (he : Function.Exact f.hom ((outgoing M d hd).app p).hom)
    (hi : Function.Injective f.hom) :
    (kernelComparison M d hd p f he hi).hom ≫ f = (kernel.ι (outgoing M d hd)).app p := by
  let ev := (evaluation Grade2 (ModuleCat k)).obj p
  let h := isLimitOfHasKernelOfPreservesLimit ev (outgoing M d hd)
  exact h.conePointUniqueUpToIso_hom_comp (ModuleCat.isLimitKernelFork f _ he hi)
    WalkingParallelPair.zero

structure BandComparisons (R : boundaryQuiver.Rep k) where
  left : ∀ p, (birthX (bandBirth R)).obj p ≅ R.obj (p, .left)
  down : ∀ p, (birthY (bandBirth R)).obj p ≅ R.obj (p, .down)
  up : ∀ p, (closedY (bandDeath R)).obj p ≅ R.obj (p, .up)
  right : ∀ p, (closedX (bandDeath R)).obj p ≅ R.obj (p, .right)
  left_π : ∀ p, (cokernel.π (xMap (bandBirth R))).app p ≫ (left p).hom = R.map (p, .dlLeft)
  down_π : ∀ p, (cokernel.π (yMap (bandBirth R))).app p ≫ (down p).hom = R.map (p, .dlDown)
  up_ι : ∀ p, (up p).hom ≫ R.map (p, .upUr) =
    (kernel.ι (outgoing (bandDeath R) yGrade yGrade_nonneg)).app p
  right_ι : ∀ p, (right p).hom ≫ R.map (p, .rightUr) =
    (kernel.ι (outgoing (bandDeath R) xGrade xGrade_nonneg)).app p

structure BandExactness (R : boundaryQuiver.Rep k) : Prop where
  left_surj : ∀ p, Function.Surjective (R.map (p,.dlLeft)).hom
  down_surj : ∀ p, Function.Surjective (R.map (p,.dlDown)).hom
  up_inj : ∀ p, Function.Injective (R.map (p,.upUr)).hom
  right_inj : ∀ p, Function.Injective (R.map (p,.rightUr)).hom
  left_exact : ∀ p, Function.Exact ((xMap (bandBirth R)).app p).hom (R.map (p,.dlLeft)).hom
  down_exact : ∀ p, Function.Exact ((yMap (bandBirth R)).app p).hom (R.map (p,.dlDown)).hom
  up_exact : ∀ p, Function.Exact (R.map (p,.upUr)).hom
    ((outgoing (bandDeath R) yGrade yGrade_nonneg).app p).hom
  right_exact : ∀ p, Function.Exact (R.map (p,.rightUr)).hom
    ((outgoing (bandDeath R) xGrade xGrade_nonneg).app p).hom

def BandExactness.comparisons {R : boundaryQuiver.Rep k} (h : BandExactness R) : BandComparisons R where
  left p := quotientComparison _ xGrade xGrade_nonneg p _ (h.left_exact p) (h.left_surj p)
  down p := quotientComparison _ yGrade yGrade_nonneg p _ (h.down_exact p) (h.down_surj p)
  up p := kernelComparison _ yGrade yGrade_nonneg p _ (h.up_exact p) (h.up_inj p)
  right p := kernelComparison _ xGrade xGrade_nonneg p _ (h.right_exact p) (h.right_inj p)
  left_π p := quotientComparison_π _ xGrade xGrade_nonneg p _ (h.left_exact p) (h.left_surj p)
  down_π p := quotientComparison_π _ yGrade yGrade_nonneg p _ (h.down_exact p) (h.down_surj p)
  up_ι p := kernelComparison_ι _ yGrade yGrade_nonneg p _ (h.up_exact p) (h.up_inj p)
  right_ι p := kernelComparison_ι _ xGrade xGrade_nonneg p _ (h.right_exact p) (h.right_inj p)

end P2505_13412

namespace P2505_13412

open BoundQuiver

variable {k : Type} [Field k]

private theorem exact_precomp {L M N P : ModuleCat k} {f : L ⟶ M} {g : M ⟶ N} {h : N ⟶ P}
    (e : Function.Exact g.hom h.hom) (s : Function.Surjective f.hom) :
    Function.Exact (f ≫ g).hom h.hom := by
  intro x
  refine (e x).trans ?_
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := s y
    exact ⟨z, congrArg g.hom hz⟩
  · rintro ⟨y, rfl⟩
    exact ⟨f.hom y, rfl⟩

private theorem exact_postcomp {L M N P : ModuleCat k} {f : L ⟶ M} {g : M ⟶ N} {h : N ⟶ P}
    (e : Function.Exact f.hom g.hom) (s : Function.Injective h.hom) :
    Function.Exact f.hom (g ≫ h).hom := by
  intro x
  refine Iff.trans ?_ (e x)
  constructor
  · intro hx
    apply s
    exact hx.trans (map_zero _).symm
  · intro hx
    exact (congrArg h.hom hx).trans (map_zero _)

private theorem exact_move_cast {L M N P : ModuleCat k} {f : L ⟶ M} {g : N ⟶ P} (h : M = N)
    (e : Function.Exact f.hom (eqToHom h ≫ g).hom) : Function.Exact (f ≫ eqToHom h).hom g.hom := by
  subst N
  simpa only [eqToHom_refl, Category.comp_id, Category.id_comp] using e

private theorem exact_remove_cast {L M N : ModuleCat k} {f : L ⟶ M} {g : M ⟶ N}
    (e : Function.Exact f.hom (eqToHom (rfl : M = M) ≫ g).hom) : Function.Exact f.hom g.hom := by
  simpa only [eqToHom_refl, Category.id_comp] using e

private theorem incoming_step (M : Rep2 k) (d : Grade2) (hd : 0 ≤ d) (p : Grade2) :
    (incoming M d hd).app p = (outgoing M d hd).app (p - d) ≫
      eqToHom (congrArg M.obj (sub_add_cancel p d)) := by
  let h : (translateBy d).obj (p - d) = p := sub_add_cancel p d
  change M.map _ = M.map _ ≫ eqToHom (congrArg M.obj h)
  rw [← eqToHom_map M h, ← M.map_comp]
  exact congrArg M.map (Subsingleton.elim _ _)

private theorem bandBirth_inX (R : boundaryQuiver.Rep k) (p : Grade2) :
    (xMap (bandBirth R)).app p = R.map (p - xGrade, .dlDown) ≫
      (R.map (p - xGrade, .downDl) ≫ eqToHom (congrArg R.obj
        (congrArg (fun q => (q, BoundaryCorner.dl)) (sub_add_cancel p xGrade)))) := by
  erw [incoming_step (bandBirth R) xGrade xGrade_nonneg, bandBirth_x, Category.assoc]

private theorem bandBirth_inY (R : boundaryQuiver.Rep k) (p : Grade2) :
    (yMap (bandBirth R)).app p = R.map (p - yGrade, .dlLeft) ≫
      (R.map (p - yGrade, .leftDl) ≫ eqToHom (congrArg R.obj
        (congrArg (fun q => (q, BoundaryCorner.dl)) (sub_add_cancel p yGrade)))) := by
  erw [incoming_step (bandBirth R) yGrade yGrade_nonneg, bandBirth_y, Category.assoc]

private theorem actualBandLeftSurj (W : CycleWord boundaryQuiver) (A : LaurentSpace k) (p : Grade2) :
    Function.Surjective ((W.rep A).map (p,.dlLeft)).hom :=
  W.map_surjective_of_target A (p,.dlLeft) (bandCoverLeft W A p)

private theorem actualBandDownSurj (W : CycleWord boundaryQuiver) (A : LaurentSpace k) (p : Grade2) :
    Function.Surjective ((W.rep A).map (p,.dlDown)).hom :=
  W.map_surjective_of_target A (p,.dlDown) (bandCoverDown W A p)

private theorem actualBandUpInj (W : CycleWord boundaryQuiver) (A : LaurentSpace k) (p : Grade2) :
    Function.Injective ((W.rep A).map (p,.upUr)).hom :=
  W.map_injective_of_source A (p,.upUr) (bandCoverUp W A p)

private theorem actualBandRightInj (W : CycleWord boundaryQuiver) (A : LaurentSpace k) (p : Grade2) :
    Function.Injective ((W.rep A).map (p,.rightUr)).hom :=
  W.map_injective_of_source A (p,.rightUr) (bandCoverRight W A p)

theorem actualBandExactness (W : CycleWord boundaryQuiver) (A : LaurentSpace k) : BandExactness (W.rep A) where
  left_surj := actualBandLeftSurj W A
  down_surj := actualBandDownSurj W A
  up_inj := actualBandUpInj W A
  right_inj := actualBandRightInj W A
  left_exact p := by
    rw [bandBirth_inX]
    let e := congrArg (fun q => (q, BoundaryCorner.dl)) (sub_add_cancel p xGrade)
    exact exact_precomp (exact_move_cast (congrArg (W.rep A).obj e)
      (W.map_exact_of_cover A (p - xGrade, .downDl) (p, .dlLeft) e trivial (bandCoverBirthX W A p)))
      (actualBandDownSurj W A (p - xGrade))
  down_exact p := by
    rw [bandBirth_inY]
    let e := congrArg (fun q => (q, BoundaryCorner.dl)) (sub_add_cancel p yGrade)
    exact exact_precomp (exact_move_cast (congrArg (W.rep A).obj e)
      (W.map_exact_of_cover A (p - yGrade, .leftDl) (p, .dlDown) e trivial (bandCoverBirthY W A p)))
      (actualBandLeftSurj W A (p - yGrade))
  up_exact p := by
    rw [bandDeath_y]
    exact exact_postcomp (exact_remove_cast
      (W.map_exact_of_cover A (p, .upUr) (p, .urRight) rfl trivial (bandCoverDeathY W A p)))
      (actualBandRightInj W A (p + yGrade))
  right_exact p := by
    rw [bandDeath_x]
    exact exact_postcomp (exact_remove_cast
      (W.map_exact_of_cover A (p, .rightUr) (p, .urUp) rfl trivial (bandCoverDeathX W A p)))
      (actualBandUpInj W A (p + xGrade))

end P2505_13412

namespace P2505_13412

open BoundQuiver

variable {k : Type} [Field k]

private theorem band_square_comp {U V W U' V' W' : ModuleCat k}
    {a : U ⟶ V} {b : V ⟶ W} {a' : U' ⟶ V'} {b' : V' ⟶ W'}
    {f : U ⟶ U'} {g : V ⟶ V'} {h : W ⟶ W'}
    (h₁ : a ≫ g = f ≫ a') (h₂ : b ≫ h = g ≫ b') :
    (a ≫ b) ≫ h = f ≫ a' ≫ b' := by
  rw [Category.assoc, h₂, ← Category.assoc a, h₁, Category.assoc]

private theorem band_natural_grid {M N : Rep2 k} (F : ∀ p, M.obj p ⟶ N.obj p)
    (hx : ∀ p, (outgoing M xGrade xGrade_nonneg).app p ≫ F (p + xGrade) =
      F p ≫ (outgoing N xGrade xGrade_nonneg).app p)
    (hy : ∀ p, (outgoing M yGrade yGrade_nonneg).app p ≫ F (p + yGrade) =
      F p ≫ (outgoing N yGrade yGrade_nonneg).app p)
    (p q : Grade2) (a : p ⟶ q) : M.map a ≫ F q = F p ≫ N.map a := by
  let dist (u v : Grade2) := (v.1 - u.1).toNat + (v.2 - u.2).toNat
  have step {p r q : Grade2} (a : p ⟶ q) (b : p ⟶ r) (c : r ⟶ q)
      (hb : M.map b ≫ F r = F p ≫ N.map b)
      (hc : M.map c ≫ F q = F r ≫ N.map c) : M.map a ≫ F q = F p ≫ N.map a := by
    have e : a = @CategoryStruct.comp Grade2 (Preorder.smallCategory Grade2).toCategoryStruct _ _ _ b c :=
      Subsingleton.elim _ _
    rw [e, M.map_comp, N.map_comp]
    exact band_square_comp hb hc
  have aux (n : ℕ) : ∀ p (a : p ⟶ q), dist p q = n → M.map a ≫ F q = F p ≫ N.map a := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro p a hd
      by_cases he : p = q
      · subst p
        rw [show a = @CategoryStruct.id Grade2 (Preorder.smallCategory Grade2).toCategoryStruct q from
          Subsingleton.elim _ _, M.map_id, N.map_id, Category.id_comp, Category.comp_id]
      have le := leOfHom a
      change p.1 ≤ q.1 ∧ p.2 ≤ q.2 at le
      by_cases h : p.1 < q.1
      · have hb : p + xGrade ≤ q := by
          change p.1 + 1 ≤ q.1 ∧ p.2 + 0 ≤ q.2
          omega
        have hn : dist (p + xGrade) q < n := by
          change (q.1 - (p.1 + 1)).toNat + (q.2 - (p.2 + 0)).toNat < n
          dsimp only [dist] at hd
          omega
        exact step a (homOfLE (le_add_of_nonneg_right xGrade_nonneg)) (homOfLE hb) (hx p)
          (ih _ hn _ _ rfl)
      · have h' : p.2 < q.2 := by
          by_contra! hn
          apply he
          exact Prod.ext (by omega) (by omega)
        have hb : p + yGrade ≤ q := by
          change p.1 + 0 ≤ q.1 ∧ p.2 + 1 ≤ q.2
          omega
        have hn : dist (p + yGrade) q < n := by
          change (q.1 - (p.1 + 0)).toNat + (q.2 - (p.2 + 1)).toNat < n
          dsimp only [dist] at hd
          omega
        exact step a (homOfLE (le_add_of_nonneg_right yGrade_nonneg)) (homOfLE hb) (hy p)
          (ih _ hn _ _ rfl)
  exact aux _ p a rfl

private theorem kernelStep (M : Rep2 k) (d e : Grade2) (hd : 0 ≤ d) (he : 0 ≤ e) (p : Grade2) :
    (outgoing (closedDeath M e he) d hd).app p ≫ (kernel.ι (outgoing M e he)).app (p+d) =
      (kernel.ι (outgoing M e he)).app p ≫ (outgoing M d hd).app p :=
  (kernel.ι (outgoing M e he)).naturality (homOfLE (le_add_of_nonneg_right hd))

private theorem quotientStep (M : Rep2 k) (d e : Grade2) (hd : 0 ≤ d) (he : 0 ≤ e) (p : Grade2) :
    (outgoing M d hd).app p ≫ (cokernel.π (incoming M e he)).app (p+d) =
      (cokernel.π (incoming M e he)).app p ≫
        (outgoing (cokernel (incoming M e he)) d hd).app p :=
  (cokernel.π (incoming M e he)).naturality (homOfLE (le_add_of_nonneg_right hd))

private theorem kernelAxisZero (M : Rep2 k) (d : Grade2) (hd : 0 ≤ d) (p : Grade2) :
    (outgoing (closedDeath M d hd) d hd).app p = 0 := by
  apply (cancel_mono ((kernel.ι (outgoing M d hd)).app (p+d))).mp
  exact (kernelStep M d d hd hd p).trans
    ((NatTrans.congr_app (kernel.condition (outgoing M d hd)) p).trans zero_comp.symm)

private theorem quotientAxisZero (M : Rep2 k) (d : Grade2) (hd : 0 ≤ d) (p : Grade2) :
    (outgoing (cokernel (incoming M d hd)) d hd).app p = 0 := by
  apply (cancel_epi ((cokernel.π (incoming M d hd)).app p)).mp
  rw [comp_zero, ← quotientStep]
  have H {q : Grade2} (h : q - d = p) (f : p ⟶ q) :
      M.map f ≫ (cokernel.π (incoming M d hd)).app q = 0 := by
    subst p
    have e : f = homOfLE (sub_le_self q hd) := Subsingleton.elim _ _
    subst f
    exact NatTrans.congr_app (cokernel.condition (incoming M d hd)) q
  exact H (add_sub_cancel_right p d) _

private theorem kernelStepCompared {U U' X X' Y Y' : ModuleCat k}
    (o : U ⟶ U') (e : U ≅ X) (e' : U' ≅ X') (i : X ⟶ Y) (i' : X' ⟶ Y')
    (f : Y ⟶ X') (j : U ⟶ Y) (j' : U' ⟶ Y') (mi : Mono i')
    (hi : e.hom ≫ i = j) (hi' : e'.hom ≫ i' = j') (hn : o ≫ j' = j ≫ f ≫ i') :
    o ≫ e'.hom = e.hom ≫ i ≫ f := by
  let := mi
  apply (cancel_mono i').mp
  rw [Category.assoc o, hi', hn, ← hi, Category.assoc, Category.assoc, Category.assoc]

private theorem quotientStepCompared {U U' X X' Y Y' : ModuleCat k}
    (o : U ⟶ U') (e : U ≅ X) (e' : U' ≅ X') (i : Y ⟶ X) (i' : Y' ⟶ X')
    (f : X ⟶ Y') (j : Y ⟶ U) (j' : Y' ⟶ U') (ep : Epi j)
    (hi : j ≫ e.hom = i) (hi' : j' ≫ e'.hom = i') (hn : (i ≫ f) ≫ j' = j ≫ o) :
    o ≫ e'.hom = e.hom ≫ f ≫ i' := by
  let := ep
  apply (cancel_epi j).mp
  rw [← Category.assoc j o, ← hn, Category.assoc (i ≫ f), hi', ← hi, Category.assoc, Category.assoc]

private theorem noCastZero (R : boundaryQuiver.Rep k) (a b : BoundaryArrow)
    (h : boundaryQuiver.target a = boundaryQuiver.source b) (hz : boundaryQuiver.zeroPair a b) :
    R.map a ≫ eqToHom (congrArg R.obj h) ≫ R.map b = 0 := R.zero_comp a b h hz

private theorem sourceVanish {U X Y Z V T S : ModuleCat k}
    (o : U ⟶ X) (a : X ⟶ Y) (f : Y ⟶ Z) (b : Z ⟶ V)
    (i : U ⟶ T) (j : T ⟶ S) (g : S ⟶ Y)
    (h : o ≫ a = i ≫ j ≫ g) (hz : g ≫ eqToHom (rfl : Y = Y) ≫ f = 0) :
    o ≫ (a ≫ f ≫ b) = 0 := by
  simp only [eqToHom_refl, Category.id_comp] at hz
  rw [← Category.assoc o, h]
  simp only [Category.assoc, ← Category.assoc g f b, hz, zero_comp, comp_zero]

private theorem targetVanish {U X Y Z V T : ModuleCat k}
    (a : U ⟶ X) (f : X ⟶ Y) (b : Z ≅ Y) (o : Z ⟶ V) (e : V ≅ T)
    {S : ModuleCat k} (g : Y ⟶ S) (j : S ⟶ T)
    (h : o ≫ e.hom = b.hom ≫ g ≫ j) (hz : f ≫ eqToHom (rfl : Y = Y) ≫ g = 0) :
    (a ≫ f ≫ b.inv) ≫ o = 0 := by
  simp only [eqToHom_refl, Category.id_comp] at hz
  apply (cancel_mono e.hom).mp
  rw [zero_comp]
  simp only [Category.assoc, h, Iso.inv_hom_id_assoc]
  rw [← Category.assoc f, hz, zero_comp, comp_zero]

private def upperApp {R : boundaryQuiver.Rep k} (c : BandComparisons R) (p : Grade2) :=
  (c.up p).hom ≫ R.map (p, .upLeft) ≫ (c.left p).inv

private def lowerApp {R : boundaryQuiver.Rep k} (c : BandComparisons R) (p : Grade2) :=
  (c.right p).hom ≫ R.map (p, .rightDown) ≫ (c.down p).inv

private theorem upperSteps {R : boundaryQuiver.Rep k} (h : BandExactness R)
    (c : BandComparisons R) (p : Grade2) :
    ((outgoing (closedY (bandDeath R)) xGrade xGrade_nonneg).app p ≫ upperApp c (p + xGrade) = 0) ∧
    (upperApp c p ≫ (outgoing (birthX (bandBirth R)) yGrade yGrade_nonneg).app p = 0) := by
  let j := (kernel.ι (outgoing (bandDeath R) yGrade yGrade_nonneg)).app p
  let j' := (kernel.ι (outgoing (bandDeath R) yGrade yGrade_nonneg)).app (p + xGrade)
  let i' := R.map (p + xGrade, .upUr)
  have mi : Mono i' := (ModuleCat.mono_iff_injective _).mpr (h.up_inj (p + xGrade))
  have hkn : (outgoing (closedY (bandDeath R)) xGrade xGrade_nonneg).app p ≫ j' =
      j ≫ R.map (p, .urUp) ≫ i' := by
    exact (kernelStep _ _ _ _ _ p).trans (congrArg (fun z => j ≫ z) (bandDeath_x R p))
  have hki := kernelStepCompared _ (c.up p) (c.up (p + xGrade))
    (R.map (p, .upUr)) i' (R.map (p, .urUp)) j j' mi (c.up_ι p) (c.up_ι _) hkn
  constructor
  · exact sourceVanish _ _ _ _ _ _ _ hki (noCastZero R (p, .urUp) (p + xGrade, .upLeft) rfl trivial)
  · let P := cokernel.π (xMap (bandBirth R))
    have ep : Epi (P.app p) := inferInstanceAs (Epi ((cokernel.π (xMap (bandBirth R))).app p))
    have hqn : (R.map (p, .dlLeft) ≫ R.map (p, .leftDl)) ≫ P.app (p + yGrade) =
        P.app p ≫ (outgoing (birthX (bandBirth R)) yGrade yGrade_nonneg).app p :=
      (congrArg (fun z => z ≫ P.app (p + yGrade)) (bandBirth_y R p).symm).trans (quotientStep _ _ _ _ _ p)
    have hqi := quotientStepCompared _ (c.left p) (c.left (p + yGrade))
      (R.map (p, .dlLeft)) (R.map (p + yGrade, .dlLeft)) (R.map (p, .leftDl))
      (P.app p) (P.app (p + yGrade)) ep (c.left_π p) (c.left_π _) hqn
    exact targetVanish _ _ _ _ _ _ _ hqi (noCastZero R (p, .upLeft) (p, .leftDl) rfl trivial)

private theorem lowerSteps {R : boundaryQuiver.Rep k} (h : BandExactness R)
    (c : BandComparisons R) (p : Grade2) :
    ((outgoing (closedX (bandDeath R)) yGrade yGrade_nonneg).app p ≫ lowerApp c (p + yGrade) = 0) ∧
    (lowerApp c p ≫ (outgoing (birthY (bandBirth R)) xGrade xGrade_nonneg).app p = 0) := by
  let j := (kernel.ι (outgoing (bandDeath R) xGrade xGrade_nonneg)).app p
  let j' := (kernel.ι (outgoing (bandDeath R) xGrade xGrade_nonneg)).app (p + yGrade)
  let i' := R.map (p + yGrade, .rightUr)
  have mi : Mono i' := (ModuleCat.mono_iff_injective _).mpr (h.right_inj (p + yGrade))
  have hkn : (outgoing (closedX (bandDeath R)) yGrade yGrade_nonneg).app p ≫ j' =
      j ≫ R.map (p, .urRight) ≫ i' := by
    exact (kernelStep _ _ _ _ _ p).trans (congrArg (fun z => j ≫ z) (bandDeath_y R p))
  have hki := kernelStepCompared _ (c.right p) (c.right (p + yGrade))
    (R.map (p, .rightUr)) i' (R.map (p, .urRight)) j j' mi (c.right_ι p) (c.right_ι _) hkn
  constructor
  · exact sourceVanish _ _ _ _ _ _ _ hki (noCastZero R (p, .urRight) (p + yGrade, .rightDown) rfl trivial)
  · let P := cokernel.π (yMap (bandBirth R))
    have ep : Epi (P.app p) := inferInstanceAs (Epi ((cokernel.π (yMap (bandBirth R))).app p))
    have hqn : (R.map (p, .dlDown) ≫ R.map (p, .downDl)) ≫ P.app (p + xGrade) =
        P.app p ≫ (outgoing (birthY (bandBirth R)) xGrade xGrade_nonneg).app p :=
      (congrArg (fun z => z ≫ P.app (p + xGrade)) (bandBirth_x R p).symm).trans (quotientStep _ _ _ _ _ p)
    have hqi := quotientStepCompared _ (c.down p) (c.down (p + xGrade))
      (R.map (p, .dlDown)) (R.map (p + xGrade, .dlDown)) (R.map (p, .downDl))
      (P.app p) (P.app (p + xGrade)) ep (c.down_π p) (c.down_π _) hqn
    exact targetVanish _ _ _ _ _ _ _ hqi (noCastZero R (p, .rightDown) (p, .downDl) rfl trivial)

private def upperDiagonal {R : boundaryQuiver.Rep k} (h : BandExactness R) (c : BandComparisons R) :
    closedY (bandDeath R) ⟶ birthX (bandBirth R) where
  app := upperApp c
  naturality p q f := by
    apply band_natural_grid (upperApp c) _ _ p q f
    · intro p
      have hz := quotientAxisZero (bandBirth R) xGrade xGrade_nonneg p
      exact ((upperSteps h c p).1).trans ((congrArg (fun z => upperApp c p ≫ z) hz).trans (comp_zero)).symm
    · intro p
      have hz := kernelAxisZero (bandDeath R) yGrade yGrade_nonneg p
      exact ((congrArg (fun z => z ≫ upperApp c (p + yGrade)) hz).trans (zero_comp)).trans
        ((upperSteps h c p).2).symm

private def lowerDiagonal {R : boundaryQuiver.Rep k} (h : BandExactness R) (c : BandComparisons R) :
    closedX (bandDeath R) ⟶ birthY (bandBirth R) where
  app := lowerApp c
  naturality p q f := by
    apply band_natural_grid (lowerApp c) _ _ p q f
    · intro p
      have hz := kernelAxisZero (bandDeath R) xGrade xGrade_nonneg p
      exact ((congrArg (fun z => z ≫ lowerApp c (p + xGrade)) hz).trans (zero_comp)).trans
        ((lowerSteps h c p).2).symm
    · intro p
      have hz := quotientAxisZero (bandBirth R) yGrade yGrade_nonneg p
      exact ((lowerSteps h c p).1).trans ((congrArg (fun z => lowerApp c p ≫ z) hz).trans (comp_zero)).symm

def BandExactness.boundary {R : boundaryQuiver.Rep k} (h : BandExactness R) (hf : R.PFD) : Boundary k where
  birth := bandBirth R
  death := bandDeath R
  birthPFD p := hf (p,.dl)
  deathPFD p := hf (p,.ur)
  birthEphemeral := bandBirth_ephemeral R
  deathEphemeral := bandDeath_ephemeral R
  upperLeft := upperDiagonal h h.comparisons
  lowerRight := lowerDiagonal h h.comparisons

private def bandArrowIsoApp {R : boundaryQuiver.Rep k} (h : BandExactness R) (hf : R.PFD) :
    ∀ v : BoundaryVertex, boundaryObj (h.boundary hf) v ≅ R.obj v
  | (_, .dl) => Iso.refl _
  | (_, .ur) => Iso.refl _
  | (p, .left) => h.comparisons.left p
  | (p, .down) => h.comparisons.down p
  | (p, .up) => h.comparisons.up p
  | (p, .right) => h.comparisons.right p

private theorem bandCancelEpi {U V W V' : ModuleCat k}
    (a : U ⟶ V) (b : V ⟶ W) (g : V ⟶ V') (a' : U ⟶ V') (b' : V' ⟶ W)
    [Epi a] (eq₁ : a ≫ g = a') (eq₂ : a ≫ b = a' ≫ b') : b = g ≫ b' := by
  apply (cancel_epi a).mp
  rw [eq₂, ← Category.assoc, eq₁]

private theorem bandCancelMono {U V W V' : ModuleCat k}
    (a : U ⟶ V) (g : V ⟶ V') (b : V ⟶ W) (a' : U ⟶ V') (b' : V' ⟶ W)
    (mi : Mono b') (eq₁ : g ≫ b' = b) (eq₂ : a ≫ b = a' ≫ b') : a ≫ g = a' := by
  let := mi
  apply (cancel_mono b').mp
  rw [Category.assoc, eq₁, eq₂]

private theorem eraseDiagonalTransport {U V W X : ModuleCat k} (a : U ⟶ V) (b : V ⟶ X)
    (e : W ≅ X) : (a ≫ b ≫ e.inv) ≫ e.hom = a ≫ b := by simp

private theorem bandArrowSquare {R : boundaryQuiver.Rep k} (h : BandExactness R) (hf : R.PFD)
    (a : BoundaryArrow) :
    (boundaryArrows (h.boundary hf)).map a ≫ (bandArrowIsoApp h hf (boundaryTarget a)).hom =
      (bandArrowIsoApp h hf (boundarySource a)).hom ≫ R.map a := by
  let B := h.boundary hf
  let b := boundaryArrows B
  let c := h.comparisons
  obtain ⟨p,e⟩ := a
  cases e
  · change b.map (p,.dlDown) ≫ (c.down p).hom = 𝟙 _ ≫ R.map (p,.dlDown)
    erw [b.dlDown, Category.id_comp]
    exact c.down_π p
  · change b.map (p,.downDl) ≫ 𝟙 _ = (c.down p).hom ≫ R.map (p,.downDl)
    erw [Category.comp_id]
    let P := (cokernel.π (yMap (bandBirth R))).app p
    have he : P ≫ b.map (p,.downDl) = (outgoing (bandBirth R) xGrade xGrade_nonneg).app p :=
      congrArg (fun f => f ≫ b.map (p,.downDl)) (b.dlDown p).symm |>.trans (b.downDl p)
    exact bandCancelEpi P _ _ _ _ (c.down_π p) (he.trans (bandBirth_x R p))
  · change b.map (p,.upUr) ≫ 𝟙 _ = (c.up p).hom ≫ R.map (p,.upUr)
    erw [b.upUr, Category.comp_id]
    exact (c.up_ι p).symm
  · change b.map (p,.urUp) ≫ (c.up (p + xGrade)).hom = 𝟙 _ ≫ R.map (p,.urUp)
    erw [Category.id_comp]
    let i := R.map (p + xGrade,.upUr)
    have mi : Mono i := (ModuleCat.mono_iff_injective _).mpr (h.up_inj (p + xGrade))
    let I := (kernel.ι (outgoing (bandDeath R) yGrade yGrade_nonneg)).app (p + xGrade)
    have he : b.map (p,.urUp) ≫ I = (outgoing (bandDeath R) xGrade xGrade_nonneg).app p :=
      congrArg (fun f => b.map (p,.urUp) ≫ f) (b.upUr (p + xGrade)).symm |>.trans (b.urUp p)
    exact bandCancelMono _ _ I _ i mi (c.up_ι _) (he.trans (bandDeath_x R p))
  · change b.map (p,.dlLeft) ≫ (c.left p).hom = 𝟙 _ ≫ R.map (p,.dlLeft)
    erw [b.dlLeft, Category.id_comp]
    exact c.left_π p
  · change b.map (p,.leftDl) ≫ 𝟙 _ = (c.left p).hom ≫ R.map (p,.leftDl)
    erw [Category.comp_id]
    let P := (cokernel.π (xMap (bandBirth R))).app p
    have he : P ≫ b.map (p,.leftDl) = (outgoing (bandBirth R) yGrade yGrade_nonneg).app p :=
      congrArg (fun f => f ≫ b.map (p,.leftDl)) (b.dlLeft p).symm |>.trans (b.leftDl p)
    exact bandCancelEpi P _ _ _ _ (c.left_π p) (he.trans (bandBirth_y R p))
  · change b.map (p,.rightUr) ≫ 𝟙 _ = (c.right p).hom ≫ R.map (p,.rightUr)
    erw [b.rightUr, Category.comp_id]
    exact (c.right_ι p).symm
  · change b.map (p,.urRight) ≫ (c.right (p + yGrade)).hom = 𝟙 _ ≫ R.map (p,.urRight)
    erw [Category.id_comp]
    let i := R.map (p + yGrade,.rightUr)
    have mi : Mono i := (ModuleCat.mono_iff_injective _).mpr (h.right_inj (p + yGrade))
    let I := (kernel.ι (outgoing (bandDeath R) xGrade xGrade_nonneg)).app (p + yGrade)
    have he : b.map (p,.urRight) ≫ I = (outgoing (bandDeath R) yGrade yGrade_nonneg).app p :=
      congrArg (fun f => b.map (p,.urRight) ≫ f) (b.rightUr (p + yGrade)).symm |>.trans (b.urRight p)
    exact bandCancelMono _ _ I _ i mi (c.right_ι _) (he.trans (bandDeath_y R p))
  · change b.map (p,.upLeft) ≫ (c.left p).hom = (c.up p).hom ≫ R.map (p,.upLeft)
    erw [b.upLeft]
    change ((c.up p).hom ≫ R.map (p,.upLeft) ≫ (c.left p).inv) ≫ (c.left p).hom = _
    exact eraseDiagonalTransport _ _ _
  · change b.map (p,.rightDown) ≫ (c.down p).hom = (c.right p).hom ≫ R.map (p,.rightDown)
    erw [b.rightDown]
    change ((c.right p).hom ≫ R.map (p,.rightDown) ≫ (c.down p).inv) ≫ (c.down p).hom = _
    exact eraseDiagonalTransport _ _ _

private theorem zeroOfSquares {U V W X Y Z : ModuleCat k} {a : U ⟶ V} {b : V ⟶ W}
    {a' : X ⟶ Y} {b' : Y ⟶ Z} {u : U ⟶ X} {v : V ⟶ Y} (w : W ≅ Z)
    (ha : a ≫ v = u ≫ a') (hb : b ≫ w.hom = v ≫ b')
    (hz : a' ≫ eqToHom (rfl : Y = Y) ≫ b' = 0) : a ≫ b = 0 := by
  simp only [eqToHom_refl, Category.id_comp] at hz
  apply (cancel_mono w.hom).mp
  rw [zero_comp, band_square_comp ha hb, hz, comp_zero]

theorem BandExactness.admissible {R : boundaryQuiver.Rep k} (h : BandExactness R) (hf : R.PFD) :
    (h.boundary hf).Admissible := by
  let B := h.boundary hf
  let b := boundaryArrows B
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p
    change b.map (p,.urUp) ≫ B.upperLeft.app (p + xGrade) = 0
    rw [← b.upLeft]
    exact zeroOfSquares (bandArrowIsoApp h hf (boundaryTarget (p+xGrade,.upLeft)))
      (bandArrowSquare h hf (p,.urUp)) (bandArrowSquare h hf (p+xGrade,.upLeft))
      (noCastZero R (p,.urUp) (p+xGrade,.upLeft) rfl trivial)
  · intro p
    change b.map (p,.urRight) ≫ B.lowerRight.app (p + yGrade) = 0
    rw [← b.rightDown]
    exact zeroOfSquares (bandArrowIsoApp h hf (boundaryTarget (p+yGrade,.rightDown)))
      (bandArrowSquare h hf (p,.urRight)) (bandArrowSquare h hf (p+yGrade,.rightDown))
      (noCastZero R (p,.urRight) (p+yGrade,.rightDown) rfl trivial)
  · intro p
    change B.upperLeft.app p ≫ b.map (p,.leftDl) = 0
    rw [← b.upLeft]
    exact zeroOfSquares (bandArrowIsoApp h hf (boundaryTarget (p,.leftDl)))
      (bandArrowSquare h hf (p,.upLeft)) (bandArrowSquare h hf (p,.leftDl))
      (noCastZero R (p,.upLeft) (p,.leftDl) rfl trivial)
  · intro p
    change B.lowerRight.app p ≫ b.map (p,.downDl) = 0
    rw [← b.rightDown]
    exact zeroOfSquares (bandArrowIsoApp h hf (boundaryTarget (p,.downDl)))
      (bandArrowSquare h hf (p,.rightDown)) (bandArrowSquare h hf (p,.downDl))
      (noCastZero R (p,.rightDown) (p,.downDl) rfl trivial)

def BandExactness.boundaryIso {R : boundaryQuiver.Rep k} (h : BandExactness R) (hf : R.PFD) :
    BoundQuiver.Iso (boundaryRepresentation (h.boundary hf) (h.admissible hf)) R where
  app v := (bandArrowIsoApp h hf v).hom
  comm a := bandArrowSquare h hf a
  isIso v := (bandArrowIsoApp h hf v).isIso_hom

end P2505_13412

namespace P2505_13412

open BoundQuiver

variable {k : Type} [Field k]

private theorem bandGradeSupport (W : CycleWord boundaryQuiver) (A : LaurentSpace k)
    (c : BoundaryCorner) : {p : Grade2 | ¬ IsZero ((W.rep A).obj (p,c))}.Finite := by
  apply (Set.finite_range (fun i : Fin W.length => (W.vertex i).1)).subset
  intro p hp
  by_contra hn
  apply hp
  apply ModuleCat.isZero_iff_subsingleton.mpr
  change Subsingleton ((W.occurrences A).Fiber (p,c) →₀ A.space)
  constructor
  intro x y
  apply Finsupp.ext
  intro i
  exact (hn ⟨i.val, congrArg Prod.fst i.property⟩).elim

theorem bandBirthFinite (W : CycleWord boundaryQuiver) (A : LaurentSpace k) :
    FiniteRep (bandBirth (W.rep A)) :=
  ⟨fun p => actualBandPFD W A (p,.dl), bandGradeSupport W A .dl⟩

theorem bandDeathFinite (W : CycleWord boundaryQuiver) (A : LaurentSpace k) :
    FiniteRep (bandDeath (W.rep A)) :=
  ⟨fun p => actualBandPFD W A (p,.ur), bandGradeSupport W A .ur⟩

theorem cycleBandRealizable (W : CycleWord boundaryQuiver) (A : LaurentSpace k) :
    ∃ (B : Boundary k) (hB : B.Admissible), Nonempty (BoundQuiver.Iso (boundaryRepresentation B hB) (W.rep A)) := by
  let h := actualBandExactness W A
  let hf := actualBandPFD W A
  exact ⟨h.boundary hf, h.admissible hf, ⟨h.boundaryIso hf⟩⟩

end P2505_13412

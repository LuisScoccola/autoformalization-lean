import P2208_00300.SizeBounds

open CategoryTheory CategoryTheory.Limits P2112_11901
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2208_00300

variable {k : Type} [Field k]

def planar (x y : ℝ) : Grade 2 := fun i => if i = 0 then x else y

def ascendingAntichain {m : ℕ} (a : Fin m → Grade 2) : Prop :=
  StrictMono (fun i => a i 0) ∧ StrictAnti (fun i => a i 1)

noncomputable def joinGrade {n : ℕ} (a b : Grade n) : Grade n := fun i => max (a i) (b i)

def generatedPlanarUpset {m : ℕ} (g : Fin m → Grade 2) : PM 2 k :=
  (upsetSupport {x | ∃ i, g i ≤ x} (fun _ _ hab ⟨i, hi⟩ => ⟨i, hi.trans hab⟩)).module k

def antichainBandSupport {m ℓ : ℕ} (g : Fin m → Grade 2) (c : Fin ℓ → Grade 2) : ConvexSupport (Grade 2) :=
  ⟨{x | (∃ i, g i ≤ x) ∧ ∃ j, ∀ d, x d < c j d}, by
    rintro a b d ⟨⟨i, hi⟩, _⟩ ⟨_, j, hj⟩ hab hbd
    exact ⟨⟨i, hi.trans hab⟩, j, fun p => (hbd p).trans_lt (hj p)⟩⟩

def antichainBand {m ℓ : ℕ} (g : Fin m → Grade 2) (c : Fin ℓ → Grade 2) : PM 2 k :=
  (antichainBandSupport g c).module k

open P2410_22242 in
set_option backward.isDefEq.respectTransparency false in
private theorem edge_map_apply {I J : Type} (g : I → Grade 2) (a b : J → I)
    (x : Grade 2) (w : (free k J (fun j => joinGrade (g (a j)) (g (b j)))).obj x)
    (hA : ∀ j i, (Finsupp.single (a j) (1 : k) - Finsupp.single (b j) 1 : I →₀ k) i ≠ 0 →
      g i ≤ joinGrade (g (a j)) (g (b j))) :
    Subtype.val ((freeMap g (fun j => joinGrade (g (a j)) (g (b j)))
      (fun j => Finsupp.single (a j) (1 : k) - Finsupp.single (b j) 1) hA).app x w) =
      (Finsupp.lmapDomain k k a - Finsupp.lmapDomain k k b) w.val := by
  let e (j : J) := joinGrade (g (a j)) (g (b j))
  let A (j : J) := Finsupp.single (a j) (1 : k) - Finsupp.single (b j) 1
  let D := freeMap g e A hA
  let L := Finsupp.lmapDomain k k a - Finsupp.lmapDomain k k b
  change ((D.app x).hom w).val = L w.val
  obtain ⟨v, hv⟩ := w
  have hv' (i : J) (hi : v i ≠ 0) : e i ≤ x := hv (Finsupp.mem_support_iff.mpr hi)
  have hmap (j : J) (hj : e j ≤ x) :
      ((D.app x).hom (((free k J e).map (homOfLE hj)).hom (gen J e j))).val = A j := by
    rw [app_map_gen, show (D.app (e j)).hom (gen J e j) = ⟨A j, freeMap_mem g e A hA j⟩ from
      freeDesc_gen _ _ _ j]
    rfl
  have hL (j : J) : L (Finsupp.single j 1) = A j := by
    simp [L, A, Finsupp.lmapDomain_apply]
  conv_lhs => rw [free_elt_eq_sum e x v hv' hv, map_sum]
  simp only [map_smul]
  let T : (free k I g).obj x →ₗ[k] (I →₀ k) := (Finsupp.supported k k {i | g i ≤ x}).subtype
  change T (∑ j : v.support, v j • (D.app x).hom (((free k J e).map
    (homOfLE (hv' j (Finsupp.mem_support_iff.mp j.2)))).hom (gen J e j))) = L v
  rw [map_sum]
  calc
    _ = ∑ j : v.support, v j • A j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul]
      exact congrArg (fun w : I →₀ k => v j • w) (hmap j (hv' j (Finsupp.mem_support_iff.mp j.2)))
    _ = ∑ j : v.support, L (Finsupp.single j (v j)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← hL, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    _ = L v := by
      rw [← map_sum, Finset.sum_coe_sort v.support (fun j => Finsupp.single j (v j))]
      exact congrArg L (Finsupp.sum_single v)

open P2410_22242 in
private theorem edge_map_column {I J : Type} (g : I → Grade 2) (a b : J → I)
    (j : J) (i : I) (hi : (Finsupp.single (a j) (1 : k) - Finsupp.single (b j) 1 : I →₀ k) i ≠ 0) :
    g i ≤ joinGrade (g (a j)) (g (b j)) := by
  by_cases hl : a j = i
  · subst i
    exact fun d => le_max_left _ _
  by_cases hr : b j = i
  · subst i
    exact fun d => le_max_right _ _
  exact False.elim (hi (by simp [hl, hr]))

private theorem consecutive_map_injective {m : ℕ} (_hm : 1 ≤ m)
    (a b : Fin (m - 1) → Fin m)
    (ha : ∀ i, (a i).val = i.val) (hb : ∀ i, (b i).val = i.val + 1) :
    Function.Injective (Finsupp.lmapDomain k k a - Finsupp.lmapDomain k k b) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  by_contra hwne
  have hs : w.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => hwne (Finsupp.support_eq_empty.mp h))
  let j := w.support.min' hs
  have hj := w.support.min'_mem hs
  have hinj : Function.Injective a := fun i j h => Fin.ext ((ha i).symm.trans ((congrArg Fin.val h).trans (ha j)))
  have h₀ := DFunLike.congr_fun hw (a j)
  change (Finsupp.mapDomain a w (a j) - Finsupp.mapDomain b w (a j)) = 0 at h₀
  rw [Finsupp.mapDomain_apply_of_injective hinj] at h₀
  have hright : Finsupp.mapDomain b w (a j) = 0 := by
    apply Finsupp.mapDomain_of_notMem_image_support
    rintro ⟨i, hi, hij⟩
    have hle := w.support.min'_le _ hi
    have heq := congrArg Fin.val hij
    rw [hb, ha] at heq
    change j.val ≤ i.val at hle
    omega
  rw [hright, sub_zero] at h₀
  exact (Finsupp.mem_support_iff.mp hj) h₀

private theorem consecutive_complement_map_kernel {m : ℕ} (D : Fin (m + 1) → Prop)
    (hD : ∀ i j l, i ≤ j → j ≤ l → D i → D l → D j) (w : Fin m →₀ k)
    (hw : ∀ i, D i.castSucc → D i.succ → w i = 0)
    (hd : ∀ i, ¬ D i →
      Finsupp.mapDomain Fin.castSucc w i - Finsupp.mapDomain Fin.succ w i = 0) : w = 0 := by
  by_contra hne
  have hs : w.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => hne (Finsupp.support_eq_empty.mp h))
  let l := w.support.min' hs
  let r := w.support.max' hs
  have hl := w.support.min'_mem hs
  have hr := w.support.max'_mem hs
  have hlr := w.support.le_max' l hl
  by_cases hDl : D l.castSucc
  · have hDr : ¬ D r.succ := by
      intro hd'
      have hl' : D l.succ := hD l.castSucc l.succ r.succ Fin.castSucc_lt_succ.le (Fin.succ_le_succ_iff.mpr hlr) hDl hd'
      exact (Finsupp.mem_support_iff.mp hl) (hw l hDl hl')
    have he := hd r.succ hDr
    rw [Finsupp.mapDomain_apply_of_injective (Fin.succ_injective _)] at he
    have hz : Finsupp.mapDomain Fin.castSucc w r.succ = 0 := by
      apply Finsupp.mapDomain_of_notMem_image_support
      rintro ⟨i, hi, hij⟩
      have hle := w.support.le_max' i hi
      have heq := congrArg Fin.val hij
      change i.val ≤ r.val at hle
      change i.val = r.val + 1 at heq
      omega
    rw [hz, zero_sub, neg_eq_zero] at he
    exact (Finsupp.mem_support_iff.mp hr) he
  · have he := hd l.castSucc hDl
    rw [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective _)] at he
    have hz : Finsupp.mapDomain Fin.succ w l.castSucc = 0 := by
      apply Finsupp.mapDomain_of_notMem_image_support
      rintro ⟨i, hi, hij⟩
      have hle := w.support.min'_le i hi
      have heq := congrArg Fin.val hij
      change l.val ≤ i.val at hle
      change i.val + 1 = l.val at heq
      omega
    rw [hz, sub_zero] at he
    exact (Finsupp.mem_support_iff.mp hl) he

private theorem between_births {m : ℕ} {g : Fin m → Grade 2} (hg : ascendingAntichain g)
    {x : Grade 2} {i j l : Fin m} (hij : i ≤ j) (hjl : j ≤ l) (hi : g i ≤ x) (hl : g l ≤ x) :
    g j ≤ x := by
  intro d
  fin_cases d
  · exact (hg.1.monotone hjl).trans (hl 0)
  · exact (hg.2.antitone hij).trans (hi 1)

private theorem incomparable_births {m : ℕ} {g : Fin m → Grade 2} (hg : ascendingAntichain g)
    {i j : Fin m} (h : g i ≤ g j) : i = j := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact False.elim ((not_le_of_gt (hg.2 hlt)) (h 1))
  · exact heq
  · exact False.elim ((not_le_of_gt (hg.1 hgt)) (h 0))

open P2410_22242 in
set_option backward.isDefEq.respectTransparency false in
private theorem consecutive_pair_in_range {m : ℕ} (g : Fin m → Grade 2) (hg : ascendingAntichain g)
    (a b : Fin (m - 1) → Fin m) (ha : ∀ i, (a i).val = i.val) (hb : ∀ i, (b i).val = i.val + 1)
    (x : Grade 2) (i j : Fin m) (hi : g i ≤ x) (hj : g j ≤ x) :
    let e (t : Fin (m - 1)) := joinGrade (g (a t)) (g (b t))
    let D := freeMap g e (fun t => Finsupp.single (a t) (1 : k) - Finsupp.single (b t) 1)
      (edge_map_column g a b)
    let V (p : Fin m) (hp : g p ≤ x) := ((free k (Fin m) g).map (homOfLE hp)).hom (gen _ g p)
    V i hi - V j hj ∈ LinearMap.range (D.app x).hom := by
  let e (t : Fin (m - 1)) := joinGrade (g (a t)) (g (b t))
  let D := freeMap g e (fun t => Finsupp.single (a t) (1 : k) - Finsupp.single (b t) 1)
    (edge_map_column g a b)
  let V (p : Fin m) (hp : g p ≤ x) := ((free k (Fin m) g).map (homOfLE hp)).hom (gen _ g p)
  change V i hi - V j hj ∈ LinearMap.range (D.app x).hom
  have hstep (t : Fin (m - 1)) (hl : g (a t) ≤ x) (hr : g (b t) ≤ x) :
      V (a t) hl - V (b t) hr ∈ LinearMap.range (D.app x).hom := by
    have ht : e t ≤ x := fun d => max_le (hl d) (hr d)
    refine ⟨((free k (Fin (m - 1)) e).map (homOfLE ht)).hom (gen _ e t), ?_⟩
    apply Subtype.ext
    rw [app_map_gen, show (D.app (e t)).hom (gen _ e t) =
        ⟨Finsupp.single (a t) (1 : k) - Finsupp.single (b t) 1,
          freeMap_mem g e _ (edge_map_column g a b) t⟩ from freeDesc_gen _ _ _ t]
    rfl
  have hforward (p q : Fin m) (hp : g p ≤ x) (hq : g q ≤ x) (hpq : p ≤ q) :
      V p hp - V q hq ∈ LinearMap.range (D.app x).hom := by
    generalize hN : q.val - p.val = N
    induction N generalizing q with
    | zero =>
      have h : p = q := Fin.ext (by have := Fin.le_iff_val_le_val.mp hpq; omega)
      subst q
      rw [sub_self]
      exact Submodule.zero_mem _
    | succ N ih =>
      let t : Fin (m - 1) := ⟨q.val - 1, by have := q.isLt; omega⟩
      have hbq : b t = q := Fin.ext (by rw [hb]; change q.val - 1 + 1 = q.val; omega)
      have hap : p ≤ a t := Fin.le_iff_val_le_val.mpr (by rw [ha]; change p.val ≤ q.val - 1; omega)
      have haq : a t ≤ q := Fin.le_iff_val_le_val.mpr (by rw [ha]; change q.val - 1 ≤ q.val; omega)
      have hact : g (a t) ≤ x := between_births hg hap haq hp hq
      have h₁ := ih (a t) hact hap (by rw [ha]; change q.val - 1 - p.val = N; omega)
      have h₂ := hstep t hact (hbq.symm ▸ hq)
      have hV : ∀ (u v : Fin m) (hu : g u ≤ x) (hv : g v ≤ x), u = v → V u hu = V v hv := by
        intro u v hu hv huv
        subst v
        rfl
      rw [hV _ _ _ _ hbq] at h₂
      simpa only [sub_add_sub_cancel] using Submodule.add_mem _ h₁ h₂
  rcases le_total i j with hij | hji
  · exact hforward i j hi hj hij
  · rw [← neg_sub]
    exact Submodule.neg_mem _ (hforward j i hj hi hji)

open P2410_22242 in
set_option backward.isDefEq.respectTransparency false in
private theorem support_free_augmentation {I : Type} (U : ConvexSupport (Grade 2)) (g : I → Grade 2)
    (hg : ∀ i, g i ∈ U.set) (hU : ∀ x ∈ U.set, ∃ i, g i ≤ x) :
    ∃ ε : free k I g ⟶ U.module k, IsSurj ε ∧
      ∀ (x : Grade 2) (i : I) (hi : g i ≤ x),
        (((ε.app x).hom (((free k I g).map (homOfLE hi)).hom (gen I g i))).val : k) =
          if x ∈ U.set then 1 else 0 := by
  let z (i : I) : U.value k (g i) := ⟨1, by simp [ConvexSupport.value, hg i]⟩
  let ε := freeDesc (U.module k) g z
  have hgen (x : Grade 2) (i : I) (hi : g i ≤ x) :
      (((ε.app x).hom (((free k I g).map (homOfLE hi)).hom (gen I g i))).val : k) =
        if x ∈ U.set then 1 else 0 := by
    rw [app_map_gen]
    erw [freeDesc_gen]
    change ((U.map (homOfLE hi)).hom (z i)).val = _
    by_cases hx : x ∈ U.set <;> simp [ConvexSupport.map, hx, z]
  refine ⟨ε, ?_, hgen⟩
  intro x y
  by_cases hx : x ∈ U.set
  · obtain ⟨i, hi⟩ := hU x hx
    refine ⟨y.val • ((free k I g).map (homOfLE hi)).hom (gen I g i), ?_⟩
    apply Subtype.ext
    rw [map_smul]
    change y.val * ((ε.app x).hom (((free k I g).map (homOfLE hi)).hom (gen I g i))).val = y.val
    rw [hgen, ite_eq_left hx, mul_one]
  · have hy := y.property
    simp only [ConvexSupport.value, ite_eq_right hx, Submodule.mem_bot] at hy
    exact ⟨0, Subtype.ext (by change (0 : k) = y.val; exact hy.symm)⟩

open P2410_22242 in
set_option backward.isDefEq.respectTransparency false in
private theorem generated_upset_presentation {m : ℕ} (hm : 1 ≤ m) (g : Fin m → Grade 2)
    (hg : ascendingAntichain g) :
    let e (i : Fin (m - 1)) := joinGrade (g ⟨i.val, by have := i.isLt; omega⟩)
      (g ⟨i.val + 1, by have := i.isLt; omega⟩)
    ∃ (ε : free k (Fin m) g ⟶ generatedPlanarUpset (k := k) g)
      (D : free k (Fin (m - 1)) e ⟶ free k (Fin m) g),
      IsSurj ε ∧ IsInj D ∧ ExactAt D ε ∧ ∀ i, Function.Injective (ε.app (g i)).hom := by
  let a (i : Fin (m - 1)) : Fin m := ⟨i.val, by have := i.isLt; omega⟩
  let b (i : Fin (m - 1)) : Fin m := ⟨i.val + 1, by have := i.isLt; omega⟩
  let e (i : Fin (m - 1)) := joinGrade (g (a i)) (g (b i))
  let U : ConvexSupport (Grade 2) := upsetSupport {x | ∃ i, g i ≤ x}
    (fun _ _ hab ⟨i, hi⟩ => ⟨i, hi.trans hab⟩)
  have hU (x : Grade 2) : x ∈ U.set ↔ ∃ i, g i ≤ x := Iff.rfl
  obtain ⟨ε, hε, hgen⟩ := support_free_augmentation (k := k) U g
    (fun i => (hU _).mpr ⟨i, le_rfl⟩) (fun x => (hU x).mp)
  let D := freeMap g e (fun j => Finsupp.single (a j) (1 : k) - Finsupp.single (b j) 1)
    (edge_map_column g a b)
  have hinj : IsInj D := by
    intro x
    rw [injective_iff_map_eq_zero]
    intro w hw
    apply Subtype.ext
    apply consecutive_map_injective (k := k) hm a b (fun _ => rfl) (fun _ => rfl)
    rw [← edge_map_apply g a b x w (edge_map_column g a b), show (D.app x).hom w = 0 from hw]
    change (0 : Fin m →₀ k) = (Finsupp.lmapDomain k k a - Finsupp.lmapDomain k k b) 0
    rw [map_zero]
  have hD : ExactAt D ε := by
    intro x
    let V (i : Fin m) (hi : g i ≤ x) := ((free k (Fin m) g).map (homOfLE hi)).hom (gen _ g i)
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      apply mem_of_gens D (fun x => LinearMap.ker (ε.app x).hom) _ x w
      intro t y ht
      have hl : g (a t) ≤ y := fun d => (le_max_left _ _).trans (ht d)
      have hr : g (b t) ≤ y := fun d => (le_max_right _ _).trans (ht d)
      have hcol : ((free k (Fin m) g).map (homOfLE ht)).hom ((D.app (e t)).hom (gen _ e t)) =
          ((free k (Fin m) g).map (homOfLE hl)).hom (gen _ g (a t)) -
          ((free k (Fin m) g).map (homOfLE hr)).hom (gen _ g (b t)) := by
        apply Subtype.ext
        rw [show (D.app (e t)).hom (gen _ e t) = ⟨_, freeMap_mem g e _ (edge_map_column g a b) t⟩ from
          freeDesc_gen _ _ _ t]
        rfl
      rw [hcol, LinearMap.mem_ker, map_sub]
      apply Subtype.ext
      change ((ε.app y).hom (((free k (Fin m) g).map (homOfLE hl)).hom (gen _ g (a t)))).val -
        ((ε.app y).hom (((free k (Fin m) g).map (homOfLE hr)).hom (gen _ g (b t)))).val = (0 : k)
      rw [hgen, hgen, sub_self]
    · intro w hw
      obtain ⟨v, hv⟩ := w
      let ha (i : Fin m) (hi : v i ≠ 0) : g i ≤ x := hv (Finsupp.mem_support_iff.mpr hi)
      by_cases hx : x ∈ U.set
      · obtain ⟨i, hi⟩ := (hU x).mp hx
        have hs : (∑ j : v.support, v j) = 0 := by
          change (ε.app x).hom (⟨v, hv⟩ : (free k (Fin m) g).obj x) = 0 at hw
          let T : (U.module k).obj x →ₗ[k] k := (U.value k x).subtype
          have hT (z : (U.module k).obj x) : T z = z.val := rfl
          have h := congrArg (T.comp (ε.app x).hom) (free_elt_eq_sum g x v ha hv)
          rw [map_sum] at h
          have hz : (T.comp (ε.app x).hom) (⟨v, hv⟩ : (free k (Fin m) g).obj x) = 0 := by
            change T ((ε.app x).hom ⟨v, hv⟩) = 0
            rw [hw, map_zero]
          rw [hz] at h
          simpa only [map_smul, LinearMap.comp_apply, hT, hgen, ite_eq_left hx, smul_eq_mul,
            mul_one] using h.symm
        rw [free_elt_eq_sum g x v ha hv]
        change (∑ j : v.support, v j • V j (ha j (Finsupp.mem_support_iff.mp j.2))) ∈ _
        have hh : (∑ j : v.support, v j • (V j (ha j (Finsupp.mem_support_iff.mp j.2)) - V i hi)) ∈
            LinearMap.range (D.app x).hom := by
          apply Submodule.sum_mem
          intro j _
          exact Submodule.smul_mem _ _ (consecutive_pair_in_range g hg a b (fun _ => rfl)
            (fun _ => rfl) x j i (ha j (Finsupp.mem_support_iff.mp j.2)) hi)
        rwa [Finset.sum_congr rfl (fun _ _ => smul_sub _ _ _), Finset.sum_sub_distrib,
          ← Finset.sum_smul, hs, zero_smul, sub_zero] at hh
      · rw [free_elt_eq_sum g x v ha hv]
        exact Submodule.sum_mem _ fun j _ => False.elim (hx ((hU x).mpr
          ⟨j, ha j (Finsupp.mem_support_iff.mp j.2)⟩))
  refine ⟨ε, D, hε, hinj, hD, fun i => ?_⟩
  rw [injective_iff_map_eq_zero]
  intro w hw
  obtain ⟨v, hv⟩ := w
  let ha (j : Fin m) (hj : v j ≠ 0) : g j ≤ g i := hv (Finsupp.mem_support_iff.mpr hj)
  have hsupport (j : v.support) : (j : Fin m) = i :=
    incomparable_births hg (ha j (Finsupp.mem_support_iff.mp j.2))
  apply Subtype.ext
  change v = 0
  by_contra hne
  have hi : i ∈ v.support := by
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr (fun h => hne (Finsupp.support_eq_empty.mp h))
    have heq : j = i := hsupport ⟨j, hj⟩
    exact heq ▸ hj
  have hs : v.support = {i} := by
    ext j
    exact ⟨fun hj => Finset.mem_singleton.mpr (hsupport ⟨j, hj⟩),
      fun hj => (Finset.mem_singleton.mp hj).symm ▸ hi⟩
  have hv' : v = Finsupp.single i (v i) := by
    ext j
    by_cases hji : j = i
    · subst j; simp
    · have hj : j ∉ v.support := by simp [hs, hji]
      simp [Finsupp.notMem_support_iff.mp hj, Ne.symm hji]
  have hw' : (⟨v, hv⟩ : (free k (Fin m) g).obj (g i)) = v i • gen (Fin m) g i := by
    apply Subtype.ext
    change v = v i • Finsupp.single i 1
    simpa [Finsupp.smul_single] using hv'
  rw [hw', map_smul] at hw
  have he : ((ε.app (g i)).hom (gen _ g i)).val = (1 : k) := by
    simpa [homOfLE_refl, Functor.map_id, (hU _).mpr ⟨i, le_rfl⟩] using hgen (g i) i le_rfl
  have hz := congrArg Subtype.val hw
  change v i * ((ε.app (g i)).hom (gen _ g i)).val = (0 : k) at hz
  erw [he, mul_one] at hz
  exact (Finsupp.mem_support_iff.mp hi) hz

open P2410_22242 in
private theorem planar_free_card_le_of_split {I J : Type} [Finite I] [Finite J]
    {g : I → Grade 2} {h : J → Grade 2} (φ : free k I g ⟶ free k J h)
    (ψ : free k J h ⟶ free k I g) (hs : φ ≫ ψ = 𝟙 _) : Nat.card I ≤ Nat.card J := by
  letI := Fintype.ofFinite I
  letI := Fintype.ofFinite J
  let r : Grade 2 := fun d => Finset.univ.sup' (Finset.univ_nonempty (α := Option I))
    (fun i => i.elim 0 (fun j => g j d))
  have hr (i : I) : g i ≤ r := fun d =>
    Finset.le_sup' (fun j : Option I => j.elim 0 (fun j => g j d)) (Finset.mem_univ (some i))
  let A : (I →₀ k) →ₗ[k] (free k I g).obj r := LinearMap.codRestrict _ LinearMap.id
    (fun _ _ _ => hr _)
  let B : (free k J h).obj r →ₗ[k] (J →₀ k) := (Finsupp.supported k k {i | h i ≤ r}).subtype
  have hinj : Function.Injective (B.comp ((φ.app r).hom.comp A)) := by
    intro v w hvw
    have hx : (φ.app r).hom (A v) = (φ.app r).hom (A w) := Subtype.ext hvw
    have h₁ := comp_eq_apply hs r (A v)
    have h₂ := comp_eq_apply hs r (A w)
    rw [hx] at h₁
    exact congrArg Subtype.val (h₁.symm.trans h₂)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa only [Module.finrank_finsupp_self, Nat.card_eq_fintype_card] using hle

open P2410_22242 in
private theorem planar_cover_of_injective_at_birth {I : Type} [Finite I]
    {X : PM 2 k} {g : I → Grade 2} (f : free k I g ⟶ X) {N : ∀ r, Submodule k (X.obj r)}
    (hf : Covers f N) (hi : ∀ i, Function.Injective (f.app (g i)).hom) : IsMinCover f N := by
  refine ⟨inferInstance, hf, fun J hJ h f' hf' => ?_⟩
  letI : Finite J := hJ
  obtain ⟨a, ha⟩ := lift_through_cover hf' f (fun r x => hf r ▸ LinearMap.mem_range_self _ x)
  obtain ⟨b, hb⟩ := lift_through_cover hf f' (fun r x => hf' r ▸ LinearMap.mem_range_self _ x)
  refine planar_free_card_le_of_split a b (free_hom_ext _ _ (fun i => hi i ?_))
  change (f.app (g i)).hom ((b.app (g i)).hom ((a.app (g i)).hom (gen I g i))) =
    (f.app (g i)).hom (gen I g i)
  rw [comp_eq_apply hb, comp_eq_apply ha]

open P2410_22242 in
private theorem planar_short_resolution {M : PM 2 k} {I J : Type} [Fintype I] [Fintype J]
    {g : I → Grade 2} {e : J → Grade 2} (ε : free k I g ⟶ M) (D : free k J e ⟶ free k I g)
    (hε : IsSurj ε) (hD : ExactAt D ε) (hmono : IsInj D)
    (hbirth : ∀ i, Function.Injective (ε.app (g i)).hom) :
    ∃ (R : Resolution M) (hR : FreeLengthAtMost R 1), MinimalResolution R ∧
      layerBarcode R 0 (hR.1 0 |>.1 0 le_rfl) = barcode g ∧
      layerBarcode R 1 (hR.1 1 |>.1 1 le_rfl) = barcode e := by
  let A : ℕ → Type := fun | 0 => I | 1 => J | _ + 2 => Empty
  let G : ∀ i, A i → Grade 2 := fun | 0 => g | 1 => e | _ + 2 => Empty.elim
  let R : Resolution M := ⟨A, G, ε, fun | 0 => D | _ + 1 => 0⟩
  have hfin : ∀ i, Finite (R.I i) := by
    rintro (_ | _ | i)
    · exact inferInstanceAs (Finite I)
    · exact inferInstanceAs (Finite J)
    · exact inferInstanceAs (Finite Empty)
  have htail : ∀ i, 1 < i → IsEmpty (R.I i) := by
    rintro (_ | _ | i) hi
    · omega
    · omega
    · exact inferInstanceAs (IsEmpty Empty)
  have hmin : MinimalResolution R := by
    intro i
    refine ⟨fun j _ => hfin j, planar_cover_of_injective_at_birth ε
      (fun r => LinearMap.range_eq_top.mpr (hε r)) hbirth, ?_⟩
    rintro (_ | j) hji
    · exact planar_cover_of_injective_at_birth D hD (fun j => hmono (e j))
    · have hzero (r : Grade 2) : R.kerAt (j + 1) r = ⊥ := by
        rw [Resolution.kerAt, LinearMap.ker_eq_bot]
        cases j with
        | zero => exact hmono r
        | succ j =>
          haveI : IsEmpty (R.I (j + 2)) := htail _ (by omega)
          haveI : Subsingleton (R.I (j + 2) →₀ k) := inferInstance
          exact fun _ _ _ => Subtype.ext (Subsingleton.elim _ _)
      have hcov : Covers (R.d (j + 1)) (R.kerAt (j + 1)) := by
        intro r
        rw [hzero]
        change LinearMap.range ((0 : free k (R.I (j + 2)) (R.g (j + 2)) ⟶
          free k (R.I (j + 1)) (R.g (j + 1))).app r).hom = ⊥
        simp
      haveI : Finite (R.I (j + 2)) := hfin _
      exact planar_cover_of_injective_at_birth _ hcov (fun i => (htail _ (by omega)).false i |>.elim)
  have hlen : FreeLengthAtMost R 1 := ⟨fun i => isRes_of_isMinRes (hmin i), htail⟩
  refine ⟨R, hlen, hmin, ?_, ?_⟩
  · change @barcode 2 I (Fintype.ofFinite I) g = barcode g
    congr
    exact Subsingleton.elim _ _
  · change @barcode 2 J (Fintype.ofFinite J) e = barcode e
    congr
    exact Subsingleton.elim _ _

/-- Lemma 5.25, p. 23. The minimal ordinary presentation of a two-parameter upset
uses the minimal births and the joins of consecutive births. -/
theorem lemma5_25 {m : ℕ} (hm : 1 ≤ m) (g : Fin m → Grade 2) (hg : ascendingAntichain g) :
    FinitelyPresented (generatedPlanarUpset (k := k) g) ∧
      bettiBarcode (generatedPlanarUpset (k := k) g) = ⟨barcode g,
        barcode fun i : Fin (m - 1) => joinGrade (g ⟨i.val, by omega⟩) (g ⟨i.val + 1, by omega⟩)⟩ ∧
      ordinarySize (generatedPlanarUpset (k := k) g) = 2 * m - 1 ∧
      ∃ (R : P2410_22242.Resolution (generatedPlanarUpset (k := k) g))
        (hR : FreeLengthAtMost R 1), MinimalResolution R ∧
        layerBarcode R 0 (hR.1 0 |>.1 0 (by decide)) = barcode g ∧
        layerBarcode R 1 (hR.1 1 |>.1 1 le_rfl) =
          barcode (fun i : Fin (m - 1) => joinGrade (g ⟨i.val, by omega⟩) (g ⟨i.val + 1, by omega⟩)) := by
  let e (i : Fin (m - 1)) := joinGrade (g ⟨i.val, by have := i.isLt; omega⟩)
    (g ⟨i.val + 1, by have := i.isLt; omega⟩)
  obtain ⟨ε, D, hε, hinj, hD, hb⟩ := generated_upset_presentation (k := k) hm g hg
  have hFP : FinitelyPresented (generatedPlanarUpset (k := k) g) := ⟨{
    generators := m, relations := m - 1, genGrade := g, relGrade := e,
    relation := D, quotient := ε, surjective := hε, exact := hD }⟩
  obtain ⟨R, hR, hmin, h₀, h₁⟩ := planar_short_resolution ε D hε hD hinj hb
  have hR₂ : FreeLengthAtMost R 2 := ⟨hR.1, fun i hi => hR.2 i (by omega)⟩
  have h₂ : layerBarcode R 2 (hR₂.1 2 |>.1 2 le_rfl) = 0 := by
    have : Finite (R.I 2) := hR₂.1 2 |>.1 2 le_rfl
    let := Fintype.ofFinite (R.I 2)
    have : IsEmpty (R.I 2) := hR.2 2 (by decide)
    change barcode (R.g 2) = 0
    simp [barcode, Finset.univ_eq_empty]
  have hbar : bettiBarcode (generatedPlanarUpset (k := k) g) = ⟨barcode g, barcode e⟩ := by
    rw [bettiBarcode_eq R hR₂ hmin]
    simp [resolutionBarcode, Fin.sum_univ_three, h₀, h₁, h₂, e]
  refine ⟨hFP, hbar, ?_, R, hR, hmin, h₀, h₁⟩
  rw [ordinarySize, hbar]
  simp [barcode]
  omega

open P2410_22242 in
set_option backward.isDefEq.respectTransparency false in
private theorem support_truncate {U W : ConvexSupport (Grade 2)}
    (hW : ∀ ⦃x y⦄, x ≤ y → x ∈ U.set → y ∈ W.set → x ∈ W.set ∧ y ∈ U.set) :
    ∃ q : U.module k ⟶ W.module k, ∀ x (v : U.value k x),
      (((q.app x).hom v).val : k) = if x ∈ W.set then v.val else 0 := by
  let Q (x : Grade 2) : U.value k x →ₗ[k] W.value k x :=
    if hx : x ∈ W.set then Submodule.inclusion (by
      rw [show W.value k x = ⊤ from ite_eq_left hx]
      exact le_top) else 0
  have hm (T : ConvexSupport (Grade 2)) {x y : Grade 2} (f : x ⟶ y) (v : T.value k x) :
      ((T.map f).hom v).val = if y ∈ T.set then v.val else 0 := by
    by_cases hy : y ∈ T.set <;> simp [ConvexSupport.map, hy]
  have hQ (x : Grade 2) (v : U.value k x) : (Q x v).val = if x ∈ W.set then v.val else 0 := by
    by_cases hx : x ∈ W.set <;> simp [Q, hx]
  refine ⟨{
    app := fun x => ModuleCat.ofHom (Q x)
    naturality := fun x y f => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      change (Q y ((U.map f).hom v)).val = ((W.map f).hom (Q x v)).val
      rw [hQ, hm, hm, hQ]
      by_cases hy : y ∈ W.set
      · by_cases hx : x ∈ U.set
        · obtain ⟨hx', hy'⟩ := hW (leOfHom f) hx hy
          simp [hy, hy', hx']
        · have hz : v.val = (0 : k) := by
            have hv := v.property
            simpa only [ConvexSupport.value, ite_eq_right hx, Submodule.mem_bot] using hv
          simp [hz, hy]
      · simp [hy] }, hQ⟩

open P2410_22242 in
set_option backward.isDefEq.respectTransparency false in
private theorem support_partition {U V W : ConvexSupport (Grade 2)} (hV : IsUpperSet V.set) (hVU : V.set ⊆ U.set)
    (hW : ∀ x, x ∈ W.set ↔ x ∈ U.set ∧ x ∉ V.set) :
    ∃ (i : V.module k ⟶ U.module k) (q : U.module k ⟶ W.module k),
      IsInj i ∧ IsSurj q ∧ ExactAt i q ∧
      ∀ (x : Grade 2), x ∈ W.set → Function.Injective (q.app x).hom := by
  let L (x : Grade 2) : V.value k x →ₗ[k] U.value k x := Submodule.inclusion (by
    by_cases hx : x ∈ V.set
    · simp only [ConvexSupport.value, ite_eq_left hx, ite_eq_left (hVU hx)]; exact le_rfl
    · simp only [ConvexSupport.value, ite_eq_right hx]; exact bot_le)
  let Q (x : Grade 2) : U.value k x →ₗ[k] W.value k x :=
    if hx : x ∈ W.set then Submodule.inclusion (by
      rw [show W.value k x = ⊤ from ite_eq_left hx]
      exact le_top) else 0
  have hm (T : ConvexSupport (Grade 2)) {x y : Grade 2} (f : x ⟶ y) (v : T.value k x) :
      ((T.map f).hom v).val = if y ∈ T.set then v.val else 0 := by
    by_cases hy : y ∈ T.set <;> simp [ConvexSupport.map, hy]
  have hz (T : ConvexSupport (Grade 2)) {x : Grade 2} (hx : x ∉ T.set) (v : T.value k x) :
      v.val = (0 : k) := by
    have h := v.property
    simpa only [ConvexSupport.value, ite_eq_right hx, Submodule.mem_bot] using h
  have hQ (x : Grade 2) (v : U.value k x) : (Q x v).val = if x ∈ W.set then v.val else 0 := by
    by_cases hx : x ∈ W.set <;> simp [Q, hx]
  let i : V.module k ⟶ U.module k := {
    app := fun x => ModuleCat.ofHom (L x)
    naturality := fun x y f => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      change (L y ((V.map f).hom v)).val = ((U.map f).hom (L x v)).val
      change ((V.map f).hom v).val = ((U.map f).hom (L x v)).val
      rw [hm, hm]
      by_cases hy : y ∈ V.set
      · simp [hy, hVU hy, L]
      · have hx : x ∉ V.set := fun h => hy (hV (leOfHom f) h)
        change (if y ∈ V.set then v.val else 0) = if y ∈ U.set then v.val else 0
        simp [hy, hz V hx v] }
  let q : U.module k ⟶ W.module k := {
    app := fun x => ModuleCat.ofHom (Q x)
    naturality := fun x y f => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      change (Q y ((U.map f).hom v)).val = ((W.map f).hom (Q x v)).val
      rw [hQ, hm, hm, hQ]
      by_cases hy : y ∈ W.set
      · have hny := ((hW y).mp hy).2
        by_cases hx : x ∈ U.set
        · have hnx : x ∉ V.set := fun hh => hny (hV (leOfHom f) hh)
          simp [hy, ((hW y).mp hy).1, (hW x).mpr ⟨hx, hnx⟩]
        · simp [hy, ((hW y).mp hy).1, hz U hx v]
      · simp [hy] }
  refine ⟨i, q, ?_, ?_, ?_, ?_⟩
  · intro x a b h
    change L x a = L x b at h
    exact Subtype.ext (congrArg (fun z : U.value k x => z.val) h)
  · intro x v
    by_cases hx : x ∈ W.set
    · refine ⟨⟨v.val, by simp [ConvexSupport.value, ((hW x).mp hx).1]⟩, ?_⟩
      exact Subtype.ext ((hQ x _).trans (ite_eq_left hx))
    · exact ⟨0, by apply Subtype.ext; rw [show ((q.app x).hom 0).val = (0 : k) from
        (hQ x _).trans (ite_eq_right hx), hz W hx v]⟩
  · intro x
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      change (Q x (L x v)).val = (0 : k)
      rw [hQ]
      by_cases hx : x ∈ W.set
      · rw [if_pos hx]
        exact hz V ((hW x).mp hx).2 v
      · exact ite_eq_right hx
    · intro v hv
      have hv' : (Q x v).val = (0 : k) := congrArg Subtype.val (LinearMap.mem_ker.mp hv)
      by_cases hx : x ∈ V.set
      · exact ⟨⟨v.val, by simp [ConvexSupport.value, hx]⟩, rfl⟩
      · have hv0 : v.val = (0 : k) := by
          by_cases hu : x ∈ U.set
          · rw [hQ, if_pos ((hW x).mpr ⟨hu, hx⟩)] at hv'
            exact hv'
          · exact hz U hu v
        exact ⟨0, Subtype.ext hv0.symm⟩
  · intro x hx a b hab
    apply Subtype.ext
    have h := congrArg Subtype.val hab
    change (Q x a).val = (Q x b).val at h
    simpa only [hQ, if_pos hx] using h

open P2410_22242 in
set_option backward.isDefEq.respectTransparency false in
private theorem support_cokernel_finitely_presented {X Y Z : PM 2 k}
    (i : X ⟶ Y) (q : Y ⟶ Z) (hq : IsSurj q) (he : ExactAt i q)
    (hX : FinitelyPresented X) (hY : FinitelyPresented Y) : FinitelyPresented Z := by
  obtain ⟨A⟩ := hX
  obtain ⟨B⟩ := hY
  obtain ⟨f, hf⟩ := lemma2_4 B.quotient B.surjective A.genGrade (A.quotient ≫ i)
  let g : Fin B.relations ⊕ Fin A.generators → Grade 2 := Sum.elim B.relGrade A.genGrade
  let F := free k (Fin B.generators) B.genGrade
  let col (j : Fin B.relations ⊕ Fin A.generators) : F.obj (g j) :=
    match j with
    | .inl a => (B.relation.app (B.relGrade a)).hom (gen _ B.relGrade a)
    | .inr a => (f.app (A.genGrade a)).hom (gen _ A.genGrade a)
  let Re := Fintype.equivFin (Fin B.relations ⊕ Fin A.generators)
  let d' := freeDesc F (g ∘ Re.symm) (fun j => col (Re.symm j))
  have hcol (a : Fin (Fintype.card (Fin B.relations ⊕ Fin A.generators)))
      (y : Grade 2) (hy : g (Re.symm a) ≤ y) :
      (d'.app y).hom (((free k _ (g ∘ Re.symm)).map (homOfLE hy)).hom (gen _ _ a)) =
        (F.map (homOfLE hy)).hom (col (Re.symm a)) := by
    exact (app_map_gen d' a (show (g ∘ Re.symm) a ≤ y from hy)).trans
      (congrArg (fun v => (F.map (homOfLE hy)).hom v) (freeDesc_gen F (g ∘ Re.symm) (fun j => col (Re.symm j)) a))
  have hcast (a b : Fin B.relations ⊕ Fin A.generators) (h : a = b) (y : Grade 2) (hy : g b ≤ y) :
      (F.map (homOfLE ((congrArg g h).trans_le hy))).hom (col a) = (F.map (homOfLE hy)).hom (col b) := by
    subst b
    rfl
  refine ⟨⟨B.generators, _, B.genGrade, g ∘ Re.symm, d', B.quotient ≫ q,
    fun x => (hq x).comp (B.surjective x), ?_⟩⟩
  intro x
  have hleft : LinearMap.range (B.relation.app x).hom ≤ LinearMap.range (d'.app x).hom := by
    rintro _ ⟨w, rfl⟩
    refine mem_of_gens B.relation (fun y => LinearMap.range (d'.app y).hom) ?_ x w
    intro j y hj
    let a := Re (.inl j)
    have ha : Re.symm a = Sum.inl j := Re.symm_apply_apply _
    have ha' : (g ∘ Re.symm) a = B.relGrade j := congrArg g ha
    refine ⟨((free k _ (g ∘ Re.symm)).map (homOfLE (ha'.trans_le hj))).hom (gen _ _ a), ?_⟩
    exact (hcol a y (ha'.trans_le hj)).trans (hcast _ _ ha y hj)
  have hright : LinearMap.range (f.app x).hom ≤ LinearMap.range (d'.app x).hom := by
    rintro _ ⟨w, rfl⟩
    refine mem_of_gens f (fun y => LinearMap.range (d'.app y).hom) ?_ x w
    intro j y hj
    let a := Re (.inr j)
    have ha : Re.symm a = Sum.inr j := Re.symm_apply_apply _
    have ha' : (g ∘ Re.symm) a = A.genGrade j := congrArg g ha
    refine ⟨((free k _ (g ∘ Re.symm)).map (homOfLE (ha'.trans_le hj))).hom (gen _ _ a), ?_⟩
    exact (hcol a y (ha'.trans_le hj)).trans (hcast _ _ ha y hj)
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    refine mem_of_gens d' (fun y => LinearMap.ker (((B.quotient ≫ q).app y).hom)) ?_ x w
    intro a y ha
    change (F.map (homOfLE ha)).hom ((d'.app (g (Re.symm a))).hom (gen _ _ a)) ∈ _
    rw [show (d'.app (g (Re.symm a))).hom (gen _ (g ∘ Re.symm) a) = col (Re.symm a) from
      freeDesc_gen F (g ∘ Re.symm) (fun j => col (Re.symm j)) a, LinearMap.mem_ker]
    change (q.app y).hom ((B.quotient.app y).hom ((F.map (homOfLE ha)).hom (col (Re.symm a)))) = 0
    have hcol_zero (b : Fin B.relations ⊕ Fin A.generators) (hb : g b ≤ y) :
        (q.app y).hom ((B.quotient.app y).hom ((F.map (homOfLE hb)).hom (col b))) = 0 := by
      cases b with
      | inl b =>
        have heq := app_map_gen B.relation b (show B.relGrade b ≤ y from hb)
        rw [show (F.map (homOfLE hb)).hom (col (.inl b)) = _ from heq.symm]
        have hz := LinearMap.mem_ker.mp (B.exact y ▸ LinearMap.mem_range_self
          (B.relation.app y).hom (((free k _ B.relGrade).map (homOfLE hb)).hom (gen _ _ b)))
        exact (congrArg (q.app y).hom hz).trans (map_zero _)
      | inr b =>
        let w := ((free k _ A.genGrade).map (homOfLE hb)).hom (gen _ _ b)
        have heq := app_map_gen f b (show A.genGrade b ≤ y from hb)
        rw [show (F.map (homOfLE hb)).hom (col (.inr b)) = (f.app y).hom w from heq.symm]
        have hz := LinearMap.mem_ker.mp (he y ▸ LinearMap.mem_range_self
          (i.app y).hom ((A.quotient.app y).hom w))
        have hh := comp_eq_apply hf y w
        change (B.quotient.app y).hom ((f.app y).hom w) = (i.app y).hom ((A.quotient.app y).hom w) at hh
        rw [hh, hz]
    exact hcol_zero (Re.symm a) ha
  · intro w hw
    obtain ⟨u, hu⟩ : (B.quotient.app x).hom w ∈ LinearMap.range (i.app x).hom := by
      rw [he x]
      exact hw
    obtain ⟨v, hv⟩ := A.surjective x u
    have heq := comp_eq_apply hf x v
    change (B.quotient.app x).hom ((f.app x).hom v) = (i.app x).hom ((A.quotient.app x).hom v) at heq
    rw [hv, hu] at heq
    have hm : w - (f.app x).hom v ∈ LinearMap.range (B.relation.app x).hom := by
      rw [B.exact x, LinearMap.mem_ker, map_sub, heq, sub_self]
    have hz := Submodule.add_mem _ (hleft hm) (hright (LinearMap.mem_range_self _ v))
    simpa only [sub_add_cancel] using hz

def closedUnitSquare : ConvexSupport (Grade 2) where
  set := Set.Icc 0 (fun _ => 1)
  convex := fun _ _ _ ha hc hab hbc => ⟨ha.1.trans hab, hbc.trans hc.2⟩

/-- Lemma 5.26, p. 23. The closed unit square is not finitely presented.
Results used: every finite presentation is controlled by a finite coordinate grid. -/
theorem lemma5_26_closed_counterexample : ¬ FinitelyPresented (closedUnitSquare.module k) := by
  intro h
  obtain ⟨_, m, G, hG⟩ := finitelyPresented_grid h
  let a : Grade 2 := fun _ => 1
  have ha : a ∈ closedUnitSquare.set := ⟨fun _ => zero_le_one, le_rfl⟩
  have h₁ : (1 : k) ∈ closedUnitSquare.value k a := by simp [ConvexSupport.value, ha]
  have hns : ¬ Subsingleton ((closedUnitSquare.module k).obj a) := by
    intro hsub
    exact one_ne_zero (congrArg Subtype.val (hsub.elim (⟨1, h₁⟩ : closedUnitSquare.value k a) 0))
  have hex : ∃ g : GridGrade m, G.grade g ≤ a := by
    by_contra hn
    exact hns (hG.below a hn)
  obtain ⟨g₀, hg₀⟩ := hex
  let A (i : Fin 2) := Finset.univ.filter (fun j : Fin (m i + 1) => G.coord i j ≤ a i)
  have hA (i : Fin 2) : (A i).Nonempty := ⟨g₀ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₀ i⟩⟩
  let g : GridGrade m := fun i => (A i).max' (hA i)
  have hga : G.grade g ≤ a := fun i => (Finset.mem_filter.mp ((A i).max'_mem (hA i))).2
  have hmax (v : GridGrade m) (hv : G.grade v ≤ a) : v ≤ g := fun i =>
    (A i).le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv i⟩)
  let C : Finset ℝ := insert 2 ((Finset.univ.image (G.coord 0)).filter (fun x => 1 < x))
  have hC : C.Nonempty := ⟨2, Finset.mem_insert_self _ _⟩
  let u := C.min' hC
  have hu : 1 < u := by
    rcases Finset.mem_insert.mp (C.min'_mem hC) with h2 | hu
    · change 1 < C.min' hC
      rw [h2]
      norm_num
    · exact (Finset.mem_filter.mp hu).2
  obtain ⟨v, hv, hvu⟩ := exists_between hu
  let b := planar v 1
  have hab : a ≤ b := by
    intro i
    fin_cases i <;> simp [a, b, planar, hv.le]
  have hfloor (t : GridGrade m) (ht : G.grade t ≤ b) : t ≤ g := by
    apply hmax
    intro i
    fin_cases i
    · by_contra! hn
      have hmem : G.coord 0 (t 0) ∈ C := Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hn⟩)
      have hle := C.min'_le _ hmem
      exact (not_le_of_gt hvu) (hle.trans (ht 0))
    · exact ht 1
  have hnot : b ∉ closedUnitSquare.set := fun hb => (not_le_of_gt hv) (hb.2 0)
  have hzero : Subsingleton ((closedUnitSquare.module k).obj b) := by
    apply Subsingleton.intro
    intro x y
    have hx := x.property
    have hy := y.property
    simp only [ConvexSupport.value, ite_eq_right hnot, Submodule.mem_bot] at hx hy
    exact Subtype.ext (hx.trans hy.symm)
  have ha' := hG.constant a g hga hmax
  have hb' := hG.constant b g (hga.trans hab) hfloor
  have hic := (ConcreteCategory.isIso_iff_bijective (step (closedUnitSquare.module k) (hga.trans hab))).mp hb'
  have hsc := (ConcreteCategory.isIso_iff_bijective (step (closedUnitSquare.module k) hga)).mp ha'
  have hsub : Subsingleton ((closedUnitSquare.module k).obj (G.grade g)) := hic.1.subsingleton
  exact hns hsc.2.subsingleton

set_option backward.isDefEq.respectTransparency false in
private theorem clipped_band_deaths {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ)
    (g : Fin m → Grade 2) (c : Fin ℓ → Grade 2) (hg : ascendingAntichain g)
    (hc : ascendingAntichain c) (hsep : ∀ i j d, g i d < c j d) :
    ∃ e : Fin (ℓ + 1) → Grade 2, ascendingAntichain e ∧
      (∀ i, ∃ j, g j ≤ e i) ∧ ∀ x, (∃ j, g j ≤ x) →
        ((¬ ∃ j, ∀ d, x d < c j d) ↔ ∃ i, e i ≤ x) := by
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨m - 1, by omega⟩
  let e (i : Fin (ℓ + 1)) : Grade 2 := planar
    (if h : 0 < i.val then c ⟨i.val - 1, by omega⟩ 0 else g a 0)
    (if h : i.val < ℓ then c ⟨i.val, h⟩ 1 else g b 1)
  have ex (i : Fin (ℓ + 1)) : e i 0 =
      if h : 0 < i.val then c ⟨i.val - 1, by omega⟩ 0 else g a 0 := rfl
  have ey (i : Fin (ℓ + 1)) : e i 1 =
      if h : i.val < ℓ then c ⟨i.val, h⟩ 1 else g b 1 := rfl
  refine ⟨e, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j hij
    have hh : i.val < j.val := hij
    change e i 0 < e j 0
    rw [ex i, ex j, dite_eq_left (show 0 < j.val by omega)]
    split_ifs with hi
    · exact hc.1 (show i.val - 1 < j.val - 1 by omega)
    · exact hsep _ _ 0
  · intro i j hij
    have hh : i.val < j.val := hij
    change e j 1 < e i 1
    rw [ey j, ey i, dite_eq_left (show i.val < ℓ by omega)]
    split_ifs with hj
    · exact hc.2 (show i.val < j.val by omega)
    · exact hsep _ _ 1
  · intro i
    by_cases hi : i.val < ℓ
    · refine ⟨a, fun d => ?_⟩
      fin_cases d
      · change g a 0 ≤ e i 0
        rw [ex i]
        split_ifs
        · exact (hsep _ _ 0).le
        · exact le_rfl
      · change g a 1 ≤ e i 1
        rw [ey i, dite_eq_left hi]
        exact (hsep _ _ 1).le
    · refine ⟨b, fun d => ?_⟩
      fin_cases d
      · change g b 0 ≤ e i 0
        rw [ex i, dite_eq_left (show 0 < i.val by omega)]
        exact (hsep _ _ 0).le
      · change g b 1 ≤ e i 1
        rw [ey i, dite_eq_right hi]
  · intro x hx
    constructor
    · intro hx'
      let A : Finset (Fin (ℓ + 1)) := Finset.univ.filter
        (fun i => ∀ j : Fin ℓ, j.val < i.val → c j 0 ≤ x 0)
      have hA : A.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ h => (Nat.not_lt_zero _ h).elim⟩⟩
      let i := A.max' hA
      have h_i := (Finset.mem_filter.mp (A.max'_mem hA)).2
      obtain ⟨g₀, hg₀⟩ := hx
      refine ⟨i, fun d => ?_⟩
      fin_cases d
      · change e i 0 ≤ x 0
        rw [ex i]
        split_ifs with h
        · exact h_i ⟨i.val - 1, by omega⟩ (show i.val - 1 < i.val by omega)
        · exact (hg.1.monotone (show a.val ≤ g₀.val from Nat.zero_le _)).trans (hg₀ 0)
      · change e i 1 ≤ x 1
        rw [ey i]
        split_ifs with h
        · by_contra! hn
          apply hx'
          refine ⟨⟨i.val, h⟩, fun d => ?_⟩
          fin_cases d
          · by_contra! hn'
            let j : Fin (ℓ + 1) := ⟨i.val + 1, by omega⟩
            have hj : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p hp => by
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hp) with hlt | he
              · exact h_i p hlt
              · exact (congrArg (fun z : Fin ℓ => c z 0) (Fin.ext he)).trans_le hn'⟩
            have hh := A.le_max' j hj
            change i.val + 1 ≤ i.val at hh
            omega
          · exact hn
        · exact (hg.2.antitone (show g₀.val ≤ b.val by dsimp [b]; have := g₀.isLt; omega)).trans (hg₀ 1)
    · rintro ⟨i, hi⟩ ⟨j, hj⟩
      by_cases h : j.val < i.val
      · have hxi := hi 0
        rw [ex, dite_eq_left (show 0 < i.val by omega)] at hxi
        exact (not_le_of_gt (hj 0)) ((hc.1.monotone (show j.val ≤ i.val - 1 by omega)).trans hxi)
      · have hyi := hi 1
        rw [ey, dite_eq_left (show i.val < ℓ by have := j.isLt; omega)] at hyi
        exact (not_le_of_gt (hj 1)) ((hc.2.antitone (show i.val ≤ j.val by omega)).trans hyi)

open P2410_22242 in
private theorem planar_short_exact_of_apps {X Y Z : PM 2 k}
    (i : X ⟶ Y) (q : Y ⟶ Z) (hi : IsInj i) (hq : IsSurj q) (he : ExactAt i q) :
    ∃ h : i ≫ q = 0, (ShortComplex.mk i q h).ShortExact := by
  have hz : i ≫ q = 0 := by
    apply NatTrans.ext
    funext x
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    change (q.app x).hom ((i.app x).hom w) = 0
    exact LinearMap.mem_ker.mp (he x ▸ LinearMap.mem_range_self _ w)
  let S := ShortComplex.mk i q hz
  have : Mono i := (NatTrans.mono_iff_mono_app _).mpr
    (fun x => (ModuleCat.mono_iff_injective _).mpr (hi x))
  have : Epi q := (NatTrans.epi_iff_epi_app _).mpr
    (fun x => (ModuleCat.epi_iff_surjective _).mpr (hq x))
  refine ⟨hz, ShortComplex.ShortExact.mk' (S.exact_iff_isZero_homology.mpr
    ((Functor.isZero_iff _).mpr (fun x => ?_))) (inferInstanceAs (Mono i)) (inferInstanceAs (Epi q))⟩
  let E := (evaluation (Grade 2) (ModuleCat k)).obj x
  have h : (S.map E).Exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr (he x)
  exact ((S.map E).exact_iff_isZero_homology.mp h).of_iso (S.mapHomologyIso E).symm

private theorem support_rank_formula (S : ConvexSupport (Grade 2))
    {a b : Grade 2} (hab : a ≤ b) : rankAt (S.module k) hab =
      if a ∈ S.set ∧ b ∈ S.set then 1 else 0 := by
  change ((Module.finrank k ((S.map (k := k) (homOfLE hab)).hom.range) : ℤ)) = _
  by_cases hb : b ∈ S.set
  · by_cases ha : a ∈ S.set
    · have hr : (S.map (k := k) (homOfLE hab)).hom.range = ⊤ := by
        apply LinearMap.range_eq_top.mpr
        intro y
        refine ⟨⟨y.val, by simp [ConvexSupport.value, ha]⟩, ?_⟩
        apply Subtype.ext
        simp [ConvexSupport.map, hb]
      have hd : Module.finrank k (S.value k b) = 1 := by
        rw [ConvexSupport.value, ite_eq_left hb, finrank_top, CommSemiring.finrank_self]
      rw [hr, finrank_top, hd]
      simp [ha, hb]
    · have hz : (S.map (k := k) (homOfLE hab)).hom = 0 := by
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        have hx : x.val = 0 := by
          have hmem := x.property
          simpa only [ConvexSupport.value, ite_eq_right ha, Submodule.mem_bot] using hmem
        simp [ConvexSupport.map, hb, hx]
      simp [hz, ha]
  · have hz : S.map (k := k) (homOfLE hab) = 0 := dite_eq_right hb
    simp [hz, hb]

private theorem band_rank_formula {m ℓ : ℕ} (g : Fin m → Grade 2) (c : Fin ℓ → Grade 2)
    {a b : Grade 2} (hab : a ≤ b) : rankAt (antichainBand (k := k) g c) hab =
      if (∃ i, g i ≤ a) ∧ (∃ j, ∀ d, b d < c j d) then 1 else 0 := by
  let S := antichainBandSupport g c
  have h : a ∈ S.set ∧ b ∈ S.set ↔ (∃ i, g i ≤ a) ∧ (∃ j, ∀ d, b d < c j d) := by
    constructor
    · rintro ⟨⟨ha, _⟩, ⟨_, hb⟩⟩
      exact ⟨ha, hb⟩
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      exact ⟨⟨⟨i, hi⟩, ⟨j, fun d => (hab d).trans_lt (hj d)⟩⟩, ⟨⟨i, hi.trans hab⟩, ⟨j, hj⟩⟩⟩
  exact (support_rank_formula (k := k) S hab).trans (if_congr h rfl rfl)

private theorem consecutive_indicator {m : ℕ} (P : Fin (m + 1) → Prop) [DecidablePred P]
    (hP : ∀ i j l, i ≤ j → j ≤ l → P i → P l → P j) :
    (∑ i, if P i then (1 : ℤ) else 0) -
      (∑ i : Fin m, if P i.castSucc ∧ P i.succ then (1 : ℤ) else 0) =
      if ∃ i, P i then 1 else 0 := by
  classical
  by_cases h : ∃ i, P i
  · let A : Finset (Fin (m + 1)) := Finset.univ.filter P
    let B : Finset (Fin m) := Finset.univ.filter (fun i => P i.castSucc ∧ P i.succ)
    have hA : A.Nonempty := by simpa [A, Finset.Nonempty] using h
    let j := A.max' hA
    have hj : P j := (Finset.mem_filter.mp (A.max'_mem hA)).2
    have hb : B.card = (A.erase j).card := by
      refine Finset.card_bij (fun i _ => i.castSucc) ?_ ?_ ?_
      · intro i hi
        obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.mp hi).2
        have hle := A.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₂⟩)
        exact Finset.mem_erase.mpr ⟨ne_of_lt ((show i.castSucc < i.succ from Fin.castSucc_lt_succ).trans_le hle),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁⟩⟩
      · intro i hi u hu h'
        exact Fin.castSucc_injective _ h'
      · intro u hu
        obtain ⟨hne, hu⟩ := Finset.mem_erase.mp hu
        have hlu := lt_of_le_of_ne (A.le_max' _ hu) hne
        let v : Fin m := ⟨u.val, by have h₁ : u.val < j.val := hlu; have h₂ := j.isLt; omega⟩
        have hv : v.castSucc = u := Fin.ext rfl
        have h₁ := (Finset.mem_filter.mp hu).2
        have h₂ : P v.succ := hP u v.succ j
          (by change u.val ≤ u.val + 1; omega)
          (by have hh : u.val < j.val := hlu; exact Nat.succ_le_of_lt hh) h₁ hj
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.symm ▸ h₁, h₂⟩, hv⟩
    have hc : B.card + 1 = A.card := by
      rw [hb]
      exact Finset.card_erase_add_one (A.max'_mem hA)
    rw [ite_eq_left h, ← Finset.sum_filter, ← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    change (A.card : ℤ) - (B.card : ℤ) = 1
    omega
  · have hn (i) : ¬ P i := fun hi => h ⟨i, hi⟩
    simp [h, hn]

private theorem consecutive_complement_indicator {m : ℕ} (P : Fin (m + 1) → Prop) [DecidablePred P]
    (hP : ∀ i j l, i ≤ j → j ≤ l → P i → P l → P j) :
    (∑ i, if ¬ P i then (1 : ℤ) else 0) -
      (∑ i : Fin m, if ¬ (P i.castSucc ∧ P i.succ) then (1 : ℤ) else 0) =
      if ¬ ∃ i, P i then 1 else 0 := by
  have hnot {I : Type} [Fintype I] (Q : I → Prop) [DecidablePred Q] :
      (∑ i, if ¬ Q i then (1 : ℤ) else 0) = (Fintype.card I : ℤ) - ∑ i, if Q i then 1 else 0 := by
    calc
      (∑ i, if ¬ Q i then (1 : ℤ) else 0) = (∑ i : I, ((1 : ℤ) - (if Q i then 1 else 0))) :=
        Finset.sum_congr rfl (fun i _ => by by_cases h : Q i <;> simp [h])
      _ = _ := by simp [Finset.sum_sub_distrib]
  rw [hnot P, hnot (fun i : Fin m => P i.castSucc ∧ P i.succ)]
  have h := consecutive_indicator P hP
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  by_cases hex : ∃ i, P i <;> simp only [hex, not_true_eq_false, not_false_eq_true, ite_false, ite_true] at h ⊢ <;> omega

private theorem band_ordinary_bound {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ)
    (g : Fin m → Grade 2) (c : Fin ℓ → Grade 2) (hg : ascendingAntichain g)
    (hc : ascendingAntichain c) (hsep : ∀ i j d, g i d < c j d) :
    FinitelyPresented (antichainBand (k := k) g c) ∧ ordinarySize (antichainBand (k := k) g c) ≤ 2 * (m + ℓ) := by
  obtain ⟨e, he, hge, hex⟩ := clipped_band_deaths hm hℓ g c hg hc hsep
  let U (t : ℕ) (a : Fin t → Grade 2) := upsetSupport {x | ∃ i, a i ≤ x}
    (fun _ _ hab ⟨i, hi⟩ => ⟨i, hi.trans hab⟩)
  have hU : IsUpperSet (U (ℓ + 1) e).set := fun _ _ hab ⟨j, hj⟩ => ⟨j, hj.trans hab⟩
  have hVU : (U (ℓ + 1) e).set ⊆ (U m g).set := by
    rintro x ⟨i, hi⟩
    obtain ⟨j, hj⟩ := hge i
    exact ⟨j, hj.trans hi⟩
  obtain ⟨i, q, hi, hq, hp, _⟩ := support_partition (k := k) (W := antichainBandSupport g c) hU hVU (by
    intro x
    change ((∃ j, g j ≤ x) ∧ ∃ j, ∀ d, x d < c j d) ↔
      (∃ j, g j ≤ x) ∧ ¬ ∃ j, e j ≤ x
    refine and_congr_right (fun h => ?_)
    rw [← hex x h]
    simp)
  obtain ⟨hV, _, hv, _⟩ := lemma5_25 (k := k) (by omega : 1 ≤ ℓ + 1) e he
  obtain ⟨hU', _, hu, _⟩ := lemma5_25 (k := k) hm g hg
  have hW := support_cokernel_finitely_presented i q hq hp hV hU'
  obtain ⟨z, hS⟩ := planar_short_exact_of_apps i q hi hq hp
  have hs := (lemma5_21 (ShortComplex.mk i q z) ⟨hV, hU', hW⟩ hS).2.2
  change ordinarySize (antichainBand (k := k) g c) ≤
    ordinarySize (generatedPlanarUpset (k := k) e) + ordinarySize (generatedPlanarUpset (k := k) g) at hs
  rw [hv, hu] at hs
  exact ⟨hW, by omega⟩

private theorem strict_rectangle_rank {a b p q : Grade 2} (hab : a ≤ b) (hpq : ∀ d, p d < q d) :
    intervalRank (OpenRectangle.interval ⟨p, fun d => (q d : WithTop ℝ),
      fun d => WithTop.coe_lt_coe.mpr (hpq d)⟩) hab =
      (if p ≤ a then (1 : ℤ) else 0) * (if ∀ d, b d < q d then 1 else 0) := by
  unfold intervalRank
  have h : (p ≤ a ∧ (∀ d, a d < q d)) ∧ (p ≤ b ∧ (∀ d, b d < q d)) ↔
      p ≤ a ∧ (∀ d, b d < q d) :=
    ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, fun d => (hab d).trans_lt (h.2 d)⟩, ⟨h.1.trans hab, h.2⟩⟩⟩
  simp only [OpenRectangle.interval, OpenRectangle.support, Set.mem_setOf_eq, WithTop.coe_lt_coe, h]
  split_ifs <;> simp_all

private theorem strict_rectangle_edges {p q p' q' : Grade 2} (h : ∀ d, p d < q d)
    (h' : ∀ d, p' d < q' d) (he :
      (OpenRectangle.interval ⟨p, fun d => (q d : WithTop ℝ), fun d => WithTop.coe_lt_coe.mpr (h d)⟩) =
      (OpenRectangle.interval ⟨p', fun d => (q' d : WithTop ℝ), fun d => WithTop.coe_lt_coe.mpr (h' d)⟩)) :
    p = p' ∧ q = q' := by
  have he' : ∀ x, (p ≤ x ∧ (∀ d, x d < q d)) ↔ (p' ≤ x ∧ (∀ d, x d < q' d)) := by
    intro x
    have hh := congrArg (fun R : GradeInterval 2 => x ∈ R.support) he
    simpa only [OpenRectangle.interval, OpenRectangle.support, Set.mem_setOf_eq, WithTop.coe_lt_coe] using Iff.of_eq hh
  have ep := le_antisymm ((he' p').mpr ⟨le_rfl, h'⟩).1 ((he' p).mp ⟨le_rfl, h⟩).1
  subst p'
  have dle (d : Fin 2) : q d ≤ q' d := by
    by_contra! hn
    let x : Grade 2 := fun j => if j = d then q' d else p j
    have hx : p ≤ x := by
      intro j
      change p j ≤ x j
      by_cases hj : j = d
      · subst j
        simpa [x] using (h' d).le
      · simp [x, hj]
    have hqx (j : Fin 2) : x j < q j := by
      by_cases hj : j = d
      · subst j
        simpa [x] using hn
      · simpa [x, hj] using h j
    have hf := ((he' x).mp ⟨hx, hqx⟩).2 d
    simpa [x] using hf
  have dge (d : Fin 2) : q' d ≤ q d := by
    by_contra! hn
    let x : Grade 2 := fun j => if j = d then q d else p j
    have hx : p ≤ x := by
      intro j
      change p j ≤ x j
      by_cases hj : j = d
      · subst j
        simpa [x] using (h d).le
      · simp [x, hj]
    have hqx (j : Fin 2) : x j < q' j := by
      by_cases hj : j = d
      · subst j
        simpa [x] using hn
      · simpa [x, hj] using h' j
    have hf := ((he' x).mpr ⟨hx, hqx⟩).2 d
    simpa [x] using hf
  exact ⟨rfl, le_antisymm dle dge⟩

set_option maxHeartbeats 600000 in
private theorem band_rectangle_bound {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ)
    (g : Fin m → Grade 2) (c : Fin ℓ → Grade 2) (hg : ascendingAntichain g)
    (hc : ascendingAntichain c) (hsep : ∀ i j d, g i d < c j d)
    (hfp : FinitelyPresented (antichainBand (k := k) g c)) : m * ℓ ≤ rectangleSize hfp := by
  cases m with
  | zero => omega
  | succ m =>
    cases ℓ with
    | zero => omega
    | succ ℓ =>
      let X (i : Fin m) := planar (g i.succ 0) (g i.castSucc 1)
      let Y (j : Fin ℓ) := planar (c j.castSucc 0) (c j.succ 1)
      let G : Fin (m + 1) ⊕ Fin m → Grade 2 := Sum.elim g X
      let C : Fin (ℓ + 1) ⊕ Fin ℓ → Grade 2 := Sum.elim c Y
      have hGC (i) (j) (d : Fin 2) : G i d < C j d := by
        cases i <;> cases j <;> fin_cases d <;> exact hsep _ _ _
      let R (i) (j) : OpenRectangle 2 := ⟨G i, fun d => (C j d : WithTop ℝ),
        fun d => WithTop.coe_lt_coe.mpr (hGC i j d)⟩
      let A₀ := (Finset.univ : Finset (Fin (m + 1) × Fin (ℓ + 1))).val.map
        (fun ij => (R (.inl ij.1) (.inl ij.2)).interval)
      let A₁ := (Finset.univ : Finset (Fin m × Fin ℓ)).val.map
        (fun ij => (R (.inr ij.1) (.inr ij.2)).interval)
      let B₀ := (Finset.univ : Finset (Fin (m + 1) × Fin ℓ)).val.map
        (fun ij => (R (.inl ij.1) (.inr ij.2)).interval)
      let B₁ := (Finset.univ : Finset (Fin m × Fin (ℓ + 1))).val.map
        (fun ij => (R (.inr ij.1) (.inl ij.2)).interval)
      let B : SignedIntervalBarcode 2 := ⟨A₀ + A₁, B₀ + B₁⟩
      have hGX (i : Fin (m + 1)) (j : Fin m) : g i ≠ X j := by
        intro h
        have h₀ : g i 0 = g j.succ 0 := congrFun h 0
        have h₁ : g i 1 = g j.castSucc 1 := congrFun h 1
        have e₀ := hg.1.injective h₀
        have e₁ := hg.2.injective h₁
        exact (show j.castSucc < j.succ from Fin.castSucc_lt_succ).ne (e₁.symm.trans e₀)
      have hCY (i : Fin (ℓ + 1)) (j : Fin ℓ) : c i ≠ Y j := by
        intro h
        have h₀ : c i 0 = c j.castSucc 0 := congrFun h 0
        have h₁ : c i 1 = c j.succ 1 := congrFun h 1
        have e₀ := hc.1.injective h₀
        have e₁ := hc.2.injective h₁
        exact (show j.castSucc < j.succ from Fin.castSucc_lt_succ).ne (e₀.symm.trans e₁)
      have hdis : B.Disjoint := by
        intro I hp hn
        change I ∈ A₀ + A₁ at hp
        change I ∈ B₀ + B₁ at hn
        rcases Multiset.mem_add.mp hp with hp | hp <;>
          rcases Multiset.mem_add.mp hn with hn | hn <;>
          obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hp <;>
          obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hn
        · exact hCY _ _ ((strict_rectangle_edges (hGC (.inl i.1) (.inl i.2))
            (hGC (.inl j.1) (.inr j.2)) (hi.trans hj.symm)).2)
        · exact hGX _ _ ((strict_rectangle_edges (hGC (.inl i.1) (.inl i.2))
            (hGC (.inr j.1) (.inl j.2)) (hi.trans hj.symm)).1)
        · exact hGX _ _ ((strict_rectangle_edges (hGC (.inl j.1) (.inr j.2))
            (hGC (.inr i.1) (.inr i.2)) (hj.trans hi.symm)).1)
        · exact hCY _ _ ((strict_rectangle_edges (hGC (.inr j.1) (.inl j.2))
            (hGC (.inr i.1) (.inr i.2)) (hj.trans hi.symm)).2)
      have hre : B.IsRectangle := by
        intro I hI
        change I ∈ (A₀ + A₁) + (B₀ + B₁) at hI
        rcases Multiset.mem_add.mp hI with hp | hn
        · rcases Multiset.mem_add.mp hp with h | h <;>
            obtain ⟨p, _, hp⟩ := Multiset.mem_map.mp h <;> exact ⟨R _ _, hp⟩
        · rcases Multiset.mem_add.mp hn with h | h <;>
            obtain ⟨p, _, hp⟩ := Multiset.mem_map.mp h <;> exact ⟨R _ _, hp⟩
      have hD : B.DecomposesRank (antichainBand (k := k) g c) := by
        intro a b hab
        have hX (i : Fin m) : X i ≤ a ↔ g i.castSucc ≤ a ∧ g i.succ ≤ a := by
          have h₀ := (hg.1 (show i.castSucc < i.succ from Fin.castSucc_lt_succ)).le
          have h₁ := (hg.2 (show i.castSucc < i.succ from Fin.castSucc_lt_succ)).le
          exact ⟨fun h => ⟨fun d => by fin_cases d; exact h₀.trans (h 0); exact h 1,
            fun d => by fin_cases d; exact h 0; exact h₁.trans (h 1)⟩, fun h d => by
              fin_cases d; exact h.2 0; exact h.1 1⟩
        have hY (j : Fin ℓ) : (∀ d, b d < Y j d) ↔
            (∀ d, b d < c j.castSucc d) ∧ (∀ d, b d < c j.succ d) := by
          have h₀ := (hc.1 (show j.castSucc < j.succ from Fin.castSucc_lt_succ)).le
          have h₁ := (hc.2 (show j.castSucc < j.succ from Fin.castSucc_lt_succ)).le
          exact ⟨fun h => ⟨fun d => by fin_cases d; exact h 0; exact (h 1).trans_le h₁,
            fun d => by fin_cases d; exact (h 0).trans_le h₀; exact h 1⟩, fun h d => by
              fin_cases d; exact h.1 0; exact h.2 1⟩
        have hG := consecutive_indicator (fun i => g i ≤ a) (fun i j l hij hjl =>
          between_births hg hij hjl)
        have hC := consecutive_indicator (fun j => ∀ d, b d < c j d) (by
          intro i j l hij hjl hi hl d
          fin_cases d
          · exact (hi 0).trans_le (hc.1.monotone hij)
          · exact (hl 1).trans_le (hc.2.antitone hjl))
        have hrhs : rankAt (antichainBand (k := k) g c) hab =
            (if ∃ i, g i ≤ a then (1 : ℤ) else 0) * (if ∃ j, ∀ d, b d < c j d then 1 else 0) := by
          rw [band_rank_formula]
          by_cases h₁ : ∃ i, g i ≤ a <;> by_cases h₂ : ∃ j, ∀ d, b d < c j d <;> simp [h₁, h₂]
        have hrank (i j) : intervalRank (R i j).interval hab =
            (if G i ≤ a then (1 : ℤ) else 0) * (if ∀ d, b d < C j d then 1 else 0) :=
          strict_rectangle_rank hab (hGC i j)
        refine Eq.trans ?_ ((congrArg₂ (· * ·) hG hC).trans hrhs.symm)
        simp only [SignedIntervalBarcode.rank, B, A₀, A₁, B₀, B₁, Multiset.map_add,
          Multiset.sum_add, Multiset.map_map, Function.comp_apply, ← Finset.sum_eq_multiset_sum,
          hrank, Fintype.sum_prod_type, G, C, Sum.elim_inl, Sum.elim_inr, hX, hY]
        rw [sub_mul, mul_sub, mul_sub]
        simp_rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        have hreorder (x y z w : ℤ) : x - y - (z - w) = x + w - (y + z) := by ring
        conv_rhs => rw [hreorder]
        refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) (congrArg₂ (· + ·) ?_ ?_)
        all_goals
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          exact congrArg₂ (· * ·) (if_congr Iff.rfl rfl rfl) (if_congr Iff.rfl rfl rfl)
      have heq : B = rectangleRankBarcode hfp :=
        (theorem2_3_rectangles hfp).choose_spec.2 B ⟨hdis, hre, hD⟩
      rw [rectangleSize, ← heq]
      change (m + 1) * (ℓ + 1) ≤ (A₀ + A₁).card + (B₀ + B₁).card
      have hc₀ : A₀.card = (m + 1) * (ℓ + 1) := by simp [A₀]
      simp only [Multiset.card_add, hc₀]
      omega

/-- Lemma 5.26, p. 23.

**Gap (error).** A closed death boundary need not give a finitely presented module.

**Change.** Uses a right-open upper boundary. -/
theorem lemma5_26 {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ)
    (g : Fin m → Grade 2) (c : Fin ℓ → Grade 2) (hg : ascendingAntichain g) (hc : ascendingAntichain c)
    (hsep : ∀ i j d, g i d < c j d) :
    ∃ h : FinitelyPresented (antichainBand (k := k) g c),
      ordinarySize (antichainBand (k := k) g c) ≤ 2 * (m + ℓ) ∧ m * ℓ ≤ rectangleSize h := by
  obtain ⟨hfp, hsize⟩ := band_ordinary_bound (k := k) hm hℓ g c hg hc hsep
  exact ⟨hfp, hsize, band_rectangle_bound hm hℓ g c hg hc hsep hfp⟩

open P2410_22242 in
private theorem planar_zero_size (M : PM 2 k) (hM : ∀ x, Subsingleton (M.obj x)) :
    FinitelyPresented M ∧ ordinarySize M = 0 := by
  let a : Fin 0 → Grade 2 := Fin.elim0
  let ε : free k (Fin 0) a ⟶ M := 0
  let D : free k (Fin 0) a ⟶ free k (Fin 0) a := 0
  have hε : IsSurj ε := fun x y => ⟨0, (hM x).elim _ y⟩
  have hD : ExactAt D ε := by
    intro x
    apply le_antisymm <;> intro w hw
    · exact LinearMap.mem_ker.mpr ((hM x).elim _ _)
    · have he : w = 0 := Subtype.ext (Subsingleton.elim _ _)
      rw [he]
      exact Submodule.zero_mem _
  refine ⟨⟨⟨0, 0, a, a, D, ε, hε, hD⟩⟩, ?_⟩
  obtain ⟨R, hR, hmin, h₀, h₁⟩ := planar_short_resolution ε D hε hD
    (fun _ _ _ _ => Subtype.ext (Subsingleton.elim _ _)) (fun j => j.elim0)
  have hR₂ : FreeLengthAtMost R 2 := ⟨hR.1, fun i hi => hR.2 i (by omega)⟩
  have h₂ : layerBarcode R 2 (hR₂.1 2 |>.1 2 le_rfl) = 0 := by
    have : Finite (R.I 2) := hR₂.1 2 |>.1 2 le_rfl
    let := Fintype.ofFinite (R.I 2)
    have : IsEmpty (R.I 2) := hR.2 2 (by decide)
    change barcode (R.g 2) = 0
    simp [barcode, Finset.univ_eq_empty]
  rw [ordinarySize, bettiBarcode_eq R hR₂ hmin]
  simp [resolutionBarcode, Fin.sum_univ_three, h₀, h₁, h₂, barcode]

/-- Proposition 5.28 and Result E, pp. 5 and 24. A family gives quadratic growth
relative to the ordinary Betti count. The factor of three comes from Lemma 5.27 in dimension two. -/
theorem proposition5_28_lower (k : Type) [Field k] :
    ∃ (M : ℕ → PM 2 k) (hM : ∀ j, FinitelyPresented (M j)),
      (∀ j, ordinarySize (M j) ≤ 4 * j ∧ j ^ 2 ≤ 3 * rankSize (hM j) ∧
        ordinarySize (M j) ^ 2 ≤ 48 * rankSize (hM j)) ∧
      ∀ b, ∃ j, b < ordinarySize (M j) := by
  let g (j : ℕ) (i : Fin j) : Grade 2 := planar (i.val : ℝ) (-(i.val : ℝ))
  let c (j : ℕ) (i : Fin j) : Grade 2 := planar ((j : ℝ) + i.val + 1) ((j : ℝ) + 1 - i.val)
  let M (j : ℕ) : PM 2 k := antichainBand (g j) (c j)
  have hg (j : ℕ) : ascendingAntichain (g j) := by
    constructor <;> intro a b h
    · change (a.val : ℝ) < b.val
      exact_mod_cast h
    · change -(b.val : ℝ) < -(a.val : ℝ)
      exact neg_lt_neg (by exact_mod_cast h)
  have hc (j : ℕ) : ascendingAntichain (c j) := by
    constructor <;> intro a b h
    · change (j : ℝ) + a.val + 1 < (j : ℝ) + b.val + 1
      have hh : (a.val : ℝ) < b.val := by exact_mod_cast h
      linarith
    · change (j : ℝ) + 1 - b.val < (j : ℝ) + 1 - a.val
      have hh : (a.val : ℝ) < b.val := by exact_mod_cast h
      linarith
  have hsep (j : ℕ) (a b : Fin j) (d : Fin 2) : g j a d < c j b d := by
    have ha : (a.val : ℝ) < j := by exact_mod_cast a.isLt
    have hb : (b.val : ℝ) < j := by exact_mod_cast b.isLt
    have ha0 : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
    have hb0 : (0 : ℝ) ≤ b.val := Nat.cast_nonneg _
    fin_cases d
    · change (a.val : ℝ) < (j : ℝ) + b.val + 1
      linarith
    · change -(a.val : ℝ) < (j : ℝ) + 1 - b.val
      linarith
  have hzero : FinitelyPresented (M 0) ∧ ordinarySize (M 0) = 0 := planar_zero_size _ (by
    intro x
    have hx : x ∉ (antichainBandSupport (g 0) (c 0)).set := fun h =>
      let ⟨⟨j, _⟩, _⟩ := h
      j.elim0
    constructor
    intro a b
    have ha := a.property
    have hb := b.property
    simp only [ConvexSupport.value, ite_eq_right hx, Submodule.mem_bot] at ha hb
    exact Subtype.ext (ha.trans hb.symm))
  have h (j : ℕ) : ∃ h : FinitelyPresented (M j), ordinarySize (M j) ≤ 4 * j ∧ j ^ 2 ≤ 3 * rankSize h := by
    cases j with
    | zero => exact ⟨hzero.1, hzero.2.le, by simp⟩
    | succ j =>
      obtain ⟨hfp, ho, hr⟩ := lemma5_26 (k := k) (by omega) (by omega) (g (j + 1)) (c (j + 1))
        (hg _) (hc _) (hsep _)
      have hr' := hr.trans (lemma5_27 (n := 2) (by decide) hfp)
      refine ⟨hfp, ?_, ?_⟩
      · change ordinarySize (antichainBand (k := k) (g (j + 1)) (c (j + 1))) ≤ 4 * (j + 1)
        exact ho.trans_eq (by omega)
      · change (j + 1) ^ 2 ≤ (2 ^ 2 - 1) * rankSize hfp
        simpa only [pow_two] using hr'
  choose hM hb using h
  refine ⟨M, hM, fun j => ⟨(hb j).1, (hb j).2, ?_⟩, ?_⟩
  · have hh := Nat.pow_le_pow_left (hb j).1 2
    have hq := Nat.mul_le_mul_left 16 (hb j).2
    calc
      ordinarySize (M j) ^ 2 ≤ (4 * j) ^ 2 := hh
      _ = 16 * j ^ 2 := by ring
      _ ≤ 48 * rankSize (hM j) := by omega
  · intro b
    let j := 3 * (4 * b) ^ 125 + 1
    refine ⟨j, ?_⟩
    by_contra! hle
    have hu := proposition5_28_upper (n := 2) (by decide) (hM j)
    change rankSize (hM j) ≤ (4 * ordinarySize (M j)) ^ 125 at hu
    have ht := hu.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 hle) 125)
    have hj : j ≤ j ^ 2 := by
      rw [pow_two]
      exact (Nat.mul_one j).symm.le.trans (Nat.mul_le_mul_left j (by dsimp [j]; omega))
    have hf := hj.trans ((hb j).2.trans (Nat.mul_le_mul_left 3 ht))
    dsimp [j] at hf
    omega

def staircaseSupport (s : ℕ) : ConvexSupport (Grade 2) :=
  ⟨{x | 0 ≤ x ∧ ∃ j : Fin s, x 0 < (j.val + 1 : ℕ) ∧ x 1 < (s - j.val : ℕ)}, by
    rintro a b c ⟨ha, _⟩ ⟨_, j, hj₀, hj₁⟩ hab hbc
    exact ⟨ha.trans hab, j, (hbc 0).trans_lt hj₀, (hbc 1).trans_lt hj₁⟩⟩

def staircase (k : Type) [Field k] (s : ℕ) : PM 2 k := (staircaseSupport s).module k

private theorem staircase_complement (s : ℕ) (x : Grade 2) (hx : 0 ≤ x) :
    x ∉ (staircaseSupport s).set ↔
      ∃ i : Fin (s + 1), planar (i.val : ℝ) (s - i.val : ℕ) ≤ x := by
  constructor
  · intro h
    let A := Finset.univ.filter (fun i : Fin (s + 1) => (i.val : ℝ) ≤ x 0)
    have hA : A.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change ((0 : ℕ) : ℝ) ≤ x 0
      rw [Nat.cast_zero]
      exact hx 0⟩⟩
    let i := A.max' hA
    have h₀ := (Finset.mem_filter.mp (A.max'_mem hA)).2
    have h₁ : ((s - i.val : ℕ) : ℝ) ≤ x 1 := by
      by_cases hi : i.val < s
      · by_contra! hn
        have hlt : x 0 < ((i.val + 1 : ℕ) : ℝ) := by
          by_contra! hle
          have hj : (⟨i.val + 1, by omega⟩ : Fin (s + 1)) ∈ A :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
          have hle' := A.le_max' _ hj
          change i.val + 1 ≤ i.val at hle'
          omega
        exact h ⟨hx, ⟨i.val, hi⟩, hlt, hn⟩
      · have he : s - i.val = 0 := Nat.sub_eq_zero_of_le (by omega)
        rw [he, Nat.cast_zero]
        exact hx 1
    refine ⟨i, fun d => ?_⟩
    fin_cases d <;> assumption
  · rintro ⟨i, hi⟩ ⟨_, j, hj₀, hj₁⟩
    by_cases hij : i.val ≤ j.val
    · have hle : ((s - j.val : ℕ) : ℝ) ≤ (s - i.val : ℕ) := by
        exact_mod_cast Nat.sub_le_sub_left hij s
      exact (not_le_of_gt hj₁) (hle.trans (hi 1))
    · have hle : ((j.val + 1 : ℕ) : ℝ) ≤ i.val := by exact_mod_cast (show j.val + 1 ≤ i.val by omega)
      exact (not_le_of_gt hj₀) (hle.trans (hi 0))

private theorem staircase_deaths_antichain (s : ℕ) :
    ascendingAntichain (fun i : Fin (s + 1) => planar (i.val : ℝ) (s - i.val : ℕ)) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    change (i.val : ℝ) < j.val
    exact_mod_cast (show i.val < j.val from hij)
  · intro i j hij
    change ((s - j.val : ℕ) : ℝ) < (s - i.val : ℕ)
    have hi := i.isLt
    have hj := j.isLt
    have hh : i.val < j.val := hij
    exact_mod_cast (show s - j.val < s - i.val by omega)

private theorem staircase_alternating_rank (s : ℕ) {a b : Grade 2} (hab : a ≤ b) :
    let d (i : Fin (s + 1)) := planar (i.val : ℝ) (s - i.val : ℕ)
    let e (i : Fin s) := joinGrade (d i.castSucc) (d i.succ)
    rankAt (staircase k s) hab =
      (∑ i : Fin (s + 1), if 0 ≤ a ∧ ¬ d i ≤ b then (1 : ℤ) else 0) -
        (∑ i : Fin s, if 0 ≤ a ∧ ¬ e i ≤ b then (1 : ℤ) else 0) := by
  let d (i : Fin (s + 1)) := planar (i.val : ℝ) (s - i.val : ℕ)
  let e (i : Fin s) := joinGrade (d i.castSucc) (d i.succ)
  have he (i : Fin s) : e i ≤ b ↔ d i.castSucc ≤ b ∧ d i.succ ≤ b := by
    constructor
    · intro h
      exact ⟨fun z => (le_max_left _ _).trans (h z), fun z => (le_max_right _ _).trans (h z)⟩
    · exact fun h z => max_le (h.1 z) (h.2 z)
  have hr := support_rank_formula (k := k) (staircaseSupport s) hab
  have hS : a ∈ (staircaseSupport s).set ∧ b ∈ (staircaseSupport s).set ↔
      0 ≤ a ∧ ¬ ∃ i, d i ≤ b := by
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨ha.1, fun h => ((staircase_complement s b (ha.1.trans hab)).mpr h) hb⟩
    · rintro ⟨ha, hd⟩
      constructor
      · by_contra hx
        obtain ⟨i, hi⟩ := (staircase_complement s a ha).mp hx
        exact hd ⟨i, hi.trans hab⟩
      · by_contra hb
        exact hd ((staircase_complement s b (ha.trans hab)).mp hb)
  change rankAt (staircase k s) hab = _
  refine hr.trans ((if_congr hS rfl rfl).trans ?_)
  by_cases ha : 0 ≤ a
  · have h := consecutive_complement_indicator (fun i => d i ≤ b)
      (fun _ _ _ hij hjl => between_births (staircase_deaths_antichain s) hij hjl)
    refine (if_congr (and_iff_right ha) rfl rfl).trans (h.symm.trans ?_)
    apply congrArg₂ (· - ·)
    · exact Finset.sum_congr rfl (fun i _ => if_congr (and_iff_right ha).symm rfl rfl)
    · exact Finset.sum_congr rfl (fun i _ => if_congr
        ((not_congr (he i)).symm.trans (and_iff_right ha).symm) rfl rfl)
  · simp [ha]

open P2410_22242 in
set_option backward.isDefEq.respectTransparency false in
private theorem staircase_finitely_presented (s : ℕ) (hs : 0 < s) : FinitelyPresented (staircase k s) := by
  let g : Fin 1 → Grade 2 := fun _ => 0
  let d (i : Fin (s + 1)) := planar (i.val : ℝ) (s - i.val : ℕ)
  have hd (i : Fin (s + 1)) : 0 ≤ d i := by
    intro a
    fin_cases a <;> exact Nat.cast_nonneg _
  have h0 : (0 : Grade 2) ∈ (staircaseSupport s).set := by
    refine ⟨le_rfl, ⟨0, hs⟩, ?_, ?_⟩
    · change (0 : ℝ) < ((0 + 1 : ℕ) : ℝ)
      norm_num
    · change (0 : ℝ) < ((s - 0 : ℕ) : ℝ)
      exact_mod_cast (show 0 < s - 0 by simpa using hs)
  obtain ⟨ε, hε, hgen⟩ := support_free_augmentation (k := k) (staircaseSupport s) g
    (fun _ => h0) (fun _ hx => ⟨0, hx.1⟩)
  let V (x : Grade 2) (hx : 0 ≤ x) : (free k (Fin 1) g).obj x :=
    ((free k (Fin 1) g).map (homOfLE hx)).hom (gen _ g 0)
  let D := freeDesc (free k (Fin 1) g) d (fun i => V (d i) (hd i))
  refine ⟨⟨1, s + 1, g, d, D, ε, hε, ?_⟩⟩
  intro x
  have hv (w : (free k (Fin 1) g).obj x) (hx : 0 ≤ x) : w = w.val 0 • V x hx := by
    apply Subtype.ext
    change w.val = w.val 0 • Finsupp.single 0 1
    apply Finsupp.ext
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [Finsupp.smul_single]
  have hv0 (w : (free k (Fin 1) g).obj x) (hx : ¬ 0 ≤ x) : w = 0 := by
    apply Subtype.ext
    apply Finsupp.ext
    intro i
    have hw := w.property
    rw [Finsupp.mem_supported'] at hw
    exact hw i hx
  have hcol (i : Fin (s + 1)) (hi : d i ≤ x) :
      (D.app x).hom (((free k (Fin (s + 1)) d).map (homOfLE hi)).hom (gen _ d i)) =
        V x ((hd i).trans hi) := by
    rw [app_map_gen, show (D.app (d i)).hom (gen _ d i) = V (d i) (hd i) from freeDesc_gen _ _ _ i]
    apply Subtype.ext
    rfl
  by_cases hx : 0 ≤ x
  · by_cases hxs : x ∈ (staircaseSupport s).set
    · have hn : ¬ ∃ i, d i ≤ x := fun h => ((staircase_complement s x hx).mpr h) hxs
      apply le_antisymm
      · rintro _ ⟨w, rfl⟩
        exact mem_of_gens_supp D x _ w (fun i hi _ => False.elim (hn ⟨i, hi⟩))
      · intro w hw
        change (ε.app x).hom w = 0 at hw
        rw [hv w hx, map_smul] at hw
        have h := congrArg Subtype.val hw
        change w.val 0 * ((ε.app x).hom (V x hx)).val = (0 : k) at h
        have h' : ((ε.app x).hom (V x hx)).val = (1 : k) :=
          (hgen x 0 hx).trans (ite_eq_left hxs)
        rw [h', mul_one] at h
        rw [hv w hx, h, zero_smul]
        exact Submodule.zero_mem _
    · obtain ⟨i, hi⟩ := (staircase_complement s x hx).mp hxs
      have hker : LinearMap.ker (ε.app x).hom = ⊤ := by
        rw [LinearMap.ker_eq_top]
        apply LinearMap.ext
        intro w
        apply Subtype.ext
        change ((ε.app x).hom w).val = (0 : k)
        have h := ((ε.app x).hom w).property
        simpa only [ConvexSupport.value, ite_eq_right hxs, Submodule.mem_bot] using h
      rw [hker]
      apply LinearMap.range_eq_top.mpr
      intro w
      refine ⟨w.val 0 • ((free k (Fin (s + 1)) d).map (homOfLE hi)).hom (gen _ d i), ?_⟩
      rw [map_smul, hcol, ← hv]
  · apply le_antisymm <;> intro w hw <;> rw [hv0 w hx] <;> exact Submodule.zero_mem _

open P2410_22242 in
private theorem planar_size_of_two_step {M : PM 2 k} {a b c : ℕ}
    {g : Fin a → Grade 2} {d : Fin b → Grade 2} {e : Fin c → Grade 2}
    (ε : free k (Fin a) g ⟶ M) (D : free k (Fin b) d ⟶ free k (Fin a) g)
    (E : free k (Fin c) e ⟶ free k (Fin b) d)
    (hε : IsSurj ε) (hD : ExactAt D ε) (hE : ExactAt E D) (hmono : IsInj E)
    (hbirth₀ : ∀ i, Function.Injective (ε.app (g i)).hom)
    (hbirth₁ : ∀ j, Function.Injective (D.app (d j)).hom) : ordinarySize M = a + b + c := by
  let A : ℕ → Type := fun | 0 => Fin a | 1 => Fin b | 2 => Fin c | _ + 3 => Empty
  let G : ∀ i, A i → Grade 2 := fun | 0 => g | 1 => d | 2 => e | _ + 3 => Empty.elim
  let R : Resolution M := ⟨A, G, ε, fun | 0 => D | 1 => E | _ + 2 => 0⟩
  have hfin : ∀ j, Finite (R.I j) := by
    rintro (_ | _ | _ | j)
    · exact inferInstanceAs (Finite (Fin a))
    · exact inferInstanceAs (Finite (Fin b))
    · exact inferInstanceAs (Finite (Fin c))
    · exact inferInstanceAs (Finite Empty)
  have htail : ∀ j, 2 < j → IsEmpty (R.I j) := by
    rintro (_ | _ | _ | j) hj
    · omega
    · omega
    · omega
    · exact inferInstanceAs (IsEmpty Empty)
  have hmin : MinimalResolution R := by
    intro j
    refine ⟨fun i _ => hfin i, planar_cover_of_injective_at_birth ε
      (fun r => LinearMap.range_eq_top.mpr (hε r)) hbirth₀, ?_⟩
    rintro (_ | _ | i) hij
    · exact planar_cover_of_injective_at_birth D hD hbirth₁
    · exact planar_cover_of_injective_at_birth E hE (fun j => hmono (e j))
    · have hzero (r : Grade 2) : R.kerAt (i + 2) r = ⊥ := by
        rw [Resolution.kerAt, LinearMap.ker_eq_bot]
        cases i with
        | zero => exact hmono r
        | succ i =>
          haveI : IsEmpty (R.I (i + 3)) := htail _ (by omega)
          haveI : Subsingleton (R.I (i + 3) →₀ k) := inferInstance
          exact fun _ _ _ => Subtype.ext (Subsingleton.elim _ _)
      have hcov : Covers (R.d (i + 2)) (R.kerAt (i + 2)) := by
        intro r
        rw [hzero]
        change LinearMap.range ((0 : free k (R.I (i + 3)) (R.g (i + 3)) ⟶
          free k (R.I (i + 2)) (R.g (i + 2))).app r).hom = ⊥
        simp
      haveI : Finite (R.I (i + 3)) := hfin _
      exact planar_cover_of_injective_at_birth _ hcov (fun v => (htail _ (by omega)).false v |>.elim)
  have hlen : FreeLengthAtMost R 2 := ⟨fun i => isRes_of_isMinRes (hmin i), htail⟩
  have cards (i : ℕ) (hi : i ≤ 2) : (layerBarcode R i (hlen.1 2 |>.1 i hi)).card = Nat.card (R.I i) := by
    have := hlen.1 2 |>.1 i hi
    let := Fintype.ofFinite (R.I i)
    change (barcode (R.g i)).card = Nat.card (R.I i)
    simp [barcode, Nat.card_eq_fintype_card]
  have heq : bettiBarcode M = ⟨layerBarcode R 0 (hlen.1 2 |>.1 0 (by decide)) +
      layerBarcode R 2 (hlen.1 2 |>.1 2 le_rfl), layerBarcode R 1 (hlen.1 2 |>.1 1 (by decide))⟩ := by
    rw [bettiBarcode_eq R hlen hmin]
    simp [resolutionBarcode, Fin.sum_univ_three]
  rw [ordinarySize, heq]
  change (layerBarcode R 0 (hlen.1 2 |>.1 0 (by decide)) +
    layerBarcode R 2 (hlen.1 2 |>.1 2 le_rfl)).card +
      (layerBarcode R 1 (hlen.1 2 |>.1 1 (by decide))).card = _
  rw [Multiset.card_add, cards 0 (by decide), cards 2 le_rfl, cards 1 (by decide)]
  change Nat.card (Fin a) + Nat.card (Fin c) + Nat.card (Fin b) = _
  simp only [Nat.card_fin]
  omega

open P2410_22242 in
private theorem staircase_ordinary_size (s : ℕ) (hs : 0 < s) :
    ordinarySize (staircase k s) = 2 * s + 2 := by
  let g : Fin 1 → Grade 2 := fun _ => 0
  let d (i : Fin (s + 1)) := planar (i.val : ℝ) (s - i.val : ℕ)
  have hd : ascendingAntichain d := staircase_deaths_antichain s
  let S (m : ℕ) (a : Fin m → Grade 2) := upsetSupport {x | ∃ j, a j ≤ x}
    (fun _ _ hab ⟨j, hj⟩ => ⟨j, hj.trans hab⟩)
  have hd₀ (i : Fin (s + 1)) : 0 ≤ d i := by
    intro a
    fin_cases a <;> exact Nat.cast_nonneg _
  have h0 : (0 : Grade 2) ∈ (staircaseSupport s).set := by
    refine ⟨le_rfl, ⟨0, hs⟩, ?_, ?_⟩
    · change (0 : ℝ) < ((0 + 1 : ℕ) : ℝ)
      norm_num
    · change (0 : ℝ) < ((s - 0 : ℕ) : ℝ)
      exact_mod_cast (show 0 < s - 0 by simpa using hs)
  obtain ⟨i, q, hi, hq, hqi, hq0⟩ := support_partition (k := k) (U := S 1 g) (V := S (s + 1) d)
    (fun _ _ hab ⟨j, hj⟩ => ⟨j, hj.trans hab⟩)
    (fun _ ⟨j, hj⟩ => ⟨0, (hd₀ j).trans hj⟩) (W := staircaseSupport s) (by
      intro x
      change x ∈ (staircaseSupport s).set ↔ (∃ j, g j ≤ x) ∧ ¬ ∃ j, d j ≤ x
      constructor
      · intro hx
        exact ⟨⟨0, hx.1⟩, fun h => ((staircase_complement s x hx.1).mpr h) hx⟩
      · rintro ⟨⟨j, hj⟩, hn⟩
        by_contra! h
        exact hn ((staircase_complement s x hj).mp h))
  obtain ⟨ε, D, hε, hDmono, hD, hb⟩ := generated_upset_presentation (k := k) (show 1 ≤ s + 1 by omega) d hd
  obtain ⟨η, T, hη, _, hT, hb₀⟩ := generated_upset_presentation (k := k) (by decide : 1 ≤ 1) g (by
    refine ⟨?_, ?_⟩ <;> intro a b h <;> exact (h.ne (Subsingleton.elim _ _)).elim)
  have hηi : IsInj η := by
    intro x
    apply LinearMap.ker_eq_bot.mp
    rw [← hT x]
    rw [LinearMap.range_eq_bot]
    apply LinearMap.ext
    intro v
    haveI : Subsingleton (Fin (1 - 1) →₀ k) := inferInstanceAs (Subsingleton (Fin 0 →₀ k))
    rw [show v = 0 from Subtype.ext (Subsingleton.elim _ _), map_zero, LinearMap.zero_apply]
  obtain ⟨v, hv⟩ := lemma2_4 η hη d (ε ≫ i)
  have hv' (x : Grade 2) (w : (free k (Fin (s + 1)) d).obj x) :
      (η.app x).hom ((v.app x).hom w) = (i.app x).hom ((ε.app x).hom w) := comp_eq_apply hv x w
  have hv₀ (j : Fin (s + 1)) : Function.Injective (v.app (d j)).hom := by
    intro a b h
    apply hb j
    apply hi (d j)
    rw [← hv', ← hv', h]
  have hvexact : ExactAt D v := by
    intro x
    rw [hD x]
    ext w
    simp only [LinearMap.mem_ker]
    constructor
    · intro h
      apply hηi x
      exact (hv' x w).trans ((congrArg (i.app x).hom h).trans ((map_zero _).trans (map_zero _).symm))
    · intro h
      apply hi x
      exact (hv' x w).symm.trans ((congrArg (η.app x).hom h).trans ((map_zero _).trans (map_zero _).symm))
  have hvq : ExactAt v (η ≫ q) := by
    intro x
    ext w
    constructor
    · rintro ⟨u, rfl⟩
      change (q.app x).hom ((η.app x).hom ((v.app x).hom u)) = 0
      rw [hv']
      exact LinearMap.mem_ker.mp (hqi x ▸ LinearMap.mem_range_self _ _)
    · intro h
      obtain ⟨z, hz⟩ : (η.app x).hom w ∈ LinearMap.range (i.app x).hom := by
        rw [hqi x]
        exact h
      obtain ⟨a, ha⟩ := hε x z
      exact ⟨a, hηi x ((hv' x a).trans (by rw [ha, hz]))⟩
  have hqη : IsSurj (η ≫ q) := fun x => (hq x).comp (hη x)
  have hbη (j : Fin 1) : Function.Injective ((η ≫ q).app (g j)).hom :=
    (hq0 (g j) h0).comp (hηi _)
  have h := planar_size_of_two_step (η ≫ q) v D hqη hvq hvexact hDmono hbη hv₀
  change ordinarySize (staircase k s) = 1 + (s + 1) + (s + 1 - 1) at h
  omega

private def staircaseHook (x y : ℕ) (h : 0 < x + y) : GradeInterval 2 :=
  (show Hook (Grade 2) from ⟨0, ↑(planar x y), WithTop.coe_lt_coe.mpr (lt_of_le_not_ge
    (fun i => by
      change (0 : ℝ) ≤ planar x y i
      fin_cases i <;> simp [planar]) (fun hc => by
      have hx := hc 0
      have hy := hc 1
      change ((x : ℝ) ≤ 0) at hx
      change ((y : ℝ) ≤ 0) at hy
      have hx' : x = 0 := by exact_mod_cast (le_antisymm hx (Nat.cast_nonneg x))
      have hy' : y = 0 := by exact_mod_cast (le_antisymm hy (Nat.cast_nonneg y))
      omega))⟩).interval

private theorem staircase_hook_endpoints (x y : ℕ) (h : 0 < x + y) :
    ∃ H : Hook (Grade 2), H.birth = 0 ∧ H.death = ↑(planar x y) ∧ H.interval = staircaseHook x y h := by
  have hle : (0 : Grade 2) ≤ planar x y := by
    intro d
    fin_cases d <;> exact Nat.cast_nonneg _
  have hn : ¬ planar x y ≤ (0 : Grade 2) := by
    intro hh
    have hx := hh 0
    have hy := hh 1
    change (x : ℝ) ≤ 0 at hx
    change (y : ℝ) ≤ 0 at hy
    have hx' : x = 0 := by exact_mod_cast (le_antisymm hx (Nat.cast_nonneg x))
    have hy' : y = 0 := by exact_mod_cast (le_antisymm hy (Nat.cast_nonneg y))
    omega
  exact ⟨⟨0, ↑(planar x y), WithTop.coe_lt_coe.mpr (lt_of_le_not_ge hle hn)⟩, rfl, rfl, rfl⟩

private theorem hook_restriction_column {H J : Hook (Grade 2)} (hbirth : J.birth ≤ H.birth)
    (hdeath : J.death ≤ H.death) :
    ∃ q : H.module k ⟶ J.module k, ∀ x (v : intervalValue k H.interval x),
      (((q.app x).hom v).val : k) = if x ∈ J.support then v.val else 0 := by
  apply support_truncate (U := H.convexSupport) (W := J.convexSupport)
  intro x y hxy hx hy
  exact ⟨⟨hbirth.trans hx.1, fun hd => hy.2 (hd.trans (WithTop.coe_le_coe.mpr hxy))⟩,
    ⟨hx.1.trans hxy, fun hd => hy.2 (hdeath.trans hd)⟩⟩

private theorem staircase_hook_column (s : ℕ) (i : Fin (s + 1)) {H : Hook (Grade 2)}
    (hH : H.birth = 0) (hd : H.death = ↑(planar (i.val : ℝ) (s - i.val : ℕ))) :
    ∃ q : H.module k ⟶ staircase k s, ∀ x (v : intervalValue k H.interval x),
      (((q.app x).hom v).val : k) = if x ∈ (staircaseSupport s).set then v.val else 0 := by
  have h₁ : (staircaseSupport s).set ⊆ H.convexSupport.set := by
    intro x hx
    refine ⟨hH.symm ▸ hx.1, fun hn => ?_⟩
    have hnx := (staircase_complement s x hx.1).mpr ⟨i, WithTop.coe_le_coe.mp (hd ▸ hn)⟩
    exact hnx hx
  have h₂ : ∀ ⦃x y⦄, x ≤ y → x ∈ H.convexSupport.set → y ∈ (staircaseSupport s).set →
      x ∈ (staircaseSupport s).set := by
    intro x y hxy hx hy
    by_contra hnx
    have hx₀ : 0 ≤ x := hH ▸ hx.1
    obtain ⟨j, hj⟩ := (staircase_complement s x hx₀).mp hnx
    exact (staircase_complement s y hy.1).mpr ⟨j, hj.trans hxy⟩ hy
  exact support_truncate (k := k) (U := H.convexSupport) (W := staircaseSupport s)
    (fun {_ _} hxy hx hy => ⟨h₂ hxy hx hy, h₁ hy⟩)

set_option backward.isDefEq.respectTransparency false in
private theorem planar_hook_ext_birth {H : Hook (Grade 2)} {M : PM 2 k} (f g : H.module k ⟶ M)
    (hfg : f.app H.birth = g.app H.birth) : f = g := by
  apply NatTrans.ext
  funext x
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change intervalValue k H.interval x at v
  by_cases hx : x ∈ H.support
  · let u : intervalValue k H.interval H.birth := ⟨v.val, by
      rw [intervalValue, ite_eq_left (show H.birth ∈ H.interval.support from H.birth_mem)]
      exact Submodule.mem_top⟩
    let a := homOfLE hx.1
    have hu : (intervalMap H.interval (k := k) a).hom u = v := by
      apply Subtype.ext
      simp [intervalMap, show x ∈ H.interval.support from hx, u]
    have hf := congrArg (fun z => z.hom u) (f.naturality a)
    have hg := congrArg (fun z => z.hom u) (g.naturality a)
    change (f.app x).hom ((intervalMap H.interval a).hom u) = (M.map a).hom ((f.app H.birth).hom u) at hf
    change (g.app x).hom ((intervalMap H.interval a).hom u) = (M.map a).hom ((g.app H.birth).hom u) at hg
    rw [hu, hfg] at hf
    rw [hu] at hg
    exact hf.trans hg.symm
  · have he : intervalValue k H.interval x = ⊥ := ite_eq_right hx
    have hv : (v.val : k) ∈ (⊥ : Submodule k k) := he ▸ v.property
    rw [show v = 0 from Subtype.ext ((Submodule.mem_bot k).mp hv), map_zero, map_zero]

set_option backward.isDefEq.respectTransparency false in
private theorem zero_birth_hook_hom_zero {H J : Hook (Grade 2)} (hH : H.birth = 0) (hJ : J.birth = 0)
    {d : Grade 2} (hd : H.death = ↑d) (hj : ¬ J.death ≤ ↑d) (f : H.module k ⟶ J.module k) : f = 0 := by
  apply planar_hook_ext_birth f 0
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change intervalValue k H.interval H.birth at v
  have hle : H.birth ≤ d := WithTop.coe_le_coe.mp (hd ▸ H.birth_lt_death.le)
  let a := homOfLE hle
  have hJd : d ∈ J.interval.support := ⟨hJ.symm ▸ (hH ▸ hle), hj⟩
  have hHd : d ∉ H.interval.support := fun hh => hh.2 (hd ▸ le_rfl)
  have hn : (intervalMap H.interval a).hom v = 0 := by simp [intervalMap, hHd]
  have hf := congrArg (fun z => z.hom v) (f.naturality a)
  change (f.app d).hom ((intervalMap H.interval a).hom v) = (intervalMap J.interval a).hom ((f.app H.birth).hom v) at hf
  rw [hn, map_zero] at hf
  apply Subtype.ext
  have he := congrArg Subtype.val hf
  simpa [intervalMap, hJd] using he.symm

private theorem staircase_hook_sum_minimal (s : ℕ) (H : Fin (s + 1) → Hook (Grade 2))
    (hb : ∀ i, (H i).birth = 0) (hd : ∀ i, (H i).death = ↑(planar (i.val : ℝ) (s - i.val : ℕ))) :
    let F (i : Fin (s + 1)) := (H i).module k
    ∀ (q : (⨁ F) ⟶ staircase k s),
      (∀ i, Function.Injective (((biproduct.ι F i ≫ q).app (H i).birth).hom)) →
      ∀ (f : (⨁ F) ⟶ (⨁ F)), f ≫ q = q → IsIso f := by
  intro F q hq f hf
  let D (i : Fin (s + 1)) := biproduct.ι F i ≫ f ≫ biproduct.π F i
  have hoff (i j : Fin (s + 1)) (hij : i ≠ j) : biproduct.ι F i ≫ f ≫ biproduct.π F j = 0 := by
    apply zero_birth_hook_hom_zero (hb i) (hb j) (hd i)
    rw [hd j, WithTop.coe_le_coe]
    exact fun h => hij (incomparable_births (staircase_deaths_antichain s) h).symm
  have hcol (i : Fin (s + 1)) : biproduct.ι F i ≫ f = D i ≫ biproduct.ι F i := by
    apply biproduct.hom_ext
    intro j
    simp only [Category.assoc]
    by_cases hij : i = j
    · subst j
      rw [biproduct.ι_π_self, Category.comp_id]
    · rw [biproduct.ι_π_ne F hij, comp_zero, hoff _ _ hij]
  have hdiag (i : Fin (s + 1)) : D i = 𝟙 (F i) := by
    apply planar_hook_ext_birth
    have he : D i ≫ (biproduct.ι F i ≫ q) = biproduct.ι F i ≫ q := by
      rw [← Category.assoc, ← hcol, Category.assoc, hf]
    letI : Mono ((biproduct.ι F i ≫ q).app (H i).birth) := (ModuleCat.mono_iff_injective _).mpr (hq i)
    apply (cancel_mono ((biproduct.ι F i ≫ q).app (H i).birth)).mp
    change (D i).app (H i).birth ≫ (biproduct.ι F i ≫ q).app (H i).birth =
      𝟙 ((F i).obj (H i).birth) ≫ (biproduct.ι F i ≫ q).app (H i).birth
    rw [Category.id_comp]
    exact congrArg (fun g => g.app (H i).birth) he
  have hf' : f = 𝟙 _ := by
    apply biproduct.hom_ext'
    intro i
    rw [hcol, hdiag, Category.id_comp, Category.comp_id]
  rw [hf']
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem staircase_hook_sum_lifts (s : ℕ) (H : Fin (s + 1) → Hook (Grade 2))
    (hb : ∀ i, (H i).birth = 0) (hd : ∀ i, (H i).death = ↑(planar (i.val : ℝ) (s - i.val : ℕ))) :
    let F (i : Fin (s + 1)) := (H i).module k
    ∀ (q : (⨁ F) ⟶ staircase k s),
      (∀ i x (v : intervalValue k (H i).interval x), (((biproduct.ι F i ≫ q).app x).hom v).val =
        if x ∈ (staircaseSupport s).set then v.val else 0) →
      ∀ (Z : Hook (Grade 2)) (f : Z.module k ⟶ staircase k s),
        ∃ g : Z.module k ⟶ (⨁ F), g ≫ q = f := by
  intro F q hq Z f
  by_cases hz : f.app Z.birth = 0
  · exact ⟨0, by simpa only [zero_comp] using (planar_hook_ext_birth f 0 hz).symm⟩
  have hZ : Z.birth ∈ (staircaseSupport s).set := by
    by_contra hn
    apply hz
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    let u : (staircaseSupport s).value k Z.birth := (f.app Z.birth).hom v
    have he : (staircaseSupport s).value k Z.birth = ⊥ := ite_eq_right hn
    have hu : (u.val : k) ∈ (⊥ : Submodule k k) := he ▸ u.property
    exact Subtype.ext ((Submodule.mem_bot k).mp hu)
  obtain ⟨i, hi⟩ : ∃ i, (H i).death ≤ Z.death := by
    by_cases ht : Z.death = ⊤
    · exact ⟨0, ht.symm ▸ le_top⟩
    obtain ⟨d, hdz⟩ := WithTop.ne_top_iff_exists.mp ht
    have hdz' : Z.death = (d : WithTop (Grade 2)) := hdz.symm
    have hle : Z.birth ≤ d := WithTop.coe_le_coe.mp (hdz' ▸ Z.birth_lt_death.le)
    have hn : d ∉ (staircaseSupport s).set := by
      intro hM
      let a := homOfLE hle
      have hmap : (Z.module k).map a = 0 := by
        have he : d ∉ Z.interval.support := fun h => h.2 (hdz' ▸ le_rfl)
        simp [Hook.module, intervalModule, intervalMap, he]
      have hmono : Mono ((staircase k s).map a) := by
        apply (ModuleCat.mono_iff_injective _).mpr
        change Function.Injective ((staircaseSupport s).map (k := k) a).hom
        simp only [ConvexSupport.map, dite_eq_left hM]
        intro v w he
        exact Subtype.ext (congrArg (fun y : (staircaseSupport s).value k d => y.val) he)
      have he := f.naturality a
      rw [hmap, zero_comp] at he
      apply hz
      apply (cancel_mono ((staircase k s).map a)).mp
      simpa only [zero_comp] using he.symm
    obtain ⟨i, hi⟩ := (staircase_complement s d (hZ.1.trans hle)).mp hn
    exact ⟨i, by rw [hd i, hdz', WithTop.coe_le_coe]; exact hi⟩
  have hJ : Z.birth ∈ (H i).support := by
    refine ⟨(hb i).symm ▸ hZ.1, fun h => ?_⟩
    exact ((staircase_complement s Z.birth hZ.1).mpr ⟨i, WithTop.coe_le_coe.mp (hd i ▸ h)⟩) hZ
  obtain ⟨u, hu⟩ := hook_restriction_column (k := k) ((hb i).symm ▸ hZ.1) hi
  let e : intervalValue k Z.interval Z.birth := ⟨1, by simp [intervalValue, show Z.birth ∈ Z.interval.support from Z.birth_mem]⟩
  let c : k := (((f.app Z.birth).hom e).val : k)
  refine ⟨(c • u) ≫ biproduct.ι F i, ?_⟩
  rw [Category.assoc]
  apply planar_hook_ext_birth
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change intervalValue k Z.interval Z.birth at v
  apply Subtype.ext
  change (((biproduct.ι F i ≫ q).app Z.birth).hom (c • (u.app Z.birth).hom v)).val = ((f.app Z.birth).hom v).val
  rw [hq i, if_pos hZ]
  change c * (((u.app Z.birth).hom v).val) = _
  rw [hu, if_pos hJ]
  have hv : v = v.val • e := Subtype.ext (mul_one _).symm
  conv_rhs => rw [hv, map_smul]
  exact mul_comm c v.val

open P2410_22242 in
set_option backward.isDefEq.respectTransparency false in
private theorem staircase_hook_augmentation (s : ℕ) (H : Fin (s + 1) → Hook (Grade 2))
    (hb : ∀ i, (H i).birth = 0) (hd : ∀ i, (H i).death = ↑(planar (i.val : ℝ) (s - i.val : ℕ))) :
    let F (i : Fin (s + 1)) := (H i).module k
    ∃ q : (⨁ F) ⟶ staircase k s,
      (∀ i x (v : intervalValue k (H i).interval x), (((biproduct.ι F i ≫ q).app x).hom v).val =
        if x ∈ (staircaseSupport s).set then v.val else 0) ∧ IsSurj q ∧
      (∀ (f : (⨁ F) ⟶ (⨁ F)), f ≫ q = q → IsIso f) ∧
      (∀ (Z : Hook (Grade 2)) (f : Z.module k ⟶ staircase k s),
        ∃ g : Z.module k ⟶ (⨁ F), g ≫ q = f) := by
  intro F
  have hex (i : Fin (s + 1)) := staircase_hook_column (k := k) s i (hb i) (hd i)
  choose p hp using hex
  let q : (⨁ F) ⟶ staircase k s := biproduct.desc p
  have hq (i : Fin (s + 1)) (x : Grade 2) (v : intervalValue k (H i).interval x) :
      (((biproduct.ι F i ≫ q).app x).hom v).val = if x ∈ (staircaseSupport s).set then v.val else 0 := by
    change (((biproduct.ι F i ≫ biproduct.desc p).app x).hom v).val = _
    rw [biproduct.ι_desc]
    exact hp i x v
  have hqsurj : IsSurj q := by
    intro x v
    by_cases hx : x ∈ (staircaseSupport s).set
    · let i : Fin (s + 1) := 0
      have hi : x ∈ (H i).interval.support := by
        refine ⟨(hb i).symm ▸ hx.1, fun h => ?_⟩
        exact ((staircase_complement s x hx.1).mpr ⟨i, WithTop.coe_le_coe.mp (hd i ▸ h)⟩) hx
      let u : intervalValue k (H i).interval x := ⟨v.val, by simp [intervalValue, hi]⟩
      refine ⟨((biproduct.ι F i).app x).hom u, ?_⟩
      exact Subtype.ext ((hq i x u).trans (if_pos hx))
    · have he : (staircaseSupport s).value k x = ⊥ := ite_eq_right hx
      have hv : (v.val : k) ∈ (⊥ : Submodule k k) := he ▸ v.property
      exact ⟨0, ((q.app x).hom.map_zero).trans (Subtype.ext ((Submodule.mem_bot k).mp hv).symm)⟩
  have hinj (i : Fin (s + 1)) : Function.Injective (((biproduct.ι F i ≫ q).app (H i).birth).hom) := by
    intro x y he
    have h0 : (H i).birth ∈ (staircaseSupport s).set := by
      rw [hb i]
      by_contra hn
      obtain ⟨j, hj⟩ := (staircase_complement s 0 le_rfl).mp hn
      have hj' : (H j).death ≤ ((H j).birth : WithTop (Grade 2)) := by
        rw [hd j, hb j, WithTop.coe_le_coe]
        exact hj
      exact (H j).birth_lt_death.not_ge hj'
    apply Subtype.ext
    exact ((hq i _ x).trans (if_pos h0)).symm.trans
      ((congrArg Subtype.val he).trans ((hq i _ y).trans (if_pos h0)))
  exact ⟨q, hq, hqsurj, staircase_hook_sum_minimal (k := k) s H hb hd q hinj,
    staircase_hook_sum_lifts (k := k) s H hb hd q hq⟩

set_option backward.isDefEq.respectTransparency false in
private theorem staircase_hook_differential (s : ℕ) (H : Fin (s + 1) → Hook (Grade 2))
    (J : Fin s → Hook (Grade 2)) (hH : ∀ i, (H i).birth = 0) (hJ : ∀ i, (J i).birth = 0)
    (hE : ∀ i, (H i.castSucc).death ≤ (J i).death ∧ (H i.succ).death ≤ (J i).death) :
    let F (i : Fin (s + 1)) := (H i).module k
    let G (i : Fin s) := (J i).module k
    ∀ (q : (⨁ F) ⟶ staircase k s),
      (∀ i x (v : intervalValue k (H i).interval x), (((biproduct.ι F i ≫ q).app x).hom v).val =
        if x ∈ (staircaseSupport s).set then v.val else 0) →
      ∃ (D : (⨁ G) ⟶ (⨁ F)) (l : ∀ i, G i ⟶ F i.castSucc) (r : ∀ i, G i ⟶ F i.succ),
        D ≫ q = 0 ∧ (∀ i, biproduct.ι G i ≫ D = l i ≫ biproduct.ι F i.castSucc - r i ≫ biproduct.ι F i.succ) ∧
        (∀ i x (v : intervalValue k (J i).interval x), (((l i).app x).hom v).val =
          if x ∈ (H i.castSucc).support then v.val else 0) ∧
        (∀ i x (v : intervalValue k (J i).interval x), (((r i).app x).hom v).val =
          if x ∈ (H i.succ).support then v.val else 0) := by
  intro F G q hq
  have hexl (i : Fin s) := hook_restriction_column (k := k)
    (show (H i.castSucc).birth ≤ (J i).birth by rw [hH, hJ]) (hE i).1
  have hexr (i : Fin s) := hook_restriction_column (k := k)
    (show (H i.succ).birth ≤ (J i).birth by rw [hH, hJ]) (hE i).2
  choose l hl using hexl
  choose r hr using hexr
  let D : (⨁ G) ⟶ (⨁ F) := biproduct.desc (fun i => l i ≫ biproduct.ι F i.castSucc - r i ≫ biproduct.ι F i.succ)
  have hD (i : Fin s) : biproduct.ι G i ≫ D = l i ≫ biproduct.ι F i.castSucc - r i ≫ biproduct.ι F i.succ :=
    biproduct.ι_desc _ _
  refine ⟨D, l, r, ?_, hD, hl, hr⟩
  apply biproduct.hom_ext'
  intro i
  rw [← Category.assoc, hD, Preadditive.sub_comp, Category.assoc, Category.assoc, comp_zero, sub_eq_zero]
  apply planar_hook_ext_birth
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change intervalValue k (J i).interval (J i).birth at v
  apply Subtype.ext
  change (((biproduct.ι F i.castSucc ≫ q).app (J i).birth).hom (((l i).app (J i).birth).hom v)).val =
    (((biproduct.ι F i.succ ≫ q).app (J i).birth).hom (((r i).app (J i).birth).hom v)).val
  rw [hq, hq, hl, hr]
  have h₁ : (J i).birth ∈ (H i.castSucc).support := by rw [hJ, ← hH i.castSucc]; exact (H i.castSucc).birth_mem
  have h₂ : (J i).birth ∈ (H i.succ).support := by rw [hJ, ← hH i.succ]; exact (H i.succ).birth_mem
  rw [ite_eq_left h₁, ite_eq_left h₂]

private theorem hook_biproduct_finrank {I : Type} [Fintype I] (H : I → Hook (Grade 2)) (x : Grade 2) :
    Module.finrank k ((⨁ fun i => (H i).module k).obj x) = ∑ i, if x ∈ (H i).support then 1 else 0 := by
  let F (i : I) := (H i).module k
  let E := (evaluation (Grade 2) (ModuleCat k)).obj x
  let e : (⨁ F).obj x ≅ ModuleCat.of k (∀ i : I, (F i).obj x) :=
    E.mapBiproduct F ≪≫ ModuleCat.biproductIsoPi (fun i => (F i).obj x)
  have finiteObj (i : I) : Module.Finite k ((F i).obj x) := by
    change Module.Finite k (intervalValue k (H i).interval x)
    infer_instance
  change Module.finrank k ((⨁ F).obj x) = _
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro i _
  change Module.finrank k (intervalValue k (H i).interval x) = _
  by_cases h : x ∈ (H i).support
  · rw [show intervalValue k (H i).interval x = ⊤ from ite_eq_left h, finrank_top, CommSemiring.finrank_self, ite_eq_left h]
  · rw [show intervalValue k (H i).interval x = ⊥ from ite_eq_right h, finrank_bot, ite_eq_right h]

open P2410_22242 in
private theorem staircase_hook_exact_apps (s : ℕ) (H : Fin (s + 1) → Hook (Grade 2))
    (J : Fin s → Hook (Grade 2)) (hH : ∀ i, (H i).birth = 0) (hJ : ∀ i, (J i).birth = 0)
    (hD : ∀ i, (H i).death = ↑(planar (i.val : ℝ) (s - i.val : ℕ)))
    (hE : ∀ i, (J i).death = ↑(joinGrade (planar (i.castSucc.val : ℝ) (s - i.castSucc.val : ℕ))
      (planar (i.succ.val : ℝ) (s - i.succ.val : ℕ)))) :
    let F (i : Fin (s + 1)) := (H i).module k
    let G (i : Fin s) := (J i).module k
    ∀ (D : (⨁ G) ⟶ (⨁ F)) (q : (⨁ F) ⟶ staircase k s), D ≫ q = 0 →
      IsInj D → IsSurj q → ExactAt D q := by
  intro F G D q hcomp hinj hsurj x
  let a := (D.app x).hom
  let b := (q.app x).hom
  change LinearMap.range a = LinearMap.ker b
  let U := (⨁ F).obj x
  have hfinite (i : Fin (s + 1)) : Module.Finite k ((F i).obj x) := by
    change Module.Finite k (intervalValue k (H i).interval x)
    infer_instance
  let e : U ≅ ModuleCat.of k (∀ i, (F i).obj x) :=
    ((evaluation (Grade 2) (ModuleCat k)).obj x).mapBiproduct F ≪≫ ModuleCat.biproductIsoPi (fun i => (F i).obj x)
  letI : Module.Finite k U := Module.Finite.of_surjective e.inv.hom
    ((ConcreteCategory.isIso_iff_bijective e.inv).mp inferInstance).2
  have hf := hook_biproduct_finrank (k := k) H x
  have hg := hook_biproduct_finrank (k := k) J x
  have hr := staircase_alternating_rank (k := k) s (show x ≤ x from le_rfl)
  have hrank : rankAt (staircase k s) (show x ≤ x from le_rfl) = (Module.finrank k ((staircase k s).obj x) : ℤ) := by
    unfold rankAt
    rw [show homOfLE (show x ≤ x from le_rfl) = 𝟙 x from Subsingleton.elim _ _, (staircase k s).map_id x]
    change (Module.finrank k (LinearMap.range (LinearMap.id : _ →ₗ[k] _)) : ℤ) = _
    rw [LinearMap.range_id, finrank_top]
  have hv (i : Fin (s + 1)) : x ∈ (H i).support ↔ 0 ≤ x ∧ ¬ planar (i.val : ℝ) (s - i.val : ℕ) ≤ x := by
    change ((H i).birth ≤ x ∧ ¬ (H i).death ≤ ↑x) ↔ _
    rw [hH i, hD i, WithTop.coe_le_coe]
  have hw (i : Fin s) : x ∈ (J i).support ↔
      0 ≤ x ∧ ¬ joinGrade (planar (i.castSucc.val : ℝ) (s - i.castSucc.val : ℕ))
        (planar (i.succ.val : ℝ) (s - i.succ.val : ℕ)) ≤ x := by
    change ((J i).birth ≤ x ∧ ¬ (J i).death ≤ ↑x) ↔ _
    rw [hJ i, hE i, WithTop.coe_le_coe]
  have hf' := congrArg (fun t : ℕ => (t : ℤ)) hf
  have hg' := congrArg (fun t : ℕ => (t : ℤ)) hg
  push_cast at hf' hg'
  have hsum : (Module.finrank k U : ℤ) = (Module.finrank k ((⨁ G).obj x) : ℤ) +
      (Module.finrank k ((staircase k s).obj x) : ℤ) := by
    have h₁ := hf'.trans (Finset.sum_congr rfl (fun i _ => if_congr (hv i) rfl rfl))
    have h₂ := hg'.trans (Finset.sum_congr rfl (fun i _ => if_congr (hw i) rfl rfl))
    change (Module.finrank k U : ℤ) = _ at h₁
    change (Module.finrank k ((⨁ G).obj x) : ℤ) = _ at h₂
    dsimp only at hr
    rw [hrank, ← h₁, ← h₂] at hr
    exact by omega
  have ha : Module.finrank k (LinearMap.range a) = Module.finrank k ((⨁ G).obj x) :=
    LinearMap.finrank_range_of_inj (show Function.Injective a from hinj x)
  have hb : Module.finrank k (LinearMap.range b) + Module.finrank k (LinearMap.ker b) = Module.finrank k U :=
    b.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (hsurj x), finrank_top] at hb
  apply Submodule.eq_of_le_of_finrank_le
  · rintro v ⟨w, rfl⟩
    exact LinearMap.mem_ker.mpr (congrArg (fun t => (t.app x).hom w) hcomp)
  · change Module.finrank k (LinearMap.ker b) ≤ Module.finrank k (LinearMap.range a)
    rw [ha]
    have hsum' : Module.finrank k U = Module.finrank k ((⨁ G).obj x) + Module.finrank k ((staircase k s).obj x) := by
      exact_mod_cast hsum
    omega

private theorem planar_biproduct_apply_sum {I : Type} [Fintype I] (F : I → PM 2 k) {M : PM 2 k}
    (q : (⨁ F) ⟶ M) (x : Grade 2) (v : (⨁ F).obj x) :
    (q.app x).hom v = ∑ i, ((biproduct.ι F i ≫ q).app x).hom (((biproduct.π F i).app x).hom v) := by
  have h : (∑ i, biproduct.π F i ≫ biproduct.ι F i ≫ q) = q := by
    simp only [← Category.assoc, ← Preadditive.sum_comp, biproduct.total, Category.id_comp]
  have he := congrArg (fun t : (⨁ F) ⟶ M => (t.app x).hom v) h
  simpa only [NatTrans.app_sum, ModuleCat.hom_sum, LinearMap.sum_apply, NatTrans.comp_app,
    ModuleCat.hom_comp, LinearMap.comp_apply] using he.symm

set_option backward.isDefEq.respectTransparency false in
private theorem hook_biproduct_column_scalar {I : Type} [Fintype I] (H : I → Hook (Grade 2)) {M : PM 2 k}
    (i j : I) (p : M ⟶ (H i).module k) (x : Grade 2) (v : M.obj x) :
    let F (i : I) := (H i).module k
    (((p ≫ biproduct.ι F i ≫ biproduct.π F j).app x).hom v).val = if i = j then ((p.app x).hom v).val else 0 := by
  intro F
  by_cases h : i = j
  · subst j
    rw [biproduct.ι_π_self, Category.comp_id, ite_eq_left rfl]
  · rw [biproduct.ι_π_ne _ h, comp_zero, ite_eq_right h]
    rfl

open P2410_22242 in
set_option backward.isDefEq.respectTransparency false in
private theorem staircase_hook_differential_injective (s : ℕ) (H : Fin (s + 1) → Hook (Grade 2))
    (J : Fin s → Hook (Grade 2)) (hb : ∀ i, (H i).birth = 0) (hc : ∀ i, (J i).birth = 0)
    (hd : ∀ i, (H i).death = ↑(planar (i.val : ℝ) (s - i.val : ℕ)))
    (he : ∀ i, (J i).death = ↑(joinGrade (planar (i.castSucc.val : ℝ) (s - i.castSucc.val : ℕ))
      (planar (i.succ.val : ℝ) (s - i.succ.val : ℕ)))) :
    let F (i : Fin (s + 1)) := (H i).module k
    let G (i : Fin s) := (J i).module k
    ∀ (D : (⨁ G) ⟶ (⨁ F)) (l : ∀ i, G i ⟶ F i.castSucc) (r : ∀ i, G i ⟶ F i.succ),
      (∀ i, biproduct.ι G i ≫ D = l i ≫ biproduct.ι F i.castSucc - r i ≫ biproduct.ι F i.succ) →
      (∀ i x (v : intervalValue k (J i).interval x), (((l i).app x).hom v).val =
        if x ∈ (H i.castSucc).support then v.val else 0) →
      (∀ i x (v : intervalValue k (J i).interval x), (((r i).app x).hom v).val =
        if x ∈ (H i.succ).support then v.val else 0) → IsInj D := by
  intro F G D l r hD hl hr x
  rw [injective_iff_map_eq_zero]
  intro v hv
  let val (i : Fin s) : intervalValue k (J i).interval x := ((biproduct.π G i).app x).hom v
  let w : Fin s →₀ k := Finsupp.equivFunOnFinite.symm (fun i => (val i).val)
  have hw (i : Fin s) : w i = (val i).val := rfl
  have hdead (i : Fin s) (hn : x ∉ (J i).support) : w i = 0 := by
    have hV : intervalValue k (J i).interval x = ⊥ := ite_eq_right hn
    exact (Submodule.mem_bot k).mp (hV ▸ (val i).property)
  have wzero : w = 0 := by
    by_cases hx : (0 : Grade 2) ≤ x
    · let d (i : Fin (s + 1)) := planar (i.val : ℝ) (s - i.val : ℕ)
      apply consecutive_complement_map_kernel (fun i => d i ≤ x) (fun _ _ _ hij hjl =>
        between_births (staircase_deaths_antichain s) hij hjl)
      · intro i h₀ h₁
        apply hdead i
        intro hs
        apply hs.2
        rw [he i, WithTop.coe_le_coe]
        exact fun a => max_le (h₀ a) (h₁ a)
      · intro j hj
        have hJ : x ∈ (H j).support := ⟨hb j |>.symm ▸ hx, fun h => hj (WithTop.coe_le_coe.mp (hd j ▸ h))⟩
        have hpoint (i : Fin s) :
            (((biproduct.ι G i ≫ D ≫ biproduct.π F j).app x).hom (val i)).val =
              (if i.castSucc = j then w i else 0) - (if i.succ = j then w i else 0) := by
          rw [← Category.assoc, hD, Preadditive.sub_comp, Category.assoc, Category.assoc,
            NatTrans.app_sub, ModuleCat.hom_sub, LinearMap.sub_apply, Submodule.coe_sub,
            hook_biproduct_column_scalar H, hook_biproduct_column_scalar H, hl, hr, hw]
          by_cases ha : i.castSucc = j <;> by_cases hb' : i.succ = j <;> simp [ha, hb', hJ]
        have hsum := planar_biproduct_apply_sum G (D ≫ biproduct.π F j) x v
        have hsum' := congrArg Subtype.val hsum
        change (((biproduct.π F j).app x).hom ((D.app x).hom v)).val = _ at hsum'
        rw [hv, map_zero, Submodule.coe_sum] at hsum'
        change (0 : k) = ∑ i, (((biproduct.ι G i ≫ D ≫ biproduct.π F j).app x).hom (val i)).val at hsum'
        simp only [hpoint, Finset.sum_sub_distrib] at hsum'
        have hmap (φ : Fin s → Fin (s + 1)) : Finsupp.mapDomain φ w j = ∑ i, if φ i = j then w i else 0 := by
          rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
          simp only [Finsupp.single_apply]
        rw [hmap, hmap]
        exact hsum'.symm
    · ext i
      exact hdead i (fun hi => hx (hc i ▸ hi.1))
  have hcoord (i : Fin s) : val i = 0 := by
    apply Subtype.ext
    exact (hw i).symm.trans (congrArg (fun a : Fin s →₀ k => a i) wzero)
  have hsum := planar_biproduct_apply_sum G (𝟙 (⨁ G)) x v
  simpa only [NatTrans.id_app, ModuleCat.hom_id, LinearMap.id_apply, ← show ∀ i, val i =
      ((biproduct.π G i).app x).hom v from fun _ => rfl, hcoord, map_zero, Finset.sum_const_zero] using hsum

private theorem planar_hook_biproduct_barcode {l : ℕ} (H : Fin l → Hook (Grade 2)) :
    IsIntervalBarcode (⨁ fun i => (H i).module k)
      ((Finset.univ : Finset (Fin l)).val.map (fun i => (H i).interval)) := by
  let U := (Finset.univ : Finset (Fin l)).val
  let f (i : Fin l) := (H i).interval
  let B := U.map f
  have hcnt (i : Fin l) : U.count i = 1 :=
    Multiset.count_eq_one_of_mem (Finset.univ : Finset (Fin l)).nodup (Finset.mem_univ i)
  let e₀ : Fin l ≃ U := {
    toFun := fun i => U.mkToType i (Fin.cast (hcnt i).symm 0)
    invFun := fun i => (i : Fin l)
    left_inv := fun _ => rfl
    right_inv := by
      rintro ⟨i, z⟩
      have : Fin.cast (hcnt i).symm 0 = z := Fin.ext (by
        change 0 = z.val
        have hz : z.val < 1 := (hcnt i) ▸ z.isLt
        omega)
      cases this
      rfl }
  let e : Fin l ≃ B := e₀.trans (U.mapEquiv f)
  refine ⟨(biproduct.isoCoproduct _) ≪≫ Sigma.mapIso (fun i => eqToIso (congrArg (intervalModule k) ?_)) ≪≫
    Sigma.reindex e (fun i => intervalModule k (intervalGrade i)) ≪≫ (biproduct.isoCoproduct _).symm⟩
  exact (Multiset.mapEquiv_apply U f (e₀ i)).symm

private theorem planar_hook_biproduct_projective {l : ℕ} (H : Fin l → Hook (Grade 2)) :
    (rankStructure 2 k).Projective (⨁ fun i => (H i).module k) := by
  apply (theorem2_7_real_projectives _).mpr
  refine ⟨_, planar_hook_biproduct_barcode H, ?_⟩
  intro I hI
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hI
  exact ⟨H i, rfl⟩

open P2410_22242 in
private theorem planar_rank_split_tail (G : PM 2 k) (hG : FinitelyPresented G) :
    (rankStructure 2 k).exact (ShortComplex.mk (0 : (0 : PM 2 k) ⟶ G) (𝟙 G) (by simp)) := by
  have hzero (x : Grade 2) : Subsingleton ((0 : PM 2 k).obj x) := by
    have hz := (Functor.isZero_iff _).mp (isZero_zero (PM 2 k)) x
    exact ⟨fun a b => congrArg (fun f => (ModuleCat.Hom.hom f) a) (hz.eq_of_src (𝟙 _) 0) |>.trans
      ((congrArg (fun f => (ModuleCat.Hom.hom f) b) (hz.eq_of_src (𝟙 _) 0)).symm)⟩
  obtain ⟨h, hs⟩ := planar_short_exact_of_apps (0 : (0 : PM 2 k) ⟶ G) (𝟙 G)
    (fun x _ _ _ => (hzero x).elim _ _) (fun x a => ⟨a, rfl⟩) (fun x => by
      change LinearMap.range (0 : ((0 : PM 2 k).obj x) →ₗ[k] (G.obj x)) = LinearMap.ker LinearMap.id
      rw [LinearMap.range_zero, LinearMap.ker_id])
  exact (rankStructure 2 k).split _ ⟨(planar_zero_size _ hzero).1, hG, hG⟩ hs inferInstance

open P2410_22242 in
private theorem staircase_short_rank_resolution {s : ℕ} (H : Fin (s + 1) → Hook (Grade 2))
    (J : Fin s → Hook (Grade 2)) (hb : ∀ i, (H i).birth = 0) (hc : ∀ i, (J i).birth = 0)
    (hd : ∀ i, (H i).death = ↑(planar (i.val : ℝ) (s - i.val : ℕ)))
    (he : ∀ i, (J i).death = ↑(joinGrade (planar (i.castSucc.val : ℝ) (s - i.castSucc.val : ℕ))
      (planar (i.succ.val : ℝ) (s - i.succ.val : ℕ)))) (hfp : FinitelyPresented (staircase k s)) :
    IsRankExactBarcode (staircase k s)
      ⟨(Finset.univ : Finset (Fin (s + 1))).val.map (fun i => (H i).interval),
        (Finset.univ : Finset (Fin s)).val.map (fun i => (J i).interval)⟩ := by
  let F := ⨁ fun i => (H i).module k
  let G := ⨁ fun i => (J i).module k
  obtain ⟨q, hq, hqs, hqm, hql⟩ := staircase_hook_augmentation (k := k) s H hb hd
  have hE (i : Fin s) : (H i.castSucc).death ≤ (J i).death ∧ (H i.succ).death ≤ (J i).death := by
    rw [hd, hd, he, WithTop.coe_le_coe, WithTop.coe_le_coe]
    exact ⟨fun j => le_max_left _ _, fun j => le_max_right _ _⟩
  obtain ⟨D, l, r, hDq, hD, hl, hr⟩ := staircase_hook_differential (k := k) s H J hb hc hE q hq
  have hi := staircase_hook_differential_injective (k := k) s H J hb hc hd he D l r hD hl hr
  have hX := staircase_hook_exact_apps (k := k) s H J hb hc hd he D q hDq hi hqs
  obtain ⟨hDq', hse⟩ := planar_short_exact_of_apps D q hi hqs hX
  have hF : (rankStructure 2 k).Projective F := planar_hook_biproduct_projective H
  have hG : (rankStructure 2 k).Projective G := planar_hook_biproduct_projective J
  have hzero : (rankStructure 2 k).Projective (0 : PM 2 k) := by
    have hZ (x : Grade 2) : Subsingleton ((0 : PM 2 k).obj x) := by
      have hz := (Functor.isZero_iff _).mp (isZero_zero (PM 2 k)) x
      exact ⟨fun a b => congrArg (fun f => (ModuleCat.Hom.hom f) a) (hz.eq_of_src (𝟙 _) 0) |>.trans
        ((congrArg (fun f => (ModuleCat.Hom.hom f) b) (hz.eq_of_src (𝟙 _) 0)).symm)⟩
    exact ⟨(planar_zero_size _ hZ).1, fun S _ f => ⟨0, (isZero_zero _).eq_of_src _ _⟩⟩
  let S := ShortComplex.mk D q hDq
  have hRh : (rankStructure 2 k).exact S := (rankStructure_exact S).mpr
    ⟨⟨hG.1, hF.1, hfp⟩, (rankExact_iff_hook_lifting S
      (fun x => (finitelyPresented_grid hG.1).1 x) (fun x => (finitelyPresented_grid hF.1).1 x)
      (fun x => (finitelyPresented_grid hfp).1 x) hse).mpr hql⟩
  let Y : ℕ → PM 2 k := fun j => match j with | 0 => staircase k s | 1 => G | _ + 2 => 0
  let T : ℕ → PM 2 k := fun j => match j with | 0 => F | 1 => G | _ + 2 => 0
  let a : ∀ j, Y (j + 1) ⟶ T j := fun j => match j with | 0 => D | _ + 1 => 0
  let p : ∀ j, T j ⟶ Y j := fun j => match j with | 0 => q | 1 => 𝟙 G | _ + 2 => 𝟙 (0 : PM 2 k)
  let R : RelativeResolution (rankStructure 2 k) (staircase k s) :=
    { syzygy := Y
      term := T
      start := Iso.refl _
      inclusion := a
      quotient := p
      zero := fun j => match j with | 0 => hDq | 1 => by exact zero_comp | _ + 2 => by exact zero_comp
      exact := fun j => match j with
        | 0 => hRh
        | 1 => planar_rank_split_tail G hG.1
        | _ + 2 => planar_rank_split_tail _ hzero.1
      projective := fun j => match j with | 0 => hF | 1 => hG | _ + 2 => hzero }
  let B₀ := (Finset.univ : Finset (Fin (s + 1))).val.map (fun i => (H i).interval)
  let B₁ := (Finset.univ : Finset (Fin s)).val.map (fun i => (J i).interval)
  let C : Fin 2 → IntervalBarcode 2 := Fin.cases B₀ (fun _ => B₁)
  refine ⟨1, R, C, ?_, ?_, ?_, ?_⟩
  · intro j f hf
    cases j with
    | zero => exact hqm f hf
    | succ j =>
      cases j with
      | zero =>
        have hf' : f ≫ 𝟙 G = 𝟙 G := hf
        rw [Category.comp_id] at hf'
        rw [hf']
        infer_instance
      | succ j =>
        have hf' : f ≫ 𝟙 (0 : PM 2 k) = 𝟙 (0 : PM 2 k) := hf
        rw [Category.comp_id] at hf'
        rw [hf']
        infer_instance
  · intro j hj
    have he' : j = (j - 2) + 2 := by omega
    rw [he']
    exact isZero_zero _
  · intro j
    fin_cases j
    · exact planar_hook_biproduct_barcode H
    · exact planar_hook_biproduct_barcode J
  · simp [relativeBarcode, Fin.sum_univ_two, show C 0 = B₀ from rfl, show C 1 = B₁ from rfl, B₀, B₁]

private theorem staircase_rank_barcode {s : ℕ} (hs : 0 < s) (hfp : FinitelyPresented (staircase k s)) :
    rankExactBarcode hfp =
      ⟨(Finset.univ : Finset (Fin (s + 1))).val.map (fun i => staircaseHook i.val (s - i.val) (by omega)),
        (Finset.univ : Finset (Fin s)).val.map (fun i => staircaseHook (i.val + 1) (s - i.val) (by omega))⟩ := by
  have hv (i : Fin (s + 1)) := staircase_hook_endpoints i.val (s - i.val) (by omega)
  have hw (i : Fin s) := staircase_hook_endpoints (i.val + 1) (s - i.val) (by omega)
  choose H hHb hHd hHi using hv
  choose J hJb hJd hJi using hw
  have he (i : Fin s) : (J i).death = ↑(joinGrade (planar (i.castSucc.val : ℝ) (s - i.castSucc.val : ℕ))
      (planar (i.succ.val : ℝ) (s - i.succ.val : ℕ))) := by
    rw [hJd, WithTop.coe_eq_coe]
    funext j
    fin_cases j
    · change ((↑(i.val + 1) : ℝ)) = max (i.val : ℝ) (↑(i.val + 1) : ℝ)
      exact (max_eq_right (by exact_mod_cast Nat.le_succ i.val)).symm
    · change (↑(s - i.val) : ℝ) = max (↑(s - i.val) : ℝ) (↑(s - (i.val + 1)) : ℝ)
      exact (max_eq_left (by exact_mod_cast (show s - (i.val + 1) ≤ s - i.val by omega))).symm
  have heq := ((rankExactBarcode_existsUnique hfp).choose_spec.2 _
    (staircase_short_rank_resolution H J hHb hJb hHd he hfp)).symm
  simpa only [rankExactBarcode, hHi, hJi] using heq

/-- Example 2.8, pp. 10–11. **Gap (proof gap).** The printed cases on one
coordinate do not establish hook lifting. Choose a minimal complement grade below the death. -/
theorem example2_8 : ∃ h : FinitelyPresented (staircase k 2),
    (rankExactBarcode h).positive = {staircaseHook 0 2 (by decide), staircaseHook 1 1 (by decide),
      staircaseHook 2 0 (by decide)} ∧
    (rankExactBarcode h).negative = {staircaseHook 2 1 (by decide), staircaseHook 1 2 (by decide)} := by
  let h := staircase_finitely_presented (k := k) 2 (by decide)
  refine ⟨h, ?_⟩
  rw [staircase_rank_barcode (by omega) h]
  constructor
  · change (Finset.univ : Finset (Fin 3)).val.map _ = _
    rw [show (Finset.univ : Finset (Fin 3)).val = (0 ::ₘ 1 ::ₘ {2}) by decide]
    rfl
  · change (Finset.univ : Finset (Fin 2)).val.map _ = _
    rw [show (Finset.univ : Finset (Fin 2)).val = (1 ::ₘ {0}) by decide]
    rfl

/-- Example 5.29, p. 24. The staircase has the stated ordinary and rank Betti sizes. -/
theorem example5_29 (s : ℕ) (hs : 2 ≤ s) :
    ∃ h : FinitelyPresented (staircase k s), ordinarySize (staircase k s) = 2 * s + 2 ∧
      rankSize h = 2 * s + 1 := by
  let h := staircase_finitely_presented (k := k) s (by omega)
  refine ⟨h, staircase_ordinary_size (k := k) s (by omega), ?_⟩
  unfold rankSize
  rw [staircase_rank_barcode (by omega) h]
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  omega

end P2208_00300

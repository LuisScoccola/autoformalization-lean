import P2211_15306.Decomposition
import P2211_15306.Topology

open CategoryTheory CategoryTheory.Limits P2112_11901 P2410_22242 P2208_00300
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2211_15306

variable {n : ℕ} {k : Type} [Field k] {P : Type} [PartialOrder P]

def CountableLevels.mesh (S : CountableLevels) (j : ℤ) : ℝ := S.level (j + 1) - S.level j

def translateGrid (G : GridEmbedding P n) (a : Grade n) : GridEmbedding P n where
  toFun x := G x + a
  inj' _ _ h := G.injective (add_right_cancel h)
  map_rel_iff' := by
    intro x y
    constructor
    · intro h
      exact G.le_iff_le.mp (fun i => (add_le_add_iff_right (a i)).mp (h i))
    · intro h i
      exact (add_le_add_iff_right (a i)).mpr (G.monotone h i)

def sampledMap (G : GridEmbedding P n) {M N : PM n k} (f : M ⟶ N) :
    restrictExtend G M ⟶ restrictExtend G N :=
  (extend G).map (Functor.whiskerLeft G.monotone.functor f)

def diagonalUnit (M : PM n k) (r : ℝ≥0) : M ⟶ shift (diagonal n r) M :=
  shiftUnit M (fun _ => r.property)

private theorem levels_floor (S : CountableLevels) (x : ℝ) :
    ∃ j : ℤ, S.level j ≤ x ∧ x < S.level (j + 1) := by
  obtain ⟨b, hb⟩ := S.above x
  obtain ⟨j, hj, hmax⟩ := Int.exists_greatest_of_bdd
    ⟨b, fun q hq => S.level.le_iff_le.mp (hq.trans hb.le)⟩ (S.below x)
  exact ⟨j, hj, lt_of_not_ge fun h => by have := hmax (j + 1) h; omega⟩

private theorem mesh_insert (T : CountableLevels) {α β : ℝ≥0} (hα : 0 < α)
    (hαβ : α < β) (hmesh : ∀ j, (α : ℝ) ≤ T.mesh j ∧ T.mesh j ≤ (β : ℝ)) (x : ℝ) :
    ∃ (U : CountableLevels) (a : ℝ≥0), 0 < a ∧ a < β ∧
      (∀ j, (a : ℝ) ≤ U.mesh j ∧ U.mesh j ≤ (β : ℝ)) ∧
      Set.range T.level ⊆ Set.range U.level ∧ x ∈ Set.range U.level := by
  by_cases hx : x ∈ Set.range T.level
  · exact ⟨T, α, hα, hαβ, hmesh, fun _ h => h, hx⟩
  obtain ⟨j, hj, hj'⟩ := levels_floor T x
  have hlt : T.level j < x := hj.lt_of_ne (fun h => hx ⟨j, h⟩)
  let a : ℝ≥0 := ⟨min (α : ℝ) (min (x - T.level j) (T.level (j + 1) - x)), by
    exact le_min α.property (le_min (sub_nonneg.mpr hj) (sub_nonneg.mpr hj'.le))⟩
  have ha : 0 < (a : ℝ) := lt_min (NNReal.coe_pos.mpr hα) (lt_min (sub_pos.mpr hlt) (sub_pos.mpr hj'))
  have haα : (a : ℝ) ≤ (α : ℝ) := min_le_left _ _
  let f (i : ℤ) : ℝ := if i ≤ j then T.level i else if i = j + 1 then x else T.level (i - 1)
  have hgap (i : ℤ) : (a : ℝ) ≤ f (i + 1) - f i ∧ f (i + 1) - f i ≤ (β : ℝ) := by
    by_cases h : i < j
    · simpa [f, show i + 1 ≤ j by omega, h.le, CountableLevels.mesh] using
        And.intro (haα.trans (hmesh i).1) (hmesh i).2
    by_cases he : i = j
    · subst i
      have hβ := (hmesh j).2
      change T.level (j + 1) - T.level j ≤ (β : ℝ) at hβ
      simp only [f, le_refl, ite_true, show ¬j + 1 ≤ j by omega, ite_false]
      exact ⟨(min_le_right _ _).trans (min_le_left _ _), by linarith⟩
    by_cases he' : i = j + 1
    · subst i
      have hβ := (hmesh j).2
      change T.level (j + 1) - T.level j ≤ (β : ℝ) at hβ
      simp only [f, show ¬j + 1 ≤ j by omega, show ¬j + 1 + 1 ≤ j by omega,
        show j + 1 + 1 ≠ j + 1 by omega, ite_false, ite_true, add_sub_cancel_right]
      exact ⟨(min_le_right _ _).trans (min_le_right _ _), by linarith⟩
    have hf : f i = T.level (i - 1) := by simp [f, show ¬i ≤ j by omega, he']
    have hf' : f (i + 1) = T.level i := by
      simp [f, show ¬i + 1 ≤ j by omega, show i + 1 ≠ j + 1 by omega]
    simpa [hf, hf', CountableLevels.mesh] using
      And.intro (haα.trans (hmesh (i - 1)).1) (hmesh (i - 1)).2
  let E : ℤ ↪o ℝ := OrderEmbedding.ofStrictMono f (strictMono_int_of_lt_succ fun i =>
    sub_pos.mp (ha.trans_le (hgap i).1))
  have hsub : Set.range T.level ⊆ Set.range E := by
    rintro _ ⟨i, rfl⟩
    by_cases h : i ≤ j
    · exact ⟨i, by change f i = _; simp [f, h]⟩
    · exact ⟨i + 1, by
        change f (i + 1) = _
        simp [f, show ¬i + 1 ≤ j by omega, show i + 1 ≠ j + 1 by omega]⟩
  let U : CountableLevels := ⟨E, fun r => by
    obtain ⟨i, hi⟩ := T.above r
    obtain ⟨q, hq⟩ := hsub (Set.mem_range_self i)
    exact ⟨q, hq ▸ hi⟩, fun r => by
    obtain ⟨i, hi⟩ := T.below r
    obtain ⟨q, hq⟩ := hsub (Set.mem_range_self i)
    exact ⟨q, hq ▸ hi⟩⟩
  refine ⟨U, a, NNReal.coe_pos.mp ha, (NNReal.coe_le_coe.mp haα).trans_lt hαβ,
    hgap, hsub, ⟨j + 1, ?_⟩⟩
  change f (j + 1) = x
  simp [f, show ¬j + 1 ≤ j by omega]

/-- Definition 4.1, p. 20. A finite grid has a countable refinement with positive lower and upper mesh bounds. -/
theorem boundedMesh_refinement (S : Finset ℝ) {β : ℝ≥0} (hβ : 0 < β) :
    ∃ (T : CountableLevels) (α : ℝ≥0), 0 < α ∧ α < β ∧
      (∀ j, (α : ℝ) ≤ T.mesh j ∧ T.mesh j ≤ (β : ℝ)) ∧
      (∀ x ∈ S, x ∈ Set.range T.level) := by
  induction S using Finset.induction_on with
  | empty =>
    let b : ℝ≥0 := β / 2
    have hb : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by positivity)
    let E : ℤ ↪o ℝ := OrderEmbedding.ofStrictMono (fun j => (b : ℝ) * (j : ℝ))
      (fun _ _ h => mul_lt_mul_of_pos_left (Int.cast_lt.mpr h) hb)
    let T : CountableLevels := ⟨E, fun r => by
      obtain ⟨j, hj⟩ := exists_int_gt (r / (b : ℝ))
      exact ⟨j, by
        change r < (b : ℝ) * (j : ℝ)
        simpa only [mul_comm] using (div_lt_iff₀ hb).mp hj⟩, fun r => by
      obtain ⟨j, hj⟩ := exists_int_lt (r / (b : ℝ))
      exact ⟨j, by
        change (b : ℝ) * (j : ℝ) ≤ r
        simpa only [mul_comm] using ((lt_div_iff₀ hb).mp hj).le⟩⟩
    have hlt : b < β := by
      change (b : ℝ) < (β : ℝ)
      change (0 : ℝ) < (β : ℝ) at hβ
      change (β : ℝ) / 2 < (β : ℝ)
      linarith
    refine ⟨T, b, NNReal.coe_pos.mp hb, hlt, fun j => ?_, by simp⟩
    have hm : T.mesh j = (b : ℝ) := by
      change (b : ℝ) * ((j + 1 : ℤ) : ℝ) - (b : ℝ) * (j : ℝ) = (b : ℝ)
      push_cast
      ring
    rw [hm]
    exact ⟨le_rfl, NNReal.coe_le_coe.mpr hlt.le⟩
  | @insert x S hx ih =>
    obtain ⟨T, α, hα, hαβ, hmesh, hS⟩ := ih
    obtain ⟨U, a, ha, haβ, hgap, hsub, hmem⟩ := mesh_insert T hα hαβ hmesh x
    refine ⟨U, a, ha, haβ, hgap, fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hmem
    · exact hsub (hS y hy)

/-- Section 2, p. 7. Shifting a grid extension translates the sampling grid in the opposite direction. -/
theorem shift_restrictExtend (G : GridEmbedding P n) (a : Grade n) (M : PM n k) :
    Nonempty (shift a (restrictExtend G M) ≅ restrictExtend (translateGrid G (-a)) (shift a M)) := by
  let F := G.monotone.functor
  let H := (translateGrid G (-a)).monotone.functor
  let e := ((OrderIso.addRight a).equivalence.symm).congrLeft (E := ModuleCat.{0} k)
  have hR : e.inverse ⋙ (Functor.whiskeringLeft P (Grade n) (ModuleCat.{0} k)).obj F =
      (Functor.whiskeringLeft P (Grade n) (ModuleCat.{0} k)).obj H := by
    change (Functor.whiskeringLeft _ _ _).obj (OrderIso.addRight a).equivalence.inverse ⋙ _ = _
    rw [← Functor.whiskeringLeft_obj_comp]
    rfl
  have hF : H ⋙ translate a = F := by
    exact CategoryTheory.Functor.ext (fun x => by change G x + -a + a = G x; simp)
      (fun _ _ _ => Subsingleton.elim _ _)
  have hX : restrict G M = restrict (translateGrid G (-a)) (shift a M) := by
    change F ⋙ M = (H ⋙ translate a) ⋙ M
    rw [hF]
  let b := ((F.lanAdjunction (ModuleCat.{0} k)).comp e.toAdjunction).ofNatIsoRight (eqToIso hR)
  let i := Adjunction.leftAdjointUniq b (H.lanAdjunction (ModuleCat.{0} k))
  exact ⟨i.app (restrict G M) ≪≫ (extend (translateGrid G (-a))).mapIso (eqToIso hX)⟩

/-- Section 4, p. 21. A shift strictly smaller than the lower mesh bound stays in a sampled cell. -/
theorem sampled_unit_isIso (S : CountableLevels) {α r : ℝ≥0}
    (hmesh : ∀ j, (α : ℝ) ≤ S.mesh j) (hr : r < α) {M : PM n k}
    (hM : IsGridExtension (S.grid n) M) : IsIso (sampledMap (S.grid n) (diagonalUnit M r)) := by
  letI : Category (GridLattice n) := Preorder.smallCategory _
  let G := S.grid n
  let η := Functor.whiskerLeft G.monotone.functor (diagonalUnit M r)
  haveI (p : GridLattice n) : IsIso (η.app p) := by
    change IsIso (step M (show G p ≤ G p + diagonal n r from fun i => le_add_of_nonneg_right r.property))
    apply lemma2_2 (fun x _ => countableGrid_floor S x) hM
    intro q hq i
    change S.level (q i) ≤ S.level (p i)
    apply S.level.monotone
    by_contra! hpq
    have hgap := hmesh (p i)
    have hh := (S.level.monotone (show p i + 1 ≤ q i by omega)).trans (hq i)
    change (α : ℝ) ≤ S.level (p i + 1) - S.level (p i) at hgap
    change S.level (p i + 1) ≤ S.level (p i) + (r : ℝ) at hh
    have hr' : (r : ℝ) < (α : ℝ) := hr
    linarith
  haveI := NatIso.isIso_of_isIso_app η
  exact Functor.map_isIso (extend G) η

@[reassoc]
private theorem step_trans (M : PM n k) {x y z : Grade n} (hxy : x ≤ y) (hyz : y ≤ z) :
    step M hxy ≫ step M hyz = step M (hxy.trans hyz) := by
  rw [step, step, step, ← Functor.map_comp, homOfLE_comp]

private theorem grid_next_bounds (S : CountableLevels) {α β : ℝ≥0}
    (hmesh : ∀ j, (α : ℝ) ≤ S.mesh j ∧ S.mesh j ≤ (β : ℝ)) {r : ℝ≥0} (hr : r ≤ α)
    (p : GridLattice n) :
    S.grid n p + diagonal n r ≤ S.grid n (p + 1) ∧
    S.grid n (p + 1) ≤ S.grid n p + diagonal n β := by
  constructor <;> intro i
  · change S.level (p i) + (r : ℝ) ≤ S.level (p i + 1)
    exact le_sub_iff_add_le'.mp ((NNReal.coe_le_coe.mpr hr).trans (hmesh (p i)).1)
  · change S.level (p i + 1) ≤ S.level (p i) + (β : ℝ)
    exact sub_le_iff_le_add'.mp (hmesh (p i)).2

set_option backward.isDefEq.respectTransparency false in
private theorem opSample_factor (S : CountableLevels) {α β r : ℝ≥0} (hα : 0 < α) (hαβ : α < β)
    (hmesh : ∀ j, (α : ℝ) ≤ S.mesh j ∧ S.mesh j ≤ (β : ℝ)) (hr : r ≤ α) (L : PM n k) :
    ∃ m : restrictExtend (S.grid n) (shift (diagonal n r) L) ⟶
        shift (diagonal n β) (restrictExtend (S.grid n) L),
      sampledMap (S.grid n) (diagonalUnit L r) ≫ m = diagonalUnit (restrictExtend (S.grid n) L) β := by
  letI : Category (GridLattice n) := Preorder.smallCategory _
  let G := S.grid n
  let F := G.monotone.functor
  let X := restrict G L
  let Y := restrict G (shift (diagonal n r) L)
  let E := restrictExtend G L
  let T := shift (diagonal n β) E
  let u : X ⟶ F ⋙ E := F.lanUnit.app X
  let v : Y ⟶ F ⋙ restrictExtend G (shift (diagonal n r) L) := F.lanUnit.app Y
  let t (p : GridLattice n) : Y.obj p ⟶ (F ⋙ T).obj p :=
    step L (grid_next_bounds S hmesh hr p).1 ≫ u.app (p + 1) ≫
      step E (grid_next_bounds S hmesh hr p).2
  have hu {p q : GridLattice n} (hpq : p ≤ q) :
      step L (G.monotone hpq) ≫ u.app q = u.app p ≫ step E (G.monotone hpq) :=
    u.naturality (homOfLE hpq)
  let η : Y ⟶ F ⋙ T :=
    { app := t
      naturality := by
        intro p q a
        have hpq := leOfHom a
        have hnext : p + 1 ≤ q + 1 := add_le_add_left hpq 1
        change step L (show G p + diagonal n r ≤ G q + diagonal n r from add_le_add_left (G.monotone hpq) _) ≫ t q =
          t p ≫ step E (show G p + diagonal n β ≤ G q + diagonal n β from add_le_add_left (G.monotone hpq) _)
        dsimp only [t]
        have h1 := grid_next_bounds S hmesh hr p
        have h2 := grid_next_bounds S hmesh hr q
        rw [step_trans_assoc, ← step_trans_assoc L h1.1 (G.monotone hnext)]
        rw [← Category.assoc (step L (G.monotone hnext)), hu hnext]
        simp only [Category.assoc, step_trans] }
  let m := (F.lan.obj Y).descOfIsLeftKanExtension (F.lanUnit.app Y) T η
  refine ⟨m, (F.lan.obj X).hom_ext_of_isLeftKanExtension (F.lanUnit.app X) _ _ ?_⟩
  apply NatTrans.ext
  funext p
  let f := Functor.whiskerLeft F (diagonalUnit L r)
  have hnat : u.app p ≫ (sampledMap G (diagonalUnit L r)).app (G p) = f.app p ≫ v.app p :=
    (NatTrans.congr_app (F.lanUnit.naturality f) p).symm
  have hm : v.app p ≫ m.app (G p) = t p :=
    (F.lan.obj Y).descOfIsLeftKanExtension_fac_app (F.lanUnit.app Y) T η p
  change u.app p ≫ (sampledMap G (diagonalUnit L r)).app (G p) ≫ m.app (G p) =
    u.app p ≫ (diagonalUnit E β).app (G p)
  rw [← Category.assoc, hnat, Category.assoc, hm]
  change step L (show G p ≤ G p + diagonal n r from fun i => le_add_of_nonneg_right r.property) ≫
    (step L (grid_next_bounds S hmesh hr p).1 ≫ u.app (p + 1) ≫ step E (grid_next_bounds S hmesh hr p).2) =
    u.app p ≫ step E (show G p ≤ G p + diagonal n β from fun i => le_add_of_nonneg_right β.property)
  have hp : p ≤ p + 1 := fun i => by
    change p i ≤ p i + 1
    omega
  rw [step_trans_assoc, ← Category.assoc, hu hp, Category.assoc, step_trans]

/-- Lemma 4.2, p. 20. A small sampled structure map factors the structure map at the upper mesh bound. -/
theorem lemma4_2 (S : CountableLevels) {α β r : ℝ≥0} (hα : 0 < α) (hαβ : α < β)
    (hmesh : ∀ j, (α : ℝ) ≤ S.mesh j ∧ S.mesh j ≤ (β : ℝ)) (hr : r ≤ α) (L : PM n k) :
    ∃ m : restrictExtend (S.grid n) (shift (diagonal n r) L) ⟶
        shift (diagonal n β) (restrictExtend (S.grid n) L),
      sampledMap (S.grid n) (diagonalUnit L r) ≫ m = diagonalUnit (restrictExtend (S.grid n) L) β :=
  opSample_factor S hα hαβ hmesh hr L

set_option backward.isDefEq.respectTransparency false in
private theorem opTrivial_of_sample (S : CountableLevels) {ε β : ℝ≥0} (hβ : 0 < β)
    (hmesh : ∀ j, S.mesh j ≤ (β : ℝ)) (L : PM n k)
    (hL : IsTrivial ε (restrictExtend (S.grid n) L)) : IsTrivial (ε + β) L := by
  letI : Category (GridLattice n) := Preorder.smallCategory _
  let G := S.grid n
  let F := G.monotone.functor
  let E := restrictExtend G L
  let c : E ⟶ L := (F.lanAdjunction (ModuleCat.{0} k)).counit.app L
  let u : restrict G L ⟶ F ⋙ E := F.lanUnit.app (restrict G L)
  have hz (p : GridLattice n) : (diagonalUnit L ε).app (G p) = 0 := by
    have he : (diagonalUnit E ε).app (G p) = 0 := NatTrans.congr_app hL (G p)
    have hc := c.naturality (homOfLE (show G p ≤ G p + diagonal n ε from
      fun i => le_add_of_nonneg_right ε.property))
    have hp : G p ≤ G p + diagonal n ε := fun i => le_add_of_nonneg_right ε.property
    change step E hp ≫ c.app (G p + diagonal n ε) = c.app (G p) ≫ step L hp at hc
    change step E hp = 0 at he
    have hu : u.app p ≫ c.app (G p) = 𝟙 (L.obj (G p)) :=
      F.lanUnit_app_app_lanAdjunction_counit_app_app L p
    rw [he, zero_comp] at hc
    change step L hp = 0
    calc
      step L hp = u.app p ≫ (c.app (G p) ≫ step L hp) := by
        exact (Category.id_comp _).symm.trans (congrArg (fun f : L.obj (G p) ⟶ L.obj (G p) =>
          f ≫ step L hp) hu.symm |>.trans (Category.assoc _ _ _))
      _ = 0 := by rw [← hc, comp_zero]
  apply NatTrans.ext
  funext x
  obtain ⟨p, hp, hmax⟩ := countableGrid_floor S (x + diagonal n β)
  have hxp : x ≤ G p := by
    intro i
    have hn : x i + (β : ℝ) < S.level (p i + 1) := by
      refine lt_of_not_ge fun h => ?_
      let q : GridLattice n := Function.update p i (p i + 1)
      have hq : G q ≤ x + diagonal n β := by
        intro j
        change S.level (q j) ≤ x j + (β : ℝ)
        by_cases hi : j = i
        · subst j
          simpa only [q, Function.update_self] using h
        · have hpj : S.level (p j) ≤ x j + (β : ℝ) := hp j
          simpa only [q, Function.update_of_ne hi] using hpj
      have hm := hmax q hq i
      change q i ≤ p i at hm
      simp only [q, Function.update_self] at hm
      omega
    have hm := hmesh (p i)
    change S.level (p i + 1) - S.level (p i) ≤ (β : ℝ) at hm
    change x i ≤ S.level (p i)
    linarith
  have hp' : G p + diagonal n ε ≤ x + diagonal n (ε + β) := by
    intro i
    have h := hp i
    change S.level (p i) ≤ x i + (β : ℝ) at h
    change S.level (p i) + (ε : ℝ) ≤ x i + ((ε + β : ℝ≥0) : ℝ)
    push_cast
    linarith
  have hpe : G p ≤ G p + diagonal n ε := fun i => le_add_of_nonneg_right ε.property
  change step L (show x ≤ x + diagonal n (ε + β) from fun i => le_add_of_nonneg_right (ε + β).property) = 0
  rw [← step_trans L (hxp.trans hpe) hp', ← step_trans L hxp hpe]
  change step L hxp ≫ (diagonalUnit L ε).app (G p) ≫ step L hp' = 0
  rw [hz, zero_comp, comp_zero]

/-- Lemma 4.3, pp. 20–21. Triviality on the sampled grid gives triviality at the enlarged scale. -/
theorem lemma4_3 (S : CountableLevels) {ε β : ℝ≥0} (hβ : 0 < β)
    (hmesh : ∀ j, S.mesh j ≤ (β : ℝ)) (L : PM n k)
    (hL : IsTrivial ε (restrictExtend (S.grid n) L)) : IsTrivial (ε + β) L :=
  opTrivial_of_sample S hβ hmesh L hL

/-- Lemma 4.3, pp. 20–21. The strict triviality bound also survives enlargement. -/
theorem lemma4_3_strict (S : CountableLevels) {ε β : ℝ≥0} (hβ : 0 < β)
    (hmesh : ∀ j, S.mesh j ≤ (β : ℝ)) (L : PM n k)
    (hL : IsStrictlyTrivial ε (restrictExtend (S.grid n) L)) : IsStrictlyTrivial (ε + β) L := by
  obtain ⟨e, he, hL⟩ := hL
  exact ⟨e + β, add_lt_add_left he β, lemma4_3 S hβ hmesh L hL⟩

private theorem opWhisker_preserves {Q : Type} [Category Q] (F : P ⥤ Q) :
    PreservesColimits ((Functor.whiskeringLeft P Q (ModuleCat.{0} k)).obj F) := by
  apply preservesColimits_of_evaluation
  intro p
  change PreservesColimits ((evaluation Q (ModuleCat.{0} k)).obj (F.obj p))
  infer_instance

private theorem opProjections {I : Type} (X : I → PM n k) :
    ∃ π : ∀ i, ∐ X ⟶ X i, (∀ i, Sigma.ι X i ≫ π i = 𝟙 _) ∧
      (∀ i j, i ≠ j → Sigma.ι X i ≫ π j = 0) := by
  refine ⟨fun i => Sigma.desc (fun j => if h : j = i then eqToHom (congrArg X h) else 0), ?_, ?_⟩
  · intro i
    simp
  · intro i j hij
    simp [hij]

open scoped DirectSum BigOperators in
private theorem coprod_component_unit {I : Type} (X : I → PM n k) {A : PM n k}
    (hA : Indecomposable A) (hP : PFD A) (f : A ⟶ ∐ X) (g : ∐ X ⟶ A) (hfg : f ≫ g = 𝟙 A)
    (π : ∀ i, ∐ X ⟶ X i) (hπ : ∀ i, Sigma.ι X i ≫ π i = 𝟙 _)
    (hπ0 : ∀ i j, i ≠ j → Sigma.ι X i ≫ π j = 0) :
    ∃ i, IsIso (f ≫ π i ≫ Sigma.ι X i ≫ g) := by
  letI : IsLocalRing (End A) := (lemma2_3 A hP).mp hA
  have hnonzero : ∃ (x : Grade n) (z : A.obj x), z ≠ 0 := by
    by_contra! h
    apply hA.1
    apply (IsZero.iff_id_eq_zero A).mpr
    ext x z
    exact h x z
  obtain ⟨x, z, hz⟩ := hnonzero
  let E := (evaluation (Grade n) (ModuleCat.{0} k)).obj x
  let V (i : I) := (X i).obj x
  let e : (∐ X).obj x ≅ ModuleCat.of k (⨁ i, V i) :=
    PreservesCoproduct.iso E X ≪≫ ModuleCat.coprodIsoDirectSum V
  have hi (i : I) : ModuleCat.ofHom (DirectSum.lof k I (fun j => V j) i) ≫ e.inv =
      (Sigma.ι X i).app x := by
    change ModuleCat.ofHom _ ≫ ((ModuleCat.coprodIsoDirectSum V).inv ≫
      (PreservesCoproduct.iso E X).inv) = E.map (Sigma.ι X i)
    rw [← Category.assoc, ModuleCat.lof_coprodIsoDirectSum_inv, PreservesCoproduct.inv_hom]
    exact Sigma.ι_comp_desc (fun j => E.map (Sigma.ι X j)) i
  let v := (f.app x).hom z
  let w : ⨁ i, V i := e.hom.hom v
  have hv : v = ∑ i ∈ w.support, ((Sigma.ι X i).app x).hom (w i) := by
    have hv' : e.inv.hom w = v := congrArg (fun a => a.hom v) e.hom_inv_id
    have hs := congrArg e.inv.hom (DirectSum.sum_support_of w)
    rw [map_sum] at hs
    rw [← hv', ← hs]
    apply Finset.sum_congr rfl
    intro i hi'
    exact congrArg (fun a => a.hom (w i)) (hi i)
  let d (i : I) := f ≫ π i ≫ Sigma.ι X i ≫ g
  let t := ∑ i ∈ w.support, d i
  have hd (i : I) (hi' : i ∈ w.support) :
      ((d i).app x).hom z = (g.app x).hom (((Sigma.ι X i).app x).hom (w i)) := by
    have hh : ((π i).app x).hom v = w i := by
      rw [hv, map_sum]
      rw [Finset.sum_eq_single_of_mem i hi']
      · exact congrArg (fun a : X i ⟶ X i => (a.app x).hom (w i)) (hπ i)
      · intro j hj hji
        exact congrArg (fun a : X j ⟶ X i => (a.app x).hom (w j)) (hπ0 j i hji)
    change (g.app x).hom (((Sigma.ι X i).app x).hom (((π i).app x).hom v)) = _
    rw [hh]
  have hsum : (t.app x).hom z = z := by
    change ((∑ i ∈ w.support, d i).app x).hom z = z
    rw [NatTrans.app_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
    calc
      ∑ i ∈ w.support, ((d i).app x).hom z =
          ∑ i ∈ w.support, (g.app x).hom (((Sigma.ι X i).app x).hom (w i)) :=
        Finset.sum_congr rfl hd
      _ = (g.app x).hom v := by rw [← map_sum, ← hv]
      _ = z := congrArg (fun a : A ⟶ A => (a.app x).hom z) hfg
  have hnot : ¬ IsIso (𝟙 A - t) := by
    intro h
    letI := h
    have hinj := ((ConcreteCategory.isIso_iff_bijective ((𝟙 A - t).app x)).mp inferInstance).1
    apply hz
    apply hinj
    simp [hsum, NatTrans.app_sub]
  have hu : IsUnit (End.of t) := by
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one (add_sub_cancel (End.of t) (1 : End A)) with h | h
    · exact h
    · exact False.elim (hnot ((CategoryTheory.isUnit_iff_isIso _).mp h))
  have he : ∑ i ∈ w.support, End.of (d i) = End.of t := by
    apply End.ext
    exact map_sum (End.addEquiv (X := A)) _ _
  rw [← he] at hu
  obtain ⟨i, -, hi'⟩ := IsLocalRing.exists_of_isUnit_sum hu
  exact ⟨i, (CategoryTheory.isUnit_iff_isIso _).mp hi'⟩

private theorem opUnit_naturality {A B : PM n k} (f : A ⟶ B) (r : ℝ≥0) :
    f ≫ diagonalUnit B r = diagonalUnit A r ≫ shiftMap (diagonal n r) f := by
  apply NatTrans.ext
  funext x
  exact (f.naturality (homOfLE (show x ≤ x + diagonal n r from
    fun i => le_add_of_nonneg_right r.property))).symm

private theorem opTrivial_of_factor {A B : PM n k} {r s : ℝ≥0}
    (f : A ⟶ B) (g : B ⟶ shift (diagonal n r) A)
    (h : f ≫ g = diagonalUnit A r) (hB : IsTrivial s B) : IsTrivial (r + s) A := by
  apply NatTrans.ext
  funext x
  have hxs : x ≤ x + diagonal n s := fun i => le_add_of_nonneg_right s.property
  have htt : x + diagonal n s + diagonal n r = x + diagonal n (r + s) := by
    funext i
    change x i + (s : ℝ) + (r : ℝ) = x i + ((r + s : ℝ≥0) : ℝ)
    push_cast
    ring
  have hxr : x ≤ x + diagonal n r := fun i => le_add_of_nonneg_right r.property
  have htail : x + diagonal n r ≤ x + diagonal n s + diagonal n r :=
    add_le_add_left hxs _
  have hzero : B.map (homOfLE hxs) = 0 := NatTrans.congr_app hB x
  have hfac : step A (hxr.trans htail) = 0 := by
    rw [← step_trans A hxr htail]
    change (diagonalUnit A r).app x ≫ (shift (diagonal n r) A).map (homOfLE hxs) = 0
    rw [← h, NatTrans.comp_app, Category.assoc, ← g.naturality, hzero, zero_comp, comp_zero]
  change step A ((hxr.trans htail).trans htt.le) = 0
  rw [← step_trans A (hxr.trans htail) htt.le, hfac, zero_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem opRoundTrips {M N : PM n k} {r : ℝ≥0} (h : Interleaved M N r) :
    ∃ f : M ⟶ shift (diagonal n r) N,
      ∃ g : shift (diagonal n r) N ⟶ shift (diagonal n (r + r)) M,
      f ≫ g = diagonalUnit M (r + r) ∧
      g ≫ shiftMap (diagonal n (r + r)) f = diagonalUnit (shift (diagonal n r) N) (r + r) := by
  obtain ⟨h⟩ := h
  let a := diagonal n r
  let b := diagonal n (r + r)
  have hd (x : Grade n) : x + a + a = x + b := by
    funext i
    change x i + (r : ℝ) + (r : ℝ) = x i + ((r + r : ℝ≥0) : ℝ)
    push_cast
    ring
  let t : shift a (shift a M) ⟶ shift b M :=
    { app := fun x => step M (hd x).le
      naturality := by
        intro x y u
        change step M (add_le_add_left (add_le_add_left (leOfHom u) a) a) ≫ step M (hd y).le =
          step M (hd x).le ≫ step M (add_le_add_left (leOfHom u) b)
        rw [step_trans, step_trans] }
  refine ⟨h.forward, shiftMap a h.backward ≫ t, ?_, ?_⟩
  · apply NatTrans.ext
    funext x
    change h.forward.app x ≫ (h.backward.app (x + a) ≫ step M (hd x).le) =
      step M (show x ≤ x + b from fun i => le_add_of_nonneg_right (r + r).property)
    rw [← Category.assoc, h.forward_backward, step_trans]
  · apply NatTrans.ext
    funext x
    change (h.backward.app (x + a) ≫ step M (hd x).le) ≫ h.forward.app (x + b) =
      step N (show x + a ≤ x + b + a from add_le_add_left
        (show x ≤ x + b from fun i => le_add_of_nonneg_right (r + r).property) a)
    rw [Category.assoc]
    have ht : step M (hd x).le ≫ h.forward.app (x + b) =
        h.forward.app (x + a + a) ≫ step N (add_le_add_left (hd x).le a) :=
      h.forward.naturality (homOfLE (hd x).le)
    rw [ht, ← Category.assoc, h.backward_forward, step_trans]

set_option backward.isDefEq.respectTransparency false in
private theorem opTrivial_unshift {M : PM n k} {a : Grade n} {r : ℝ≥0}
    (h : IsTrivial r (shift a M)) : IsTrivial r M := by
  apply NatTrans.ext
  funext x
  have he : x - a + a = x := sub_add_cancel x a
  have he' : x - a + diagonal n r + a = x + diagonal n r := by rw [add_right_comm, he]
  have hz := NatTrans.congr_app h (x - a)
  change step M (show x - a + a ≤ x - a + diagonal n r + a from
    add_le_add_left (show x - a ≤ x - a + diagonal n r from fun i => le_add_of_nonneg_right r.property) a) = 0 at hz
  have transfer (u v : Grade n) (hu : u = x) (hv : v = x + diagonal n r)
      (huv : u ≤ v) (hh : step M huv = 0) :
      step M (show x ≤ x + diagonal n r from fun i => le_add_of_nonneg_right r.property) = 0 := by
    subst u
    subst v
    exact hh
  exact transfer _ _ he he' _ hz

private theorem opFloor_ahead (S : CountableLevels) {β : ℝ≥0}
    (hmesh : ∀ j, S.mesh j ≤ (β : ℝ)) (x : Grade n) :
    ∃ p : GridLattice n, x ≤ S.grid n p ∧ S.grid n p ≤ x + diagonal n β := by
  obtain ⟨p, hp, hmax⟩ := countableGrid_floor S (x + diagonal n β)
  refine ⟨p, fun i => ?_, hp⟩
  have hn : x i + (β : ℝ) < S.level (p i + 1) := by
    refine lt_of_not_ge fun h => ?_
    let q : GridLattice n := Function.update p i (p i + 1)
    have hq : S.grid n q ≤ x + diagonal n β := by
      intro j
      change S.level (q j) ≤ x j + (β : ℝ)
      by_cases hi : j = i
      · subst j
        simpa only [q, Function.update_self] using h
      · have hpj : S.level (p j) ≤ x j + (β : ℝ) := hp j
        simpa only [q, Function.update_of_ne hi] using hpj
    have hm : q i ≤ p i := hmax q hq i
    simp only [q, Function.update_self] at hm
    omega
  have hm := hmesh (p i)
  change S.level (p i + 1) - S.level (p i) ≤ (β : ℝ) at hm
  change x i ≤ S.level (p i)
  linarith

set_option backward.isDefEq.respectTransparency false in
private theorem opSample_trivial (S : CountableLevels) {e β : ℝ≥0}
    (hmesh : ∀ j, S.mesh j ≤ (β : ℝ)) {M : PM n k}
    (hM : IsTrivial e M) : IsTrivial (e + β) (restrictExtend (S.grid n) M) := by
  letI : Category (GridLattice n) := Preorder.smallCategory _
  let G := S.grid n
  let F := G.monotone.functor
  let X := restrict G M
  let E := restrictExtend G M
  let u : X ⟶ F ⋙ E := F.lanUnit.app X
  apply (F.lan.obj X).hom_ext_of_isLeftKanExtension (F.lanUnit.app X)
  apply NatTrans.ext
  funext p
  obtain ⟨q, hq, hq'⟩ := opFloor_ahead S hmesh (G p + diagonal n e)
  have he : G p ≤ G p + diagonal n e := fun i => le_add_of_nonneg_right e.property
  have hpq : p ≤ q := G.le_iff_le.mp (he.trans hq)
  have hq'' : G q ≤ G p + diagonal n (e + β) := by
    intro i
    have hh := hq' i
    change G q i ≤ G p i + (e : ℝ) + (β : ℝ) at hh
    change G q i ≤ G p i + ((e + β : ℝ≥0) : ℝ)
    push_cast
    linarith
  have h : step M (G.monotone hpq) = 0 := by
    have hz : step M he = 0 := NatTrans.congr_app hM (G p)
    rw [← step_trans M he hq, hz, zero_comp]
  have hu : step M (G.monotone hpq) ≫ u.app q = u.app p ≫ step E (G.monotone hpq) :=
    u.naturality (homOfLE hpq)
  change u.app p ≫ step E ((G.monotone hpq).trans hq'') = u.app p ≫ 0
  rw [← step_trans E (G.monotone hpq) hq'', ← Category.assoc, ← hu, h, zero_comp, zero_comp, comp_zero]

set_option backward.isDefEq.respectTransparency false in
private theorem opTrivial_shift {M : PM n k} (a : Grade n) {e : ℝ≥0}
    (hM : IsTrivial e M) : IsTrivial e (shift a M) := by
  apply NatTrans.ext
  funext x
  have h : x + a + diagonal n e = x + diagonal n e + a := add_right_comm _ _ _
  have he : x + a ≤ x + a + diagonal n e := fun i => le_add_of_nonneg_right e.property
  change step M (he.trans h.le) = 0
  have hz : step M he = 0 := NatTrans.congr_app hM (x + a)
  rw [← step_trans M he h.le, hz, zero_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem opNeighbor (hn : 1 ≤ n) {ε : ℝ≥0} (hε : 0 < ε)
    {M : PM n k} (hM : FinitelyPresented M) (hnear : IsNearlyIndecomposable ε M) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ N : PM n k, PFD N →
      interleavingDist M N < (δ : ℝ≥0∞) → IsNearlyIndecomposable ε N := by
  obtain ⟨A, B, hA, ⟨e, he, heB⟩, ⟨v⟩⟩ := hnear
  have hAf := (finitelyPresented_summands hM ⟨v⟩).1
  have hAp := finitelyPresented_pfd hAf
  obtain ⟨cuts, ⟨vf⟩⟩ := (lemma2_1 hn A hAp).mp hAf
  let β : ℝ≥0 := (ε - e) / 4
  have hβ : 0 < β := div_pos (tsub_pos_of_lt he) (by norm_num)
  have hstrict : β + (e + β) + β < ε := by
    have he' : (e : ℝ) < (ε : ℝ) := he
    apply NNReal.coe_lt_coe.mp
    dsimp [β]
    push_cast [NNReal.coe_sub he.le]
    linarith
  obtain ⟨S, α, hα, hαβ, hmesh, hcuts⟩ := boundedMesh_refinement cuts hβ
  letI : Category (GridLattice n) := Preorder.smallCategory _
  let G := S.grid n
  have hG : IsGridExtension G A := by
    apply gridExtension_refine (G := finiteGrid n cuts) (H := G) _ ⟨_, ⟨vf⟩⟩
    rintro _ ⟨p, rfl⟩
    have hp (i : Fin n) : ∃ j, S.level j = ((p i : {x // x ∈ cuts}) : ℝ) :=
      hcuts (p i) (p i).property
    choose q hq using hp
    exact ⟨q, funext hq⟩
  let F : PM n k ⥤ PM n k :=
    (Functor.whiskeringLeft (GridLattice n) (Grade n) (ModuleCat k)).obj G.monotone.functor ⋙ extend G
  let Shift (a : Grade n) : PM n k ⥤ PM n k :=
    (Functor.whiskeringLeft (Grade n) (Grade n) (ModuleCat k)).obj (translate a)
  haveI : PreservesColimits F := by
    letI := opWhisker_preserves (k := k) G.monotone.functor
    change PreservesColimits ((Functor.whiskeringLeft _ _ (ModuleCat k)).obj G.monotone.functor ⋙
      G.monotone.functor.lan)
    infer_instance
  haveI : F.Additive := by
    letI := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
    exact Functor.additive_of_preservesBinaryBiproducts F
  let c : F.obj A ⟶ A := (G.monotone.functor.lanAdjunction (ModuleCat k)).counit.app A
  haveI : IsIso c := restrictExtend_iso hG
  let Q : F.obj A ≅ A := asIso c
  let δ := α / 3
  refine ⟨δ, div_pos hα (by norm_num), fun N hN hd => ?_⟩
  rw [interleavingDist_congr v (Iso.refl N)] at hd
  obtain ⟨r, hr, hi⟩ := exists_interleaving_lt hd
  let a := diagonal n r
  let t := r + r
  let τ := diagonal n t
  have ht : t < α := by
    have hr' : (r : ℝ) < (α : ℝ) / 3 := by exact_mod_cast hr
    have hh : 0 < (α : ℝ) := hα
    apply NNReal.coe_lt_coe.mp
    change ((r + r : ℝ≥0) : ℝ) < (α : ℝ)
    push_cast
    linarith
  obtain ⟨f, g, hfg, hgf⟩ := opRoundTrips hi
  let L := shift a N
  let u := F.map (diagonalUnit A t)
  haveI : IsIso u := sampled_unit_isIso S (fun j => (hmesh j).1) ht hG
  let fA : A ⟶ F.obj L := Q.inv ≫ F.map (biprod.inl ≫ f)
  let gA : F.obj L ⟶ A := F.map (g ≫ shiftMap τ biprod.fst) ≫ inv u ≫ Q.hom
  have hfgA : fA ≫ gA = 𝟙 A := by
    have hA' : (biprod.inl ≫ f) ≫ (g ≫ shiftMap τ biprod.fst) = diagonalUnit A t := by
      rw [Category.assoc, ← Category.assoc f, hfg, ← opUnit_naturality]
      simp [t]
    dsimp only [fA, gA]
    rw [Category.assoc, ← CategoryTheory.Functor.map_comp_assoc, hA']
    change Q.inv ≫ u ≫ inv u ≫ Q.hom = _
    simp
  obtain ⟨D⟩ := theorem2_1_exists N hN
  let d := D.decomposition.some
  haveI (a : Grade n) : PreservesColimits (Shift a) := opWhisker_preserves (translate a)
  let J := Shift a ⋙ F
  haveI : PreservesColimits J := by dsimp only [J]; infer_instance
  let E := J.mapIso d ≪≫ PreservesCoproduct.iso J D.summand
  obtain ⟨π, hπ, hπ0⟩ := opProjections (fun j => J.obj (D.summand j))
  obtain ⟨i, hi⟩ := coprod_component_unit (fun j => J.obj (D.summand j)) hA hAp
    (fA ≫ E.hom) (E.inv ≫ gA) (by simpa only [Category.assoc, Iso.hom_inv_id_assoc] using hfgA) π hπ hπ0
  obtain ⟨p, hp, hp0⟩ := opProjections D.summand
  let iD := Sigma.ι D.summand i ≫ d.inv
  let pD := d.hom ≫ p i
  have hip : iD ≫ pD = 𝟙 _ := by simp [iD, pD, hp]
  haveI : IsSplitMono iD := IsSplitMono.mk' ⟨pD, hip⟩
  let C := cokernel iD
  let b := binaryBiconeOfIsSplitMonoOfCokernel (cokernelIsCokernel iD)
  let iC : C ⟶ N := b.inr
  let pC : N ⟶ C := b.snd
  have hiC : iC ≫ pC = 𝟙 C := b.inr_snd
  have hiD : iD ≫ pC = 0 := b.inl_snd
  refine ⟨D.summand i, C, D.indecomposable i, ?_, ⟨biprod.uniqueUpToIso _ _
    (isBilimitBinaryBiconeOfIsSplitMonoOfCokernel (cokernelIsCokernel iD))⟩⟩
  have hSigmaI (j : D.Index) : Sigma.ι (fun j => J.obj (D.summand j)) j ≫ E.inv =
      J.map (Sigma.ι D.summand j ≫ d.inv) := by
    simp [E, CategoryTheory.Functor.map_comp, PreservesCoproduct.inv_hom, sigmaComparison]
  have hSigmaP : E.hom ≫ π i = J.map pD := by
    apply (cancel_epi E.inv).mp
    apply Sigma.hom_ext
    intro j
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, hSigmaI j, ← CategoryTheory.Functor.map_comp]
    by_cases hji : j = i
    · subst j
      simp [iD, pD, hp, hπ]
    · simp [iD, pD, hp0 _ _ hji, hπ0 _ _ hji]
  let s := fA ≫ J.map pD ≫ J.map iD ≫ gA
  haveI : IsIso s := by
    have hh := hi
    dsimp only [s, iD]
    rw [← hSigmaI, ← hSigmaP]
    simpa only [Category.assoc] using hh
  let jD := inv s ≫ fA ≫ J.map pD
  have hjD : jD ≫ J.map iD ≫ gA = 𝟙 A := by
    change inv s ≫ s = _
    simp
  let q := J.map iC - (J.map iC ≫ gA) ≫ jD ≫ J.map iD
  have hq : q ≫ J.map pC = 𝟙 _ := by
    have h₁ := congrArg J.map hiC
    have h₂ := congrArg J.map hiD
    simp only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_zero] at h₁ h₂
    simp [q, Preadditive.sub_comp, Category.assoc, h₁, h₂]
  have hqA : q ≫ gA = 0 := by
    change (J.map iC - (J.map iC ≫ gA) ≫ jD ≫ J.map iD) ≫ gA = 0
    simp only [Preadditive.sub_comp, Category.assoc, hjD, Category.comp_id, sub_self]
  have hqA' : q ≫ F.map (g ≫ shiftMap τ biprod.fst) = 0 := by
    have h := congrArg (fun z => z ≫ Q.inv ≫ u) hqA
    simpa [gA, Category.assoc] using h
  have htotal : F.map (shiftMap τ biprod.fst) ≫ F.map (shiftMap τ biprod.inl) +
      F.map (shiftMap τ biprod.snd) ≫ F.map (shiftMap τ biprod.inr) = 𝟙 (F.obj (shift τ (A ⊞ B))) := by
    haveI : (Shift τ).Additive := by
      letI := preservesBinaryBiproducts_of_preservesBinaryCoproducts (Shift τ)
      exact Functor.additive_of_preservesBinaryBiproducts _
    have hh := congrArg (F.map ∘ (Shift τ).map) (biprod.total (X := A) (Y := B))
    change F.map ((Shift τ).map biprod.fst) ≫ F.map ((Shift τ).map biprod.inl) +
      F.map ((Shift τ).map biprod.snd) ≫ F.map ((Shift τ).map biprod.inr) =
        𝟙 (F.obj ((Shift τ).obj (A ⊞ B)))
    simpa only [Function.comp_apply, Functor.map_add, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_id] using hh
  let l : F.obj (shift a C) ⟶ F.obj (shift τ B) := q ≫ F.map (g ≫ shiftMap τ biprod.snd)
  let m : F.obj (shift τ B) ⟶ F.obj (shift τ (shift a C)) :=
    F.map (shiftMap τ biprod.inr ≫ shiftMap τ f ≫ shiftMap τ (shiftMap a pC))
  have hrep : l ≫ m = F.map (diagonalUnit (shift a C) t) := by
    let w : F.obj (shift a C) ⟶ F.obj (shift τ (A ⊞ B)) := q ≫ F.map g
    have h0 : w ≫ F.map (shiftMap τ biprod.fst) = 0 := by
      simpa only [w, CategoryTheory.Functor.map_comp, Category.assoc] using hqA'
    have hw : w ≫ F.map (shiftMap τ biprod.snd) = l := by
      simp only [w, l, CategoryTheory.Functor.map_comp, Category.assoc]
    have hsub : w = l ≫ F.map (shiftMap τ biprod.inr) := by
      have hh := congrArg (fun x => w ≫ x) htotal
      change w ≫ (F.map (shiftMap τ biprod.fst) ≫ F.map (shiftMap τ biprod.inl) +
        F.map (shiftMap τ biprod.snd) ≫ F.map (shiftMap τ biprod.inr)) = w ≫ 𝟙 _ at hh
      rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc w, h0, hw,
        zero_comp, zero_add, Category.comp_id] at hh
      exact hh.symm
    let p' : L ⟶ shift a C := shiftMap a pC
    have hq' : (q : F.obj (shift a C) ⟶ F.obj L) ≫ F.map p' = 𝟙 _ := hq
    have hgfp : g ≫ (shiftMap τ f ≫ shiftMap τ p') = p' ≫ diagonalUnit (shift a C) t := by
      have hgf' : g ≫ shiftMap τ f = diagonalUnit L t := hgf
      rw [← Category.assoc, hgf']
      exact (opUnit_naturality p' t).symm
    calc
      l ≫ m = (l ≫ F.map (shiftMap τ biprod.inr)) ≫ F.map (shiftMap τ f ≫ shiftMap τ p') := by
        change l ≫ F.map (shiftMap τ biprod.inr ≫ shiftMap τ f ≫ shiftMap τ p') = _
        simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      _ = q ≫ F.map (g ≫ (shiftMap τ f ≫ shiftMap τ p')) := by
        rw [← hsub]
        change (q ≫ F.map g) ≫ _ = _
        simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      _ = F.map (diagonalUnit (shift a C) t) := by
        rw [hgfp, CategoryTheory.Functor.map_comp, ← Category.assoc, hq', Category.id_comp]
  obtain ⟨m', hm'⟩ := lemma4_2 S hα hαβ hmesh ht.le (shift a C)
  have htrivB : IsTrivial (e + β) (F.obj (shift τ B)) :=
    opSample_trivial S (fun j => (hmesh j).2) (opTrivial_shift τ heB)
  have htrivC : IsTrivial (β + (e + β)) (F.obj (shift a C)) :=
    opTrivial_of_factor l (m ≫ m') (by rw [← Category.assoc, hrep]; exact hm') htrivB
  exact ⟨_, hstrict, opTrivial_unshift (lemma4_3 S hβ (fun j => (hmesh j).2) _ htrivC)⟩

/-- Theorem B, pp. 20–22. A nearly indecomposable finitely presented module has a neighborhood of nearly indecomposable PFD modules. -/
theorem nearlyIndecomposable_neighbor (hn : 1 ≤ n) {ε : ℝ≥0} (hε : 0 < ε)
    {M : PM n k} (hM : FinitelyPresented M) (hnear : IsNearlyIndecomposable ε M) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ N : PM n k, PFD N →
      interleavingDist M N < (δ : ℝ≥0∞) → IsNearlyIndecomposable ε N :=
  opNeighbor hn hε hM hnear

/-- Theorem B, pp. 20–22. Nearly indecomposable classes form an open set. -/
theorem theoremB (hn : 1 ≤ n) {ε : ℝ≥0} (hε : 0 < ε) :
    IsOpen (nearlyIndecomposableClasses (n := n) (k := k) ε) := by
  apply EMetric.isOpen_iff.mpr
  rintro x ⟨M, hM, rfl, hnear⟩
  obtain ⟨δ, hδ, h⟩ := nearlyIndecomposable_neighbor hn hε hM hnear
  refine ⟨δ, ENNReal.coe_pos.mpr hδ, ?_⟩
  intro y
  refine Quotient.inductionOn y ?_
  rintro ⟨N, hN⟩ hy
  change edist (moduleClass N hN) (moduleClass M hM) < (δ : ℝ≥0∞) at hy
  rw [edist_comm, edist_moduleClass] at hy
  exact ⟨N, hN, rfl, h N (finitelyPresented_pfd hN) hy⟩

end P2211_15306

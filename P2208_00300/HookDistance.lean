import P2208_00300.Intervals
import Mathlib.Data.ZMod.Basic

open CategoryTheory CategoryTheory.Limits P2112_11901
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2208_00300

variable {n : ℕ} {k : Type} [Field k]

def endpointDist : WithTop ℝ → WithTop ℝ → ℝ≥0∞
  | ⊤, ⊤ => 0
  | (a : ℝ), (b : ℝ) => edist a b
  | ⊤, (_ : ℝ) | (_ : ℝ), ⊤ => ⊤

def rectangleEndpointDist (R S : OpenRectangle n) : ℝ≥0∞ :=
  max (edist R.birth S.birth) (⨆ j, endpointDist (R.death j) (S.death j))

def hookDeathDist : WithTop (Grade n) → WithTop (Grade n) → ℝ≥0∞
  | ⊤, ⊤ => 0
  | (a : Grade n), (b : Grade n) => edist a b
  | ⊤, (_ : Grade n) | (_ : Grade n), ⊤ => ⊤

def hookEndpointDist (H J : Hook (Grade n)) : ℝ≥0∞ :=
  max (edist H.birth J.birth) (hookDeathDist H.death J.death)

def OpenRectangle.halfWidth (R : OpenRectangle n) : ℝ≥0∞ :=
  ⨅ j : Fin n, endpointDist (R.birth j) (R.death j) / 2

def Hook.halfWidth (H : Hook (Grade n)) : ℝ≥0∞ :=
  hookDeathDist H.birth H.death / 2

private theorem hd_value_zero (I : GradeInterval n) {x : Grade n}
    (hx : x ∉ I.support) (v : intervalValue k I x) : (v : k) = 0 := by
  have hv := v.property
  change (v : k) ∈ (if x ∈ I.support then (⊤ : Submodule k k) else ⊥) at hv
  rw [ite_eq_right hx] at hv
  exact (Submodule.mem_bot k).mp hv

private theorem hd_value_one (I : GradeInterval n) {x : Grade n} (hx : x ∈ I.support) :
    (1 : k) ∈ intervalValue k I x := by
  simp [intervalValue, hx]

private theorem hd_step_apply (I : GradeInterval n) {x y : Grade n} (h : x ≤ y)
    (v : intervalValue k I x) :
    (show intervalValue k I y from (step (intervalModule k I) h).hom v).val =
      if y ∈ I.support then (v : k) else 0 := by
  change (show intervalValue k I y from (intervalMap I (homOfLE h)).hom v).val = _
  unfold intervalMap
  by_cases hy : y ∈ I.support
  · rw [dite_eq_left hy, ite_eq_left hy]
    rfl
  · rw [dite_eq_right hy, ite_eq_right hy]
    rfl

private theorem hd_morphism (I J : GradeInterval n) (a : Grade n)
    (h : ∀ ⦃x y : Grade n⦄, x ≤ y → x ∈ I.support → y + a ∈ J.support →
      y ∈ I.support ∧ x + a ∈ J.support) :
    ∃ f : intervalModule k I ⟶ shift a (intervalModule k J),
      ∀ (x : Grade n) (v : intervalValue k I x),
        (show intervalValue k J (x + a) from (f.app x).hom v).val =
          if x + a ∈ J.support then (v : k) else 0 := by
  let app (x : Grade n) : (intervalModule k I).obj x ⟶ (intervalModule k J).obj (x + a) :=
    if hx : x + a ∈ J.support then
      ModuleCat.ofHom (Submodule.inclusion (show intervalValue k I x ≤ intervalValue k J (x + a) by
        change intervalValue k I x ≤ (if x + a ∈ J.support then ⊤ else ⊥)
        rw [ite_eq_left hx]
        exact le_top))
    else 0
  have happ (x : Grade n) (v : intervalValue k I x) :
      (show intervalValue k J (x + a) from (app x).hom v).val =
        if x + a ∈ J.support then (v : k) else 0 := by
    dsimp only [app]
    by_cases hx : x + a ∈ J.support
    · erw [dite_eq_left hx]
      exact (ite_eq_left hx).symm
    · erw [dite_eq_right hx]
      exact (ite_eq_right hx).symm
  refine ⟨{ app := app, naturality := ?_ }, happ⟩
  intro x y f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change (show intervalValue k J (y + a) from
      (app y).hom ((step (intervalModule k I) (leOfHom f)).hom v)).val =
    (show intervalValue k J (y + a) from
      (step (intervalModule k J) (show x + a ≤ y + a from fun j =>
        add_le_add (leOfHom f j) le_rfl)).hom ((app x).hom v)).val
  erw [happ, hd_step_apply, hd_step_apply, happ]
  by_cases hy : y + a ∈ J.support
  · by_cases hx : x ∈ I.support
    · obtain ⟨hi, hj⟩ := h (leOfHom f) hx hy
      simp [hy, hi, hj]
    · simp [hd_value_zero I hx v]
  · simp [hy]

private theorem hd_zero_interleaved (I : GradeInterval n) (ε : ℝ≥0) :
    Interleaved (intervalModule k I) 0 ε ↔
      ∀ x ∈ I.support, x + diagonal n ε + diagonal n ε ∉ I.support := by
  constructor
  · rintro ⟨h⟩ x hx hy
    have hz : h.forward.app x = 0 :=
      ((Functor.isZero_iff _).mp (isZero_zero (PM n k)) _).eq_of_tgt _ _
    have hle : x ≤ x + diagonal n ε + diagonal n ε := fun j =>
      (le_add_of_nonneg_right (NNReal.coe_nonneg ε)).trans
        (le_add_of_nonneg_right (NNReal.coe_nonneg ε))
    have he : (0 : (intervalModule k I).obj x ⟶ (0 : PM n k).obj (x + diagonal n ε)) ≫
        h.backward.app (x + diagonal n ε) = step (intervalModule k I) hle :=
      (congrArg (fun u : (intervalModule k I).obj x ⟶ (0 : PM n k).obj (x + diagonal n ε) =>
        u ≫ h.backward.app (x + diagonal n ε)) hz.symm).trans (h.forward_backward x)
    rw [zero_comp] at he
    let v : intervalValue k I x := ⟨1, hd_value_one I hx⟩
    have hv := hd_step_apply I hle v
    rw [ite_eq_left hy] at hv
    erw [← he] at hv
    exact zero_ne_one hv
  · intro h
    refine ⟨⟨fun _ => NNReal.coe_nonneg _, fun _ => NNReal.coe_nonneg _, 0, 0, ?_, ?_⟩⟩
    · intro x
      have hle : x ≤ x + diagonal n ε + diagonal n ε := fun j =>
        (le_add_of_nonneg_right (NNReal.coe_nonneg ε)).trans
          (le_add_of_nonneg_right (NNReal.coe_nonneg ε))
      change (0 : (intervalModule k I).obj x ⟶ (0 : PM n k).obj (x + diagonal n ε)) ≫
        (0 : (0 : PM n k).obj (x + diagonal n ε) ⟶
          (intervalModule k I).obj (x + diagonal n ε + diagonal n ε)) = step _ hle
      rw [zero_comp]
      symm
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      change (show intervalValue k I (x + diagonal n ε + diagonal n ε) from
        (step (intervalModule k I) hle).hom v).val = 0
      erw [hd_step_apply]
      by_cases hx : x ∈ I.support
      · rw [ite_eq_right (h x hx)]
      · rw [hd_value_zero I hx v, ite_self]
    · intro x
      exact ((Functor.isZero_iff _).mp (isZero_zero (PM n k)) x).eq_of_src _ _

private theorem hd_dist_of_threshold {M N : PM n k} (d : ℝ≥0∞)
    (h : ∀ ε : ℝ≥0, Interleaved M N ε ↔ d ≤ (ε : ℝ≥0∞)) :
    interleavingDist M N = d := by
  apply le_antisymm
  · by_cases hd : d = ⊤
    · simp [hd]
    · lift d to ℝ≥0 using hd
      exact iInf₂_le d ((h d).2 le_rfl)
  · exact le_iInf₂ fun ε he => (h ε).1 he

private theorem hd_shift_le (ε : ℝ≥0) (x : Grade n) : x ≤ x + diagonal n ε :=
  fun _ => le_add_of_nonneg_right (NNReal.coe_nonneg ε)

private theorem hd_two_shift_le (ε : ℝ≥0) (x : Grade n) :
    x ≤ x + diagonal n ε + diagonal n ε :=
  (hd_shift_le ε x).trans (hd_shift_le ε (x + diagonal n ε))

private theorem hd_round_scalar (I J : GradeInterval n) (ε : ℝ≥0)
    (f : intervalModule k I ⟶ shift (diagonal n ε) (intervalModule k J))
    (g : intervalModule k J ⟶ shift (diagonal n ε) (intervalModule k I))
    (hf : ∀ (x : Grade n) (v : intervalValue k I x),
      (show intervalValue k J (x + diagonal n ε) from (f.app x).hom v).val =
        if x + diagonal n ε ∈ J.support then v.val else 0)
    (hg : ∀ (x : Grade n) (v : intervalValue k J x),
      (show intervalValue k I (x + diagonal n ε) from (g.app x).hom v).val =
        if x + diagonal n ε ∈ I.support then v.val else 0)
    (hm : ∀ x ∈ I.support, x + diagonal n ε + diagonal n ε ∈ I.support →
      x + diagonal n ε ∈ J.support) (x : Grade n) :
    f.app x ≫ g.app (x + diagonal n ε) = step (intervalModule k I) (hd_two_shift_le ε x) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  change (show intervalValue k I (x + diagonal n ε + diagonal n ε) from
    (g.app (x + diagonal n ε)).hom ((f.app x).hom w)).val =
      (show intervalValue k I (x + diagonal n ε + diagonal n ε) from
        (step (intervalModule k I) (hd_two_shift_le ε x)).hom w).val
  erw [hg, hf, hd_step_apply]
  by_cases hx : x ∈ I.support
  · by_cases hz : x + diagonal n ε + diagonal n ε ∈ I.support
    · simp only [ite_eq_left hz, ite_eq_left (hm x hx hz)]
    · simp only [ite_eq_right hz]
  · rw [hd_value_zero I hx w, ite_self, ite_self]

private theorem hd_pair_construct (I J : GradeInterval n) (b c : Grade n) (ε : ℝ≥0)
    (hI : ∀ ⦃x⦄, x ∈ I.support → b ≤ x)
    (hJ : ∀ ⦃x⦄, x ∈ J.support → c ≤ x)
    (dI : ∀ ⦃x y⦄, b ≤ x → x ≤ y → y ∈ I.support → x ∈ I.support)
    (dJ : ∀ ⦃x y⦄, c ≤ x → x ≤ y → y ∈ J.support → x ∈ J.support)
    (bc : c ≤ b + diagonal n ε) (cb : b ≤ c + diagonal n ε)
    (ij : ∀ x, b ≤ x → x + diagonal n ε ∈ J.support → x ∈ I.support)
    (ji : ∀ x, c ≤ x → x + diagonal n ε ∈ I.support → x ∈ J.support) :
    Interleaved (intervalModule k I) (intervalModule k J) ε := by
  let a := diagonal n ε
  have hs {x y : Grade n} (h : x ≤ y) : x + a ≤ y + a := fun j => add_le_add (h j) le_rfl
  obtain ⟨f, hf⟩ := hd_morphism (k := k) I J a (fun _ _ h hx hy =>
    ⟨ij _ ((hI hx).trans h) hy, dJ (bc.trans (hs (hI hx))) (hs h) hy⟩)
  obtain ⟨g, hg⟩ := hd_morphism (k := k) J I a (fun _ _ h hx hy =>
    ⟨ji _ ((hJ hx).trans h) hy, dI (cb.trans (hs (hJ hx))) (hs h) hy⟩)
  refine ⟨⟨fun _ => NNReal.coe_nonneg ε, fun _ => NNReal.coe_nonneg ε, f, g, ?_, ?_⟩⟩
  · exact hd_round_scalar I J ε f g hf hg (fun x hx hz => ji _ (bc.trans (hs (hI hx))) hz)
  · exact hd_round_scalar J I ε g f hg hf (fun x hx hz => ij _ (cb.trans (hs (hJ hx))) hz)

private theorem hd_pair_both_zero (I J : GradeInterval n) (ε : ℝ≥0)
    (hI : Interleaved (intervalModule k I) 0 ε) (hJ : Interleaved (intervalModule k J) 0 ε) :
    Interleaved (intervalModule k I) (intervalModule k J) ε := by
  have aux (L : GradeInterval n) (hL : Interleaved (intervalModule k L) 0 ε) (x : Grade n) :
      step (intervalModule k L) (hd_two_shift_le ε x) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    change (show intervalValue k L _ from (step (intervalModule k L) (hd_two_shift_le ε x)).hom w).val = 0
    erw [hd_step_apply]
    by_cases hx : x ∈ L.support
    · rw [ite_eq_right ((hd_zero_interleaved _ _).1 hL x hx)]
    · rw [hd_value_zero L hx w, ite_self]
  refine ⟨⟨fun _ => NNReal.coe_nonneg ε, fun _ => NNReal.coe_nonneg ε, 0, 0, ?_, ?_⟩⟩
  · intro x
    rw [aux I hI]
    exact zero_comp
  · intro x
    rw [aux J hJ]
    exact zero_comp

private theorem hd_nonzero_shift (I J : GradeInterval n) (a b : Grade n)
    (hb : b ∈ I.support) (hmin : ∀ x ∈ I.support, b ≤ x)
    (f : intervalModule k I ⟶ shift a (intervalModule k J)) (hf : f ≠ 0) :
    b + a ∈ J.support ∧ ∀ x, b ≤ x → x + a ∈ J.support → x ∈ I.support := by
  have nat (x : Grade n) (h : b ≤ x) :
      step (intervalModule k I) h ≫ f.app x = f.app b ≫
        step (intervalModule k J) (show b + a ≤ x + a from fun j => add_le_add (h j) le_rfl) :=
    f.naturality (homOfLE h)
  have hfb : f.app b ≠ 0 := by
    intro hzero
    apply hf
    ext1
    funext x
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    by_cases hx : x ∈ I.support
    · let w : intervalValue k I b := ⟨(show intervalValue k I x from v).val, by simp [intervalValue, hb]⟩
      have hs : (step (intervalModule k I) (hmin x hx)).hom w = v := by
        apply Subtype.ext
        erw [hd_step_apply, ite_eq_left hx]
      have hcomp : step (intervalModule k I) (hmin x hx) ≫ f.app x =
          (0 : (intervalModule k I).obj b ⟶ (intervalModule k J).obj (x + a)) :=
        (nat x (hmin x hx)).trans (by erw [hzero, zero_comp])
      have he := congrArg (fun g : (intervalModule k I).obj b ⟶ (intervalModule k J).obj (x + a) =>
        g.hom w) hcomp
      change (f.app x).hom ((step (intervalModule k I) (hmin x hx)).hom w) = 0 at he
      change (f.app x).hom v = 0
      erw [hs] at he
      exact he
    · have hz : v = 0 := Subtype.ext (hd_value_zero I hx v)
      rw [hz, map_zero, map_zero]
  have hpoint : ∃ w : intervalValue k I b,
      (show intervalValue k J (b + a) from (f.app b).hom w).val ≠ 0 := by
    by_contra! hn
    apply hfb
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    exact Subtype.ext (hn w)
  obtain ⟨w, hw⟩ := hpoint
  refine ⟨not_not.mp (fun h => hw (hd_value_zero J h ((f.app b).hom w))), ?_⟩
  intro x hx hj
  by_contra hi
  have hn := congrArg (fun g : (intervalModule k I).obj b ⟶ (intervalModule k J).obj (x + a) =>
      (show intervalValue k J (x + a) from g.hom w).val) (nat x hx)
  have hz : (step (intervalModule k I) hx).hom w = 0 :=
    Subtype.ext (hd_value_zero I hi _)
  change (show intervalValue k J (x + a) from (f.app x).hom ((step (intervalModule k I) hx).hom w)).val =
    (show intervalValue k J (x + a) from
      (step (intervalModule k J) (show b + a ≤ x + a from fun j => add_le_add (hx j) le_rfl)).hom
        ((f.app b).hom w)).val at hn
  erw [hz, map_zero, hd_step_apply, ite_eq_left hj] at hn
  exact hw hn.symm

private theorem hd_pair_nonzero (I J : GradeInterval n) (ε : ℝ≥0)
    (h : AsymInterleaving (intervalModule k I) (intervalModule k J) (diagonal n ε) (diagonal n ε))
    (hbig : ¬ Interleaved (intervalModule k I) 0 ε ∨ ¬ Interleaved (intervalModule k J) 0 ε) :
    h.forward ≠ 0 ∧ h.backward ≠ 0 := by
  have key (L : GradeInterval n) (hl : ∀ x, step (intervalModule k L) (hd_two_shift_le ε x) = 0) :
      Interleaved (intervalModule k L) 0 ε := by
    apply (hd_zero_interleaved _ _).2
    intro x hx hz
    let v : intervalValue k L x := ⟨1, hd_value_one L hx⟩
    have hv := hd_step_apply L (hd_two_shift_le ε x) v
    rw [ite_eq_left hz] at hv
    erw [hl x] at hv
    exact zero_ne_one hv
  constructor
  · intro hf
    have hf' (x : Grade n) : h.forward.app x = 0 := congrArg (fun t => t.app x) hf
    rcases hbig with hb | hb
    · exact hb (key I (fun x => (h.forward_backward x).symm.trans (by erw [hf' x, zero_comp]; rfl)))
    · exact hb (key J (fun x => (h.backward_forward x).symm.trans (by erw [hf' _, comp_zero]; rfl)))
  · intro hg
    have hg' (x : Grade n) : h.backward.app x = 0 := congrArg (fun t => t.app x) hg
    rcases hbig with hb | hb
    · exact hb (key I (fun x => (h.forward_backward x).symm.trans (by erw [hg' _, comp_zero]; rfl)))
    · exact hb (key J (fun x => (h.backward_forward x).symm.trans (by erw [hg' x, zero_comp]; rfl)))

private theorem hd_real_edist_le (x y : ℝ) (ε : ℝ≥0) :
    edist x y ≤ (ε : ℝ≥0∞) ↔ x ≤ y + (ε : ℝ) ∧ y ≤ x + (ε : ℝ) := by
  rw [edist_le_coe, ← NNReal.coe_le_coe, coe_nndist, Real.dist_eq, abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

private theorem hd_grade_edist_le (x y : Grade n) (ε : ℝ≥0) :
    edist x y ≤ (ε : ℝ≥0∞) ↔
      x ≤ y + diagonal n ε ∧ y ≤ x + diagonal n ε := by
  rw [edist_le_coe]
  change nndist (show Fin n → ℝ from x) (show Fin n → ℝ from y) ≤ ε ↔ _
  rw [nndist_pi_le_iff]
  constructor
  · intro h
    have hj j := (hd_real_edist_le (x j) (y j) ε).1 (edist_le_coe.2 (h j))
    exact ⟨fun j => (hj j).1, fun j => (hj j).2⟩
  · intro h j
    exact edist_le_coe.1 ((hd_real_edist_le (x j) (y j) ε).2 ⟨h.1 j, h.2 j⟩)

private theorem hd_div_two_le (d : ℝ≥0∞) (ε : ℝ≥0) :
    d / 2 ≤ (ε : ℝ≥0∞) ↔ d ≤ ((ε + ε : ℝ≥0) : ℝ≥0∞) := by
  rw [ENNReal.div_le_iff (by norm_num) (by norm_num), ENNReal.coe_add, mul_two]

private theorem hd_rect_side_le (R : OpenRectangle n) (j : Fin n) (ε : ℝ≥0) :
    endpointDist (R.birth j) (R.death j) / 2 ≤ (ε : ℝ≥0∞) ↔
      R.death j ≤ (((R.birth + diagonal n ε + diagonal n ε) j : ℝ) : WithTop ℝ) := by
  rw [hd_div_two_le]
  cases hd : R.death j with
  | top => simp [endpointDist]
  | coe d =>
    have hb : R.birth j < d := WithTop.coe_lt_coe.mp (hd ▸ R.birth_lt_death j)
    rw [WithTop.coe_le_coe]
    change edist (R.birth j) d ≤ ((ε + ε : ℝ≥0) : ℝ≥0∞) ↔
      d ≤ R.birth j + (ε : ℝ) + (ε : ℝ)
    rw [hd_real_edist_le, NNReal.coe_add]
    constructor
    · intro h
      linarith [h.2]
    · intro h
      exact ⟨by linarith [NNReal.coe_nonneg ε], by linarith⟩

private theorem hd_rect_zero_radius (R : OpenRectangle n) (ε : ℝ≥0) :
    Interleaved (R.module k) 0 ε ↔ R.halfWidth ≤ (ε : ℝ≥0∞) := by
  show Interleaved (intervalModule k R.interval) 0 ε ↔ _
  rw [hd_zero_interleaved]
  have hb : R.birth ≤ R.birth + diagonal n ε + diagonal n ε :=
    fun j => by
      change R.birth j ≤ R.birth j + (ε : ℝ) + (ε : ℝ)
      linarith [NNReal.coe_nonneg ε]
  constructor
  · intro h
    have hn := h R.birth R.birth_mem
    have hj : ∃ j : Fin n, R.death j ≤
        (((R.birth + diagonal n ε + diagonal n ε) j : ℝ) : WithTop ℝ) := by
      by_contra! hp
      exact hn ⟨hb, hp⟩
    obtain ⟨j, hj⟩ := hj
    exact (iInf_le _ j).trans ((hd_rect_side_le R j ε).2 hj)
  · intro h x hx hy
    by_cases hn : Nonempty (Fin n)
    · let _ := hn
      obtain ⟨j, hj⟩ := Finite.exists_min (fun j : Fin n =>
        endpointDist (R.birth j) (R.death j) / 2)
      have hd := (hd_rect_side_le R j ε).1 ((le_iInf hj).trans h)
      have hx' : R.birth ≤ x := hx.1
      have hp : ((R.birth + diagonal n ε + diagonal n ε) j) ≤
          ((x + diagonal n ε + diagonal n ε) j) :=
        add_le_add (add_le_add (hx' j) le_rfl) le_rfl
      exact ((hd.trans (WithTop.coe_le_coe.mpr hp)).not_gt (hy.2 j))
    · have : IsEmpty (Fin n) := not_nonempty_iff.mp hn
      simp [OpenRectangle.halfWidth] at h

/-- Lemma 4.4, p. 15. The distance of a rectangle to zero is half its shortest side. -/
theorem lemma4_4_rectangle_zero (R : OpenRectangle n) :
    interleavingDist (R.module k) 0 = R.halfWidth := by
  exact hd_dist_of_threshold _ (hd_rect_zero_radius R)

private theorem hd_endpoint_le (s t : WithTop ℝ) (ε : ℝ≥0) :
    endpointDist s t ≤ (ε : ℝ≥0∞) ↔
      t ≤ s + ((ε : ℝ) : WithTop ℝ) ∧ s ≤ t + ((ε : ℝ) : WithTop ℝ) := by
  cases s <;> cases t
  · simp [endpointDist]
  · simp [endpointDist]
  · simp [endpointDist]
  · simp only [endpointDist, ← WithTop.coe_add, WithTop.coe_le_coe]
    exact (hd_real_edist_le _ _ _).trans and_comm

private theorem hd_rect_endpoint_le (R S : OpenRectangle n) (ε : ℝ≥0) :
    rectangleEndpointDist R S ≤ (ε : ℝ≥0∞) ↔
      (S.birth ≤ R.birth + diagonal n ε ∧ R.birth ≤ S.birth + diagonal n ε) ∧
        (∀ j, S.death j ≤ R.death j + ((ε : ℝ) : WithTop ℝ)) ∧
        (∀ j, R.death j ≤ S.death j + ((ε : ℝ) : WithTop ℝ)) := by
  rw [rectangleEndpointDist, max_le_iff, iSup_le_iff, hd_grade_edist_le, and_comm (a := R.birth ≤ _)]
  simp only [hd_endpoint_le, forall_and]

private theorem hd_rect_cross (R S : OpenRectangle n) (ε : ℝ≥0)
    (h : ∀ j, S.death j ≤ R.death j + ((ε : ℝ) : WithTop ℝ)) (x : Grade n)
    (hx : R.birth ≤ x) (hy : x + diagonal n ε ∈ S.support) : x ∈ R.support := by
  refine ⟨hx, fun j => ?_⟩
  have hsy := hy.2 j
  cases hd : R.death j with
  | top => simp
  | coe d =>
    have hle := h j
    rw [hd, ← WithTop.coe_add] at hle
    have hlt := WithTop.coe_lt_coe.mp (hsy.trans_le hle)
    exact WithTop.coe_lt_coe.mpr (lt_of_add_lt_add_right hlt)

private theorem hd_rect_nonzero_death (R S : OpenRectangle n) (ε : ℝ≥0)
    (hb : R.birth + diagonal n ε ∈ S.support)
    (h : ∀ x, R.birth ≤ x → x + diagonal n ε ∈ S.support → x ∈ R.support) :
    ∀ j, S.death j ≤ R.death j + ((ε : ℝ) : WithTop ℝ) := by
  intro j
  cases hd : R.death j with
  | top => simp
  | coe d =>
    rw [← WithTop.coe_add]
    by_contra! hbad
    let x : Grade n := fun c => if c = j then d else R.birth c
    have hself : x j = d := ite_eq_left rfl
    have hne {c : Fin n} (hc : c ≠ j) : x c = R.birth c := ite_eq_right hc
    have hbx : R.birth ≤ x := by
      intro c
      by_cases hc : c = j
      · subst c
        change R.birth j ≤ x j
        erw [hself]
        exact (WithTop.coe_lt_coe.mp (hd ▸ R.birth_lt_death j)).le
      · change R.birth c ≤ x c
        erw [hne hc]
    have hy : x + diagonal n ε ∈ S.support := by
      refine ⟨hb.1.trans (fun c => add_le_add (hbx c) le_rfl), fun c => ?_⟩
      change (↑(x c + (ε : ℝ)) : WithTop ℝ) < S.death c
      by_cases hc : c = j
      · subst c
        erw [hself]
        exact hbad
      · erw [hne hc]
        exact hb.2 c
    have hh := (h x hbx hy).2 j
    change (↑(x j) : WithTop ℝ) < R.death j at hh
    erw [hd, hself] at hh
    exact lt_irrefl _ hh

private theorem hd_rect_pair_radius (R S : OpenRectangle n) (ε : ℝ≥0) :
    Interleaved (R.module k) (S.module k) ε ↔
      min (rectangleEndpointDist R S) (max R.halfWidth S.halfWidth) ≤ (ε : ℝ≥0∞) := by
  rw [min_le_iff, max_le_iff]
  constructor
  · rintro ⟨h⟩
    by_cases hz : Interleaved (R.module k) 0 ε ∧ Interleaved (S.module k) 0 ε
    · exact Or.inr ⟨(hd_rect_zero_radius R ε).1 hz.1, (hd_rect_zero_radius S ε).1 hz.2⟩
    · have hbig : ¬ Interleaved (R.module k) 0 ε ∨ ¬ Interleaved (S.module k) 0 ε := not_and_or.mp hz
      obtain ⟨hf, hg⟩ := hd_pair_nonzero R.interval S.interval ε h hbig
      obtain ⟨hb, hRS⟩ := hd_nonzero_shift R.interval S.interval (diagonal n ε) R.birth
        R.birth_mem (fun _ hx => hx.1) h.forward hf
      obtain ⟨hc, hSR⟩ := hd_nonzero_shift S.interval R.interval (diagonal n ε) S.birth
        S.birth_mem (fun _ hx => hx.1) h.backward hg
      exact Or.inl ((hd_rect_endpoint_le R S ε).2
        ⟨⟨hb.1, hc.1⟩, hd_rect_nonzero_death R S ε hb hRS, hd_rect_nonzero_death S R ε hc hSR⟩)
  · rintro (h | ⟨hR, hS⟩)
    · obtain ⟨⟨hbc, hcb⟩, hdRS, hdSR⟩ := (hd_rect_endpoint_le R S ε).1 h
      apply hd_pair_construct R.interval S.interval R.birth S.birth ε
        (fun _ h => h.1) (fun _ h => h.1) ?_ ?_ hbc hcb
        (hd_rect_cross R S ε hdRS) (hd_rect_cross S R ε hdSR)
      · intro x y hx hxy hy
        exact ⟨hx, fun j => (WithTop.coe_le_coe.mpr (hxy j)).trans_lt (hy.2 j)⟩
      · intro x y hx hxy hy
        exact ⟨hx, fun j => (WithTop.coe_le_coe.mpr (hxy j)).trans_lt (hy.2 j)⟩
    · exact hd_pair_both_zero R.interval S.interval ε ((hd_rect_zero_radius R ε).2 hR)
        ((hd_rect_zero_radius S ε).2 hS)

/-- Lemma 4.4, p. 15. Two rectangles either match by endpoints or both match zero. -/
theorem lemma4_4_rectangle (R S : OpenRectangle n) :
    interleavingDist (R.module k) (S.module k) =
      min (rectangleEndpointDist R S) (max R.halfWidth S.halfWidth) := by
  exact hd_dist_of_threshold _ (hd_rect_pair_radius R S)

private theorem hd_hook_width_le (H : Hook (Grade n)) (ε : ℝ≥0) :
    H.halfWidth ≤ (ε : ℝ≥0∞) ↔
      H.death ≤ ((H.birth + diagonal n ε + diagonal n ε : Grade n) : WithTop (Grade n)) := by
  rw [Hook.halfWidth, hd_div_two_le]
  cases hd : H.death with
  | top => simp [hookDeathDist]
  | coe d =>
    have hb : H.birth ≤ d := WithTop.coe_le_coe.mp (hd ▸ H.birth_lt_death.le)
    rw [WithTop.coe_le_coe]
    change edist H.birth d ≤ ((ε + ε : ℝ≥0) : ℝ≥0∞) ↔ _
    rw [hd_grade_edist_le]
    have he : diagonal n (ε + ε) = diagonal n ε + diagonal n ε :=
      funext fun j => NNReal.coe_add _ _
    simp only [he, ← add_assoc]
    have hle : d ≤ d + diagonal n ε + diagonal n ε := fun j => by
      change d j ≤ d j + (ε : ℝ) + (ε : ℝ)
      linarith [NNReal.coe_nonneg ε]
    exact and_iff_right (hb.trans hle)

private theorem hd_hook_zero_radius (H : Hook (Grade n)) (ε : ℝ≥0) :
    Interleaved (H.module k) 0 ε ↔ H.halfWidth ≤ (ε : ℝ≥0∞) := by
  show Interleaved (intervalModule k H.interval) 0 ε ↔ _
  rw [hd_zero_interleaved, hd_hook_width_le]
  have hb : H.birth ≤ H.birth + diagonal n ε + diagonal n ε := fun j => by
    change H.birth j ≤ H.birth j + (ε : ℝ) + (ε : ℝ)
    linarith [NNReal.coe_nonneg ε]
  constructor
  · intro h
    exact not_not.mp (fun hd => h H.birth H.birth_mem ⟨hb, hd⟩)
  · intro h x hx hy
    have hx' : H.birth ≤ x := hx.1
    have hp : H.birth + diagonal n ε + diagonal n ε ≤ x + diagonal n ε + diagonal n ε :=
      fun j => add_le_add (add_le_add (hx' j) le_rfl) le_rfl
    exact hy.2 (h.trans (WithTop.coe_le_coe.mpr hp))

/-- Lemma 4.4, p. 15. The distance of a hook to zero is half its longest side. -/
theorem lemma4_4_hook_zero (H : Hook (Grade n)) :
    interleavingDist (H.module k) 0 = H.halfWidth := by
  exact hd_dist_of_threshold _ (hd_hook_zero_radius H)

private theorem hd_hook_death_le (s t : WithTop (Grade n)) (ε : ℝ≥0) :
    hookDeathDist s t ≤ (ε : ℝ≥0∞) ↔
      t ≤ s + (diagonal n ε : WithTop (Grade n)) ∧ s ≤ t + (diagonal n ε : WithTop (Grade n)) := by
  cases s <;> cases t
  · simp [hookDeathDist]
  · simp [hookDeathDist]
  · simp [hookDeathDist]
  · simp only [hookDeathDist, ← WithTop.coe_add, WithTop.coe_le_coe]
    exact (hd_grade_edist_le _ _ _).trans and_comm

private theorem hd_hook_endpoint_le (H J : Hook (Grade n)) (ε : ℝ≥0) :
    hookEndpointDist H J ≤ (ε : ℝ≥0∞) ↔
      (J.birth ≤ H.birth + diagonal n ε ∧ H.birth ≤ J.birth + diagonal n ε) ∧
        J.death ≤ H.death + (diagonal n ε : WithTop (Grade n)) ∧
        H.death ≤ J.death + (diagonal n ε : WithTop (Grade n)) := by
  rw [hookEndpointDist, max_le_iff, hd_grade_edist_le, hd_hook_death_le, and_comm (a := H.birth ≤ _)]

private theorem hd_hook_cross (H J : Hook (Grade n)) (ε : ℝ≥0)
    (h : J.death ≤ H.death + (diagonal n ε : WithTop (Grade n))) (x : Grade n)
    (hx : H.birth ≤ x) (hy : x + diagonal n ε ∈ J.support) : x ∈ H.support := by
  refine ⟨hx, fun hbad => hy.2 (h.trans ?_)⟩
  cases hd : H.death with
  | top => rw [hd] at hbad; exact (WithTop.not_top_le_coe _ hbad).elim
  | coe d =>
    rw [hd] at hbad
    rw [← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr (fun j => add_le_add ((WithTop.coe_le_coe.mp hbad) j) le_rfl)

private theorem hd_hook_nonzero_death (H J : Hook (Grade n)) (ε : ℝ≥0)
    (hb : H.birth + diagonal n ε ∈ J.support)
    (h : ∀ x, H.birth ≤ x → x + diagonal n ε ∈ J.support → x ∈ H.support) :
    J.death ≤ H.death + (diagonal n ε : WithTop (Grade n)) := by
  cases hd : H.death with
  | top => simp
  | coe d =>
    rw [← WithTop.coe_add]
    by_contra hbad
    have hbd : H.birth ≤ d := WithTop.coe_le_coe.mp (hd ▸ H.birth_lt_death.le)
    have hy : d + diagonal n ε ∈ J.support :=
      ⟨hb.1.trans (fun j => add_le_add (hbd j) le_rfl), hbad⟩
    exact (h d hbd hy).2 (hd ▸ le_rfl)

private theorem hd_hook_pair_radius (H J : Hook (Grade n)) (ε : ℝ≥0) :
    Interleaved (H.module k) (J.module k) ε ↔
      min (hookEndpointDist H J) (max H.halfWidth J.halfWidth) ≤ (ε : ℝ≥0∞) := by
  rw [min_le_iff, max_le_iff]
  constructor
  · rintro ⟨h⟩
    by_cases hz : Interleaved (H.module k) 0 ε ∧ Interleaved (J.module k) 0 ε
    · exact Or.inr ⟨(hd_hook_zero_radius H ε).1 hz.1, (hd_hook_zero_radius J ε).1 hz.2⟩
    · have hbig : ¬ Interleaved (H.module k) 0 ε ∨ ¬ Interleaved (J.module k) 0 ε := not_and_or.mp hz
      obtain ⟨hf, hg⟩ := hd_pair_nonzero H.interval J.interval ε h hbig
      obtain ⟨hb, hHJ⟩ := hd_nonzero_shift H.interval J.interval (diagonal n ε) H.birth
        H.birth_mem (fun _ hx => hx.1) h.forward hf
      obtain ⟨hc, hJH⟩ := hd_nonzero_shift J.interval H.interval (diagonal n ε) J.birth
        J.birth_mem (fun _ hx => hx.1) h.backward hg
      exact Or.inl ((hd_hook_endpoint_le H J ε).2
        ⟨⟨hb.1, hc.1⟩, hd_hook_nonzero_death H J ε hb hHJ, hd_hook_nonzero_death J H ε hc hJH⟩)
  · rintro (h | ⟨hH, hJ⟩)
    · obtain ⟨⟨hbc, hcb⟩, hdHJ, hdJH⟩ := (hd_hook_endpoint_le H J ε).1 h
      apply hd_pair_construct H.interval J.interval H.birth J.birth ε
        (fun _ h => h.1) (fun _ h => h.1) ?_ ?_ hbc hcb
        (hd_hook_cross H J ε hdHJ) (hd_hook_cross J H ε hdJH)
      · intro x y hx hxy hy
        exact ⟨hx, fun h => hy.2 (h.trans (WithTop.coe_le_coe.mpr hxy))⟩
      · intro x y hx hxy hy
        exact ⟨hx, fun h => hy.2 (h.trans (WithTop.coe_le_coe.mpr hxy))⟩
    · exact hd_pair_both_zero H.interval J.interval ε ((hd_hook_zero_radius H ε).2 hH)
        ((hd_hook_zero_radius J ε).2 hJ)

/-- Lemma 4.4, p. 15. Two hooks either match by endpoints or both match zero. -/
theorem lemma4_4_hook (H J : Hook (Grade n)) :
    interleavingDist (H.module k) (J.module k) =
      min (hookEndpointDist H J) (max H.halfWidth J.halfWidth) := by
  exact hd_dist_of_threshold _ (hd_hook_pair_radius H J)

def InterleavingAttained (M N : PM n k) : Prop :=
  ∀ (ε : ℝ≥0), interleavingDist M N ≤ (ε : ℝ≥0∞) → Interleaved M N ε

/-- Lemma 4.4, p. 15. Every finite value in the four distance formulas is attained. -/
theorem lemma4_4_attainment (R S : OpenRectangle n) (H J : Hook (Grade n)) :
    InterleavingAttained (R.module k) 0 ∧ InterleavingAttained (R.module k) (S.module k) ∧
      InterleavingAttained (H.module k) 0 ∧ InterleavingAttained (H.module k) (J.module k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ε h
    rw [lemma4_4_rectangle_zero] at h
    exact (hd_rect_zero_radius R ε).2 h
  · intro ε h
    rw [lemma4_4_rectangle] at h
    exact (hd_rect_pair_radius R S ε).2 h
  · intro ε h
    rw [lemma4_4_hook_zero] at h
    exact (hd_hook_zero_radius H ε).2 h
  · intro ε h
    rw [lemma4_4_hook] at h
    exact (hd_hook_pair_radius H J ε).2 h

/-- Section 4.2, p. 15. A finite diagonal determines both a hook and a rectangle. -/
structure FiniteDiagonal (n : ℕ) where
  birth : Grade n
  death : Grade n
  strict : ∀ j, birth j < death j

def FiniteDiagonal.rectangle (A : FiniteDiagonal n) : OpenRectangle n :=
  ⟨A.birth, fun j => A.death j, fun j => WithTop.coe_lt_coe.mpr (A.strict j)⟩

def FiniteDiagonal.hook {n : ℕ} (hn : 1 ≤ n) (A : FiniteDiagonal n) : Hook (Grade n) :=
  ⟨A.birth, A.death, WithTop.coe_lt_coe.mpr (lt_of_le_not_ge (fun j => (A.strict j).le)
    (fun h => (A.strict ⟨0, hn⟩).not_ge (h ⟨0, hn⟩)))⟩

def diagonalBarcode {I : Type} (A : I → FiniteDiagonal n) : IndexedBarcode n :=
  ⟨I, fun i => (A i).rectangle.interval⟩

def diagonalHookBarcode {I : Type} (hn : 1 ≤ n) (A : I → FiniteDiagonal n) : IndexedBarcode n :=
  ⟨I, fun i => ((A i).hook hn).interval⟩

private theorem hd_diagonal_width {n : ℕ} (hn : 1 ≤ n) (A : FiniteDiagonal n) (ε : ℝ≥0)
    (h : (A.hook hn).halfWidth ≤ (ε : ℝ≥0∞)) : A.rectangle.halfWidth ≤ (ε : ℝ≥0∞) := by
  have hw := (hd_hook_width_le (A.hook hn) ε).1 h
  have hw' : A.death ≤ A.birth + diagonal n ε + diagonal n ε := WithTop.coe_le_coe.mp hw
  let j : Fin n := ⟨0, hn⟩
  exact (iInf_le _ j).trans ((hd_rect_side_le A.rectangle j ε).2 (WithTop.coe_le_coe.mpr (hw' j)))

private theorem hd_diagonal_endpoints {n : ℕ} (hn : 1 ≤ n) (A B : FiniteDiagonal n) (ε : ℝ≥0)
    (h : hookEndpointDist (A.hook hn) (B.hook hn) ≤ (ε : ℝ≥0∞)) :
    rectangleEndpointDist A.rectangle B.rectangle ≤ (ε : ℝ≥0∞) := by
  obtain ⟨hb, hAB, hBA⟩ := (hd_hook_endpoint_le (A.hook hn) (B.hook hn) ε).1 h
  have hAB' : B.death ≤ A.death + diagonal n ε := WithTop.coe_le_coe.mp hAB
  have hBA' : A.death ≤ B.death + diagonal n ε := WithTop.coe_le_coe.mp hBA
  apply (hd_rect_endpoint_le A.rectangle B.rectangle ε).2
  refine ⟨hb, fun j => ?_, fun j => ?_⟩
  · change (B.death j : WithTop ℝ) ≤ (A.death j : WithTop ℝ) + ((ε : ℝ) : WithTop ℝ)
    rw [← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr (hAB' j)
  · change (A.death j : WithTop ℝ) ≤ (B.death j : WithTop ℝ) + ((ε : ℝ) : WithTop ℝ)
    rw [← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr (hBA' j)

/-- Lemma 4.5, p. 15. Passing from hooks to rectangles preserves any matching cost bound. -/
theorem lemma4_5 {I J : Type} (hn : 1 ≤ n) (A : I → FiniteDiagonal n) (B : J → FiniteDiagonal n)
    (ε : ℝ≥0) (h : (diagonalHookBarcode hn A).MatchingWithin k (diagonalHookBarcode hn B) ε) :
    (diagonalBarcode A).MatchingWithin k (diagonalBarcode B) ε := by
  obtain ⟨S, T, e, hmatch, hS, hT⟩ := h
  refine ⟨S, T, e, ?_, ?_, ?_⟩
  · intro i
    apply (hd_rect_pair_radius (A i.val).rectangle (B (e i).val).rectangle ε).2
    have hh := (hd_hook_pair_radius ((A i.val).hook hn) ((B (e i).val).hook hn) ε).1 (hmatch i)
    rw [min_le_iff, max_le_iff] at hh ⊢
    exact hh.imp (hd_diagonal_endpoints hn _ _ ε) (fun h =>
      ⟨hd_diagonal_width hn _ ε h.1, hd_diagonal_width hn _ ε h.2⟩)
  · intro i hi
    exact (hd_rect_zero_radius (A i).rectangle ε).2
      (hd_diagonal_width hn _ ε ((hd_hook_zero_radius ((A i).hook hn) ε).1 (hS i hi)))
  · intro i hi
    exact (hd_rect_zero_radius (B i).rectangle ε).2
      (hd_diagonal_width hn _ ε ((hd_hook_zero_radius ((B i).hook hn) ε).1 (hT i hi)))

/-- Lemma 4.5, p. 15. The converse fails for one thin rectangle and the empty barcode. -/
theorem lemma4_5_converse_counterexample (k : Type) [Field k] :
    ∃ (A : Unit → FiniteDiagonal 2) (B : Empty → FiniteDiagonal 2) (ε : ℝ≥0),
      (diagonalBarcode A).MatchingWithin k (diagonalBarcode B) ε ∧
      ¬ (diagonalHookBarcode (by decide) A).MatchingWithin k (diagonalHookBarcode (by decide) B) ε := by
  let D : FiniteDiagonal 2 := ⟨0, ![1, 3], by
    intro i
    fin_cases i
    · change (0 : ℝ) < 1
      norm_num
    · change (0 : ℝ) < 3
      norm_num⟩
  let A : Unit → FiniteDiagonal 2 := fun _ => D
  let B : Empty → FiniteDiagonal 2 := Empty.elim
  refine ⟨A, B, 1, ?_, ?_⟩
  · refine ⟨∅, ∅, Equiv.equivOfIsEmpty _ _, ?_, ?_, ?_⟩
    · rintro ⟨i, hi⟩
      exact hi.elim
    · intro i _
      apply (hd_rect_zero_radius D.rectangle 1).2
      apply (iInf_le _ (0 : Fin 2)).trans
      apply (hd_rect_side_le D.rectangle 0 1).2
      apply WithTop.coe_le_coe.mpr
      change (1 : ℝ) ≤ 0 + ((1 : ℝ≥0) : ℝ) + ((1 : ℝ≥0) : ℝ)
      norm_num
    · intro i
      exact i.elim
  · rintro ⟨S, T, e, _, hS, _⟩
    have hU : () ∉ S := fun h => (e ⟨(), h⟩).val.elim
    have hz := (hd_hook_zero_radius (D.hook (by decide)) 1).1 (hS () hU)
    have hD := (hd_hook_width_le (D.hook (by decide)) 1).1 hz
    have hbad := (WithTop.coe_le_coe.mp hD) (1 : Fin 2)
    change (3 : ℝ) ≤ 0 + ((1 : ℝ≥0) : ℝ) + ((1 : ℝ≥0) : ℝ) at hbad
    norm_num at hbad

def transferDiagonal (i : Fin 3) : FiniteDiagonal 2 where
  birth := ![(i.val : ℝ) / 4, (2 - (i.val : ℝ)) / 4]
  death := ![(i.val : ℝ) / 4 + 9 / 4, (2 - (i.val : ℝ)) / 4 + 9 / 4]
  strict j := by fin_cases j <;> simp <;> linarith

private theorem hd_transfer_support (i : Fin 3) (x : Grade 2) :
    x ∈ (transferDiagonal i).rectangle.interval.support ↔
      ∀ c, (transferDiagonal i).birth c ≤ x c ∧
        x c < (transferDiagonal i).birth c + 9 / 4 := by
  have hd (c : Fin 2) : (transferDiagonal i).death c = (transferDiagonal i).birth c + 9 / 4 := by
    fin_cases c <;> rfl
  change ((transferDiagonal i).birth ≤ x ∧
    ∀ c, (x c : WithTop ℝ) < ((transferDiagonal i).death c : ℝ)) ↔ _
  simp only [WithTop.coe_lt_coe, hd]
  constructor
  · exact fun h c => ⟨h.1 c, h.2 c⟩
  · exact fun h => ⟨fun c => (h c).1, fun c => (h c).2⟩

private theorem hd_transfer_near (i j : Fin 3) (c : Fin 2) :
    (transferDiagonal i).birth c ≤ (transferDiagonal j).birth c + 1 / 2 := by
  have hi : (i.val : ℝ) ≤ 2 := by exact_mod_cast (show i.val ≤ 2 by omega)
  have hj : (j.val : ℝ) ≤ 2 := by exact_mod_cast (show j.val ≤ 2 by omega)
  have hni : 0 ≤ (i.val : ℝ) := by positivity
  have hnj : 0 ≤ (j.val : ℝ) := by positivity
  fin_cases c
  · change (i.val : ℝ) / 4 ≤ (j.val : ℝ) / 4 + 1 / 2
    linarith
  · change (2 - (i.val : ℝ)) / 4 ≤ (2 - (j.val : ℝ)) / 4 + 1 / 2
    linarith

private theorem hd_transfer_shift_apply (x : Grade 2) (c : Fin 2) :
    (x + diagonal 2 1) c = x c + 1 := by
  change x c + ((1 : ℝ≥0) : ℝ) = x c + 1
  norm_num

private theorem hd_transfer_natural (i j : Fin 3) {x y : Grade 2} (hxy : x ≤ y)
    (hx : x ∈ (transferDiagonal i).rectangle.interval.support)
    (hy : y + diagonal 2 1 ∈ (transferDiagonal j).rectangle.interval.support) :
    y ∈ (transferDiagonal i).rectangle.interval.support ∧
      x + diagonal 2 1 ∈ (transferDiagonal j).rectangle.interval.support := by
  rw [hd_transfer_support] at hx hy ⊢
  simp only [hd_transfer_support, hd_transfer_shift_apply] at hy ⊢
  constructor
  · intro c
    exact ⟨(hx c).1.trans (hxy c), by linarith [(hy c).2, hd_transfer_near j i c]⟩
  · intro c
    exact ⟨by linarith [(hx c).1, hd_transfer_near j i c],
      by linarith [(hy c).2, hxy c]⟩

private theorem hd_transfer_middle (i j : Fin 3) {x : Grade 2}
    (hx : x ∈ (transferDiagonal i).rectangle.interval.support)
    (hxx : x + diagonal 2 1 + diagonal 2 1 ∈ (transferDiagonal i).rectangle.interval.support) :
    x + diagonal 2 1 ∈ (transferDiagonal j).rectangle.interval.support := by
  simp only [hd_transfer_support, hd_transfer_shift_apply] at hx hxx ⊢
  intro c
  exact ⟨by linarith [(hx c).1, hd_transfer_near j i c],
    by linarith [(hxx c).2, hd_transfer_near i j c]⟩

private theorem hd_transfer_offdiag {i j : Fin 3} (hij : i ≠ j) {x : Grade 2}
    (hx : x ∈ (transferDiagonal i).rectangle.interval.support) :
    x + diagonal 2 1 + diagonal 2 1 ∉ (transferDiagonal j).rectangle.interval.support := by
  intro hy
  simp only [hd_transfer_support, hd_transfer_shift_apply] at hx hy
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h | h
  · have h' : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt h)
    have hx' := (hx 1).1
    have hy' := (hy 1).2
    change (2 - (i.val : ℝ)) / 4 ≤ x 1 at hx'
    change x 1 + 1 + 1 < (2 - (j.val : ℝ)) / 4 + 9 / 4 at hy'
    linarith
  · have h' : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt h)
    have hx' := (hx 0).1
    have hy' := (hy 0).2
    change (i.val : ℝ) / 4 ≤ x 0 at hx'
    change x 0 + 1 + 1 < (j.val : ℝ) / 4 + 9 / 4 at hy'
    linarith

private theorem hd_component_round (I J L : GradeInterval n) (a : Grade n) (x : Grade n)
    (f : intervalModule k I ⟶ shift a (intervalModule k J))
    (g : intervalModule k J ⟶ shift a (intervalModule k L))
    (hf : ∀ (v : intervalValue k I x),
      (show intervalValue k J (x + a) from (f.app x).hom v).val =
        if x + a ∈ J.support then v.val else 0)
    (hg : ∀ (v : intervalValue k J (x + a)),
      (show intervalValue k L (x + a + a) from (g.app (x + a)).hom v).val =
        if x + a + a ∈ L.support then v.val else 0)
    (v : intervalValue k I x) :
    (show intervalValue k L (x + a + a) from
      (g.app (x + a)).hom ((f.app x).hom v)).val =
      if x + a + a ∈ L.support then (if x + a ∈ J.support then v.val else 0) else 0 := by
  erw [hg, hf]

private theorem hd_biproduct_app_ext {ι : Type} [Fintype ι] (S : ι → PM n k)
    {x : Grade n} {Y : ModuleCat k} {f g : (⨁ S).obj x ⟶ Y}
    (h : ∀ i, (biproduct.ι S i).app x ≫ f = (biproduct.ι S i).app x ≫ g) : f = g := by
  let e := (evaluation (Grade n) (ModuleCat k)).obj x
  have ht := congrArg e.map (biproduct.total (f := S))
  rw [Functor.map_sum] at ht
  have hh : ∑ i, (biproduct.π S i).app x ≫ (biproduct.ι S i).app x = 𝟙 _ := ht
  calc
    f = (∑ i, (biproduct.π S i).app x ≫ (biproduct.ι S i).app x) ≫ f := by rw [hh, Category.id_comp]
    _ = (∑ i, (biproduct.π S i).app x ≫ (biproduct.ι S i).app x) ≫ g := by
      simp only [Preadditive.sum_comp, Category.assoc, h]
    _ = g := by rw [hh, Category.id_comp]

private theorem hd_biproduct_app_ext' {ι : Type} [Fintype ι] (S : ι → PM n k)
    {x : Grade n} {Y : ModuleCat k} {f g : Y ⟶ (⨁ S).obj x}
    (h : ∀ i, f ≫ (biproduct.π S i).app x = g ≫ (biproduct.π S i).app x) : f = g := by
  let e := (evaluation (Grade n) (ModuleCat k)).obj x
  have ht := congrArg e.map (biproduct.total (f := S))
  rw [Functor.map_sum] at ht
  have hh : ∑ i, (biproduct.π S i).app x ≫ (biproduct.ι S i).app x = 𝟙 _ := ht
  calc
    f = f ≫ (∑ i, (biproduct.π S i).app x ≫ (biproduct.ι S i).app x) := by rw [hh, Category.comp_id]
    _ = g ≫ (∑ i, (biproduct.π S i).app x ≫ (biproduct.ι S i).app x) := by
      simp only [Preadditive.comp_sum, ← Category.assoc, h]
    _ = g := by rw [hh, Category.comp_id]

private theorem hd_transfer_nonzero (i : Fin 3) :
    ¬ Interleaved ((transferDiagonal i).rectangle.module (ZMod 2)) 0 1 := by
  intro h
  have hz := (hd_zero_interleaved _ 1).1 h _ (transferDiagonal i).rectangle.birth_mem
  apply hz
  simp only [hd_transfer_support, hd_transfer_shift_apply]
  intro c
  change (transferDiagonal i).birth c ≤ (transferDiagonal i).birth c + 1 + 1 ∧
    (transferDiagonal i).birth c + 1 + 1 < (transferDiagonal i).birth c + 9 / 4
  constructor <;> linarith

private theorem hd_biproduct_entry {ι : Type} [Fintype ι] (S : ι → PM n k)
    (i j : ι) (x : Grade n) :
    (biproduct.ι S i).app x ≫ (biproduct.π S j).app x =
      if h : i = j then eqToHom (congrArg (fun l => (S l).obj x) h) else 0 := by
  by_cases h : i = j
  · subst j
    rw [dite_eq_left rfl]
    exact congrArg (fun t : S i ⟶ S i => t.app x) (biproduct.ι_π_self S i)
  · rw [dite_eq_right h]
    exact congrArg (fun t : S i ⟶ S j => t.app x) (biproduct.ι_π_ne S h)

private theorem hd_transfer_rectangles :
    Interleaved ((transferDiagonal 1).rectangle.module (ZMod 2))
      (∐ fun i => (transferDiagonal i).rectangle.module (ZMod 2)) 1 := by
  let I (i : Fin 3) := (transferDiagonal i).rectangle.interval
  let S (i : Fin 3) := intervalModule (ZMod 2) (I i)
  let a := diagonal 2 1
  have ha : 0 ≤ a := fun _ => NNReal.coe_nonneg _
  have hle (x : Grade 2) : x ≤ x + a + a :=
    (le_add_of_nonneg_right ha).trans (le_add_of_nonneg_right ha)
  have hF (i : Fin 3) := hd_morphism (k := ZMod 2) (I 1) (I i) a
    (fun _ _ hxy hx hy => hd_transfer_natural 1 i hxy hx hy)
  have hG (i : Fin 3) := hd_morphism (k := ZMod 2) (I i) (I 1) a
    (fun _ _ hxy hx hy => hd_transfer_natural i 1 hxy hx hy)
  choose F hF using hF
  choose G hG using hG
  let f : S 1 ⟶ shift a (⨁ S) := ∑ i, F i ≫ shiftMap a (biproduct.ι S i)
  let g : (⨁ S) ⟶ shift a (S 1) := biproduct.desc G
  have heF (x : Grade 2) : f.app x = ∑ i, (F i).app x ≫ (biproduct.ι S i).app (x + a) := by
    let e := (evaluation (Grade 2) (ModuleCat (ZMod 2))).obj x
    exact Functor.map_sum e (fun i : Fin 3 => F i ≫ shiftMap a (biproduct.ι S i)) Finset.univ
  have heG (i : Fin 3) (x : Grade 2) : (biproduct.ι S i).app x ≫ g.app x = (G i).app x :=
    congrArg (fun t : S i ⟶ shift a (S 1) => t.app x) (biproduct.ι_desc G i)
  have hFp (j : Fin 3) (x : Grade 2) : f.app x ≫ (biproduct.π S j).app (x + a) = (F j).app x := by
    erw [heF, Preadditive.sum_comp, Finset.sum_eq_single j]
    · erw [Category.assoc, hd_biproduct_entry, dite_eq_left rfl, eqToHom_refl, Category.comp_id]
    · intro i _ hij
      erw [Category.assoc, hd_biproduct_entry, dite_eq_right hij, comp_zero]
    · simp
  have hround (i j l : Fin 3) (x : Grade 2)
      (u : S i ⟶ shift a (S j)) (v : S j ⟶ shift a (S l))
      (hu : ∀ (w : intervalValue (ZMod 2) (I i) x),
        (show intervalValue (ZMod 2) (I j) (x + a) from (u.app x).hom w).val =
          if x + a ∈ (I j).support then w.val else 0)
      (hv : ∀ (w : intervalValue (ZMod 2) (I j) (x + a)),
        (show intervalValue (ZMod 2) (I l) (x + a + a) from (v.app (x + a)).hom w).val =
          if x + a + a ∈ (I l).support then w.val else 0) :
      u.app x ≫ v.app (x + a) = if h : i = l then
        eqToHom (congrArg (fun m => (S m).obj x) h) ≫ step (S l) (hle x) else 0 := by
    by_cases h : i = l
    · subst l
      rw [dite_eq_left rfl, eqToHom_refl, Category.id_comp]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro w
      apply Subtype.ext
      change (show intervalValue _ (I i) (x + a + a) from
        (v.app (x + a)).hom ((u.app x).hom w)).val =
        (show intervalValue _ (I i) (x + a + a) from (step (S i) (hle x)).hom w).val
      erw [hd_component_round _ _ _ _ _ u v hu hv, hd_step_apply]
      by_cases hx : x ∈ (I i).support
      · by_cases hxx : x + a + a ∈ (I i).support
        · have hm := hd_transfer_middle i j hx hxx
          simp only [ite_eq_left hxx, ite_eq_left (show x + a ∈ (I j).support from hm)]
        · simp only [ite_eq_right hxx]
      · rw [hd_value_zero _ hx w, ite_self, ite_self]
    · rw [dite_eq_right h]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro w
      apply Subtype.ext
      change (show intervalValue _ (I l) (x + a + a) from
        (v.app (x + a)).hom ((u.app x).hom w)).val = 0
      erw [hd_component_round _ _ _ _ _ u v hu hv]
      by_cases hx : x ∈ (I i).support
      · exact ite_eq_right (show x + a + a ∉ (I l).support from hd_transfer_offdiag h hx)
      · rw [hd_value_zero _ hx w, ite_self, ite_self]
  have hi : Interleaved (S 1) (⨁ S) 1 := by
    refine ⟨⟨ha, ha, f, g, ?_, ?_⟩⟩
    · intro x
      change f.app x ≫ g.app (x + a) = step (S 1) (hle x)
      erw [heF, Preadditive.sum_comp]
      have hs : (∑ i, ((F i).app x ≫ (biproduct.ι S i).app (x + a)) ≫ g.app (x + a)) =
          ∑ i, (F i).app x ≫ (G i).app (x + a) := by
        apply Finset.sum_congr rfl
        intro i _
        erw [Category.assoc, heG]
      erw [hs]
      have hh (j : Fin 3) : (F j).app x ≫ (G j).app (x + a) = step (S 1) (hle x) := by
        have hr := hround 1 j 1 x (F j) (G j) (hF j x) (hG j (x + a))
        erw [dite_eq_left rfl, eqToHom_refl, Category.id_comp] at hr
        exact hr
      have hconst : (∑ i, (F i).app x ≫ (G i).app (x + a)) =
          ∑ _ : Fin 3, step (S 1) (hle x) := Finset.sum_congr rfl (fun i _ => hh i)
      erw [hconst, Fin.sum_univ_three]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro w
      apply Subtype.ext
      let t : ZMod 2 := (show intervalValue _ (I 1) (x + a + a) from
        (step (S 1) (hle x)).hom w).val
      change t + t + t = t
      rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
    · intro x
      change g.app x ≫ f.app (x + a) = step (⨁ S) (hle x)
      apply hd_biproduct_app_ext S
      intro i
      apply hd_biproduct_app_ext' S
      intro j
      change ((biproduct.ι S i).app x ≫ (g.app x ≫ f.app (x + a))) ≫
        (biproduct.π S j).app (x + a + a) =
        ((biproduct.ι S i).app x ≫ step (⨁ S) (hle x)) ≫ (biproduct.π S j).app (x + a + a)
      erw [← Category.assoc, heG, Category.assoc, hFp]
      have hnat : step (S i) (hle x) ≫ (biproduct.ι S i).app (x + a + a) =
          (biproduct.ι S i).app x ≫ step (⨁ S) (hle x) :=
        (biproduct.ι S i).naturality (homOfLE (hle x))
      rw [← hnat, Category.assoc, hd_biproduct_entry]
      by_cases h : i = j
      · subst j
        rw [dite_eq_left rfl, eqToHom_refl, Category.comp_id]
        have hr := hround i 1 i x (G i) (F i) (hG i x) (hF i (x + a))
        erw [dite_eq_left rfl, eqToHom_refl, Category.id_comp] at hr
        exact hr
      · rw [dite_eq_right h, comp_zero]
        have hr := hround i 1 j x (G i) (F j) (hG i x) (hF j (x + a))
        erw [dite_eq_right h] at hr
        exact hr
  exact interleaved_of_iso (Iso.refl _) (biproduct.isoCoproduct S) hi

private theorem hd_transfer_hooks :
    ¬ Interleaved (((transferDiagonal 1).hook (by decide)).module (ZMod 2))
      (∐ fun i => ((transferDiagonal i).hook (by decide)).module (ZMod 2)) 1 := by
  let H (i : Fin 3) := (transferDiagonal i).hook (by decide)
  let S (i : Fin 3) := (H i).module (ZMod 2)
  let a := diagonal 2 1
  let x : Grade 2 := fun _ => 1 / 2
  let y := x + a
  let z := y + a
  have hx (i : Fin 3) : x ∈ (H i).interval.support := by
    constructor
    · intro c
      fin_cases c <;> fin_cases i <;> norm_num [H, x, FiniteDiagonal.hook, transferDiagonal]
    · change ¬ ((transferDiagonal i).death : WithTop (Grade 2)) ≤ x
      rw [WithTop.coe_le_coe]
      intro h
      have he := h 0
      have hi : 0 ≤ (i.val : ℝ) := by positivity
      change (i.val : ℝ) / 4 + 9 / 4 ≤ 1 / 2 at he
      linarith
  have hz0 : z ∈ (H 0).interval.support := by
    constructor
    · exact (hx 0).1.trans (fun c => by
        change (1 / 2 : ℝ) ≤ 1 / 2 + ((1 : ℝ≥0) : ℝ) + ((1 : ℝ≥0) : ℝ)
        norm_num)
    · change ¬ ((transferDiagonal 0).death : WithTop (Grade 2)) ≤ z
      rw [WithTop.coe_le_coe]
      intro h
      have he := h 1
      change (2 - ((0 : Fin 3).val : ℝ)) / 4 + 9 / 4 ≤
        1 / 2 + ((1 : ℝ≥0) : ℝ) + ((1 : ℝ≥0) : ℝ) at he
      norm_num at he
  have hz2 : z ∈ (H 2).interval.support := by
    constructor
    · exact (hx 2).1.trans (fun c => by
        change (1 / 2 : ℝ) ≤ 1 / 2 + ((1 : ℝ≥0) : ℝ) + ((1 : ℝ≥0) : ℝ)
        norm_num)
    · change ¬ ((transferDiagonal 2).death : WithTop (Grade 2)) ≤ z
      rw [WithTop.coe_le_coe]
      intro h
      have he := h 0
      change (((2 : Fin 3).val : ℝ)) / 4 + 9 / 4 ≤
        1 / 2 + ((1 : ℝ≥0) : ℝ) + ((1 : ℝ≥0) : ℝ) at he
      norm_num at he
  intro hh
  obtain ⟨h⟩ := interleaved_of_iso (Iso.refl (S 1)) (biproduct.isoCoproduct S).symm hh
  let embed (i : Fin 3) (t : ZMod 2) : (S i).obj x :=
    ⟨t, by simp [intervalValue, hx i]⟩
  let src (p : ZMod 2 × ZMod 2) : (⨁ S).obj x :=
    ((biproduct.ι S 0).app x).hom (embed 0 p.1) + ((biproduct.ι S 2).app x).hom (embed 2 p.2)
  let enc (p : ZMod 2 × ZMod 2) : ZMod 2 :=
    (show intervalValue (ZMod 2) (H 1).interval y from (h.backward.app x).hom (src p)).val
  have hle : x ≤ z := (le_add_of_nonneg_right h.nonnegLeft).trans (le_add_of_nonneg_right h.nonnegRight)
  have hsrc (p : ZMod 2 × ZMod 2) (i : Fin 3) (hi : i = 0 ∨ i = 2) :
      ((biproduct.π S i).app x).hom (src p) = embed i (if i = 0 then p.1 else p.2) := by
    have hassoc (j : Fin 3) (t : ZMod 2) :
        ((biproduct.π S i).app x).hom (((biproduct.ι S j).app x).hom (embed j t)) =
        (((biproduct.ι S j).app x) ≫ ((biproduct.π S i).app x)).hom (embed j t) := rfl
    dsimp only [src]
    rw [map_add, hassoc, hassoc, hd_biproduct_entry, hd_biproduct_entry]
    rcases hi with rfl | rfl <;> simp
  have hdecode (p : ZMod 2 × ZMod 2) (i : Fin 3) (hi : i = 0 ∨ i = 2)
      (hzi : z ∈ (H i).interval.support) :
      (show intervalValue (ZMod 2) (H i).interval z from
        ((biproduct.π S i).app z).hom ((h.forward.app y).hom ((h.backward.app x).hom (src p)))).val =
        if i = 0 then p.1 else p.2 := by
    have hr : h.backward.app x ≫ h.forward.app y = step (⨁ S) hle := h.backward_forward x
    have hp : step (⨁ S) hle ≫ (biproduct.π S i).app z =
        (biproduct.π S i).app x ≫ step (S i) hle :=
      (biproduct.π S i).naturality (homOfLE hle)
    have hv := congrArg (fun f : (⨁ S).obj x ⟶ (S i).obj z =>
      (show intervalValue _ (H i).interval z from f.hom (src p)).val)
      ((congrArg (fun f : (⨁ S).obj x ⟶ (⨁ S).obj z => f ≫ (biproduct.π S i).app z) hr).trans hp)
    change _ = (show intervalValue _ (H i).interval z from
      (step (S i) hle).hom (((biproduct.π S i).app x).hom (src p))).val at hv
    erw [hd_step_apply (H i).interval hle] at hv
    rw [ite_eq_left hzi] at hv
    rw [hsrc p i hi] at hv
    exact hv
  have hinj : Function.Injective enc := by
    intro p q hpq
    have hpq' : (h.backward.app x).hom (src p) = (h.backward.app x).hom (src q) := Subtype.ext hpq
    apply Prod.ext
    · have hp := hdecode p 0 (Or.inl rfl) hz0
      have hq := hdecode q 0 (Or.inl rfl) hz0
      erw [hpq'] at hp
      exact (hq.symm.trans hp).symm
    · have hp := hdecode p 2 (Or.inr rfl) hz2
      have hq := hdecode q 2 (Or.inr rfl) hz2
      erw [hpq'] at hp
      simpa using (hq.symm.trans hp).symm
  have hcard := Fintype.card_le_of_injective enc hinj
  norm_num [Fintype.card_prod, ZMod.card] at hcard

/-- Lemma 4.6, pp. 15–16. **Gap (error).** Three overlapping squares over `𝔽₂`
interleave with the middle square at radius one. Each square is significant,
but the hook round trip has rank two and cannot factor through a single hook. -/
theorem lemma4_6_counterexample :
    Interleaved ((transferDiagonal 1).rectangle.module (ZMod 2))
      (∐ fun i => (transferDiagonal i).rectangle.module (ZMod 2)) 1 ∧
    (∀ i, ¬ Interleaved ((transferDiagonal i).rectangle.module (ZMod 2)) 0 1) ∧
    ¬ Interleaved (((transferDiagonal 1).hook (by decide)).module (ZMod 2))
      (∐ fun i => ((transferDiagonal i).hook (by decide)).module (ZMod 2)) 1 := by
  exact ⟨hd_transfer_rectangles, hd_transfer_nonzero, hd_transfer_hooks⟩

end P2208_00300

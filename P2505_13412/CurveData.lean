import P2505_13412.Basic

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300 P2506_01828
open scoped Classical ZeroObject ENat

noncomputable section

namespace P2505_13412

variable {k : Type} [Field k]

/-- Definition 3.2, p. 14. A representation is ephemeral when multiplication by `xy` vanishes. -/
def Ephemeral (M : Rep2 k) : Prop := xyMap M = 0

/-- Definition 3.3, p. 14. A spread curve has no two consecutive diagonal grades. -/
structure SpreadCurve extends Spread Grade2 where
  thin : ∀ p ∈ toSpread.set, p + xyGrade ∉ toSpread.set

abbrev SpreadCurve.module (C : SpreadCurve) (k : Type) [Field k] : Rep2 k :=
  C.toSpread.module k

def FiniteSpreadCurve := {C : SpreadCurve // C.toSpread.set.Finite}

structure CurveFamily where
  Index : Type
  curve : Index → SpreadCurve

abbrev CurveFamily.module (D : CurveFamily) (k : Type) [Field k] : Rep2 k :=
  ∐ (fun i : D.Index => (D.curve i).module k)

def CurveFamily.Equivalent (D E : CurveFamily) : Prop :=
  ∃ e : D.Index ≃ E.Index, ∀ i, D.curve i = E.curve (e i)

def CurveFamily.LocallyFinite (D : CurveFamily) : Prop :=
  ∀ p : Grade2, Finite {i : D.Index // p ∈ (D.curve i).toSpread.set}

def CurveFamily.multiplicity (D : CurveFamily) (C : SpreadCurve) : ℕ :=
  Nat.card {i : D.Index // D.curve i = C}

theorem CurveFamily.multiplicity_finite (D : CurveFamily) (hD : D.LocallyFinite) (C : SpreadCurve) :
    Finite {i : D.Index // D.curve i = C} := by
  obtain ⟨p, hp⟩ := C.toSpread.connected.1
  letI := hD p
  exact Finite.of_injective (fun i : {i : D.Index // D.curve i = C} =>
    (⟨i.val, i.property.symm ▸ hp⟩ : {j : D.Index // p ∈ (D.curve j).toSpread.set}))
    (fun _ _ e => Subtype.ext (congrArg (fun j : {j : D.Index // p ∈ (D.curve j).toSpread.set} => j.val) e))

def CurveFamily.card (D : CurveFamily) : ℕ∞ := ENat.card D.Index

structure CurveDecomposition (M : Rep2 k) extends CurveFamily where
  iso : M ≅ toCurveFamily.module k

/-- Definition 3.3, p. 14. Thinness is equivalent to vanishing of the diagonal maps. -/
theorem spread_ephemeral_iff (I : Spread Grade2) :
    Ephemeral (I.module k) ↔ ∀ p ∈ I.set, p + xyGrade ∉ I.set := by
  let U := I.toConvexSupport
  change xyMap (I.module k) = 0 ↔ ∀ p ∈ I.set, p + xyGrade ∉ I.set
  constructor
  · intro h p hp hq
    let q := p + xyGrade
    have hp' : q - xyGrade ∈ U.set := by simpa [q] using hp
    let x : U.value k (q - xyGrade) := ⟨1, by simp [ConvexSupport.value, hp']⟩
    have hz := congrArg (fun f : shiftBack xyGrade (I.module k) ⟶ I.module k =>
      ((show U.value k q from (f.app q).hom x) : k)) h
    have hm : (if q ∈ U.set then (x : k) else 0) = 0 := by
      rw [← U.map_coe (homOfLE (sub_le_self q xyGrade_nonneg)) x]
      exact hz
    exact one_ne_zero (by simpa only [ite_eq_left (show q ∈ U.set from hq), x] using hm)
  · intro h
    apply NatTrans.ext
    funext q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change U.value k (q - xyGrade) at x
    apply Subtype.ext
    change ((U.map (homOfLE (sub_le_self q xyGrade_nonneg))).hom x : k) = 0
    rw [U.map_coe]
    by_cases hq : q ∈ U.set
    · rw [ite_eq_left hq]
      refine U.value_coe_eq_zero (fun hp => ?_) x
      exact h (q - xyGrade) hp (by simpa using hq)
    · rw [ite_eq_right hq]

private theorem curve_end_scalar (C : SpreadCurve) :
    Function.Surjective (fun c : k => c • 𝟙 (C.module k)) := by
  intro f
  let U := C.toSpread.toConvexSupport
  let unit (p : U.set) : U.value k p := ⟨1, by simp [ConvexSupport.value, p.property]⟩
  let val (p : Grade2) (v : (C.module k).obj p) : k := (show U.value k p from v).val
  let scalar (p : U.set) : k := val p ((f.app p).hom (unit p))
  have step (p q : U.set) (hpq : (p : Grade2) ≤ q) : scalar p = scalar q := by
    let g := homOfLE hpq
    have hu : (U.map g).hom (unit p) = unit q := by
      apply Subtype.ext
      simp only [U.map_coe, ite_eq_left q.property, unit]
    have h := congrArg (fun m : (C.module k).obj p ⟶ (C.module k).obj q =>
      val q (m.hom (unit p))) (f.naturality g)
    change val q ((f.app q).hom ((U.map g).hom (unit p))) =
      ((U.map g).hom ((f.app p).hom (unit p)) : k) at h
    have hm := U.map_coe g (show U.value k p from (f.app p).hom (unit p))
    rw [hu, hm, ite_eq_left q.property] at h
    exact h.symm
  obtain ⟨p, hp⟩ := C.toSpread.connected.1
  let base : U.set := ⟨p, hp⟩
  have same (q : U.set) : scalar base = scalar q := by
    induction C.toSpread.connected.2 base q with
    | refl => rfl
    | tail _ h ih => exact ih.trans (h.elim (step _ _) fun hqp => (step _ _ hqp).symm)
  refine ⟨scalar base, ?_⟩
  ext q x
  apply Subtype.ext
  change scalar base * val q x = val q ((f.app q).hom x)
  by_cases hq : q ∈ U.set
  · let t : U.set := ⟨q, hq⟩
    have hx : x = val q x • unit t := by
      apply Subtype.ext
      change val q x = val q x * 1
      exact (mul_one _).symm
    have hm := (congrArg (f.app q).hom hx).trans
      ((f.app q).hom.map_smul (val q x) (show (C.module k).obj q from unit t))
    rw [hm]
    change scalar base * val q x = val q x * scalar t
    rw [same t, mul_comm]
  · rw [show val q x = 0 from U.value_coe_eq_zero hq _, mul_zero]
    exact (U.value_coe_eq_zero hq _).symm

/-- Theorem 3.4, p. 14. Thin spread representations are indecomposable. -/
theorem curve_indecomposable (C : SpreadCurve) : Indecomposable (C.module k) := by
  let X := C.module k
  refine ⟨?_, ?_⟩
  · intro h
    obtain ⟨p, hp⟩ := C.toSpread.connected.1
    let U := C.toSpread.toConvexSupport
    have hp' : p ∈ U.set := hp
    let x : U.value k p := ⟨1, by simp only [ConvexSupport.value, ite_eq_left hp', Submodule.mem_top]⟩
    have hz := congrArg (fun f : X ⟶ X => ((show U.value k p from (f.app p).hom x) : k))
      ((IsZero.iff_id_eq_zero X).mp h)
    exact one_ne_zero hz
  · intro Y Z e
    let l : X ⟶ X := e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv
    let r : X ⟶ X := e.hom ≫ biprod.snd ≫ biprod.inr ≫ e.inv
    obtain ⟨c, hc⟩ := curve_end_scalar C l
    change c • 𝟙 X = l at hc
    by_cases h : c = 0
    · left
      have hl : l = 0 := by rw [← hc, h, zero_smul]
      apply (IsZero.iff_id_eq_zero _).mpr
      have hz := congrArg (fun f : X ⟶ X =>
        (biprod.inl ≫ e.inv ≫ f ≫ e.hom ≫ biprod.fst : Y ⟶ Y)) hl
      simpa [l] using hz
    · right
      have hlr : l ≫ r = 0 := by simp [l, r]
      have hr := congrArg (fun f : X ⟶ X => (c⁻¹ • 𝟙 X) ≫ f) hlr
      have hr0 : r = 0 := by
        rw [← hc, ← Category.assoc, Linear.smul_comp, Linear.comp_smul,
          Category.id_comp, smul_smul, inv_mul_cancel₀ h, one_smul, Category.id_comp,
          comp_zero] at hr
        exact hr
      apply (IsZero.iff_id_eq_zero _).mpr
      have hz := congrArg (fun f : X ⟶ X =>
        (biprod.inr ≫ e.inv ≫ f ≫ e.hom ≫ biprod.snd : Z ⟶ Z)) hr0
      simpa [r] using hz

end P2505_13412

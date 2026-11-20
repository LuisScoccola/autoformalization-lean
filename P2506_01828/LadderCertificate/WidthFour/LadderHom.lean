import Persistence.ExactClass

open CategoryTheory P2410_22242 P2208_00300
open scoped Classical

noncomputable section

namespace P2506_01828.LadderCertificate.WidthFour

variable {P : Type} [PartialOrder P] {k : Type} [Field k]

def ScalarCoordinates (U V : ConvexSupport P) (c : P → k) : Prop :=
  (∀ a, a ∉ U.set ∩ V.set → c a = 0) ∧
    (∀ a b, a ≤ b → a ∈ U.set → b ∈ V.set → c a = c b)

def unitAt (U : ConvexSupport P) (a : P) (ha : a ∈ U.set) : U.value k a :=
  ⟨1, by simp [ConvexSupport.value, ha]⟩

def appLinear (U V : ConvexSupport P) (f : U.module k ⟶ V.module k) (a : P) :
    U.value k a →ₗ[k] V.value k a := (f.app a).hom

def coordinate (U V : ConvexSupport P) (f : U.module k ⟶ V.module k) (a : P) : k :=
  if ha : a ∈ U.set then (appLinear U V f a (unitAt U a ha)).val else 0

theorem coordinate_app (U V : ConvexSupport P) (f : U.module k ⟶ V.module k) (a : P)
    (x : U.value k a) : (appLinear U V f a x).val = coordinate U V f a * x.val := by
  by_cases ha : a ∈ U.set
  · have hx : x.val • unitAt U a ha = x := Subtype.ext (by simp [unitAt])
    have h := congrArg (fun z : U.value k a => (appLinear U V f a z).val) hx
    change (appLinear U V f a (x.val • unitAt U a ha)).val = _ at h
    rw [map_smul] at h
    change x.val * (appLinear U V f a (unitAt U a ha)).val = _ at h
    rw [coordinate, dite_eq_left ha, mul_comm, h]
  · have h : x = 0 := Subtype.ext (U.value_coe_eq_zero ha x)
    simp [h, coordinate, ha]

theorem coordinate_spec (U V : ConvexSupport P) (f : U.module k ⟶ V.module k) :
    ScalarCoordinates U V (coordinate U V f) := by
  constructor
  · intro a h
    by_cases ha : a ∈ U.set
    · have hv : a ∉ V.set := fun hv => h ⟨ha, hv⟩
      exact (dite_eq_left ha).trans (V.value_coe_eq_zero hv _)
    · exact dite_eq_right ha
  · intro a b h ha hb
    let x := unitAt (k := k) U a ha
    have hn := congrArg (fun m : (U.module k).obj a ⟶ (V.module k).obj b => (m.hom x).val)
      (f.naturality (homOfLE h))
    change (appLinear U V f b ((U.map (homOfLE h)).hom x)).val =
      ((V.map (homOfLE h)).hom (appLinear U V f a x)).val at hn
    erw [coordinate_app U V f b, U.map_coe (homOfLE h) x,
      V.map_coe (homOfLE h) (appLinear U V f a x), ite_eq_left hb, coordinate_app U V f a] at hn
    change coordinate U V f b * (if b ∈ U.set then (1 : k) else 0) = coordinate U V f a * 1 at hn
    by_cases hu : b ∈ U.set <;> simpa [coordinate, ha, hu] using hn.symm

def coordinateValue (U V : ConvexSupport P) (c : P → k) (hc : ScalarCoordinates U V c)
    (a : P) (x : U.value k a) : V.value k a :=
  ⟨c a * x.val, by
    by_cases ha : a ∈ V.set
    · simp only [ConvexSupport.value, ite_eq_left ha, Submodule.mem_top]
    · rw [ConvexSupport.value, ite_eq_right ha, hc.1 a (fun h => ha h.2), zero_mul]
      exact Submodule.zero_mem _⟩

def coordinateMap (U V : ConvexSupport P) (c : P → k) (hc : ScalarCoordinates U V c) :
    U.module k ⟶ V.module k where
  app a := ModuleCat.ofHom
    { toFun := coordinateValue U V c hc a
      map_add' := fun x y => Subtype.ext (mul_add (c a) x.val y.val)
      map_smul' := fun s x => Subtype.ext (by change c a * (s * x.val) = s * (c a * x.val); ring) }
  naturality a b f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change U.value k a at x
    apply Subtype.ext
    change c b * ((U.map f).hom x).val = ((V.map f).hom (coordinateValue U V c hc a x)).val
    erw [U.map_coe f x, V.map_coe f (coordinateValue U V c hc a x)]
    change c b * (if b ∈ U.set then x.val else 0) = if b ∈ V.set then c a * x.val else 0
    by_cases ha : a ∈ U.set
    · by_cases hb : b ∈ V.set
      · rw [ite_eq_left hb, hc.2 a b (leOfHom f) ha hb]
        by_cases hu : b ∈ U.set
        · simp [hu]
        · simp [hu, hc.1 b (fun h => hu h.1)]
      · simp [hb, hc.1 b (fun h => hb h.2)]
    · simp [U.value_coe_eq_zero ha x]

theorem coordinate_coordinateMap (U V : ConvexSupport P) (c : P → k) (hc : ScalarCoordinates U V c) :
    coordinate U V (coordinateMap U V c hc) = c := by
  funext a
  by_cases ha : a ∈ U.set
  · rw [coordinate, dite_eq_left ha]
    exact mul_one _
  · rw [coordinate, dite_eq_right ha, hc.1 a (fun h => ha h.1)]

theorem coordinate_injective (U V : ConvexSupport P) : Function.Injective (coordinate U V (k := k)) := by
  intro f g h
  apply CategoryTheory.NatTrans.ext
  ext a : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change U.value k a at x
  apply Subtype.ext
  change (appLinear U V f a x).val = (appLinear U V g a x).val
  rw [coordinate_app, coordinate_app, h]

theorem coordinate_comp (U V W : ConvexSupport P) (f : U.module k ⟶ V.module k)
    (g : V.module k ⟶ W.module k) (a : P) :
    coordinate U W (f ≫ g) a = coordinate U V f a * coordinate V W g a := by
  by_cases ha : a ∈ U.set
  · rw [coordinate, dite_eq_left ha]
    change (appLinear V W g a (appLinear U V f a (unitAt U a ha))).val = _
    rw [coordinate_app V W g, coordinate_app U V f]
    change coordinate V W g a * (coordinate U V f a * 1) = _
    rw [mul_one, mul_comm]
  · simp [coordinate, ha]

def CoordinateEdge (U V : ConvexSupport P) (a b : P) : Prop :=
  (a ≤ b ∧ a ∈ U.set ∧ b ∈ V.set) ∨ (b ≤ a ∧ b ∈ U.set ∧ a ∈ V.set)

structure ComponentLabels (U V : ConvexSupport P) (I : Type) where
  label : P → Option I
  representative : I → P
  at_rep : ∀ i, label (representative i) = some i
  outside : ∀ a, a ∉ U.set ∩ V.set → label a = none
  edge : ∀ a b, CoordinateEdge U V a b → label a = label b
  reach_zero : ∀ a, label a = none → ∃ b, b ∉ U.set ∩ V.set ∧
    Relation.ReflTransGen (CoordinateEdge U V) a b
  reach_rep : ∀ a i, label a = some i →
    Relation.ReflTransGen (CoordinateEdge U V) a (representative i)

theorem coordinate_along {U V : ConvexSupport P} {c : P → k} (h : ScalarCoordinates U V c)
    {a b : P} (r : Relation.ReflTransGen (CoordinateEdge U V) a b) : c a = c b := by
  induction r with
  | refl => rfl
  | tail _ e ih =>
    apply ih.trans
    rcases e with ⟨l, ha, hb⟩ | ⟨l, ha, hb⟩
    · exact h.2 _ _ l ha hb
    · exact (h.2 _ _ l ha hb).symm

def labelVector {U V : ConvexSupport P} {I : Type} (L : ComponentLabels U V I)
    (v : I → k) (a : P) : k := (L.label a).elim 0 v

theorem labelVector_spec {U V : ConvexSupport P} {I : Type} (L : ComponentLabels U V I)
    (v : I → k) : ScalarCoordinates U V (labelVector L v) := by
  constructor
  · intro a ha
    simp [labelVector, L.outside a ha]
  · intro a b hab ha hb
    simp only [labelVector, L.edge a b (Or.inl ⟨hab, ha, hb⟩)]

theorem labelVector_recover {U V : ConvexSupport P} {I : Type} (L : ComponentLabels U V I)
    {c : P → k} (h : ScalarCoordinates U V c) :
    labelVector L (c ∘ L.representative) = c := by
  funext a
  cases e : L.label a with
  | none =>
    obtain ⟨b, hb, hr⟩ := L.reach_zero a e
    simp only [labelVector, e, Option.elim]
    exact ((coordinate_along h hr).trans (h.1 b hb)).symm
  | some i =>
    simp only [labelVector, e, Option.elim, Function.comp_apply]
    exact (coordinate_along h (L.reach_rep a i e)).symm

def coordinatesEquiv {U V : ConvexSupport P} {I : Type} (L : ComponentLabels U V I) :
    (U.module k ⟶ V.module k) ≃ (I → k) where
  toFun f := coordinate U V f ∘ L.representative
  invFun v := coordinateMap U V (labelVector L v) (labelVector_spec L v)
  left_inv f := coordinate_injective U V (by
    rw [coordinate_coordinateMap]
    exact labelVector_recover L (coordinate_spec U V f))
  right_inv v := by
    funext i
    change coordinate U V (coordinateMap U V _ _) (L.representative i) = v i
    rw [coordinate_coordinateMap]
    simp [labelVector, L.at_rep]

end P2506_01828.LadderCertificate.WidthFour

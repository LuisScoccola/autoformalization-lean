import P2506_01828.Spread

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300
open scoped Classical ZeroObject

noncomputable section

namespace P2506_01828

section CategoryRadical

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]

def InRadical {X Y : C} (f : X ⟶ Y) : Prop :=
  ∀ g : Y ⟶ X, IsIso (𝟙 X - f ≫ g)

def InRadicalSquared (A : ObjectProperty C) {X Y : C} (f : X ⟶ Y) : Prop :=
  ∃ (Z : C) (_ : A Z) (g : X ⟶ Z) (h : Z ⟶ Y), InRadical g ∧ InRadical h ∧ g ≫ h = f

def IrreducibleWithin (A : ObjectProperty C) {X Y : C} (f : X ⟶ Y) : Prop :=
  ¬ (∃ g : Y ⟶ X, f ≫ g = 𝟙 X) ∧ ¬ (∃ g : Y ⟶ X, g ≫ f = 𝟙 Y) ∧
    ∀ (Z : C), A Z → ∀ (g : X ⟶ Z) (h : Z ⟶ Y), g ≫ h = f →
      (∃ r : Z ⟶ X, g ≫ r = 𝟙 X) ∨ (∃ s : Y ⟶ Z, s ≫ h = 𝟙 Y)

def RadicalApproximation (A : ObjectProperty C) {X Y : C} (f : X ⟶ Y) : Prop :=
  A X ∧ A Y ∧ InRadical f ∧ ∀ (Z : C), A Z → ∀ g : Z ⟶ Y, InRadical g →
    ∃ h : Z ⟶ X, h ≫ f = g

def MinimalRadicalApproximation (A : ObjectProperty C) {X Y : C} (f : X ⟶ Y) : Prop :=
  RadicalApproximation A f ∧ RightMinimal f

private theorem iso_one_sub_comp_swap {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X)
    (h : IsIso (𝟙 Y - g ≫ f)) : IsIso (𝟙 X - f ≫ g) := by
  let u := inv (𝟙 Y - g ≫ f)
  have hu : u - g ≫ f ≫ u = 𝟙 Y := by
    simpa only [u, Preadditive.sub_comp, Category.id_comp, Category.assoc] using
      IsIso.hom_inv_id (𝟙 Y - g ≫ f)
  have hv : u - u ≫ g ≫ f = 𝟙 Y := by
    simpa only [u, Preadditive.comp_sub, Category.comp_id] using IsIso.inv_hom_id (𝟙 Y - g ≫ f)
  refine ⟨𝟙 X + f ≫ u ≫ g, ?_, ?_⟩
  · have e := congrArg (fun t : Y ⟶ Y => f ≫ t ≫ g) hu
    simp [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc] at e
    simp only [Preadditive.comp_add, Preadditive.sub_comp, Category.id_comp,
      Category.comp_id, Category.assoc]
    rw [e, sub_add_cancel]
  · have e := congrArg (fun t : Y ⟶ Y => f ≫ t ≫ g) hv
    simp [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc] at e
    simp only [Preadditive.add_comp, Preadditive.comp_sub, Category.id_comp,
      Category.comp_id, Category.assoc]
    rw [sub_add_eq_sub_sub, sub_right_comm, add_sub_assoc, e, add_sub_cancel_right]

private theorem local_id_ne_zero (X : C) [IsLocalRing (End X)] : (𝟙 X : X ⟶ X) ≠ 0 :=
  fun h => one_ne_zero (congrArg End.of h : (1 : End X) = 0)

private theorem local_idempotent_eq {X : C} [IsLocalRing (End X)] {e : X ⟶ X}
    (he : e ≫ e = e) : e = 0 ∨ e = 𝟙 X := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (End.of e) with h | h
  · have : IsIso e := (isUnit_iff_isIso _).mp h
    exact Or.inr ((cancel_epi e).mp (he.trans (Category.comp_id e).symm))
  · have : IsIso (𝟙 X - e) := (isUnit_iff_isIso _).mp h
    left
    apply (cancel_epi (𝟙 X - e)).mp
    simp [Preadditive.sub_comp, he]

private theorem radical_iff_no_section {X Y : C} [IsLocalRing (End X)] (f : X ⟶ Y) :
    InRadical f ↔ ¬ ∃ g : Y ⟶ X, f ≫ g = 𝟙 X := by
  constructor
  · intro hf ⟨g, hg⟩
    have : IsIso (0 : X ⟶ X) := by simpa [hg] using hf g
    exact local_id_ne_zero X (by simpa only [Limits.zero_comp] using
      (IsIso.hom_inv_id (0 : X ⟶ X)).symm)
  · intro hf g
    have hu : IsUnit (1 - End.of (f ≫ g)) := by
      apply (IsLocalRing.isUnit_or_isUnit_one_sub_self (End.of (f ≫ g))).resolve_left
      intro h
      have : IsIso (f ≫ g) := (isUnit_iff_isIso (End.of (f ≫ g))).mp h
      exact hf ⟨g ≫ inv (f ≫ g), by rw [← Category.assoc, IsIso.hom_inv_id]⟩
    exact (isUnit_iff_isIso _).mp hu

private theorem radical_iff_no_retraction {X Y : C} [IsLocalRing (End Y)] (f : X ⟶ Y) :
    InRadical f ↔ ¬ ∃ g : Y ⟶ X, g ≫ f = 𝟙 Y := by
  constructor
  · intro hf ⟨g, hg⟩
    have : IsIso (0 : Y ⟶ Y) := by
      simpa [hg] using iso_one_sub_comp_swap g f (hf g)
    exact local_id_ne_zero Y (by simpa only [Limits.zero_comp] using
      (IsIso.hom_inv_id (0 : Y ⟶ Y)).symm)
  · intro hf g
    apply iso_one_sub_comp_swap f g
    have hu : IsUnit (1 - End.of (g ≫ f)) := by
      apply (IsLocalRing.isUnit_or_isUnit_one_sub_self (End.of (g ≫ f))).resolve_left
      intro h
      have : IsIso (g ≫ f) := (isUnit_iff_isIso (End.of (g ≫ f))).mp h
      exact hf ⟨inv (g ≫ f) ≫ g, by rw [Category.assoc, IsIso.inv_hom_id]⟩
    exact (isUnit_iff_isIso _).mp hu

private theorem mem_jacobson_iff_one_sub_mul {R : Type*} [Ring R] {x : R} :
    x ∈ Ring.jacobson R ↔ ∀ y : R, IsUnit (1 - y * x) := by
  change x ∈ sInf {I : Ideal R | IsCoatom I} ↔ _
  rw [Submodule.mem_sInf]
  constructor
  · intro h
    have leftInv (y : R) : ∃ b : R, b * (1 - y * x) = 1 := by
      apply Ideal.mem_span_singleton'.mp
      by_contra hz
      have hproper := (Ideal.ne_top_iff_one _).mpr hz
      obtain ⟨I, hI, hle⟩ := Ideal.exists_le_maximal _ hproper
      have hx : x ∈ I := h I hI.out
      have hsub : 1 - y * x ∈ I := hle (Ideal.mem_span_singleton_self _)
      have hone : (1 : R) ∈ I := by
        simpa only [sub_add_cancel] using I.add_mem hsub (I.mul_mem_left y hx)
      exact (Ideal.ne_top_iff_one I).mp hI.ne_top hone
    intro y
    obtain ⟨b, hb⟩ := leftInv y
    have hrew : b = 1 - (-(b * y)) * x := by
      rw [neg_mul, sub_neg_eq_add, mul_assoc]
      exact sub_eq_iff_eq_add.mp (by simpa only [mul_sub, mul_one] using hb)
    obtain ⟨c, hc⟩ := leftInv (-(b * y))
    rw [← hrew] at hc
    have he : 1 - y * x = c := calc
      1 - y * x = (c * b) * (1 - y * x) := by rw [hc, one_mul]
      _ = c := by rw [mul_assoc, hb, mul_one]
    exact ⟨⟨1 - y * x, b, he ▸ hc, hb⟩, rfl⟩
  · intro h I hI
    by_contra hx
    have hel : I < Ideal.span {x} ⊔ I := by
      refine lt_of_le_of_ne le_sup_right fun hEq => hx ?_
      rw [hEq]
      exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self x)
    have hone : (1 : R) ∈ Ideal.span {x} ⊔ I := by rw [hI.2 _ hel]; exact Submodule.mem_top
    obtain ⟨y, b, hb, hy⟩ := Ideal.mem_span_singleton_sup.mp hone
    have hsub : 1 - y * x ∈ I := by rwa [← hy, add_sub_cancel_left]
    exact hI.1 (Ideal.eq_top_of_isUnit_mem I hsub (h y))

/-- Lemma 2.14(2). The endomorphism radical agrees with the Jacobson radical. -/
theorem lemma2_14_end {X : C} (f : End X) :
    InRadical f.asHom ↔ f ∈ Ring.jacobson (End X) := by
  rw [mem_jacobson_iff_one_sub_mul]
  constructor
  · intro hf g
    exact (isUnit_iff_isIso (1 - g * f)).mpr (hf g.asHom)
  · intro hf g
    exact (isUnit_iff_isIso (1 - End.of g * f)).mp (hf (End.of g))

/-- Definition 2.13(1). Between objects with local endomorphism rings, radical maps are the nonisomorphisms. -/
theorem radical_iff_not_isIso {X Y : C} [IsLocalRing (End X)] [IsLocalRing (End Y)]
    (f : X ⟶ Y) : InRadical f ↔ ¬ IsIso f := by
  rw [radical_iff_no_section, not_iff_not]
  constructor
  · rintro ⟨g, hg⟩
    have he : (g ≫ f) ≫ (g ≫ f) = g ≫ f := by rw [Category.assoc, ← Category.assoc f, hg, Category.id_comp]
    rcases local_idempotent_eq he with h | h
    · exfalso
      exact (local_id_ne_zero X) (by calc
        𝟙 X = f ≫ (g ≫ f) ≫ g := by simp [← Category.assoc, hg]
        _ = 0 := by simp [h])
    · exact ⟨g, hg, h⟩
  · intro h
    exact ⟨inv f, IsIso.hom_inv_id f⟩

/-- Lemma 2.15. Between indecomposables, irreducibility is membership in the radical but not its square. -/
theorem lemma2_15 [HasFiniteBiproducts C] [IsIdempotentComplete C]
    (A : ObjectProperty C)
    (hA : ∀ {Z W : C} (i : Z ⟶ W) (p : W ⟶ Z), i ≫ p = 𝟙 Z → A W → A Z)
    {X Y : C} (_ : A X) (_ : A Y) [IsLocalRing (End X)] [IsLocalRing (End Y)]
    (f : X ⟶ Y) : IrreducibleWithin A f ↔ InRadical f ∧ ¬ InRadicalSquared A f := by
  constructor
  · rintro ⟨hf, _, hfac⟩
    refine ⟨(radical_iff_no_section f).mpr hf, ?_⟩
    rintro ⟨Z, hZ, g, h, hg, hh, he⟩
    exact (hfac Z hZ g h he).elim ((radical_iff_no_section g).mp hg)
      ((radical_iff_no_retraction h).mp hh)
  · rintro ⟨hf, hsq⟩
    refine ⟨(radical_iff_no_section f).mp hf, (radical_iff_no_retraction f).mp hf, ?_⟩
    intro Z hZ g h he
    by_contra hn
    exact hsq ⟨Z, hZ, g, h, (radical_iff_no_section g).mpr (fun hg => hn (Or.inl hg)),
      (radical_iff_no_retraction h).mpr (fun hh => hn (Or.inr hh)), he⟩

/-- Lemma 2.16. A fully faithful functor preserves and reflects right minimality and the radical. -/
theorem lemma2_16 (F : C ⥤ D) [F.Additive] (hF : F.FullyFaithful) {X Y : C} (f : X ⟶ Y) :
    (RightMinimal (F.map f) ↔ RightMinimal f) ∧ (InRadical (F.map f) ↔ InRadical f) := by
  have := hF.reflectsIsomorphisms
  constructor
  · constructor
    · intro h e he
      have : IsIso (F.map e) := h _ (by rw [← F.map_comp, he])
      exact isIso_of_reflects_iso e F
    · intro h e he
      obtain ⟨d, rfl⟩ := hF.map_surjective e
      have : IsIso d := h _ (hF.map_injective (by rwa [F.map_comp]))
      infer_instance
  · constructor
    · intro h g
      have : IsIso (F.map (𝟙 X - f ≫ g)) := by
        simpa [F.map_sub, F.map_comp] using h (F.map g)
      exact isIso_of_reflects_iso _ F
    · intro h g
      obtain ⟨d, rfl⟩ := hF.map_surjective g
      have : IsIso (𝟙 X - f ≫ d) := h d
      simpa [F.map_sub, F.map_comp] using (inferInstance : IsIso (F.map (𝟙 X - f ≫ d)))

end CategoryRadical

variable {P : Type} [PartialOrder P] {k : Type} [Field k]

def SpreadRadicalDomain (S T : Spread P) : Prop :=
  (∃ x ∈ covers S.set, T.set = S.set ∪ (Set.Iic x \ downward S.set)) ∨
  (∃ s ∈ cocovers T.set, S.set = T.set ∪ (Set.Ici s \ upward T.set))

abbrev SpreadRadicalIndex (S : Spread P) := {T : Spread P // SpreadRadicalDomain S T}

abbrev spreadRadicalSource (k : Type) [Field k] (S : Spread P) : PMod P k :=
  ∐ (fun T : SpreadRadicalIndex S => T.1.module k)

private theorem reverse_chain {A : Type*} {R : A → A → Prop}
    (hs : ∀ a b, R a b → R b a) {a b : A} (h : Relation.ReflTransGen R a b) :
    Relation.ReflTransGen R b a := by
  induction h with
  | refl => exact .refl
  | tail _ hcmp ih => exact (Relation.ReflTransGen.single (hs _ _ hcmp)).trans ih

set_option maxHeartbeats 2000000 in
private theorem spread_irreducible_characterization [Finite P] (S T : Spread P)
    (f : T.module k ⟶ S.module k) :
    (IrreducibleWithin SpreadDecomposable f ↔ f ≠ 0 ∧ SpreadRadicalDomain S T) ∧
    (IrreducibleWithin SpreadDecomposable f → Module.finrank k (T.module k ⟶ S.module k) = 1) := by
  let supportOne {P : Type} [PartialOrder P] (U : ConvexSupport P) {p : P} (hp : p ∈ U.set) : U.value k p :=
    ⟨1, by simp [ConvexSupport.value, hp]⟩

  let supportApp {P : Type} [PartialOrder P] {U V : ConvexSupport P} (f : U.module k ⟶ V.module k) (p : P) :
      U.value k p →ₗ[k] V.value k p := (f.app p).hom

  let supportCoeff {P : Type} [PartialOrder P] {U V : ConvexSupport P} (f : U.module k ⟶ V.module k) (p : P) : k :=
    if hp : p ∈ U.set then (supportApp f p (supportOne U hp) : k) else 0

  have supportCoeff_left {P : Type} [PartialOrder P] {U V : ConvexSupport P} (f : U.module k ⟶ V.module k)
      {p : P} (hp : p ∉ U.set) : supportCoeff f p = 0 := dite_eq_right hp

  have supportCoeff_right {P : Type} [PartialOrder P] {U V : ConvexSupport P} (f : U.module k ⟶ V.module k)
      {p : P} (hp : p ∉ V.set) : supportCoeff f p = 0 := by
    by_cases h : p ∈ U.set
    · exact (dite_eq_left h).trans (V.value_coe_eq_zero hp _)
    · exact supportCoeff_left f h

  have supportEval {P : Type} [PartialOrder P] {U V : ConvexSupport P} (f : U.module k ⟶ V.module k)
      {p : P} (a : U.value k p) : (supportApp f p a : k) = (a : k) * supportCoeff f p := by
    by_cases hp : p ∈ U.set
    · have e : a = (a : k) • supportOne U hp := by
        apply Subtype.ext
        change (a : k) = (a : k) * 1
        exact (mul_one _).symm
      rw [show (supportApp f p a : k) = (supportApp f p ((a : k) • supportOne U hp) : k) from
          congrArg (fun b : U.value k p => (supportApp f p b : k)) e, map_smul]
      simp only [supportCoeff, dite_eq_left hp]
      rfl
    · have e : a = 0 := Subtype.ext (U.value_coe_eq_zero hp a)
      simp [e]

  have supportCoeff_ext {P : Type} [PartialOrder P] {U V : ConvexSupport P} {f g : U.module k ⟶ V.module k}
      (h : ∀ p, supportCoeff f p = supportCoeff g p) : f = g := by
    apply NatTrans.ext
    funext p
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change supportApp f p (show U.value k p from a) = supportApp g p (show U.value k p from a)
    apply Subtype.ext
    let z : U.value k p := a
    exact (supportEval f z).trans ((congrArg ((z : k) * ·) (h p)).trans (supportEval g z).symm)

  have supportCoeff_nat {P : Type} [PartialOrder P] {U V : ConvexSupport P} (f : U.module k ⟶ V.module k)
      {a b : P} (hab : a ≤ b) (ha : a ∈ U.set) (hb : b ∈ V.set) :
      supportCoeff f a = supportCoeff f b := by
    let z : U.value k a := supportOne U ha
    have h := congrArg (fun m : (U.module k).obj a ⟶ (V.module k).obj b =>
      ((show U.value k a →ₗ[k] V.value k b from m.hom) z : k)) (f.naturality (homOfLE hab))
    change (supportApp f b ((U.map (homOfLE hab)).hom z) : k) =
      ((V.map (homOfLE hab)).hom (supportApp f a z) : k) at h
    rw [supportEval f, U.map_coe, V.map_coe, ite_eq_left hb, supportEval f] at h
    have hz : (z : k) = 1 := rfl
    by_cases hbu : b ∈ U.set
    · simpa only [ite_eq_left hbu, hz, one_mul] using h.symm
    · simpa only [ite_eq_right hbu, hz, zero_mul, one_mul, supportCoeff_left f hbu] using h.symm

  have supportCoeff_connected {P : Type} [PartialOrder P] {U V : ConvexSupport P} (f : U.module k ⟶ V.module k)
      {W : Set P} (hW : ConnectedSupport W) (hU : W ⊆ U.set) (hV : W ⊆ V.set) (p q : W) :
      supportCoeff f p = supportCoeff f q := by
    induction hW.2 p q with
    | refl => rfl
    | tail _ e ih =>
        apply ih.trans
        rcases e with h | h
        · exact supportCoeff_nat f h (hU (Subtype.property _)) (hV (Subtype.property _))
        · exact (supportCoeff_nat f h (hU (Subtype.property _)) (hV (Subtype.property _))).symm

  have supportFinrank {P : Type} [PartialOrder P] {U V : ConvexSupport P} {f : U.module k ⟶ V.module k}
      (hf : f ≠ 0) (hW : ConnectedSupport (U.set ∩ V.set)) :
      Module.finrank k (U.module k ⟶ V.module k) = 1 := by
    obtain ⟨p, hp⟩ := hW.1
    let L : (U.module k ⟶ V.module k) →ₗ[k] k :=
      { toFun := fun g => (supportApp g p (supportOne U hp.1) : k)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hL (g : U.module k ⟶ V.module k) : L g = supportCoeff g p := by
      simp only [supportCoeff, dite_eq_left hp.1]
      rfl
    have he : Function.Injective L := by
      intro g h hgh
      rw [hL, hL] at hgh
      apply supportCoeff_ext
      intro q
      by_cases hqu : q ∈ U.set
      · by_cases hqv : q ∈ V.set
        · have hg := supportCoeff_connected g hW (fun _ hx => hx.1) (fun _ hx => hx.2) ⟨q, hqu, hqv⟩ ⟨p, hp⟩
          have hh := supportCoeff_connected h hW (fun _ hx => hx.1) (fun _ hx => hx.2) ⟨q, hqu, hqv⟩ ⟨p, hp⟩
          exact hg.trans (hgh.trans hh.symm)
        · rw [supportCoeff_right g hqv, supportCoeff_right h hqv]
      · rw [supportCoeff_left g hqu, supportCoeff_left h hqu]
    have hl : L f ≠ 0 := fun hl => hf (he (hl.trans (map_zero L).symm))
    have hs : Function.Surjective L := fun a =>
      ⟨(a / L f) • f, by rw [map_smul]; exact div_mul_cancel₀ a hl⟩
    exact (LinearEquiv.ofBijective L ⟨he, hs⟩).finrank_eq.trans (Module.finrank_self k)

  have spread_id_ne_zero {P : Type} [PartialOrder P] (S : Spread P) : (𝟙 (S.module k) : S.module k ⟶ S.module k) ≠ 0 := by
    intro h
    obtain ⟨p, hp⟩ := S.connected.1
    have e := congrArg (fun f : S.module k ⟶ S.module k =>
      (supportApp f p (supportOne S.toConvexSupport hp) : k)) h
    exact one_ne_zero (show (1 : k) = 0 from e)

  have spread_is_decomposable {P : Type} [PartialOrder P] [Finite P] (S : Spread P) : SpreadDecomposable (S.module k) := by
    let T : FPSpread P k := ⟨S, (finite_fp_iff_pfd _).mpr (fun p => by
      change Module.Finite k (S.toConvexSupport.value k p)
      infer_instance)⟩
    refine ⟨S.module k, 𝟙 _, 𝟙 _, ?_, Category.id_comp _⟩
    refine ⟨1, fun _ => T, ⟨?_⟩⟩
    exact (coproductUniqueIso (fun _ : Fin 1 => T.toSpread.module k)).symm

  have spread_irreducible_ne_zero {P : Type} [PartialOrder P] [Finite P] {T S : Spread P}
      {f : T.module k ⟶ S.module k} (hf : IrreducibleWithin SpreadDecomposable f) : f ≠ 0 := by
    rintro rfl
    rcases hf.2.2 (T.module k) (spread_is_decomposable T) 0 0 (by simp) with ⟨r, hr⟩ | ⟨s, hs⟩
    · exact spread_id_ne_zero T (by simpa using hr.symm)
    · exact spread_id_ne_zero S (by simpa using hs.symm)

  have spread_radical_inter_connected {P : Type} [PartialOrder P] {S T : Spread P} (h : SpreadRadicalDomain S T) :
      ConnectedSupport (T.set ∩ S.set) := by
    rcases h with ⟨x, _, hx⟩ | ⟨s, _, hs⟩
    · have hh : S.set ⊆ T.set := fun _ hp => hx.symm ▸ Or.inl hp
      rw [Set.inter_eq_right.mpr hh]
      exact S.connected
    · have hh : T.set ⊆ S.set := fun _ hp => hs.symm ▸ Or.inl hp
      rw [Set.inter_eq_left.mpr hh]
      exact T.connected

  let SupportScalars {P : Type} [PartialOrder P] (U V : Set P) (c : P → k) : Prop :=
    (∀ p, p ∉ U → c p = 0) ∧ (∀ p, p ∉ V → c p = 0) ∧
      (∀ ⦃a b⦄, a ≤ b → a ∈ U → b ∈ V → c a = c b)

  have supportCoeff_valid {P : Type} [PartialOrder P] {U V : ConvexSupport P} (f : U.module k ⟶ V.module k) :
      SupportScalars U.set V.set (supportCoeff f) :=
    ⟨fun _ => supportCoeff_left f, fun _ => supportCoeff_right f, fun _ _ => supportCoeff_nat f⟩

  let supportHomApp {P : Type} [PartialOrder P] (U V : ConvexSupport P) (c : P → k)
      (hc : SupportScalars U.set V.set c) (p : P) : U.value k p →ₗ[k] V.value k p := {
    toFun a := ⟨(a : k) * c p, by
      by_cases hp : p ∈ V.set
      · simp only [ConvexSupport.value, ite_eq_left hp, Submodule.mem_top]
      · simp only [hc.2.1 p hp, mul_zero, Submodule.zero_mem]⟩
    map_add' := fun a b => Subtype.ext (add_mul (a : k) (b : k) (c p))
    map_smul' := fun r a => Subtype.ext (mul_assoc r (a : k) (c p))
    }

  let supportHom {P : Type} [PartialOrder P] (U V : ConvexSupport P) (c : P → k)
      (hc : SupportScalars U.set V.set c) : U.module k ⟶ V.module k := {
    app p := ModuleCat.ofHom (supportHomApp U V c hc p)
    naturality a b m := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z'
      let z : U.value k a := z'
      apply Subtype.ext
      change ((U.map (k := k) m).hom z : k) * c b =
        ((V.map (k := k) m).hom (supportHomApp U V c hc a z) : k)
      rw [U.map_coe, V.map_coe]
      change (if b ∈ U.set then (z : k) else 0) * c b = (if b ∈ V.set then (z : k) * c a else 0)
      by_cases hbu : b ∈ U.set
      · by_cases hbv : b ∈ V.set
        · by_cases hau : a ∈ U.set
          · simp only [ite_eq_left hbu, ite_eq_left hbv, hc.2.2 (leOfHom m) hau hbv]
          · simp only [U.value_coe_eq_zero hau z, zero_mul, ite_eq_left hbu, ite_eq_left hbv]
        · simp only [ite_eq_left hbu, ite_eq_right hbv, hc.2.1 b hbv, mul_zero]
      · by_cases hbv : b ∈ V.set
        · by_cases hau : a ∈ U.set
          · simp only [ite_eq_right hbu, ite_eq_left hbv, hc.2.2 (leOfHom m) hau hbv,
              hc.1 b hbu, mul_zero]
          · simp only [U.value_coe_eq_zero hau z, ite_eq_right hbu, ite_eq_left hbv, zero_mul]
        · simp only [ite_eq_right hbu, ite_eq_right hbv, zero_mul]
    }

  have supportCoeff_hom {P : Type} [PartialOrder P] (U V : ConvexSupport P) (c : P → k)
      (hc : SupportScalars U.set V.set c) (p : P) : supportCoeff (supportHom U V c hc) p = c p := by
    by_cases hp : p ∈ U.set
    · simp only [supportCoeff, dite_eq_left hp]
      exact one_mul (c p)
    · rw [supportCoeff_left _ hp, hc.1 p hp]

  have supportCoeff_comp {P : Type} [PartialOrder P] {U V W : ConvexSupport P} (f : U.module k ⟶ V.module k)
      (g : V.module k ⟶ W.module k) (p : P) :
      supportCoeff (f ≫ g) p = supportCoeff f p * supportCoeff g p := by
    by_cases hp : p ∈ U.set
    · simp only [supportCoeff, dite_eq_left hp]
      exact supportEval g (supportApp f p (supportOne U hp))
    · rw [supportCoeff_left _ hp, supportCoeff_left _ hp, zero_mul]

  have supportCoeff_id {P : Type} [PartialOrder P] {U : ConvexSupport P} {p : P} (hp : p ∈ U.set) :
      supportCoeff (𝟙 (U.module k)) p = 1 := dite_eq_left hp

  have supportCoeff_zero {P : Type} [PartialOrder P] (U V : ConvexSupport P) (p : P) :
      supportCoeff (0 : U.module k ⟶ V.module k) p = 0 := by
    by_cases hp : p ∈ U.set
    · exact dite_eq_left hp
    · exact dite_eq_right hp

  have supportCoeff_ne_zero {P : Type} [PartialOrder P] {U V : ConvexSupport P} {f : U.module k ⟶ V.module k}
      (hf : f ≠ 0) : ∃ p, supportCoeff f p ≠ 0 := by
    by_contra! h
    apply hf
    exact supportCoeff_ext (fun p => (h p).trans (supportCoeff_zero U V p).symm)

  let supportIndicator {P : Type} [PartialOrder P] (U : Set P) (p : P) : k := if p ∈ U then 1 else 0

  have supportIndicator_valid {P : Type} [PartialOrder P] {U V : Set P}
      (h : ∀ ⦃a b⦄, a ≤ b → a ∈ U → b ∈ V → (a ∈ V ↔ b ∈ U)) :
      SupportScalars U V (supportIndicator (U ∩ V) : P → k) := by
    refine ⟨fun p hp => ite_eq_right (fun h => hp h.1), fun p hp => ite_eq_right (fun h => hp h.2), ?_⟩
    intro a b hab hau hbv
    unfold supportIndicator
    by_cases hav : a ∈ V
    · rw [ite_eq_left (show a ∈ U ∩ V from ⟨hau, hav⟩),
        ite_eq_left (show b ∈ U ∩ V from ⟨(h hab hau hbv).mp hav, hbv⟩)]
    · rw [ite_eq_right (show a ∉ U ∩ V from fun hm => hav hm.2),
        ite_eq_right (show b ∉ U ∩ V from fun hm => hav ((h hab hau hbv).mpr hm.1))]

  have connected_closed {P : Type} [PartialOrder P] {U V : Set P} (h : ConnectedSupport U) {p : P} (hp : p ∈ U)
      (hpV : p ∈ V)
      (hcl : ∀ ⦃a b⦄, a ∈ U → b ∈ U → a ∈ V → (a ≤ b ∨ b ≤ a) → b ∈ V) : U ⊆ V := by
    intro q hq
    have aux (a : U) (e : Relation.ReflTransGen
        (fun x y : U => (x : P) ≤ (y : P) ∨ (y : P) ≤ (x : P)) ⟨p, hp⟩ a) : (a : P) ∈ V := by
      induction e with
      | refl => exact hpV
      | tail _ hcmp ih => exact hcl (Subtype.property _) (Subtype.property _) ih hcmp
    exact aux ⟨q, hq⟩ (h.2 ⟨p, hp⟩ ⟨q, hq⟩)

  have split_section_support {P : Type} [PartialOrder P] {U V : Spread P} {f : U.module k ⟶ V.module k}
      {g : V.module k ⟶ U.module k} (h : f ≫ g = 𝟙 _) : U.set = V.set := by
    have hU : U.set ⊆ V.set := by
      intro p hp
      have he : supportCoeff f p * supportCoeff g p = 1 := by
        rw [← supportCoeff_comp, h, supportCoeff_id hp]
      by_contra hv
      exact zero_ne_one (by simpa only [supportCoeff_right f hv, zero_mul] using he)
    have hV : V.set ⊆ U.set := by
      obtain ⟨p, hp⟩ := U.connected.1
      apply connected_closed V.connected (hU hp) hp
      intro a b hav hbv hau hab
      have hm : supportCoeff f a * supportCoeff g a = 1 := by
        rw [← supportCoeff_comp, h, supportCoeff_id hau]
      by_contra hbu
      have hz : supportCoeff f a = 0 ∨ supportCoeff g a = 0 := by
        rcases hab with hab | hba
        · exact Or.inl ((supportCoeff_nat f hab hau hbv).trans (supportCoeff_left f hbu))
        · exact Or.inr ((supportCoeff_nat g hba hbv hau).symm.trans (supportCoeff_right g hbu))
      rcases hz with hz | hz <;> simp [hz] at hm
    exact Set.Subset.antisymm hU hV

  let EpiShape {P : Type} [PartialOrder P] (U V : Set P) : Prop :=
    V ⊆ U ∧ ∀ ⦃a b⦄, a ∈ U → b ∈ V → a ≤ b → a ∈ V

  have epiShape_of_coeff {P : Type} [PartialOrder P] {U V : Set P} {c : P → k} (hc : SupportScalars U V c)
      (hn : ∀ p ∈ V, c p ≠ 0) : EpiShape U V := by
    have hsub : V ⊆ U := fun p hp => Classical.byContradiction fun h => hn p hp (hc.1 p h)
    refine ⟨hsub, ?_⟩
    intro a b ha hb hab
    exact Classical.byContradiction fun h => hn b hb ((hc.2.2 hab ha hb).symm.trans (hc.2.1 a h))

  have epiShape_indicator {P : Type} [PartialOrder P] {U V : Set P} (h : EpiShape U V) :
      SupportScalars U V (supportIndicator V : P → k) := by
    refine ⟨fun p hp => ite_eq_right (fun hv => hp (h.1 hv)), fun p hp => ite_eq_right hp, ?_⟩
    intro a b hab ha hb
    exact (ite_eq_left (h.2 ha hb hab)).trans (ite_eq_left hb).symm

  have exists_cover_in {P : Type} [PartialOrder P] [Finite P] {S T : Spread P} (h : EpiShape T.set S.set)
      (hne : T.set ≠ S.set) : ∃ x ∈ covers S.set, x ∈ T.set := by
    obtain ⟨p, hp⟩ := S.connected.1
    have hb : ∃ a ∈ S.set, ∃ b ∈ T.set \ S.set, a ≤ b := by
      by_contra hh
      apply hne
      refine Set.Subset.antisymm (connected_closed T.connected (h.1 hp) hp ?_) h.1
      intro a b _ hb' ha hcmp
      rcases hcmp with hab | hba
      · exact Classical.byContradiction fun hn => hh ⟨a, ha, b, ⟨hb', hn⟩, hab⟩
      · exact h.2 hb' ha hba
    obtain ⟨a, ha, b, hb, hab⟩ := hb
    have hbu : b ∈ upward S.set \ S.set := ⟨⟨a, ha, hab⟩, hb.2⟩
    obtain ⟨x, hxb, hx⟩ := (Set.toFinite (upward S.set \ S.set)).isPWO.exists_le_minimal hbu
    obtain ⟨y, hy, hyx⟩ := hx.1.1
    exact ⟨x, hx, T.convex (h.1 hy) hb.1 hyx hxb⟩

  let coverSpread {P : Type} [PartialOrder P] (S : Spread P) {x : P} (hx : x ∈ covers S.set) : Spread P := by
    have hxd : x ∉ downward S.set := by
      rintro ⟨s, hs, hxs⟩
      obtain ⟨t, ht, htx⟩ := hx.1.1
      exact hx.1.2 (S.convex ht hs htx hxs)
    have hx' : x ∈ Set.Iic x \ downward S.set := ⟨le_rfl, hxd⟩
    refine ⟨⟨S.set ∪ (Set.Iic x \ downward S.set), ?_⟩, ?_⟩
    · intro a b c ha hc hab hbc
      rcases hc with hc | hc
      · exact Or.inl (S.convex (ha.elim id (fun h => False.elim (h.2 ⟨c, hc, hab.trans hbc⟩))) hc hab hbc)
      · by_cases hd : b ∈ downward S.set
        · obtain ⟨s, hs, hbs⟩ := hd
          exact Or.inl (S.convex (ha.elim id (fun h => False.elim (h.2 ⟨s, hs, hab.trans hbs⟩))) hs hab hbs)
        · exact Or.inr ⟨hbc.trans hc.1, hd⟩
    · obtain ⟨s, hs, hsx⟩ := hx.1.1
      let V := S.set ∪ (Set.Iic x \ downward S.set)
      let R : V → V → Prop := fun a b => (a : P) ≤ (b : P) ∨ (b : P) ≤ (a : P)
      let emb : S.set → V := fun a => ⟨a, Or.inl a.2⟩
      have chain (a : V) : Relation.ReflTransGen R (emb ⟨s, hs⟩) a := by
        rcases a with ⟨a, ha⟩
        rcases ha with ha | ha
        · exact Relation.ReflTransGen.lift (r := fun p q : S.set => (p : P) ≤ (q : P) ∨ (q : P) ≤ (p : P))
            (p := R) emb (fun _ _ h => h) ⟨s, hs⟩ ⟨a, ha⟩ (S.connected.2 ⟨s, hs⟩ ⟨a, ha⟩)
        · exact (Relation.ReflTransGen.single (b := (⟨x, Or.inr hx'⟩ : V)) (r := R) (Or.inl hsx)).tail (Or.inr ha.1)
      exact ⟨⟨s, Or.inl hs⟩, fun a b => (reverse_chain (R := R) (fun _ _ h => Or.symm h) (chain a)).trans (chain b)⟩

  have coverSpread_epi {P : Type} [PartialOrder P] (S : Spread P) {x : P} (hx : x ∈ covers S.set) :
      EpiShape (coverSpread S hx).set S.set := by
    refine ⟨fun _ => Or.inl, ?_⟩
    intro a b ha hb hab
    exact ha.elim id (fun h => False.elim (h.2 ⟨b, hb, hab⟩))

  have coverSpread_overlap {P : Type} [PartialOrder P] {S T : Spread P} {x : P} (hx : x ∈ covers S.set)
      (h : EpiShape T.set S.set) (hxT : x ∈ T.set) :
      SupportScalars T.set (coverSpread S hx).set
        (supportIndicator (T.set ∩ (coverSpread S hx).set) : P → k) := by
    apply supportIndicator_valid
    intro a b hab ha hb
    constructor
    · intro hav
      rcases hb with hb | hb
      · exact h.1 hb
      · exact T.convex ha hxT hab hb.1
    · intro hbt
      rcases hb with hb | hb
      · exact Or.inl (h.2 ha hb hab)
      · by_cases hd : a ∈ downward S.set
        · obtain ⟨s, hs, has⟩ := hd
          exact Or.inl (h.2 ha hs has)
        · exact Or.inr ⟨hab.trans hb.1, hd⟩

  have epiShape_mul_factor {P : Type} [PartialOrder P] {S T : Spread P} {c : P → k}
      (hc : SupportScalars T.set S.set c) (hn : ∀ p ∈ S.set, c p ≠ 0)
      {x : P} (hx : x ∈ covers S.set) (hxT : x ∈ T.set) :
      ∃ (a b : P → k), SupportScalars T.set (coverSpread S hx).set a ∧
        SupportScalars (coverSpread S hx).set S.set b ∧ ∀ p, a p * b p = c p := by
    have hs := epiShape_of_coeff hc hn
    refine ⟨supportIndicator _, c, coverSpread_overlap hx hs hxT, ⟨?_, hc.2.1, ?_⟩, ?_⟩
    · intro p hp
      exact hc.2.1 p fun hm => hp (Or.inl hm)
    · intro p q hpq hp hq
      exact hc.2.2 hpq (hs.1 ((coverSpread_epi S hx).2 hp hq hpq)) hq
    · intro p
      by_cases hp : p ∈ S.set
      · simp only [supportIndicator, ite_eq_left (show p ∈ T.set ∩ (coverSpread S hx).set from
          ⟨hs.1 hp, Or.inl hp⟩), one_mul]
      · rw [hc.2.1 p hp, mul_zero]

  have epiShape_factor_unique {P : Type} [PartialOrder P] [Finite P] {S T W : Spread P} {x : P}
      (hx : x ∈ covers S.set) (he : T.set = (coverSpread S hx).set)
      {a b : P → k} (ha : SupportScalars T.set W.set a) (hb : SupportScalars W.set S.set b)
      (hn : ∀ p ∈ S.set, a p * b p ≠ 0) : W.set = S.set ∨ W.set = T.set := by
    by_cases hw : W.set = S.set
    · exact Or.inl hw
    right
    have hA : ∀ p ∈ S.set, a p ≠ 0 := fun p hp => (mul_ne_zero_iff.mp (hn p hp)).1
    have hB : ∀ p ∈ S.set, b p ≠ 0 := fun p hp => (mul_ne_zero_iff.mp (hn p hp)).2
    have hs := epiShape_of_coeff hb hB
    obtain ⟨y, hy, hyW⟩ := exists_cover_in hs hw
    obtain ⟨s, hs', hsy⟩ := hy.1.1
    have hay : a y ≠ 0 := by
      rw [← ha.2.2 hsy (he.symm ▸ Or.inl hs') hyW]
      exact hA s hs'
    have hyT : y ∈ T.set := Classical.byContradiction fun h => hay (ha.1 y h)
    have hyx : y = x := by
      have hym := he ▸ hyT
      rcases hym with hym | hym
      · exact False.elim (hy.1.2 hym)
      · exact le_antisymm hym.1 (hx.2 y hy.1 hym.1)
    subst y
    have ht : T.set ⊆ W.set := by
      intro p hp
      have hp' := he ▸ hp
      rcases hp' with hp' | hp'
      · exact hs.1 hp'
      · exact Classical.byContradiction fun h => hay ((ha.2.2 hp'.1 hp hyW).symm.trans (ha.2.1 p h))
    have hane : ∀ p ∈ T.set, a p ≠ 0 := by
      intro p hp
      have hp' := he ▸ hp
      rcases hp' with hp' | hp'
      · exact hA p hp'
      · rwa [ha.2.2 hp'.1 hp hyW]
    refine Set.Subset.antisymm (connected_closed W.connected hyW hyT ?_) ht
    intro p q _ hq hp hpq
    rcases hpq with hpq | hqp
    · exact Classical.byContradiction fun h => hane p hp ((ha.2.2 hpq hp hq).trans (ha.1 q h))
    · have hp' := he ▸ hp
      rcases hp' with hp' | hp'
      · exact he.symm ▸ Or.inl (hs.2 hq hp' hqp)
      · by_cases hd : q ∈ downward S.set
        · obtain ⟨s, hss, hqs⟩ := hd
          exact he.symm ▸ Or.inl (hs.2 hq hss hqs)
        · exact he.symm ▸ Or.inr ⟨hqp.trans hp'.1, hd⟩

  let componentRel {P : Type} [PartialOrder P] (U : Set P) : Setoid U := {
    r := Relation.ReflTransGen (fun a b : U => (a : P) ≤ (b : P) ∨ (b : P) ≤ (a : P))
    iseqv := ⟨fun _ => .refl, fun h => reverse_chain
      (R := fun a b : U => (a : P) ≤ (b : P) ∨ (b : P) ≤ (a : P)) (fun _ _ e => Or.symm e) h,
      fun h h' => h.trans h'⟩
    }

  let componentSpread {P : Type} [PartialOrder P] (U : ConvexSupport P) (i : Quotient (componentRel U.set)) : Spread P := by
    let W := {p : P | ∃ hp : p ∈ U.set, Quotient.mk (componentRel U.set) ⟨p, hp⟩ = i}
    have step {a b : U.set} (h : (a : P) ≤ (b : P) ∨ (b : P) ≤ (a : P)) :
        Quotient.mk (componentRel U.set) a = Quotient.mk (componentRel U.set) b :=
      Quotient.sound (Relation.ReflTransGen.single h)
    refine ⟨⟨W, ?_⟩, ?_⟩
    · intro a b c ⟨ha, ea⟩ ⟨hc, _⟩ hab hbc
      have hb := U.convex ha hc hab hbc
      exact ⟨hb, (step (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (Or.inl hab)).symm.trans ea⟩
    · constructor
      · obtain ⟨a, rfl⟩ := Quotient.exists_rep i
        exact ⟨a, a.2, rfl⟩
      · intro a b
        obtain ⟨ha, ea⟩ := a.2
        obtain ⟨hb, eb⟩ := b.2
        have h : Relation.ReflTransGen (fun x y : U.set => (x : P) ≤ (y : P) ∨ (y : P) ≤ (x : P))
            ⟨(a : P), ha⟩ ⟨(b : P), hb⟩ := Quotient.exact (ea.trans eb.symm)
        have aux (z : U.set) (e : Relation.ReflTransGen
            (fun x y : U.set => (x : P) ≤ (y : P) ∨ (y : P) ≤ (x : P)) ⟨(a : P), ha⟩ z) :
            ∃ hz : (z : P) ∈ W, Relation.ReflTransGen
              (fun x y : W => (x : P) ≤ (y : P) ∨ (y : P) ≤ (x : P)) a ⟨z, hz⟩ := by
          induction e with
          | refl => exact ⟨a.2, .refl⟩
          | @tail y z _ hcmp ih =>
              obtain ⟨⟨_, ey⟩, hy⟩ := ih
              exact ⟨⟨z.2, (step hcmp).symm.trans ey⟩, hy.tail hcmp⟩
        obtain ⟨_, h'⟩ := aux ⟨b, hb⟩ h
        exact h'

  have componentShape {P : Type} [PartialOrder P] (U : ConvexSupport P) (i : Quotient (componentRel U.set)) :
      EpiShape U.set (componentSpread U i).set := by
    refine ⟨fun _ hp => hp.1, ?_⟩
    intro a b ha ⟨hb, eb⟩ hab
    exact ⟨ha, (Quotient.sound (s := componentRel U.set) (Relation.ReflTransGen.single (Or.inl hab))).trans eb⟩

  have componentShape_up {P : Type} [PartialOrder P] (U : ConvexSupport P) (i : Quotient (componentRel U.set))
      {a b : P} (ha : a ∈ (componentSpread U i).set) (hb : b ∈ U.set) (hab : a ≤ b) :
      b ∈ (componentSpread U i).set := by
    obtain ⟨ha, ea⟩ := ha
    exact ⟨hb, (Quotient.sound (s := componentRel U.set) (Relation.ReflTransGen.single (Or.inr hab))).trans ea⟩

  have convex_decomposable {P : Type} [PartialOrder P] [Finite P] (U : ConvexSupport P) : SpreadDecomposable (U.module k) := by
    let Q := Quotient (componentRel U.set)
    let : Fintype Q := Fintype.ofFinite Q
    let e := Fintype.equivFin Q
    let W (i : Fin (Fintype.card Q)) := componentSpread U (e.symm i)
    let F (i : Fin (Fintype.card Q)) := (W i).module k
    have : HasBiproductsOfShape (Fin (Fintype.card Q)) (PMod P k) :=
      (Abelian.hasFiniteBiproducts (C := PMod P k)).out _
    have hI (i : Fin (Fintype.card Q)) : SupportScalars (W i).set U.set
        (supportIndicator (W i).set) :=
      ⟨fun p hp => ite_eq_right hp, fun p hp => ite_eq_right (fun h => hp h.1),
       fun {_ _} hab ha hb =>
         (ite_eq_left ha).trans (ite_eq_left (componentShape_up U (e.symm i) ha hb hab)).symm⟩
    have hP (i : Fin (Fintype.card Q)) : SupportScalars U.set (W i).set
        (supportIndicator (W i).set) := epiShape_indicator (componentShape U (e.symm i))
    let ii (i : Fin (Fintype.card Q)) : F i ⟶ U.module k :=
      supportHom (W i).toConvexSupport U (supportIndicator (W i).set) (hI i)
    let pp (i : Fin (Fintype.card Q)) : U.module k ⟶ F i :=
      supportHom U (W i).toConvexSupport (supportIndicator (W i).set) (hP i)
    refine ⟨⨁ F, biproduct.lift pp, biproduct.desc ii, ?_, ?_⟩
    · refine ⟨_, fun i => ⟨W i, (finite_fp_iff_pfd _).mpr (fun p => ?_)⟩, ⟨biproduct.isoCoproduct F⟩⟩
      change Module.Finite k ((W i).toConvexSupport.value k p)
      infer_instance
    · rw [biproduct.lift_desc]
      apply supportCoeff_ext
      intro p
      by_cases hp : p ∈ U.set
      · let j := e (Quotient.mk (componentRel U.set) ⟨p, hp⟩)
        have hm (i : Fin (Fintype.card Q)) : p ∈ (W i).set ↔ i = j := by
          change (∃ h : p ∈ U.set, Quotient.mk (componentRel U.set) ⟨p, h⟩ = e.symm i) ↔ i = j
          simp only [Equiv.eq_symm_apply]
          exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨hp, h.symm⟩⟩
        rw [supportCoeff_id hp]
        unfold supportCoeff
        rw [dite_eq_left hp]
        change (supportApp (∑ i, pp i ≫ ii i) p (supportOne U hp) : k) = 1
        let ev : (U.module k ⟶ U.module k) →ₗ[k] k :=
          { toFun := fun f => (supportApp f p (supportOne U hp) : k)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        change ev (∑ i, pp i ≫ ii i) = 1
        rw [map_sum]
        have evc (f : U.module k ⟶ U.module k) : ev f = supportCoeff f p := by
          simp only [supportCoeff, dite_eq_left hp]
          rfl
        have term (i : Fin (Fintype.card Q)) : ev (pp i ≫ ii i) =
            supportIndicator (W i).set p * supportIndicator (W i).set p := by
          rw [evc, supportCoeff_comp]
          exact congrArg₂ (· * ·) (supportCoeff_hom U (W i).toConvexSupport _ (hP i) p)
            (supportCoeff_hom (W i).toConvexSupport U _ (hI i) p)
        simp only [term]
        rw [Finset.sum_eq_single j]
        · simp [supportIndicator, hm]
        · intro i _ hij
          simp [supportIndicator, hm, hij]
        · simp
      · rw [supportCoeff_left _ hp, supportCoeff_left _ hp]

  let coeffImage {P : Type} [PartialOrder P] {U V : ConvexSupport P} {c : P → k} (hc : SupportScalars U.set V.set c) :
      ConvexSupport P := {
    set := {p | c p ≠ 0}
    convex := by
      intro a b d ha hd hab hbd
      have hu : a ∈ U.set := Classical.byContradiction fun h => ha (hc.1 a h)
      have hv : d ∈ V.set := Classical.byContradiction fun h => hd (hc.2.1 d h)
      have hub : b ∈ U.set := U.convex hu (Classical.byContradiction fun h => hd (hc.1 d h)) hab hbd
      exact fun h => hd ((hc.2.2 hbd hub hv).symm.trans h)
    }

  have coeffImage_factor {P : Type} [PartialOrder P] {U V : ConvexSupport P} {c : P → k} (hc : SupportScalars U.set V.set c) :
      SupportScalars U.set (coeffImage hc).set c ∧
        SupportScalars (coeffImage hc).set V.set (supportIndicator (coeffImage hc).set : P → k) := by
    have h' : (coeffImage hc).set ⊆ V.set := fun p hp => Classical.byContradiction fun h => hp (hc.2.1 p h)
    refine ⟨⟨hc.1, fun _ h => Classical.byContradiction h, fun {_ _} hab ha hb => hc.2.2 hab ha (h' hb)⟩, ?_⟩
    refine ⟨fun _ h => ite_eq_right h, fun _ h => ite_eq_right (fun hp => h (h' hp)), ?_⟩
    intro a b hab ha hb
    have hau : a ∈ U.set := Classical.byContradiction fun h => ha (hc.1 a h)
    have hbb : b ∈ (coeffImage hc).set := fun h => ha ((hc.2.2 hab hau hb).trans h)
    exact (ite_eq_left ha).trans (ite_eq_left hbb).symm

  have irreducible_coeff_nonzero_all {P : Type} [PartialOrder P] [Finite P] {U V : Spread P}
      {f : U.module k ⟶ V.module k} (h : IrreducibleWithin SpreadDecomposable f) :
      (∀ p ∈ U.set, supportCoeff f p ≠ 0) ∨ (∀ p ∈ V.set, supportCoeff f p ≠ 0) := by
    let c := supportCoeff f
    let W := coeffImage (supportCoeff_valid f)
    have hvalid := coeffImage_factor (supportCoeff_valid f)
    let a := supportHom U.toConvexSupport W c hvalid.1
    let b := supportHom W V.toConvexSupport (supportIndicator W.set) hvalid.2
    have e : a ≫ b = f := by
      apply supportCoeff_ext
      intro p
      simp only [a, b, supportCoeff_comp, supportCoeff_hom]
      change c p * supportIndicator W.set p = c p
      by_cases hc : c p = 0
      · rw [hc, zero_mul]
      · simp only [supportIndicator, ite_eq_left (show p ∈ W.set from hc), mul_one]
    have ha (p : P) : supportCoeff a p = c p := supportCoeff_hom _ _ _ hvalid.1 p
    have hb (p : P) : supportCoeff b p = supportIndicator W.set p := supportCoeff_hom _ _ _ hvalid.2 p
    rcases h.2.2 (W.module k) (convex_decomposable W) a b e with ⟨g, hg⟩ | ⟨g, hg⟩
    · left
      intro p hp hz
      have eq : supportCoeff (a ≫ g) p = 1 := by rw [hg, supportCoeff_id hp]
      rw [supportCoeff_comp, ha, show c p = 0 from hz, zero_mul] at eq
      exact zero_ne_one eq
    · right
      intro p hp hz
      have eq : supportCoeff (g ≫ b) p = 1 := by rw [hg, supportCoeff_id hp]
      rw [supportCoeff_comp, hb] at eq
      simp only [supportIndicator, ite_eq_right (show p ∉ W.set from fun hz' => hz' hz), mul_zero] at eq
      exact zero_ne_one eq

  have spread_eq_of_set {P : Type} [PartialOrder P] {U V : Spread P} (h : U.set = V.set) : U = V := by
    cases U with
    | mk U hU =>
      cases V with
      | mk V hV =>
        cases U
        cases V
        cases h
        rfl

  have spread_iso_of_eq_of_ne_zero {P : Type} [PartialOrder P] {U V : Spread P} (he : U.set = V.set)
      {f : U.module k ⟶ V.module k} (hf : f ≠ 0) : IsIso f := by
    have eq : U = V := spread_eq_of_set he
    subst V
    obtain ⟨p, hp⟩ := supportCoeff_ne_zero hf
    have hpU : p ∈ U.set := Classical.byContradiction fun h => hp (supportCoeff_left f h)
    let d : P → k := fun q => (supportCoeff f q)⁻¹
    have hd : SupportScalars U.set U.set d :=
      ⟨fun q h => by simp [d, supportCoeff_left f h], fun q h => by simp [d, supportCoeff_left f h],
        fun {_ _} hab ha hb => congrArg Inv.inv (supportCoeff_nat f hab ha hb)⟩
    let g := supportHom U.toConvexSupport U.toConvexSupport d hd
    have e (a b : U.module k ⟶ U.module k)
        (h : ∀ q, supportCoeff (a ≫ b) q = supportCoeff f q * d q) : a ≫ b = 𝟙 _ := by
      apply supportCoeff_ext
      intro q
      rw [h]
      by_cases hq : q ∈ U.set
      · have hn : supportCoeff f q ≠ 0 := (supportCoeff_connected f U.connected (fun _ h => h)
          (fun _ h => h) ⟨p, hpU⟩ ⟨q, hq⟩) ▸ hp
        rw [supportCoeff_id hq]
        exact mul_inv_cancel₀ hn
      · rw [supportCoeff_left f hq, supportCoeff_left _ hq, zero_mul]
    have hg (q : P) : supportCoeff g q = d q := supportCoeff_hom U.toConvexSupport U.toConvexSupport d hd q
    exact ⟨g, e f g (fun q => by rw [supportCoeff_comp, hg]),
      e g f (fun q => by rw [supportCoeff_comp, hg, mul_comm])⟩

  let NoIntermediate {P : Type} [PartialOrder P] (U V : Spread P) (c : P → k) : Prop :=
    ∀ (W : Spread P) (a b : P → k), SupportScalars U.set W.set a → SupportScalars W.set V.set b →
      (∀ p, a p * b p = c p) → W.set = U.set ∨ W.set = V.set

  have noIntermediate_of_irreducible {P : Type} [PartialOrder P] [Finite P] {U V : Spread P}
      {f : U.module k ⟶ V.module k} (h : IrreducibleWithin SpreadDecomposable f) :
      NoIntermediate U V (supportCoeff f) := by
    intro W a b ha hb hab
    let fa := supportHom U.toConvexSupport W.toConvexSupport a ha
    let fb := supportHom W.toConvexSupport V.toConvexSupport b hb
    have e : fa ≫ fb = f := by
      apply supportCoeff_ext
      intro p
      simpa only [fa, fb, supportCoeff_comp, supportCoeff_hom] using hab p
    rcases h.2.2 (W.module k) (spread_is_decomposable W) fa fb e with ⟨g, hg⟩ | ⟨g, hg⟩
    · exact Or.inl (split_section_support hg).symm
    · exact Or.inr (split_section_support hg).symm

  have irreducible_of_noIntermediate {P : Type} [PartialOrder P] {U V : Spread P} {f : U.module k ⟶ V.module k}
      (hne : U.set ≠ V.set) (hf : f ≠ 0) (hc : ConnectedSupport (U.set ∩ V.set))
      (hi : NoIntermediate U V (supportCoeff f)) :
      IrreducibleWithin SpreadDecomposable f := by
    refine ⟨fun ⟨g, hg⟩ => hne (split_section_support hg),
      fun ⟨g, hg⟩ => hne (split_section_support hg).symm, ?_⟩
    intro Z hZ a b hab
    obtain ⟨N, i, p, ⟨n, S, ⟨e⟩⟩, hip⟩ := hZ
    have : HasBiproductsOfShape (Fin n) (PMod P k) := (Abelian.hasFiniteBiproducts (C := PMod P k)).out n
    let F (j : Fin n) := (S j).toSpread.module k
    let q : N ≅ ⨁ F := e ≪≫ (biproduct.isoCoproduct F).symm
    let A := a ≫ i ≫ q.hom
    let B := q.inv ≫ p ≫ b
    let fa (j : Fin n) := A ≫ biproduct.π F j
    let fb (j : Fin n) := biproduct.ι F j ≫ B
    have he : ∑ j, fa j ≫ fb j = f := calc
      _ = ∑ j, A ≫ (biproduct.π F j ≫ biproduct.ι F j) ≫ B := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [fa, fb, Category.assoc]
      _ = A ≫ B := by
        simp only [← Preadditive.sum_comp, ← Preadditive.comp_sum, biproduct.total, Category.id_comp]
      _ = f := by
        simp only [A, B, Category.assoc, Iso.hom_inv_id_assoc]
        rw [← Category.assoc i p, hip, Category.id_comp, hab]
    have hex : ∃ j, fa j ≫ fb j ≠ 0 := by
      by_contra! hh
      exact hf (he.symm.trans (by simp [hh]))
    obtain ⟨j, hj⟩ := hex
    let g := fa j ≫ fb j
    have hprod (r : P) : supportCoeff (fa j) r * supportCoeff (fb j) r = supportCoeff g r :=
      (supportCoeff_comp _ _ _).symm
    obtain ⟨r, hr⟩ := supportCoeff_ne_zero hj
    have hrU : r ∈ U.set := Classical.byContradiction fun h => hr (supportCoeff_left g h)
    have hrV : r ∈ V.set := Classical.byContradiction fun h => hr (supportCoeff_right g h)
    have eh (t : P) : supportCoeff f t = (supportCoeff f r / supportCoeff g r) * supportCoeff g t := by
      by_cases htU : t ∈ U.set
      · by_cases htV : t ∈ V.set
        · rw [supportCoeff_connected f hc (fun _ h => h.1) (fun _ h => h.2) ⟨t, htU, htV⟩ ⟨r, hrU, hrV⟩,
            supportCoeff_connected g hc (fun _ h => h.1) (fun _ h => h.2) ⟨t, htU, htV⟩ ⟨r, hrU, hrV⟩,
            div_mul_cancel₀ _ hr]
        · rw [supportCoeff_right f htV, supportCoeff_right g htV, mul_zero]
      · rw [supportCoeff_left f htU, supportCoeff_left g htU, mul_zero]
    let d := supportCoeff f r / supportCoeff g r
    let c (t : P) := d * supportCoeff (fa j) t
    have hca : SupportScalars U.set (S j).set c := by
      have h := supportCoeff_valid (fa j)
      exact ⟨fun t ht => by simp [c, h.1 t ht], fun t ht => by simp [c, h.2.1 t ht],
        fun {_ _} hxy hx hy => congrArg (d * ·) (h.2.2 hxy hx hy)⟩
    rcases hi (S j).toSpread c (supportCoeff (fb j)) hca (supportCoeff_valid (fb j))
        (fun t => by dsimp only [c]; rw [mul_assoc, hprod]; exact (eh t).symm) with hjU | hjV
    · left
      have hfa : fa j ≠ 0 := fun h => hj (by simp [h])
      have : IsIso (fa j) := spread_iso_of_eq_of_ne_zero hjU.symm hfa
      exact ⟨i ≫ q.hom ≫ biproduct.π F j ≫ inv (fa j), by
        simpa only [fa, A, Category.assoc] using IsIso.hom_inv_id (fa j)⟩
    · right
      have hfb : fb j ≠ 0 := fun h => hj (by simp [h])
      have : IsIso (fb j) := spread_iso_of_eq_of_ne_zero hjV hfb
      exact ⟨inv (fb j) ≫ biproduct.ι F j ≫ q.inv ≫ p, by
        simpa only [fb, B, Category.assoc] using IsIso.inv_hom_id (fb j)⟩

  let dualSpread {P : Type} [PartialOrder P] (U : Spread P) : Spread Pᵒᵈ := {
    set := U.set
    convex := fun _ _ _ ha hc hab hbc => U.convex hc ha hbc hab
    connected := ⟨U.connected.1, fun p q => Relation.ReflTransGen.mono (fun _ _ h => h.symm) p q (U.connected.2 p q)⟩
    }

  have dualScalars {P : Type} [PartialOrder P] {U V : Set P} {c : P → k} (h : SupportScalars U V c) :
      @SupportScalars Pᵒᵈ _ V U c :=
    ⟨h.2.1, h.1, fun {_ _} hab ha hb => (h.2.2 hab hb ha).symm⟩

  have dualNoIntermediate {P : Type} [PartialOrder P] {U V : Spread P} {c : P → k} (hi : NoIntermediate U V c) :
      NoIntermediate (dualSpread V) (dualSpread U) c := by
    intro W a b ha hb he
    exact (hi (dualSpread W) b a (dualScalars (P := Pᵒᵈ) hb) (dualScalars (P := Pᵒᵈ) ha)
      (fun p => (mul_comm (b p) (a p)).trans (he (OrderDual.toDual p)))).symm

  have epiShape_to_cover {P : Type} [PartialOrder P] [Finite P] {U V : Spread P} {c : P → k}
      (hc : SupportScalars U.set V.set c) (hn : ∀ p ∈ V.set, c p ≠ 0)
      (hne : U.set ≠ V.set) (hi : NoIntermediate U V c) :
      ∃ x ∈ covers V.set, U.set = V.set ∪ (Set.Iic x \ downward V.set) := by
    obtain ⟨x, hx, hxu⟩ := exists_cover_in (epiShape_of_coeff hc hn) hne
    obtain ⟨a, b, ha, hb, he⟩ := epiShape_mul_factor hc hn hx hxu
    refine ⟨x, hx, ?_⟩
    rcases hi (coverSpread V hx) a b ha hb he with h | h
    · exact h.symm
    · have hx' : x ∈ (coverSpread V hx).set := Or.inr ⟨le_rfl, fun ⟨p, hp, hxp⟩ =>
          by obtain ⟨q, hq, hqx⟩ := hx.1.1
             exact hx.1.2 (V.convex hq hp hqx hxp)⟩
      exact False.elim (hx.1.2 (h ▸ hx'))

  have noIntermediate_of_cover {P : Type} [PartialOrder P] [Finite P] {U V : Spread P} {c : P → k}
      (hc : SupportScalars U.set V.set c) (hne : ∃ p, c p ≠ 0)
      {x : P} (hx : x ∈ covers V.set) (he : U.set = (coverSpread V hx).set) : NoIntermediate U V c := by
    intro W a b ha hb hab
    obtain ⟨p, hp⟩ := hne
    have hpv : p ∈ V.set := Classical.byContradiction fun h => hp (hc.2.1 p h)
    have hsub : V.set ⊆ U.set := fun _ h => he.symm ▸ Or.inl h
    have hns : ∀ q ∈ V.set, a q * b q ≠ 0 := by
      intro q hq
      rw [hab]
      have hcov : V.set ⊆ {q | c q ≠ 0} := connected_closed V.connected hpv hp (by
        intro l r hl hr hlc hlr
        change c l ≠ 0 at hlc
        change c r ≠ 0
        rcases hlr with hlr | hrl
        · exact (hc.2.2 hlr (hsub hl) hr) ▸ hlc
        · exact (hc.2.2 hrl (hsub hr) hl).symm ▸ hlc)
      exact hcov hq
    exact (epiShape_factor_unique hx he ha hb hns).symm

  have cover_ne {P : Type} [PartialOrder P] {U V : Spread P} {x : P} (hx : x ∈ covers V.set)
      (he : U.set = (coverSpread V hx).set) : U.set ≠ V.set := by
    have hx' : x ∈ (coverSpread V hx).set := Or.inr ⟨le_rfl, fun ⟨p, hp, hxp⟩ =>
      by obtain ⟨q, hq, hqx⟩ := hx.1.1
         exact hx.1.2 (V.convex hq hp hqx hxp)⟩
    exact fun h => hx.1.2 ((he.symm.trans h) ▸ hx')

  have classification {P : Type} [PartialOrder P] [Finite P] (S T : Spread P) (f : T.module k ⟶ S.module k) :
      IrreducibleWithin SpreadDecomposable f ↔ f ≠ 0 ∧ SpreadRadicalDomain S T := by
    let Sd : Spread Pᵒᵈ := dualSpread (P := P) S
    let Td : Spread Pᵒᵈ := dualSpread (P := P) T
    let c : P → k := supportCoeff (P := P) f
    have dualGood (hs : SupportScalars T.set S.set c) :
        SupportScalars (P := Pᵒᵈ) Sd.set Td.set c := dualScalars (P := P) hs
    constructor
    · intro hf
      have hz := spread_irreducible_ne_zero hf
      have hne : T.set ≠ S.set := fun he => by
        have : IsIso f := spread_iso_of_eq_of_ne_zero he hz
        exact hf.1 ⟨inv f, IsIso.hom_inv_id f⟩
      refine ⟨hz, ?_⟩
      have hi := noIntermediate_of_irreducible hf
      rcases irreducible_coeff_nonzero_all hf with h | h
      · right
        have hw : ∀ p ∈ Td.set, c p ≠ 0 := h
        have hdistinct : Sd.set ≠ Td.set := hne.symm
        have hi' : NoIntermediate (P := Pᵒᵈ) Sd Td c := dualNoIntermediate (P := P) hi
        have he := epiShape_to_cover (P := Pᵒᵈ) (U := Sd) (V := Td) (c := c)
          (dualGood (supportCoeff_valid f)) hw hdistinct hi'
        exact he
      · left
        exact epiShape_to_cover (U := T) (V := S) (supportCoeff_valid f) h hne hi
    · rintro ⟨hf, hd⟩
      have hc := spread_radical_inter_connected hd
      have hn := supportCoeff_ne_zero hf
      have hs := supportCoeff_valid f
      rcases hd with ⟨x, hx, he⟩ | ⟨x, hx, he⟩
      · exact irreducible_of_noIntermediate (cover_ne (U := T) (V := S) hx he) hf hc
          (noIntermediate_of_cover (U := T) (V := S) hs hn hx he)
      · have hxd : x ∈ covers Td.set := hx
        have hed : Sd.set = (coverSpread Td hxd).set := he
        have hi := noIntermediate_of_cover (P := Pᵒᵈ) (U := Sd) (V := Td) (c := c)
          (dualGood hs) hn hxd hed
        have hx' : x ∈ S.set := by
          rw [he]
          refine Or.inr ⟨le_rfl, ?_⟩
          rintro ⟨q, hq, hqx⟩
          obtain ⟨r, hr, hxr⟩ := hx.1.1
          exact hx.1.2 (T.convex hq hr hqx hxr)
        have hne : T.set ≠ S.set := fun h => hx.1.2 (h.symm ▸ hx')
        have hi' := dualNoIntermediate (P := Pᵒᵈ) (U := Sd) (V := Td) (c := c) hi
        have horig : NoIntermediate (P := P) T S c := hi'
        exact irreducible_of_noIntermediate hne hf hc horig

  have hom_dim {P : Type} [PartialOrder P] [Finite P] (S T : Spread P)
      (f : T.module k ⟶ S.module k) (hf : IrreducibleWithin SpreadDecomposable f) :
      Module.finrank k (T.module k ⟶ S.module k) = 1 := by
    apply supportFinrank (spread_irreducible_ne_zero hf)
    rcases irreducible_coeff_nonzero_all hf with h | h
    · have hsub : T.set ⊆ S.set := fun p hp => Classical.byContradiction fun h' => h p hp (supportCoeff_right f h')
      rw [Set.inter_eq_left.mpr hsub]
      exact T.connected
    · have hsub : S.set ⊆ T.set := fun p hp => Classical.byContradiction fun h' => h p hp (supportCoeff_left f h')
      rw [Set.inter_eq_right.mpr hsub]
      exact S.connected
  exact ⟨classification S T f, hom_dim S T f⟩

/-- Proposition 4.11's cited input. BBH25 Proposition 6.8 characterizes the nonzero irreducible spread maps. -/
theorem spread_irreducible_iff [Finite P] (S T : Spread P) (f : T.module k ⟶ S.module k) :
    IrreducibleWithin SpreadDecomposable f ↔ f ≠ 0 ∧ SpreadRadicalDomain S T := by
  exact (spread_irreducible_characterization S T f).1

/-- Proposition 4.11's cited input. The Hom space for an irreducible spread pair has dimension one. -/
theorem spread_irreducible_hom_dim [Finite P] (S T : Spread P)
    (f : T.module k ⟶ S.module k) (hf : IrreducibleWithin SpreadDecomposable f) :
    Module.finrank k (T.module k ⟶ S.module k) = 1 := by
  exact (spread_irreducible_characterization S T f).2 hf

end P2506_01828

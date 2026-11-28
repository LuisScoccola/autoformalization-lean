import P2506_01828.Projectivization

open CategoryTheory CategoryTheory.Limits
open scoped Classical ENat

noncomputable section

namespace P2506_01828

variable {k : Type} [Field k]
variable {C D : Type*} [Category.{0} C] [Abelian C] [Category.{0} D] [Abelian D]

structure FiniteAdditiveClass (k : Type) [Field k] (C : Type*) [Category.{0} C] [Abelian C]
    [Linear k C] where
  Index : Type
  finite : Finite Index
  indecomposable : Index → C
  localEnd : ∀ i, IsLocalRing (End (indecomposable i))
  distinct : ∀ i j, Nonempty (indecomposable i ≅ indecomposable j) → i = j
  finiteHom : ∀ X Y : C, Module.Finite k (X ⟶ Y)

abbrev FiniteAdditiveClass.generator [Linear k C] (A : FiniteAdditiveClass k C) : C :=
  letI := A.finite
  ∐ A.indecomposable

abbrev FiniteAdditiveClass.objects [Linear k C] (A : FiniteAdditiveClass k C) : ObjectProperty C :=
  AddGenerator A.generator

structure RadicalFamily [Linear k C] (A : FiniteAdditiveClass k C) where
  source : A.Index → C
  map : ∀ i, source i ⟶ A.indecomposable i
  minimal : ∀ i, MinimalRadicalApproximation A.objects (map i)

def radicalSpace [Linear k C] (X Y : C) : Submodule k (X ⟶ Y) :=
  Submodule.span k {f | InRadical f}

def radicalSquareSpace [Linear k C] (A : ObjectProperty C) (X Y : C) : Submodule k (X ⟶ Y) :=
  Submodule.span k {f | InRadicalSquared A f}

/-- Definition 2.13. Radical maps form a linear subspace of each Hom space. -/
theorem mem_radicalSpace [Linear k C] {X Y : C} (f : X ⟶ Y) :
    f ∈ radicalSpace (k := k) X Y ↔ InRadical f := by
  refine ⟨fun hf => (mem_projectivizedRadical f).mp ?_, fun hf => ?_⟩
  swap
  · exact Submodule.subset_span (show f ∈ {g | InRadical g} from hf)
  change f ∈ Submodule.span k {g | InRadical g} at hf
  induction hf using Submodule.span_induction with
  | mem g hg => exact (mem_projectivizedRadical g).mpr hg
  | zero => exact (projectivizedRadical X Y).zero_mem
  | add g h _ _ hg hh => exact (projectivizedRadical X Y).add_mem hg hh
  | smul r g _ hg =>
    let a : (End X)ᵐᵒᵖ := MulOpposite.op (End.of (r • 𝟙 X))
    have ha : a • (show (projectivize X).obj Y from g) = (r • g : X ⟶ Y) := by
      change (r • 𝟙 X) ≫ g = r • g
      simp
    exact ha ▸ (projectivizedRadical X Y).smul_mem a hg

private theorem radical_swap {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X)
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

private theorem radical_comp_right {X Y Z : C} {f : X ⟶ Y} (hf : InRadical f) (g : Y ⟶ Z) :
    InRadical (f ≫ g) := by
  intro h
  simpa only [Category.assoc] using hf (g ≫ h)

private theorem radical_comp_left {X Y Z : C} (f : X ⟶ Y) {g : Y ⟶ Z} (hg : InRadical g) :
    InRadical (f ≫ g) := by
  intro h
  apply radical_swap
  simpa only [Category.assoc] using radical_swap (h ≫ f) g (hg (h ≫ f))

private theorem addGenerator_biprod (G : C) {X Y : C} (hX : AddGenerator G X) (hY : AddGenerator G Y) :
    AddGenerator G (X ⊞ Y) := by
  obtain ⟨m, i, p, hi⟩ := hX
  obtain ⟨n, j, q, hj⟩ := hY
  let U : Fin m → C := fun _ => G
  let V : Fin n → C := fun _ => G
  let W : Fin (m + n) → C := fun _ => G
  let l : (∐ U) ⟶ ∐ W := Sigma.desc (fun a => Sigma.ι W (Fin.castAdd n a))
  let r : (∐ V) ⟶ ∐ W := Sigma.desc (fun a => Sigma.ι W (Fin.natAdd m a))
  let d : (∐ W) ⟶ X ⊞ Y := Sigma.desc (Fin.addCases
    (fun a => Sigma.ι U a ≫ p ≫ biprod.inl) (fun a => Sigma.ι V a ≫ q ≫ biprod.inr))
  have hl : l ≫ d = p ≫ biprod.inl := by
    apply Sigma.hom_ext
    intro a
    simp [l, d]
  have hr : r ≫ d = q ≫ biprod.inr := by
    apply Sigma.hom_ext
    intro a
    simp [r, d]
  refine ⟨m + n, biprod.desc (i ≫ l) (j ≫ r), d, ?_⟩
  apply biprod.hom_ext' <;> simp [hl, hr, reassoc_of% hi, reassoc_of% hj]

/-- Lemma 2.15. In the additive closure, a sum of radical factorizations factors through one object. -/
theorem mem_radicalSquareSpace [Linear k C] (G : C) {X Y : C} (f : X ⟶ Y) :
    f ∈ radicalSquareSpace (k := k) (AddGenerator G) X Y ↔ InRadicalSquared (AddGenerator G) f := by
  refine ⟨?_, fun hf => Submodule.subset_span (show f ∈ {g | InRadicalSquared (AddGenerator G) g} from hf)⟩
  intro hf
  change f ∈ Submodule.span k {g | InRadicalSquared (AddGenerator G) g} at hf
  induction hf using Submodule.span_induction with
  | mem g hg => exact hg
  | zero =>
    obtain ⟨Z, hZ⟩ := (inferInstance : HasZeroObject C).zero
    refine ⟨Z, ⟨0, 0, 0, hZ.eq_of_src _ _⟩, 0, 0, ?_, ?_, by simp⟩
    all_goals intro u; simp only [Limits.zero_comp, sub_zero]; infer_instance
  | add f₁ f₂ _ _ hf₁ hf₂ =>
    obtain ⟨Z₁, hZ₁, g₁, h₁, hg₁, hh₁, rfl⟩ := hf₁
    obtain ⟨Z₂, hZ₂, g₂, h₂, hg₂, hh₂, rfl⟩ := hf₂
    refine ⟨Z₁ ⊞ Z₂, addGenerator_biprod G hZ₁ hZ₂, biprod.lift g₁ g₂, biprod.desc h₁ h₂,
      ?_, ?_, biprod.lift_desc⟩
    · rw [biprod.lift_eq]
      exact (mem_radicalSpace (k := k) _).mp (Submodule.add_mem _
        ((mem_radicalSpace (k := k) _).mpr (radical_comp_right hg₁ _))
        ((mem_radicalSpace (k := k) _).mpr (radical_comp_right hg₂ _)))
    · rw [biprod.desc_eq]
      exact (mem_radicalSpace (k := k) _).mp (Submodule.add_mem _
        ((mem_radicalSpace (k := k) _).mpr (radical_comp_left _ hh₁))
        ((mem_radicalSpace (k := k) _).mpr (radical_comp_left _ hh₂)))
  | smul a f _ hf =>
    obtain ⟨Z, hZ, g, h, hg, hh, rfl⟩ := hf
    exact ⟨Z, hZ, a • g, h, (mem_radicalSpace (k := k) _).mp (Submodule.smul_mem _ a
      ((mem_radicalSpace (k := k) _).mpr hg)), hh, by simp⟩

private theorem radical_sum [Linear k C] {X Y : C} {J : Type*} (s : Finset J)
    (f : J → (X ⟶ Y)) (hf : ∀ j ∈ s, InRadical (f j)) : InRadical (∑ j ∈ s, f j) := by
  apply (mem_radicalSpace (k := k) _).mp
  exact Submodule.sum_mem _ (fun j hj => (mem_radicalSpace (k := k) _).mpr (hf j hj))

private noncomputable def radical_sum.sigmaProjection {J : Type} [Finite J]
    (F : J → C) (j : J) : (∐ F) ⟶ F j :=
  Sigma.desc (fun l => if e : l = j then eqToHom (congrArg F e) else 0)

private theorem sigma_ι_projection {J : Type} [Finite J] (F : J → C) (j : J) :
    Sigma.ι F j ≫ radical_sum.sigmaProjection F j = 𝟙 (F j) := by
  delta radical_sum.sigmaProjection
  simp

private theorem sigma_ι_projection_ne {J : Type} [Finite J] {F : J → C} {j l : J}
    (h : j ≠ l) : Sigma.ι F j ≫ radical_sum.sigmaProjection F l = 0 := by
  delta radical_sum.sigmaProjection
  simp [h]

private theorem sigma_total {J : Type} [Finite J] [Fintype J] (F : J → C) :
    ∑ j, radical_sum.sigmaProjection F j ≫ Sigma.ι F j = 𝟙 (∐ F) := by
  apply Sigma.hom_ext
  intro j
  rw [Preadditive.comp_sum, Finset.sum_eq_single j]
  · simp [← Category.assoc, sigma_ι_projection]
  · intro l _ h
    simp [← Category.assoc, sigma_ι_projection_ne h.symm]
  · simp

private theorem radical_sigma_desc [Linear k C] {J : Type} [Finite J]
    {F : J → C} {Y : C} (f : (∐ F) ⟶ Y) (hf : ∀ j, InRadical (Sigma.ι F j ≫ f)) :
    InRadical f := by
  letI := Fintype.ofFinite J
  rw [← Category.id_comp f, ← sigma_total F, Preadditive.sum_comp]
  refine radical_sum (k := k) _ _ ?_
  intro j _
  simpa only [Category.assoc] using radical_comp_left (radical_sum.sigmaProjection F j) (hf j)

private theorem radical_sigma_lift [Linear k C] {J : Type} [Finite J]
    {F : J → C} {X : C} (f : X ⟶ ∐ F) (hf : ∀ j, InRadical (f ≫ radical_sum.sigmaProjection F j)) :
    InRadical f := by
  letI := Fintype.ofFinite J
  rw [← Category.comp_id f, ← sigma_total F, Preadditive.comp_sum]
  refine radical_sum (k := k) _ _ ?_
  intro j _
  simpa only [Category.assoc] using radical_comp_right (hf j) (Sigma.ι F j)

private theorem sigma_addGenerator [Linear k C] (A : FiniteAdditiveClass k C) {m : ℕ}
    (a : Fin m → A.Index) : A.objects (∐ fun j => A.indecomposable (a j)) := by
  letI := A.finite
  let F : Fin m → C := fun j => A.indecomposable (a j)
  let D : Fin m → C := fun _ => A.generator
  refine ⟨m, Sigma.desc (fun j => Sigma.ι A.indecomposable (a j) ≫ Sigma.ι D j),
    Sigma.desc (fun j => radical_sum.sigmaProjection A.indecomposable (a j) ≫ Sigma.ι F j), ?_⟩
  apply Sigma.hom_ext
  intro j
  simp [F, D, reassoc_of% (sigma_ι_projection A.indecomposable (a j))]

private theorem radical_of_killed_by_minimal {M Y X : C} {r : M ⟶ Y}
    (hr : RightMinimal r) {t : X ⟶ M} (ht : t ≫ r = 0) : InRadical t := by
  intro u
  apply radical_swap
  apply hr
  simp [Preadditive.sub_comp, Category.assoc, ht]

private theorem comp_minimal_mem_square [Linear k C] (G : C) {M Y X : C} {r : M ⟶ Y}
    (hr : MinimalRadicalApproximation (AddGenerator G) r) (t : X ⟶ M) :
    t ≫ r ∈ radicalSquareSpace (k := k) (AddGenerator G) X Y ↔ InRadical t := by
  rw [mem_radicalSquareSpace]
  constructor
  · rintro ⟨Z, hZ, u, v, hu, hv, he⟩
    obtain ⟨w, hw⟩ := hr.1.2.2.2 Z hZ v hv
    have hkill : (t - u ≫ w) ≫ r = 0 := by
      simp [Preadditive.sub_comp, Category.assoc, hw, he]
    apply (mem_radicalSpace (k := k) _).mp
    simpa only [sub_add_cancel] using (radicalSpace (k := k) X M).add_mem
      ((mem_radicalSpace (k := k) _).mpr (radical_of_killed_by_minimal hr.2 hkill))
      ((mem_radicalSpace (k := k) _).mpr (radical_comp_right hu w))
  · intro ht
    exact ⟨M, hr.1.1, t, r, ht, hr.1.2.2.1, rfl⟩

private theorem square_le_radical [Linear k C] (G X Y : C) :
    radicalSquareSpace (k := k) (AddGenerator G) X Y ≤ radicalSpace (k := k) X Y := by
  intro f hf
  obtain ⟨Z, _, u, v, hu, _, rfl⟩ := (mem_radicalSquareSpace (k := k) G f).mp hf
  exact (mem_radicalSpace (k := k) _).mpr (radical_comp_right hu v)
  where
  radicalTopMap [Linear k C] (G X : C) {M Y : C} (r : M ⟶ Y) (hr : InRadical r) :
      (X ⟶ M) →ₗ[k] ((radicalSpace (k := k) X Y) ⧸
        (radicalSquareSpace (k := k) (AddGenerator G) X Y).comap (radicalSpace (k := k) X Y).subtype) :=
    ((radicalSquareSpace (k := k) (AddGenerator G) X Y).comap
      (radicalSpace (k := k) X Y).subtype).mkQ.comp
      ((Linear.rightComp k X r).codRestrict _ (fun t =>
        (mem_radicalSpace (k := k) _).mpr (radical_comp_left t hr)))

private theorem radicalTopMap_eq_zero [Linear k C] (G X : C) {M Y : C} (r : M ⟶ Y)
    (hr : InRadical r) (t : X ⟶ M) :
    square_le_radical.radicalTopMap (k := k) G X r hr t = 0 ↔
      t ≫ r ∈ radicalSquareSpace (k := k) (AddGenerator G) X Y := by
  unfold square_le_radical.radicalTopMap
  rw [LinearMap.comp_apply, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  rfl

private theorem radicalTop_finrank [Linear k C] (G X Y : C) [Module.Finite k (X ⟶ Y)] :
    Module.finrank k ((radicalSpace (k := k) X Y) ⧸ (radicalSquareSpace (k := k)
      (AddGenerator G) X Y).comap (radicalSpace (k := k) X Y).subtype) =
      Module.finrank k (radicalSpace (k := k) X Y) -
        Module.finrank k (radicalSquareSpace (k := k) (AddGenerator G) X Y) := by
  let V := radicalSpace (k := k) X Y
  let W := radicalSquareSpace (k := k) (AddGenerator G) X Y
  let Q := W.comap V.subtype
  have hdim : Module.finrank k Q = Module.finrank k W := by
    have h := Q.equivMapOfInjective V.subtype V.injective_subtype
    rw [LinearEquiv.finrank_eq h, Submodule.map_comap_subtype, inf_eq_right.mpr (square_le_radical G X Y)]
  have hq := Submodule.finrank_quotient_add_finrank Q
  change Module.finrank k (V ⧸ Q) = Module.finrank k V - Module.finrank k W
  omega

private theorem finrank_quot_of_surjective {V W : Type*}
    [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]
    (F : V →ₗ[k] W) (hF : Function.Surjective F) :
    Module.finrank k (V ⧸ LinearMap.ker F) = Module.finrank k W :=
  LinearEquiv.finrank_eq (F.quotKerEquivOfSurjective hF)

private theorem coord_radical [Linear k C] (A : FiniteAdditiveClass k C) {h j : A.Index}
    (hne : h ≠ j) (f : A.indecomposable h ⟶ A.indecomposable j) : InRadical f := by
  letI := A.localEnd h
  letI := A.localEnd j
  apply (radical_iff_not_isIso f).2
  intro hi
  exact hne (A.distinct _ _ ⟨asIso f⟩)

private theorem summand_top_finrank [Linear k C] (A : FiniteAdditiveClass k C) {m : ℕ}
    (a : Fin m → A.Index) (h : A.Index) :
    let X := A.indecomposable h
    let F : Fin m → C := fun j => A.indecomposable (a j)
    Module.finrank k ((X ⟶ ∐ F) ⧸ radicalSpace (k := k) X (∐ F)) =
      Nat.card {j : Fin m // a j = h} * (Module.finrank k (X ⟶ X) -
        Module.finrank k (radicalSpace (k := k) X X)) := by
  classical
  dsimp only
  let X := A.indecomposable h
  let F : Fin m → C := fun j => A.indecomposable (a j)
  let J := {j : Fin m // a j = h}
  let V := radicalSpace (k := k) X X
  let d (j : J) : (∐ F) ⟶ X := radical_sum.sigmaProjection F j ≫ eqToHom (congrArg A.indecomposable j.2)
  let T : (X ⟶ ∐ F) →ₗ[k] (J → (X ⟶ X) ⧸ V) :=
    LinearMap.pi (fun j => V.mkQ.comp (Linear.rightComp k X (d j)))
  have hk : LinearMap.ker T = radicalSpace (k := k) X (∐ F) := by
    ext u
    rw [LinearMap.mem_ker, mem_radicalSpace]
    have hz (j : J) : T u j = 0 ↔ InRadical (u ≫ d j) := by
      change V.mkQ (u ≫ d j) = 0 ↔ _
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ, mem_radicalSpace]
    constructor
    · intro hu
      apply radical_sigma_lift (k := k)
      intro j
      by_cases hj : a j = h
      · have e := (hz ⟨j, hj⟩).mp (congrFun hu ⟨j, hj⟩)
        have e' := radical_comp_right e (eqToHom (congrArg A.indecomposable hj.symm))
        simpa [d] using e'
      · exact coord_radical A (Ne.symm hj) _
    · intro hu
      funext j
      exact (hz j).mpr (radical_comp_right hu (d j))
  have hs : Function.Surjective T := by
    intro y
    choose w hw using fun j => V.mkQ_surjective (y j)
    let u (j : J) : X ⟶ ∐ F :=
      w j ≫ eqToHom (congrArg A.indecomposable j.2.symm) ≫ Sigma.ι F j
    refine ⟨∑ j : J, u j, ?_⟩
    funext j
    change V.mkQ ((∑ l : J, u l) ≫ d j) = y j
    rw [Preadditive.sum_comp, Finset.sum_eq_single j]
    · simpa [u, d, reassoc_of% (sigma_ι_projection F j.val)] using hw j
    · intro l _ hl
      have hn : l.val ≠ j.val := fun e => hl (Subtype.ext e)
      simp [u, d, reassoc_of% (sigma_ι_projection_ne (F := F) hn)]
    · simp
  letI := A.finiteHom X (∐ F)
  letI := A.finiteHom X X
  have hdim := finrank_quot_of_surjective T hs
  rw [hk, Module.finrank_pi_fintype k, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hdim
  have hV := Submodule.finrank_quotient_add_finrank V
  have he : Module.finrank k ((X ⟶ X) ⧸ V) =
      Module.finrank k (X ⟶ X) - Module.finrank k V := by omega
  rw [he, ← Nat.card_eq_fintype_card] at hdim
  exact hdim

private theorem lift_mod_radical [Linear k C] (A : FiniteAdditiveClass k C) {M S : C}
    (l : S ⟶ M) (hM : A.objects M)
    (hl : ∀ j (u : A.indecomposable j ⟶ M), ∃ t : A.indecomposable j ⟶ S,
      InRadical (t ≫ l - u)) : ∃ q : M ⟶ S, q ≫ l = 𝟙 M := by
  letI := A.finite
  obtain ⟨n, i, p, hip⟩ := hM
  let D : Fin n → C := fun _ => A.generator
  have hg (j : Fin n) : ∃ z : A.generator ⟶ S, InRadical (z ≫ l - Sigma.ι D j ≫ p) := by
    choose t ht using fun b => hl b (Sigma.ι A.indecomposable b ≫ Sigma.ι D j ≫ p)
    refine ⟨Sigma.desc t, radical_sigma_desc (k := k) _ (fun b => ?_)⟩
    simpa [Preadditive.comp_sub, Category.assoc] using ht b
  choose z hz using hg
  have hz' : InRadical ((Sigma.desc z : (∐ D) ⟶ S) ≫ l - p) := by
    apply radical_sigma_desc (k := k)
    intro j
    simpa [Preadditive.comp_sub, Category.assoc] using hz j
  let e := (i ≫ Sigma.desc z) ≫ l
  have he : InRadical (e - 𝟙 M) := by
    simpa [e, Preadditive.comp_sub, ← Category.assoc, hip] using radical_comp_left i hz'
  have hn : InRadical (𝟙 M - e) := by
    apply (mem_radicalSpace (k := k) _).mp
    rw [← neg_sub]
    exact (radicalSpace (k := k) M M).neg_mem ((mem_radicalSpace (k := k) _).mpr he)
  have : IsIso e := by simpa using hn (𝟙 M)
  exact ⟨inv e ≫ i ≫ Sigma.desc z, by simpa only [e, Category.assoc] using IsIso.inv_hom_id e⟩

private theorem local_source_section {X Y : C} [IsLocalRing (End X)] (f : X ⟶ Y)
    (hf : ¬ InRadical f) : ∃ p : Y ⟶ X, f ≫ p = 𝟙 X := by
  unfold InRadical at hf
  push Not at hf
  obtain ⟨v, hv⟩ := hf
  have hu : IsUnit (End.of (f ≫ v)) := by
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (End.of (f ≫ v)) with h | h
    · exact h
    · exact (hv ((isUnit_iff_isIso _).mp h)).elim
  have : IsIso (f ≫ v) := (isUnit_iff_isIso _).mp hu
  exact ⟨v ≫ inv (f ≫ v), by rw [← Category.assoc, IsIso.hom_inv_id]⟩

private theorem minimal_top_surj [Linear k C] (A : FiniteAdditiveClass k C) {M Y : C}
    {r : M ⟶ Y} (hr : MinimalRadicalApproximation A.objects r) (h : A.Index)
    (hX : A.objects (A.indecomposable h)) :
    Function.Surjective (square_le_radical.radicalTopMap (k := k) A.generator (A.indecomposable h) r hr.1.2.2.1) := by
  intro x
  obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨u, hu⟩ := hr.1.2.2.2 _ hX v ((mem_radicalSpace (k := k) _).mp hv)
  refine ⟨u, ?_⟩
  delta square_le_radical.radicalTopMap
  dsimp only [LinearMap.comp_apply]
  congr 1
  exact Subtype.ext hu

private theorem radicalTop_finrank_eq [Linear k C] (A : FiniteAdditiveClass k C) {M Y : C}
    {r : M ⟶ Y} (hr : MinimalRadicalApproximation A.objects r) (h : A.Index)
    (hX : A.objects (A.indecomposable h)) :
    let X := A.indecomposable h
    Module.finrank k ((X ⟶ M) ⧸ radicalSpace (k := k) X M) =
      Module.finrank k (radicalSpace (k := k) X Y) -
        Module.finrank k (radicalSquareSpace (k := k) A.objects X Y) := by
  let X := A.indecomposable h
  letI := A.finiteHom X Y
  let T := square_le_radical.radicalTopMap (k := k) A.generator X r hr.1.2.2.1
  have he : LinearMap.ker T = radicalSpace (k := k) X M := by
    ext t
    exact (radicalTopMap_eq_zero _ _ _ _ _).trans
      ((comp_minimal_mem_square A.generator hr t).trans (mem_radicalSpace t).symm)
  have hd := finrank_quot_of_surjective T (minimal_top_surj A hr h hX)
  rw [he, radicalTop_finrank] at hd
  exact hd

private theorem singleton_addGenerator [Linear k C] (A : FiniteAdditiveClass k C) (h : A.Index) :
    A.objects (A.indecomposable h) := by
  letI := A.finite
  let D : Fin 1 → C := fun _ => A.generator
  exact ⟨1, Sigma.ι A.indecomposable h ≫ Sigma.ι D 0,
    Sigma.desc (fun _ => radical_sum.sigmaProjection A.indecomposable h), by
      simp [D, sigma_ι_projection]⟩

private theorem composition_radical_span [Linear k C] (A : FiniteAdditiveClass k C)
    {m : ℕ} (a : Fin m → A.Index) {X Y : C}
    (f : ∀ j, A.indecomposable (a j) ⟶ Y) :
    Submodule.span k {g | ∃ (j : Fin m) (u : X ⟶ A.indecomposable (a j)), u ≫ f j = g} ≤
      LinearMap.range (Linear.rightComp k X (Sigma.desc f)) := by
  apply Submodule.span_le.mpr
  rintro g ⟨j, u, rfl⟩
  refine ⟨u ≫ Sigma.ι (fun l => A.indecomposable (a l)) j, ?_⟩
  change (u ≫ _) ≫ Sigma.desc f = _
  simp [Category.assoc]

private theorem radicalTop_surj_of_span [Linear k C] (A : FiniteAdditiveClass k C)
    {m : ℕ} (a : Fin m → A.Index) {X Y : C}
    (f : ∀ j, A.indecomposable (a j) ⟶ Y) (hr : InRadical (Sigma.desc f))
    (hb : radicalSpace (k := k) X Y = radicalSquareSpace (k := k) A.objects X Y ⊔
        Submodule.span k {g | ∃ (j : Fin m) (u : X ⟶ A.indecomposable (a j)), u ≫ f j = g}) :
    Function.Surjective (square_le_radical.radicalTopMap (k := k) A.generator X (Sigma.desc f) hr) := by
  intro z
  obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.mkQ_surjective _ z
  rw [hb] at hv
  obtain ⟨s, hs, w, hw, he⟩ := Submodule.mem_sup.mp hv
  obtain ⟨u, hu⟩ := composition_radical_span A a f hw
  refine ⟨u, ?_⟩
  have huv : u ≫ Sigma.desc f = w := hu
  let W := (radicalSquareSpace (k := k) A.objects X Y).comap (radicalSpace (k := k) X Y).subtype
  change W.mkQ _ = W.mkQ _
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  change u ≫ Sigma.desc f - v ∈ radicalSquareSpace (k := k) A.objects X Y
  rw [huv, ← he, add_comm s w, sub_add_eq_sub_sub, sub_self, zero_sub]
  exact Submodule.neg_mem _ hs

private theorem radicalTop_ker_of_dimensions [Linear k C] (A : FiniteAdditiveClass k C)
    {m : ℕ} (a : Fin m → A.Index) (h : A.Index) {Y : C}
    (f : ∀ j, A.indecomposable (a j) ⟶ Y) (hr : InRadical (Sigma.desc f))
    (hs : Function.Surjective (square_le_radical.radicalTopMap (k := k) A.generator (A.indecomposable h) (Sigma.desc f) hr))
    (hc : let X := A.indecomposable h
      Nat.card {j : Fin m // a j = h} *
        (Module.finrank k (X ⟶ X) - Module.finrank k (radicalSpace (k := k) X X)) =
        Module.finrank k (radicalSpace (k := k) X Y) -
          Module.finrank k (radicalSquareSpace (k := k) A.objects X Y)) :
    LinearMap.ker (square_le_radical.radicalTopMap (k := k) A.generator (A.indecomposable h) (Sigma.desc f) hr) =
      radicalSpace (k := k) (A.indecomposable h) (∐ fun j => A.indecomposable (a j)) := by
  let X := A.indecomposable h
  let S := ∐ fun j => A.indecomposable (a j)
  let T := square_le_radical.radicalTopMap (k := k) A.generator X (Sigma.desc f) hr
  let V := radicalSpace (k := k) X S
  letI := A.finiteHom X S
  letI := A.finiteHom X Y
  have hle : V ≤ LinearMap.ker T := by
    intro t ht
    apply (radicalTopMap_eq_zero _ _ _ _ _).mpr
    exact (mem_radicalSquareSpace (k := k) A.generator _).mpr
      ⟨S, sigma_addGenerator A a, t, Sigma.desc f, (mem_radicalSpace (k := k) _).mp ht, hr, rfl⟩
  have h1 := finrank_quot_of_surjective T hs
  rw [radicalTop_finrank] at h1
  have h2 : Module.finrank k ((X ⟶ S) ⧸ V) =
      Module.finrank k (radicalSpace (k := k) X Y) -
        Module.finrank k (radicalSquareSpace (k := k) A.objects X Y) :=
    (summand_top_finrank A a h).trans hc
  have h3 := Submodule.finrank_quotient_add_finrank V
  have h4 := Submodule.finrank_quotient_add_finrank (LinearMap.ker T)
  change Module.finrank k ((X ⟶ S) ⧸ LinearMap.ker T) =
    Module.finrank k (radicalSpace (k := k) X Y) -
      Module.finrank k (radicalSquareSpace (k := k) A.objects X Y) at h1
  rw [h2] at h3
  rw [h1] at h4
  exact (Submodule.eq_of_le_of_finrank_eq hle (Nat.add_left_cancel (h3.trans h4.symm))).symm

private theorem minimal_of_radicalTop [Linear k C] (A : FiniteAdditiveClass k C)
    {m : ℕ} (a : Fin m → A.Index) (i : A.Index)
    (f : ∀ j, A.indecomposable (a j) ⟶ A.indecomposable i)
    (hr : InRadical (Sigma.desc f))
    (hs : ∀ h, Function.Surjective (square_le_radical.radicalTopMap (k := k) A.generator (A.indecomposable h) (Sigma.desc f) hr))
    (hk : ∀ h, LinearMap.ker (square_le_radical.radicalTopMap (k := k) A.generator (A.indecomposable h) (Sigma.desc f) hr) =
      radicalSpace (k := k) (A.indecomposable h) (∐ fun j => A.indecomposable (a j))) :
    MinimalRadicalApproximation A.objects (Sigma.desc f) := by
  let Y := A.indecomposable i
  let F : Fin m → C := fun j => A.indecomposable (a j)
  let S := ∐ F
  let s : S ⟶ Y := Sigma.desc f
  have hS : A.objects S := sigma_addGenerator A a
  have hY : A.objects Y := singleton_addGenerator A i
  obtain ⟨M, r, hmin⟩ := exists_minimal_radical_approximation A.generator Y A.finiteHom hY
  obtain ⟨l, hl⟩ := hmin.1.2.2.2 S hS s hr
  have hLift (h : A.Index) (u : A.indecomposable h ⟶ M) :
      ∃ t : A.indecomposable h ⟶ S, InRadical (t ≫ l - u) := by
    obtain ⟨t, ht⟩ := hs h (square_le_radical.radicalTopMap (k := k) A.generator (A.indecomposable h) r hmin.1.2.2.1 u)
    refine ⟨t, (comp_minimal_mem_square (k := k) A.generator hmin _).mp ?_⟩
    rw [Preadditive.sub_comp, Category.assoc, hl]
    let W := (radicalSquareSpace (k := k) A.objects (A.indecomposable h) Y).comap
      (radicalSpace (k := k) (A.indecomposable h) Y).subtype
    change W.mkQ _ = W.mkQ _ at ht
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ] at ht
    exact ht
  obtain ⟨q, hq⟩ := lift_mod_radical A l hmin.1.1 hLift
  constructor
  · refine ⟨hS, hY, hr, fun Z hZ g hg => ?_⟩
    obtain ⟨u, hu⟩ := hmin.1.2.2.2 Z hZ g hg
    refine ⟨u ≫ q, ?_⟩
    change (u ≫ q) ≫ s = g
    rw [Category.assoc, ← hl, ← Category.assoc q, hq, Category.id_comp, hu]
  · intro E hE
    change E ≫ s = s at hE
    have he : InRadical (𝟙 S - E) := by
      apply radical_sigma_desc (k := k)
      intro j
      refine (mem_radicalSpace (k := k) _).mp ?_
      rw [← hk (a j), LinearMap.mem_ker, radicalTopMap_eq_zero]
      change (Sigma.ι F j ≫ (𝟙 S - E)) ≫ s ∈ radicalSquareSpace (k := k) A.objects _ _
      rw [Category.assoc, Preadditive.sub_comp, Category.id_comp, hE, sub_self, Limits.comp_zero]
      exact Submodule.zero_mem _
    simpa using he (𝟙 S)

private theorem radicalTop_finrank_iso [Linear k C] {X M S : C} (e : S ≅ M) :
    Module.finrank k ((X ⟶ S) ⧸ radicalSpace (k := k) X S) =
      Module.finrank k ((X ⟶ M) ⧸ radicalSpace (k := k) X M) := by
  let L : (X ⟶ S) ≃ₗ[k] (X ⟶ M) :=
    { Linear.rightComp k X e.hom with
      invFun := fun u => u ≫ e.inv
      left_inv := fun u => by simp [Linear.rightComp, Category.assoc]
      right_inv := fun u => by simp [Linear.rightComp, Category.assoc] }
  have hL : (radicalSpace (k := k) X S).map L.toLinearMap = radicalSpace (k := k) X M := by
    ext u
    rw [Submodule.mem_map, mem_radicalSpace]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact radical_comp_right ((mem_radicalSpace (k := k) _).mp hv) e.hom
    · intro hu
      exact ⟨u ≫ e.inv, (mem_radicalSpace (k := k) _).mpr (radical_comp_right hu e.inv), by
        change (u ≫ e.inv) ≫ e.hom = u
        simp⟩
  exact LinearEquiv.finrank_eq (Submodule.Quotient.equiv _ _ L hL)

private theorem retract_addGenerator {G X M : C} (i : X ⟶ M) (p : M ⟶ X)
    (hi : i ≫ p = 𝟙 X) (hM : AddGenerator G M) : AddGenerator G X := by
  obtain ⟨n, u, v, huv⟩ := hM
  exact ⟨n, i ≫ u, v ≫ p, by rw [Category.assoc, ← Category.assoc u, huv, Category.id_comp, hi]⟩

private theorem radical_id_isZero {X : C} (h : InRadical (𝟙 X)) : IsZero X := by
  have : IsIso (0 : X ⟶ X) := by simpa using h (𝟙 X)
  exact (IsZero.iff_id_eq_zero X).mpr (by
    simpa only [Limits.zero_comp] using (IsIso.hom_inv_id (0 : X ⟶ X)).symm)

private theorem split_kernel {X Z : C} (i : X ⟶ Z) (p : Z ⟶ X) (hi : i ≫ p = 𝟙 X) :
    ∃ q : Z ⟶ kernel p, kernel.ι p ≫ q = 𝟙 (kernel p) ∧
      Nonempty ((X ⊞ kernel p) ≅ Z) := by
  let q : Z ⟶ kernel p := kernel.lift p (𝟙 Z - p ≫ i) (by
    simp [Preadditive.sub_comp, Category.assoc, hi])
  have hq : q ≫ kernel.ι p = 𝟙 Z - p ≫ i := kernel.lift_ι _ _ _
  have hK : kernel.ι p ≫ q = 𝟙 (kernel p) := by
    apply (cancel_mono (kernel.ι p)).mp
    rw [Category.assoc, hq, Preadditive.comp_sub]
    simp [← Category.assoc]
  have hI : i ≫ q = 0 := by
    apply (cancel_mono (kernel.ι p)).mp
    rw [Category.assoc, hq, Preadditive.comp_sub]
    simp [← Category.assoc, hi]
  refine ⟨q, hK, ⟨⟨biprod.desc i (kernel.ι p), biprod.lift p q, ?_, ?_⟩⟩⟩
  · apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [hi, hK, hI]
  · rw [biprod.lift_desc, hq, add_sub_cancel]

private noncomputable def split_kernel.biprod_sigma_cons [Linear k C] (A : FiniteAdditiveClass k C)
    {n : ℕ} (h : A.Index) (a : Fin n → A.Index) :
    (A.indecomposable h ⊞ (∐ fun j => A.indecomposable (a j))) ≅
      (∐ fun j => A.indecomposable (Fin.cons (α := fun _ => A.Index) h a j)) := by
  let F : Fin n → C := fun j => A.indecomposable (a j)
  let W : Fin (n + 1) → C := fun j => A.indecomposable (Fin.cons (α := fun _ => A.Index) h a j)
  let g : A.indecomposable h ⟶ ∐ W := eqToHom (by simp [W]) ≫ Sigma.ι W 0
  let t (j : Fin n) : F j ⟶ ∐ W := eqToHom (by simp [F, W]) ≫ Sigma.ι W j.succ
  let v : (∐ W) ⟶ A.indecomposable h ⊞ (∐ F) := Sigma.desc (Fin.cases
    (eqToHom (by simp [W]) ≫ biprod.inl)
    (fun j => eqToHom (by simp [F, W]) ≫ Sigma.ι F j ≫ biprod.inr))
  have hg : g ≫ v = biprod.inl := by simp [g, v]
  have ht (j : Fin n) : t j ≫ v = Sigma.ι F j ≫ biprod.inr := by simp [t, v]
  have hd : Sigma.desc t ≫ v = biprod.inr := by
    apply Sigma.hom_ext
    intro j
    simpa using ht j
  refine ⟨biprod.desc g (Sigma.desc t), v, ?_, ?_⟩
  · apply biprod.hom_ext'
    · simpa only [biprod.inl_desc_assoc, Category.comp_id] using hg
    · simpa only [biprod.inr_desc_assoc, Category.comp_id] using hd
  · apply Sigma.hom_ext
    intro j
    change Sigma.ι W j ≫ (v ≫ biprod.desc g (Sigma.desc t)) = Sigma.ι W j ≫ 𝟙 (∐ W)
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [v, g]
    · simp [v, t]

private theorem addGenerator_decomposition [Linear k C] (A : FiniteAdditiveClass k C) {M : C}
    (hM : A.objects M) : ∃ (m : ℕ) (a : Fin m → A.Index),
      Nonempty ((∐ fun j => A.indecomposable (a j)) ≅ M) := by
  let G := A.generator
  have aux (n : ℕ) (Z : C) (hZ : A.objects Z) (hn : Module.finrank k (G ⟶ Z) = n) :
      ∃ (m : ℕ) (a : Fin m → A.Index), Nonempty ((∐ fun j => A.indecomposable (a j)) ≅ Z) := by
    induction n using Nat.strong_induction_on generalizing Z with
    | ind n ih =>
      by_cases hz : IsZero Z
      · let a : Fin 0 → A.Index := Fin.elim0
        let F : Fin 0 → C := fun j => A.indecomposable (a j)
        have hF : IsZero (∐ F) := (IsZero.iff_id_eq_zero _).mpr (by
          apply Sigma.hom_ext
          intro j
          exact Fin.elim0 j)
        exact ⟨0, a, ⟨hF.iso hz⟩⟩
      · letI := A.finite
        have hex : ∃ (h : A.Index) (i : A.indecomposable h ⟶ Z), ¬ InRadical i := by
          by_contra! h
          obtain ⟨m, i, p, hi⟩ := hZ
          let D : Fin m → C := fun _ => G
          have hp : InRadical p := radical_sigma_desc (k := k) p (fun j =>
            radical_sigma_desc (k := k) (Sigma.ι D j ≫ p) (fun l => h l _))
          exact hz (radical_id_isZero (hi ▸ radical_comp_left i hp))
        obtain ⟨h, i, hi⟩ := hex
        let X := A.indecomposable h
        letI := A.localEnd h
        obtain ⟨p, hp⟩ := local_source_section i hi
        obtain ⟨q, hq, ⟨e⟩⟩ := split_kernel i p hp
        let K := kernel p
        have hK : A.objects K := retract_addGenerator (kernel.ι p) q hq hZ
        letI := A.finiteHom G K
        letI := A.finiteHom G Z
        let L : (G ⟶ K) →ₗ[k] (G ⟶ Z) := Linear.rightComp k G (kernel.ι p)
        have hL : Function.Injective L := fun a b hab => (cancel_mono (kernel.ι p)).mp hab
        have ht : LinearMap.range L ≠ ⊤ := by
          intro htop
          let v : G ⟶ X := radical_sum.sigmaProjection A.indecomposable h
          obtain ⟨w, hw⟩ := LinearMap.range_eq_top.mp htop (v ≫ i)
          have he := congrArg (fun t : G ⟶ Z => t ≫ p) hw
          have hv : v = 0 := by
            change (w ≫ kernel.ι p) ≫ p = (v ≫ i) ≫ p at he
            simpa [Category.assoc, hp] using he.symm
          have hm := sigma_ι_projection A.indecomposable h
          change Sigma.ι A.indecomposable h ≫ v = 𝟙 X at hm
          rw [hv, Limits.comp_zero] at hm
          exact one_ne_zero (congrArg End.of hm.symm : (1 : End X) = 0)
        have hlt : Module.finrank k (G ⟶ K) < n := by
          rw [← hn, ← LinearMap.finrank_range_of_inj hL]
          exact Submodule.finrank_lt ht
        obtain ⟨m, a, ⟨ea⟩⟩ := ih _ hlt K hK rfl
        exact ⟨m + 1, Fin.cons (α := fun _ => A.Index) h a, ⟨(split_kernel.biprod_sigma_cons A h a).symm ≪≫
          biprod.mapIso (Iso.refl X) ea ≪≫ e⟩⟩
  exact aux _ M hM rfl

/-- Proposition 4.10. Radical lifts of bases over the source residue division rings give a minimal approximation. Ground-field dimensions express the basis cardinalities. -/
theorem proposition4_10_of_basis [Linear k C] (A : FiniteAdditiveClass k C) (i : A.Index)
    (m : ℕ) (a : Fin m → A.Index) (f : ∀ j, A.indecomposable (a j) ⟶ A.indecomposable i)
    (hf : ∀ j, InRadical (f j))
    (hb : ∀ h : A.Index,
      let X := A.indecomposable h
      let Y := A.indecomposable i
      radicalSpace (k := k) X Y = radicalSquareSpace (k := k) A.objects X Y ⊔
        Submodule.span k {g | ∃ (j : Fin m) (u : X ⟶ A.indecomposable (a j)), u ≫ f j = g})
    (hc : ∀ h : A.Index,
      let X := A.indecomposable h
      let Y := A.indecomposable i
      Nat.card {j : Fin m // a j = h} *
        (Module.finrank k (X ⟶ X) - Module.finrank k (radicalSpace (k := k) X X)) =
          Module.finrank k (radicalSpace (k := k) X Y) -
            Module.finrank k (radicalSquareSpace (k := k) A.objects X Y)) :
    MinimalRadicalApproximation A.objects (Sigma.desc f) := by
  have hr : InRadical (Sigma.desc f) := by
    refine radical_sigma_desc (k := k) (F := fun l => A.indecomposable (a l)) _ ?_
    intro j
    rw [Sigma.ι_desc]
    exact hf j
  have hs (h : A.Index) := radicalTop_surj_of_span A a f hr (hb h)
  exact minimal_of_radicalTop A a i f hr hs
    (fun h => radicalTop_ker_of_dimensions A a h f hr (hs h) (hc h))

/-- Proposition 4.10. The multiplicity of each source summand is the radical quotient dimension over its residue division ring. The equality expresses this by multiplying dimensions over the ground field. -/
theorem proposition4_10 [Linear k C] (A : FiniteAdditiveClass k C) (R : RadicalFamily A)
    (i : A.Index) :
    ∃ (m : ℕ) (a : Fin m → A.Index),
      Nonempty ((∐ fun j => A.indecomposable (a j)) ≅ R.source i) ∧
      ∀ h : A.Index,
        let X := A.indecomposable h
        let Y := A.indecomposable i
        Nat.card {j : Fin m // a j = h} *
          (Module.finrank k (X ⟶ X) - Module.finrank k (radicalSpace (k := k) X X)) =
            Module.finrank k (radicalSpace (k := k) X Y) -
              Module.finrank k (radicalSquareSpace (k := k) A.objects X Y) := by
  obtain ⟨m, a, ⟨e⟩⟩ := addGenerator_decomposition A (R.minimal i).1.1
  refine ⟨m, a, ⟨e⟩, fun h => ?_⟩
  exact (summand_top_finrank A a h).symm.trans ((radicalTop_finrank_iso e).trans
    (radicalTop_finrank_eq A (R.minimal i) h (singleton_addGenerator A h)))

abbrev containsInjectives (A : ObjectProperty C) : Prop := ∀ X, Injective X → A X

private theorem ordinaryGlobalDim_le_iff {E : Type*} [Category E] [Abelian E] (d : ℕ) :
    ordinaryGlobalDim E ≤ d ↔ ∀ X : E, HasProjectiveDimensionLE X d := by
  constructor
  · intro h X
    have hlt : ordinaryGlobalDim E < ((d + 1 : ℕ) : ℕ∞) :=
      h.trans_lt (by exact_mod_cast Nat.lt_succ_self d)
    obtain ⟨j, hj⟩ := iInf_lt_iff.mp hlt
    obtain ⟨hjX, hj⟩ := iInf_lt_iff.mp hj
    have := hjX X
    have hjd : j ≤ d := Nat.le_of_lt_succ (by exact_mod_cast hj)
    exact hasProjectiveDimensionLT_of_ge X (j + 1) (d + 1) (by omega)
  · intro h
    exact iInf_le_of_le d (iInf_le _ h)

private theorem enat_le_of_nat_bounds {a b : ℕ∞} (h : ∀ d : ℕ, b ≤ d → a ≤ d) : a ≤ b := by
  rcases eq_or_ne b ⊤ with rfl | hb
  · exact le_top
  · obtain ⟨d, rfl⟩ := ENat.ne_top_iff_exists.mp hb
    exact h d le_rfl

private theorem generatorDim_lower [Linear k C] (A : FiniteAdditiveClass k C) :
    approximationGlobalDim A.objects ≤ generatorGlobalDim A.generator := by
  apply enat_le_of_nat_bounds
  intro d hd
  apply iSup_le
  intro X
  exact (proposition2_18_dimension A.generator X (A.finiteHom A.generator) d).mpr
    ((ordinaryGlobalDim_le_iff d).mp hd _)

private theorem addGenerator_indecomposable [Linear k C] (A : FiniteAdditiveClass k C)
    (i : A.Index) : A.objects (A.indecomposable i) := by
  classical
  letI := A.finite
  let D : Fin 1 → C := fun _ => A.generator
  let p : A.generator ⟶ A.indecomposable i := Sigma.desc (fun j =>
    if e : j = i then eqToHom (congrArg A.indecomposable e) else 0)
  refine ⟨1, Sigma.ι A.indecomposable i ≫ Sigma.ι D 0, Sigma.desc (fun _ => p), ?_⟩
  simp [D, p]

private theorem image_short_exact {E : Type*} [Category E] [Abelian E] {X Y : E} (f : X ⟶ Y) :
    (ShortComplex.mk (kernel.ι f) (Limits.factorThruImage f)
      (comp_factorThruImage_eq_zero (kernel.condition f))).ShortExact ∧
    (ShortComplex.mk (Limits.image.ι f) (cokernel.π f)
      (image_ι_comp_eq_zero (cokernel.condition f))).ShortExact := by
  refine ⟨⟨ShortComplex.exact_of_g_is_cokernel _ (ShortComplex.exact_kernel f).isColimitImage⟩,
    ⟨ShortComplex.exact_of_f_is_kernel _ (ShortComplex.exact_cokernel f).isLimitImage'⟩⟩

private theorem radical_local_target {X Y : C} [IsLocalRing (End Y)] (f : X ⟶ Y) :
    InRadical f ↔ ¬ ∃ g : Y ⟶ X, g ≫ f = 𝟙 Y := by
  constructor
  · intro hf ⟨g, hg⟩
    have : IsIso (0 : Y ⟶ Y) := by simpa [hg] using radical_swap g f (hf g)
    have he : (𝟙 Y : Y ⟶ Y) = 0 := by
      simpa only [Limits.zero_comp] using (IsIso.hom_inv_id (0 : Y ⟶ Y)).symm
    exact one_ne_zero (congrArg End.of he : (1 : End Y) = 0)
  · intro hf g
    apply radical_swap f g
    have hu : IsUnit (1 - End.of (g ≫ f)) := by
      apply (IsLocalRing.isUnit_or_isUnit_one_sub_self (End.of (g ≫ f))).resolve_left
      intro h
      have : IsIso (g ≫ f) := (isUnit_iff_isIso (End.of (g ≫ f))).mp h
      exact hf ⟨inv (g ≫ f) ≫ g, by rw [Category.assoc, IsIso.inv_hom_id]⟩
    exact (isUnit_iff_isIso _).mp hu

private theorem finite_length_pd {R : Type} [Ring R] (n : ℕ)
    (hs : ∀ S : ModuleCat.{0} R, IsSimpleModule R S → HasProjectiveDimensionLE S n)
    (M : ModuleCat.{0} R) [IsArtinian R M] [IsNoetherian R M] : HasProjectiveDimensionLE M n := by
  classical
  have hp (P : Submodule R M) : HasProjectiveDimensionLE (ModuleCat.of R P) n := by
    refine wellFounded_lt.induction (C := fun U : Submodule R M =>
      HasProjectiveDimensionLE (ModuleCat.of R U) n) P ?_
    intro P ih
    · by_cases hP : P = ⊥
      · subst P
        have hz : IsZero (ModuleCat.of R (⊥ : Submodule R M)) :=
          ModuleCat.isZero_iff_subsingleton.mpr inferInstance
        have := hz.hasProjectiveDimensionLT_zero
        exact hasProjectiveDimensionLT_of_ge _ 0 _ (Nat.zero_le _)
      · obtain ⟨J, hJ, _⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule R P)).resolve_left
          (by
            intro he
            apply hP
            refine bot_unique fun x hx => ?_
            have hz : (⟨x, hx⟩ : P) ∈ (⊥ : Submodule R P) := by rw [he]; exact Submodule.mem_top
            exact (Submodule.mem_bot R).mpr (congrArg Subtype.val ((Submodule.mem_bot R).mp hz)))
        have hlt : J.map P.subtype < P := calc
          _ < (⊤ : Submodule R P).map P.subtype :=
            (Submodule.map_lt_map_iff_of_injective P.subtype_injective).mpr hJ.lt_top
          _ = P := by rw [Submodule.map_top, Submodule.range_subtype]
        let t := P.subtype.comp J.subtype
        have hr : t.range = J.map P.subtype := by simp [t, LinearMap.range_comp]
        let e := (LinearEquiv.ofInjective t (P.subtype_injective.comp J.subtype_injective)).trans
          (LinearEquiv.ofEq _ _ hr)
        have := ih _ hlt
        have hJpd := hasProjectiveDimensionLT_of_iso e.symm.toModuleIso (n + 1)
        have hQ := hs (ModuleCat.of R (P ⧸ J)) (isSimpleModule_iff_isCoatom.mpr hJ)
        have hex := LinearMap.exact_subtype_mkQ J
        let S := ModuleCat.shortComplexOfCompEqZero _ _ hex.linearMap_comp_eq_zero
        have hS := ModuleCat.shortComplex_shortExact S hex J.subtype_injective J.mkQ_surjective
        exact hS.hasProjectiveDimensionLT_X₂ (n + 1) hJpd hQ
  have := hp ⊤
  exact hasProjectiveDimensionLT_of_iso (Submodule.topEquiv : (⊤ : Submodule R M) ≃ₗ[R] M).toModuleIso (n + 1)

private theorem fin_algebra_pd (k R : Type) [Field k] [Ring R] [Algebra k R] [Module.Finite k R]
    (n : ℕ) (hs : ∀ S : ModuleCat.{0} R, IsSimpleModule R S → HasProjectiveDimensionLE S n)
    (M : ModuleCat.{0} R) : HasProjectiveDimensionLE M n := by
  apply HasProjectiveDimensionLT.mk
  intro a ha N e
  have hN : HasInjectiveDimensionLE N n := ModuleCat.hasInjectiveDimensionLE_of_quotients N n (by
    intro I
    let Q := ModuleCat.of R (R ⧸ I)
    have : IsArtinian R Q := isArtinian_of_tower k (by
      change IsArtinian k (R ⧸ I)
      let e : R →ₗ[k] R ⧸ I := I.mkQ.restrictScalars k
      have := Module.Finite.of_surjective e I.mkQ_surjective
      infer_instance)
    have : IsNoetherian R Q := isNoetherian_of_tower k (by
      change IsNoetherian k (R ⧸ I)
      let e : R →ₗ[k] R ⧸ I := I.mkQ.restrictScalars k
      have := Module.Finite.of_surjective e I.mkQ_surjective
      infer_instance)
    have := finite_length_pd n hs Q
    have := hasProjectiveDimensionLT_of_iso (Shrink.linearEquiv R (R ⧸ I)).symm.toModuleIso (n + 1)
    exact HasProjectiveDimensionLT.subsingleton _ (n + 1) _ le_rfl N)
  exact e.eq_zero_of_hasInjectiveDimensionLT (n + 1) ha

private theorem relativeSimple_classification [Linear k C] (A : FiniteAdditiveClass k C)
    (M : ModuleCat.{0} (End A.generator)ᵐᵒᵖ) [IsSimpleModule (End A.generator)ᵐᵒᵖ M] :
    ∃ i : A.Index, Nonempty (relativeSimple A.generator (A.indecomposable i) ≅ M) := by
  classical
  let R := (End A.generator)ᵐᵒᵖ
  let H := projectivize A.generator
  letI := A.finite
  letI := Fintype.ofFinite A.Index
  let ι (i : A.Index) := Sigma.ι A.indecomposable i
  let p (i : A.Index) : A.generator ⟶ A.indecomposable i := Sigma.desc (fun j =>
    if e : j = i then eqToHom (congrArg A.indecomposable e) else 0)
  have hp (i : A.Index) : ι i ≫ p i = 𝟙 _ := by simp [ι, p]
  have hsum : ∑ i, p i ≫ ι i = 𝟙 A.generator := by
    apply Sigma.hom_ext
    intro i
    rw [Preadditive.comp_sum, Finset.sum_eq_single i]
    · simp only [← Category.assoc, show Sigma.ι A.indecomposable i = ι i from rfl,
        hp, Category.id_comp, Category.comp_id]
    · intro j _ hj
      simp [p, Ne.symm hj]
    · simp
  have := IsSimpleModule.nontrivial R M
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  let L : H.obj A.generator ≃ₗ[R] R := {
    toFun := fun a => MulOpposite.op (End.of a)
    invFun := fun a => a.unop.asHom
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let q : H.obj A.generator →ₗ[R] M := (LinearMap.toSpanSingleton R M x).comp L.toLinearMap
  have hq : q (𝟙 A.generator) = x := one_smul R x
  obtain ⟨i, hi⟩ : ∃ i : A.Index, q (p i ≫ ι i) ≠ 0 := by
    by_contra! he
    let t (i : A.Index) : H.obj A.generator := p i ≫ ι i
    let u : H.obj A.generator := 𝟙 A.generator
    have ht : (∑ i, t i) = u := hsum
    have hqt (i : A.Index) : q (t i) = 0 := he i
    exact hx (hq.symm.trans ((congrArg q ht.symm).trans (by rw [map_sum]; simp [hqt])))
  let Q := H.obj (A.indecomposable i)
  let u : Q →ₗ[R] M := q.comp (H.map (ι i)).hom
  have hu : u (p i) ≠ 0 := hi
  have hu' : Function.Surjective u := by
    intro m
    obtain ⟨r, hr⟩ := IsSimpleModule.toSpanSingleton_surjective R hu m
    refine ⟨r • (show Q from p i), ?_⟩
    rw [map_smul]
    exact hr
  let J := projectivizedRadical A.generator (A.indecomposable i)
  have hJ : J ≠ ⊤ := by
    intro hj
    have hm : (show Q from p i) ∈ J := by rw [hj]; exact Submodule.mem_top
    have hv := (mem_projectivizedRadical (p i)).mp hm
    letI := A.localEnd i
    exact (radical_local_target (p i)).mp hv ⟨ι i, hp i⟩
  have hle : u.ker ≤ J := by
    intro v hv
    by_contra hn
    have hnr := fun h => hn ((mem_projectivizedRadical (show A.generator ⟶ _ from v)).mpr h)
    letI := A.localEnd i
    obtain ⟨w, hw⟩ := not_not.mp (hnr ∘ (radical_local_target _).mpr)
    let r : R := MulOpposite.op (End.of (p i ≫ w))
    have he : r • v = p i := by
      change (p i ≫ w) ≫ (show A.generator ⟶ A.indecomposable i from v) = p i
      rw [Category.assoc, hw, Category.comp_id]
    exact hu (by rw [← he, map_smul, LinearMap.mem_ker.mp hv, smul_zero])
  have hcoat : IsCoatom u.ker := isSimpleModule_iff_isCoatom.mp
    ((u.quotKerEquivOfSurjective hu').isSimpleModule_iff.mpr inferInstance)
  have he : u.ker = J := by
    by_contra hn
    exact hJ (hcoat.2 _ (lt_of_le_of_ne hle hn))
  exact ⟨i, ⟨((Submodule.quotEquivOfEq _ _ he.symm).trans
    (u.quotKerEquivOfSurjective hu')).toModuleIso⟩⟩

/-- Lemma 4.3. The global dimension of the endomorphism algebra is bounded by the radical kernels. -/
theorem lemma4_3 [Linear k C] (A : FiniteAdditiveClass k C) (R : RadicalFamily A) :
    generatorGlobalDim A.generator ≤ (⨆ i, approximationDim A.objects (kernel (R.map i))) + 2 := by
  let b : ℕ∞ := ⨆ i, approximationDim A.objects (kernel (R.map i))
  by_cases hb : b = ⊤
  · change _ ≤ b + 2
    simp [hb]
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hb
  change _ ≤ b + 2
  rw [← hd, show (d : ℕ∞) + 2 = ((d + 2 : ℕ) : ℕ∞) by norm_cast]
  let S := (End A.generator)ᵐᵒᵖ
  let H := projectivize A.generator
  have : Module.Finite k (A.generator ⟶ A.generator) := A.finiteHom _ _
  have : Module.Finite k (End A.generator) := Module.Finite.equiv End.linearEquiv.symm
  have : Module.Finite k S := Module.Finite.equiv (MulOpposite.opLinearEquiv k)
  apply (ordinaryGlobalDim_le_iff (d + 2)).mpr
  apply fin_algebra_pd k S (d + 2)
  intro M hM
  letI := hM
  obtain ⟨i, ⟨e⟩⟩ := relativeSimple_classification A M
  let f := H.map (R.map i)
  have h₀ : HasProjectiveDimensionLE (H.obj (kernel (R.map i))) d :=
    (proposition2_18_dimension A.generator _ (A.finiteHom A.generator) d).mp
      ((le_iSup (fun i => approximationDim A.objects (kernel (R.map i))) i).trans_eq hd.symm)
  have h₁ : HasProjectiveDimensionLE (kernel f) d :=
    hasProjectiveDimensionLT_of_iso (PreservesKernel.iso H (R.map i)) (d + 1)
  have hU := ((proposition2_18_projective A.generator).1 _ (R.minimal i).1.1).1
  have hV := ((proposition2_18_projective A.generator).1 _ (R.minimal i).1.2.1).1
  have h₂ := ((image_short_exact f).1.hasProjectiveDimensionLT_X₃_iff d hU).mpr h₁
  have h₃ := ((image_short_exact f).2.hasProjectiveDimensionLT_X₃_iff (d + 1) hV).mpr h₂
  have hRange := (lemma4_2 A.generator (R.minimal i).1.1 (R.minimal i).1.2.1 (R.map i)).mp
    (R.minimal i).1
  let e' := ModuleCat.cokernelIsoRangeQuotient f ≪≫
    (Submodule.quotEquivOfEq _ _ hRange).toModuleIso
  exact hasProjectiveDimensionLT_of_iso (e' ≪≫ e) (d + 2 + 1)

/-- Proposition 4.4, first part. The two global dimensions differ by at most two. -/
theorem proposition4_4_bounds [Linear k C] (A : FiniteAdditiveClass k C) :
    approximationGlobalDim A.objects ≤ generatorGlobalDim A.generator ∧
      generatorGlobalDim A.generator ≤ approximationGlobalDim A.objects + 2 := by
  classical
  have h (i : A.Index) := exists_minimal_radical_approximation A.generator (A.indecomposable i)
    A.finiteHom (addGenerator_indecomposable A i)
  choose X f hf using h
  let R : RadicalFamily A := ⟨X, f, hf⟩
  exact ⟨generatorDim_lower A, (lemma4_3 A R).trans (add_le_add
    (iSup_le fun i => le_iSup (approximationDim A.objects) (kernel (R.map i))) le_rfl)⟩

/-- Proposition 4.4, second part.

**Gap (error).** The unqualified equality fails at dimension zero.

**Change.** Equates a bound of `d` on the relative dimension with a bound of `d + 2` on the generator dimension. -/
theorem proposition4_4 [Linear k C] [EnoughInjectives C]
    (A : FiniteAdditiveClass k C) (hA : containsInjectives A.objects) (d : ℕ) :
    approximationGlobalDim A.objects ≤ d ↔ generatorGlobalDim A.generator ≤ (d : ℕ∞) + 2 := by
  constructor
  · intro h
    exact (proposition4_4_bounds A).2.trans (add_le_add h le_rfl)
  · intro h
    have h' : generatorGlobalDim A.generator ≤ ((d + 2 : ℕ) : ℕ∞) := by
      exact_mod_cast h
    have hall : ∀ T : ModuleCat.{0} (End A.generator)ᵐᵒᵖ, HasProjectiveDimensionLE T (d + 2) :=
      (ordinaryGlobalDim_le_iff (d + 2)).mp h'
    apply iSup_le
    intro X
    let H := projectivize A.generator
    let f := Injective.ι X
    let g := Injective.ι (cokernel f)
    let c := cokernel.π f ≫ g
    let e : X ≅ kernel c :=
      (IsLimit.conePointUniqueUpToIso (Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel f))
        (kernelIsKernel (cokernel.π f))) ≪≫ (kernelCompMono (cokernel.π f) g).symm
    have h0 : Projective (H.obj (Injective.under X)) :=
      ((proposition2_18_projective A.generator).1 _ (hA _ inferInstance)).1
    have h1 : Projective (H.obj (Injective.under (cokernel f))) :=
      ((proposition2_18_projective A.generator).1 _ (hA _ inferInstance)).1
    let c' : H.obj (Injective.under X) ⟶ H.obj (Injective.under (cokernel f)) := H.map c
    have hImage : HasProjectiveDimensionLE (Limits.image c') (d + 1) :=
      ((image_short_exact c').2.hasProjectiveDimensionLT_X₃_iff (d + 1) h1).mp (hall _)
    have : HasProjectiveDimensionLE (kernel c') d :=
      ((image_short_exact c').1.hasProjectiveDimensionLT_X₃_iff d h0).mp hImage
    exact (proposition2_18_dimension A.generator X (A.finiteHom A.generator) d).mpr
      (hasProjectiveDimensionLT_of_iso (H.mapIso e ≪≫ PreservesKernel.iso H c).symm (d + 1))

/-- Proposition 4.4 counterexample. The field as its own module has global dimension zero, not two. -/
theorem proposition4_4_counterexample :
    let G := FGModuleCat.of ℚ ℚ
    generatorGlobalDim G = 0 ∧ approximationGlobalDim (AddGenerator G) = 0 := by
  let G := FGModuleCat.of ℚ ℚ
  change generatorGlobalDim G = 0 ∧ approximationGlobalDim (AddGenerator G) = 0
  have hf (X : FGModuleCat ℚ) : Module.Finite ℚ (G ⟶ X) := by
    let e : (G ⟶ X) ≃ₗ[ℚ] X := {
      toFun := fun f => f.hom.hom 1
      invFun := fun x => ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ X x)⟩
      left_inv := fun f => by
        apply FGModuleCat.hom_ext
        apply LinearMap.ext_ring
        exact one_smul _ _
      right_inv := fun _ => one_smul _ _
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    exact Module.Finite.equiv e.symm
  let e : End G ≃+* ℚ := {
    toFun := fun f => f.asHom.hom.hom 1
    invFun := fun x => End.of (FGModuleCat.ofHom (LinearMap.toSpanSingleton ℚ ℚ x))
    left_inv := fun f => by
      apply End.ext
      apply FGModuleCat.hom_ext
      apply LinearMap.ext_ring
      exact one_smul _ _
    right_inv := fun _ => one_mul _
    map_add' := fun _ _ => rfl
    map_mul' := fun f g => by
      change f.asHom.hom.hom (g.asHom.hom.hom 1) = f.asHom.hom.hom 1 * g.asHom.hom.hom 1
      have h := f.asHom.hom.hom.map_smul (g.asHom.hom.hom 1) (1 : ℚ)
      rw [show (g.asHom.hom.hom 1) • (1 : ℚ) = g.asHom.hom.hom 1 from mul_one _] at h
      exact h.trans (mul_comm _ _) }
  let S := (End G)ᵐᵒᵖ
  letI : Nontrivial S := ⟨⟨e.op.symm 0, e.op.symm 1, fun h => zero_ne_one (e.op.symm.injective h)⟩⟩
  letI : DivisionRing S := DivisionRing.ofIsUnitOrEqZero (fun a => by
    by_cases ha : a = 0
    · exact Or.inr ha
    · have h : IsUnit (e.op a) := isUnit_iff_ne_zero.mpr (fun h => ha (e.op.injective (h.trans e.op.map_zero.symm)))
      exact Or.inl ((isUnit_map_iff e.op a).mp h))
  have h (X : ModuleCat.{0} S) : HasProjectiveDimensionLE X 0 := by
    letI : Projective X := ModuleCat.projective_of_free (Module.Free.chooseBasis S X)
    infer_instance
  refine ⟨le_antisymm ((ordinaryGlobalDim_le_iff 0).mpr h) (by simp), le_antisymm ?_ (by simp)⟩
  exact iSup_le fun X => (proposition2_18_dimension G X hf 0).mpr (h _)

structure ApproximationTransfer (A : ObjectProperty D) (B : ObjectProperty C) where
  functor : D ⥤ C
  additive : functor.Additive
  exactLeft : PreservesFiniteLimits functor
  exactRight : PreservesFiniteColimits functor
  fullFaithful : functor.FullyFaithful
  objects : ∀ X, A X → B (functor.obj X)
  approximations : ∀ {X Y : D} (f : X ⟶ Y), Approximation A f → Approximation B (functor.map f)

/-- Lemma 4.7. A full faithful transfer reflects a minimal radical approximation in its image. -/
theorem lemma4_7 {A : ObjectProperty D} {B : ObjectProperty C}
    (F : ApproximationTransfer A B) {X Y : D} (hX : A X) (hY : A Y) (f : X ⟶ Y)
    (hf : MinimalRadicalApproximation B (F.functor.map f)) : MinimalRadicalApproximation A f := by
  letI := F.additive
  have hm := lemma2_16 F.functor F.fullFaithful f
  refine ⟨⟨hX, hY, hm.2.mp hf.1.2.2.1, ?_⟩, hm.1.mp hf.2⟩
  intro Z hZ g hg
  obtain ⟨u, hu⟩ := hf.1.2.2.2 _ (F.objects _ hZ) (F.functor.map g)
    ((lemma2_16 F.functor F.fullFaithful g).2.mpr hg)
  obtain ⟨v, rfl⟩ := F.fullFaithful.map_surjective u
  exact ⟨v, F.fullFaithful.map_injective (by simpa only [Functor.map_comp] using hu)⟩

private theorem minimal_retract_at_stage {E : Type*} [Category E] [Abelian E]
    {A : ObjectProperty E} {X Y : E} (R : ApproximationResolution A X)
    (S : ApproximationResolution A Y) (hR : ∀ i, RightMinimal (R.map i))
    (h : Retract X Y) (j : ℕ) : Nonempty (Retract (R.term j) (S.term j)) := by
  have step (j : ℕ) (r : Retract (R.syzygy j) (S.syzygy j)) :
      Nonempty (Retract (R.term j) (S.term j)) ∧
        Nonempty (Retract (R.syzygy (j + 1)) (S.syzygy (j + 1))) := by
    obtain ⟨i, hi⟩ := (S.approximation j).2 _ (R.approximation j).1 (R.map j ≫ r.i)
    obtain ⟨p, hp⟩ := (R.approximation j).2 _ (S.approximation j).1 (S.map j ≫ r.r)
    have hip : (i ≫ p) ≫ R.map j = R.map j := by
      rw [Category.assoc, hp, ← Category.assoc, hi, Category.assoc, r.retract, Category.comp_id]
    have := hR j _ hip
    let p' := p ≫ inv (i ≫ p)
    have hpi : i ≫ p' = 𝟙 _ := by simp [p', ← Category.assoc]
    have hinv : inv (i ≫ p) ≫ R.map j = R.map j := by
      rw [← cancel_epi (i ≫ p), IsIso.hom_inv_id_assoc, hip]
    have hp' : R.map j ≫ r.i = i ≫ S.map j := hi.symm
    have hq' : S.map j ≫ r.r = p' ≫ R.map j := by simp [p', hinv, hp]
    let u := kernel.map (R.map j) (S.map j) i r.i hp'
    let v := kernel.map (S.map j) (R.map j) p' r.r hq'
    have huv : u ≫ v = 𝟙 _ := by
      apply (cancel_mono (kernel.ι (R.map j))).mp
      simp only [u, v, Category.assoc, kernel.lift_ι, kernel.lift_ι_assoc, Category.id_comp]
      rw [hpi, Category.comp_id]
    refine ⟨⟨⟨i, p', hpi⟩⟩, ⟨⟨(R.next j).hom ≫ u ≫ (S.next j).inv,
      (S.next j).hom ≫ v ≫ (R.next j).inv, ?_⟩⟩⟩
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc u, huv, Category.id_comp, Iso.hom_inv_id]
  have hsyz (j : ℕ) : Nonempty (Retract (R.syzygy j) (S.syzygy j)) := by
    induction j with
    | zero =>
      exact ⟨⟨R.start.hom ≫ h.i ≫ S.start.inv, S.start.hom ≫ h.r ≫ R.start.inv, by simp⟩⟩
    | succ j ih => exact (step j ih.some).2
  exact (step j (hsyz j).some).1

private theorem approximationDim_iso {E : Type*} [Category E] [Abelian E]
    {A : ObjectProperty E} {X Y : E} (e : X ≅ Y) : approximationDim A X = approximationDim A Y := by
  have h {U V : E} (e' : U ≅ V) : approximationDim A V ≤ approximationDim A U := by
    apply le_iInf
    intro d
    apply le_iInf
    rintro ⟨R, hR⟩
    exact iInf_le_of_le d (iInf_le _ ⟨{ R with start := R.start ≪≫ e' }, hR⟩)
  exact le_antisymm (h e.symm) (h e)

/-- Lemma 4.8. Exact transfer of approximations preserves their dimensions. -/
theorem lemma4_8 [Linear k D] (A : FiniteAdditiveClass k D) {B : ObjectProperty C}
    (F : ApproximationTransfer A.objects B) (X : D) :
    approximationDim A.objects X = approximationDim B (F.functor.obj X) := by
  classical
  let H := F.functor
  letI : H.Additive := F.additive
  letI : PreservesFiniteLimits H := F.exactLeft
  have hker {U V : D} (g : U ⟶ V) : H.obj (kernel g) ≅ kernel (H.map g) :=
    PreservesKernel.iso H g
  have h (Y : D) := corollary2_19 A.generator Y A.finiteHom
  choose T f hf using h
  let Y : ℕ → D := Nat.rec X (fun _ Z => kernel (f Z))
  let R : ApproximationResolution A.objects X :=
    ⟨fun j => T (Y j), Y, Iso.refl _, fun j => f (Y j), fun _ => Iso.refl _,
      fun j => (hf (Y j)).1⟩
  let S : ApproximationResolution B (H.obj X) :=
    ⟨fun j => H.obj (R.term j), fun j => H.obj (R.syzygy j), H.mapIso R.start,
      fun j => H.map (R.map j), fun j => H.mapIso (R.next j) ≪≫ hker (R.map j),
      fun j => F.approximations _ (R.approximation j)⟩
  have hS (j : ℕ) : RightMinimal (S.map j) :=
    (lemma2_16 H F.fullFaithful (R.map j)).1.mpr (hf (Y j)).2
  apply le_antisymm
  · apply le_iInf
    intro d
    apply le_iInf
    rintro ⟨U, hU⟩
    refine iInf_le_of_le d (iInf_le _ ⟨R, fun j hj => ?_⟩)
    obtain ⟨r⟩ := minimal_retract_at_stage S U hS (Iso.refl _).retract j
    have hz : IsZero (S.term j) := (IsZero.iff_id_eq_zero _).mpr (by
      rw [← r.retract, (hU j hj).eq_of_tgt r.i 0, Limits.zero_comp])
    apply (IsZero.iff_id_eq_zero _).mpr
    apply F.fullFaithful.map_injective
    change H.map (𝟙 (R.term j)) = H.map 0
    rw [H.map_id, H.map_zero]
    exact (IsZero.iff_id_eq_zero _).mp hz
  · apply le_iInf
    intro d
    apply le_iInf
    rintro ⟨U, hU⟩
    let V : ApproximationResolution B (H.obj X) :=
      ⟨fun j => H.obj (U.term j), fun j => H.obj (U.syzygy j), H.mapIso U.start,
        fun j => H.map (U.map j), fun j => H.mapIso (U.next j) ≪≫ hker (U.map j),
        fun j => F.approximations _ (U.approximation j)⟩
    exact iInf_le_of_le d (iInf_le _ ⟨V, fun j hj => H.map_isZero (hU j hj)⟩)

private theorem transfer_kernel_bound [Linear k D] [Linear k C]
    (A : FiniteAdditiveClass k D) (B : FiniteAdditiveClass k C) {U V : C} (r : U ⟶ V)
    (F : ApproximationTransfer A.objects B.objects) {X Y : D}
    (eX : F.functor.obj X ≅ U) (eY : F.functor.obj Y ≅ V) :
    approximationDim B.objects (kernel r) ≤ approximationGlobalDim A.objects := by
  let H := F.functor
  letI : H.Additive := F.additive
  letI : PreservesFiniteLimits H := F.exactLeft
  obtain ⟨f, hf⟩ := F.fullFaithful.map_surjective (eX.hom ≫ r ≫ eY.inv)
  let e := PreservesKernel.iso H f ≪≫ kernel.mapIso (H.map f) r eX eY (by simp [H, hf])
  rw [← approximationDim_iso e, ← lemma4_8 A F]
  exact le_iSup (approximationDim A.objects) (kernel f)

private theorem transfer_generator_bound [Linear k D] [Linear k C]
    (A : FiniteAdditiveClass k D) (B : FiniteAdditiveClass k C) (R : RadicalFamily B)
    {I : Type} (F : I → ApproximationTransfer A.objects B.objects)
    (hcover : ∀ i, ∃ (j : I) (X Y : D), A.objects X ∧ A.objects Y ∧
      Nonempty ((F j).functor.obj X ≅ R.source i) ∧
      Nonempty ((F j).functor.obj Y ≅ B.indecomposable i)) :
    generatorGlobalDim B.generator ≤ approximationGlobalDim A.objects + 2 := by
  refine (lemma4_3 B R).trans (add_le_add (iSup_le fun i => ?_) le_rfl)
  obtain ⟨j, X, Y, _, _, ⟨eX⟩, ⟨eY⟩⟩ := hcover i
  exact transfer_kernel_bound A B (R.map i) (F j) eX eY

/-- Proposition 4.6. Each target radical map has source and target in one common essential image. -/
theorem proposition4_6 [Linear k D] [Linear k C]
    (A : FiniteAdditiveClass k D) (B : FiniteAdditiveClass k C) (R : RadicalFamily B)
    {I : Type} [Finite I] (F : I → ApproximationTransfer A.objects B.objects)
    (hcover : ∀ i, ∃ (j : I) (X Y : D), A.objects X ∧ A.objects Y ∧
      Nonempty ((F j).functor.obj X ≅ R.source i) ∧
      Nonempty ((F j).functor.obj Y ≅ B.indecomposable i)) :
    approximationGlobalDim B.objects ≤ approximationGlobalDim A.objects + 2 := by
  exact (generatorDim_lower B).trans (transfer_generator_bound A B R F hcover)

/-- Proposition 4.6, injective case. Injectives on the target side suffice for equality. -/
theorem proposition4_6_injective [Linear k D] [Linear k C] [EnoughInjectives C]
    (A : FiniteAdditiveClass k D) (B : FiniteAdditiveClass k C) (R : RadicalFamily B)
    {I : Type} [Finite I] [Nonempty I] (F : I → ApproximationTransfer A.objects B.objects)
    (hcover : ∀ i, ∃ (j : I) (X Y : D), A.objects X ∧ A.objects Y ∧
      Nonempty ((F j).functor.obj X ≅ R.source i) ∧
      Nonempty ((F j).functor.obj Y ≅ B.indecomposable i))
    (hB : containsInjectives B.objects) : approximationGlobalDim B.objects = approximationGlobalDim A.objects := by
  apply le_antisymm
  · apply enat_le_of_nat_bounds
    intro d hd
    exact (proposition4_4 B hB d).mpr ((transfer_generator_bound A B R F hcover).trans
      (add_le_add hd le_rfl))
  · let j : I := Classical.choice inferInstance
    apply iSup_le
    intro X
    rw [lemma4_8 A (F j)]
    exact le_iSup (approximationDim B.objects) _

end P2506_01828

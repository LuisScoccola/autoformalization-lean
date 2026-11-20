import P2506_01828.Radical

open CategoryTheory CategoryTheory.Limits
open scoped Classical ENat

noncomputable section

namespace P2506_01828

variable {C : Type*} [Category.{0} C] [Abelian C]

def AddGenerator (G X : C) : Prop :=
  ∃ (m : ℕ) (i : X ⟶ ∐ (fun _ : Fin m => G)) (p : (∐ fun _ : Fin m => G) ⟶ X), i ≫ p = 𝟙 X

def Approximation (A : ObjectProperty C) {X Y : C} (f : X ⟶ Y) : Prop :=
  A X ∧ ∀ Z, A Z → ∀ g : Z ⟶ Y, ∃ h : Z ⟶ X, h ≫ f = g

structure ApproximationResolution (A : ObjectProperty C) (X : C) where
  term : ℕ → C
  syzygy : ℕ → C
  start : syzygy 0 ≅ X
  map : ∀ j, term j ⟶ syzygy j
  next : ∀ j, syzygy (j + 1) ≅ kernel (map j)
  approximation : ∀ j, Approximation A (map j)

def ApproximationResolution.LengthLE {A : ObjectProperty C} {X : C}
    (R : ApproximationResolution A X) (d : ℕ) : Prop := ∀ j, d < j → IsZero (R.term j)

def approximationDim (A : ObjectProperty C) (X : C) : ℕ∞ :=
  ⨅ (d : ℕ) (_ : ∃ R : ApproximationResolution A X, R.LengthLE d), (d : ℕ∞)

def approximationGlobalDim (A : ObjectProperty C) : ℕ∞ := ⨆ X, approximationDim A X

def ordinaryGlobalDim (D : Type*) [Category D] [Abelian D] : ℕ∞ :=
  ⨅ (d : ℕ) (_ : ∀ X : D, HasProjectiveDimensionLE X d), (d : ℕ∞)

abbrev projectivize (G : C) : C ⥤ ModuleCat.{0} (End G)ᵐᵒᵖ := preadditiveCoyonedaObj G

abbrev generatorGlobalDim (G : C) : ℕ∞ := ordinaryGlobalDim (ModuleCat.{0} (End G)ᵐᵒᵖ)

def projectivizedRadical (G Y : C) : Submodule (End G)ᵐᵒᵖ ((projectivize G).obj Y) :=
  Submodule.span (End G)ᵐᵒᵖ {f | InRadical (show G ⟶ Y from f)}

abbrev relativeSimple (G Y : C) : ModuleCat.{0} (End G)ᵐᵒᵖ :=
  ModuleCat.of (End G)ᵐᵒᵖ (((projectivize G).obj Y) ⧸ projectivizedRadical G Y)

private theorem radical_precomp {X Y Z : C} (a : X ⟶ Y) {b : Y ⟶ Z} (hb : InRadical b) :
    InRadical (a ≫ b) := by
  intro c
  let d := b ≫ c
  have : IsIso (𝟙 Y - d ≫ a) := by simpa only [d, Category.assoc] using hb (c ≫ a)
  let u := inv (𝟙 Y - d ≫ a)
  have h₁ : u - d ≫ a ≫ u = 𝟙 Y := by
    simpa only [Preadditive.sub_comp, Category.id_comp, Category.assoc, u] using
      IsIso.hom_inv_id (𝟙 Y - d ≫ a)
  have h₂ : u - u ≫ d ≫ a = 𝟙 Y := by
    simpa only [Preadditive.comp_sub, Category.comp_id, u] using
      IsIso.inv_hom_id (𝟙 Y - d ≫ a)
  rw [Category.assoc]
  have h₃ := congrArg (fun v : Y ⟶ Y => a ≫ v ≫ d) h₁
  have h₄ := congrArg (fun v : Y ⟶ Y => a ≫ v ≫ d) h₂
  simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc, Category.id_comp] at h₃ h₄
  change IsIso (𝟙 X - a ≫ d)
  refine ⟨𝟙 X + a ≫ u ≫ d, ?_, ?_⟩
  · simp only [Preadditive.sub_comp, Preadditive.comp_add, Category.assoc, Category.id_comp,
      Category.comp_id]
    have h : a ≫ d ≫ a ≫ u ≫ d = a ≫ u ≫ d - a ≫ d := by
      calc
        _ = (a ≫ u ≫ d) - ((a ≫ u ≫ d) - (a ≫ d ≫ a ≫ u ≫ d)) := by abel
        _ = _ := congrArg ((a ≫ u ≫ d) - ·) h₃
    rw [h]
    abel
  · simp only [Preadditive.comp_sub, Preadditive.add_comp, Category.assoc, Category.id_comp,
      Category.comp_id]
    have h : a ≫ u ≫ d ≫ a ≫ d = a ≫ u ≫ d - a ≫ d := by
      calc
        _ = (a ≫ u ≫ d) - ((a ≫ u ≫ d) - (a ≫ u ≫ d ≫ a ≫ d)) := by abel
        _ = _ := congrArg ((a ≫ u ≫ d) - ·) h₄
    rw [h]
    abel

private theorem radical_zero (X Y : C) : InRadical (0 : X ⟶ Y) := fun _ => by
  rw [Limits.zero_comp, sub_zero]
  infer_instance

private theorem radical_add {X Y : C} {f g : X ⟶ Y} (hf : InRadical f) (hg : InRadical g) :
    InRadical (f + g) := by
  intro u
  let p := 𝟙 X - f ≫ u
  have : IsIso p := hf u
  have : IsIso (𝟙 X - inv p ≫ g ≫ u) := by
    simpa only [Category.assoc] using radical_precomp (inv p) hg u
  have fac : p ≫ (𝟙 X - inv p ≫ g ≫ u) = 𝟙 X - (f + g) ≫ u := by
    rw [Preadditive.comp_sub, Category.comp_id, IsIso.hom_inv_id_assoc, Preadditive.add_comp]
    change (𝟙 X - f ≫ u) - g ≫ u = 𝟙 X - (f ≫ u + g ≫ u)
    abel
  rw [← fac]
  infer_instance

/-- Definition 2.20. The projectivized radical is precisely the set of radical maps out of the generator. -/
theorem mem_projectivizedRadical {G Y : C} (f : G ⟶ Y) :
    (show (projectivize G).obj Y from f) ∈ projectivizedRadical G Y ↔ InRadical f := by
  let R : Submodule (End G)ᵐᵒᵖ ((projectivize G).obj Y) := {
    carrier := {f | InRadical (show G ⟶ Y from f)}
    zero_mem' := radical_zero G Y
    add_mem' := radical_add
    smul_mem' := fun r _ hf => radical_precomp r.unop.asHom hf }
  have hR : projectivizedRadical G Y ≤ R := Submodule.span_le.mpr (fun _ hx => hx)
  exact ⟨fun hf => hR hf, fun hf => Submodule.subset_span hf⟩

private theorem addGenerator_self (G : C) : AddGenerator G G := by
  let D : Fin 1 → C := fun _ => G
  exact ⟨1, Sigma.ι D 0, Sigma.desc (fun _ => 𝟙 G), Sigma.ι_comp_desc _ _⟩

private theorem addGenerator_of_retract {G X Y : C} (i : X ⟶ Y) (p : Y ⟶ X)
    (hip : i ≫ p = 𝟙 X) (hY : AddGenerator G Y) : AddGenerator G X := by
  obtain ⟨n, j, q, hjq⟩ := hY
  exact ⟨n, i ≫ j, q ≫ p, by simp [← Category.assoc, Category.assoc i, hjq, hip]⟩

private theorem projectivize_from_self {G Y : C}
    (q : (projectivize G).obj G ⟶ (projectivize G).obj Y) :
    (projectivize G).map (show G ⟶ Y from q (𝟙 G)) = q := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let r : (End G)ᵐᵒᵖ := MulOpposite.op (End.of x)
  have hx : r • (show (projectivize G).obj G from 𝟙 G) = x := Category.comp_id _
  change (x ≫ (show G ⟶ Y from q (𝟙 G))) = q x
  calc
    _ = r • q (𝟙 G) := rfl
    _ = q (r • (show (projectivize G).obj G from 𝟙 G)) := (map_smul q.hom _ _).symm
    _ = _ := congrArg q hx

private theorem projectivize_copower_hom (G Y : C) (n : ℕ) :
    Function.Bijective (fun f : (∐ fun _ : Fin n => G) ⟶ Y => (projectivize G).map f) := by
  let D : Fin n → C := fun _ => G
  let H := projectivize G
  constructor
  · intro f g h
    apply Sigma.hom_ext
    intro j
    exact congrArg (fun m : H.obj (∐ D) ⟶ H.obj Y => (show G ⟶ Y from m (Sigma.ι D j))) h
  · intro q
    let z (j : Fin n) : H.obj G ⟶ H.obj Y := H.map (Sigma.ι D j) ≫ q
    let a (j : Fin n) : G ⟶ Y := z j (𝟙 G)
    have : H.Additive := additive_coyonedaObj G
    have hpres : PreservesFiniteCoproducts H := Functor.preservesFiniteCoproductsOfAdditive H
    have : PreservesColimitsOfShape (Discrete (Fin n)) H := hpres.preserves _
    have : PreservesColimit (Discrete.functor D) H := inferInstance
    have : IsIso (sigmaComparison H D) := by
      rw [← PreservesCoproduct.inv_hom]
      infer_instance
    have : Epi (sigmaComparison H D) := epi_of_epi_fac (IsIso.inv_hom_id (sigmaComparison H D))
    refine ⟨Sigma.desc a, ?_⟩
    apply (cancel_epi (sigmaComparison H D)).mp
    apply Sigma.hom_ext
    intro j
    simp only [ι_comp_sigmaComparison_assoc]
    change H.map (Sigma.ι D j) ≫ H.map (Sigma.desc a) = z j
    calc
      _ = H.map (Sigma.ι D j ≫ Sigma.desc a) := (H.map_comp _ _).symm
      _ = H.map (a j) := congrArg (fun g : G ⟶ Y => H.map g) (Sigma.ι_comp_desc a j)
      _ = _ := projectivize_from_self (z j)

/-- Proposition 2.18(2), citing ARS95, Chapter II, Proposition 2.1. The source is in the additive closure. -/
theorem proposition2_18_hom (G X Y : C) (hX : AddGenerator G X) :
    Function.Bijective (fun f : X ⟶ Y => (projectivize G).map f) := by
  obtain ⟨n, i, p, hip⟩ := hX
  let H := projectivize G
  have he : H.map i ≫ H.map p = 𝟙 (H.obj X) := by rw [← H.map_comp, hip, H.map_id]
  constructor
  · intro f g h
    change H.map f = H.map g at h
    have eq : p ≫ f = p ≫ g := (projectivize_copower_hom G Y n).1 (by
      change H.map (p ≫ f) = H.map (p ≫ g)
      rw [H.map_comp, H.map_comp, h])
    simpa only [← Category.assoc, hip, Category.id_comp] using congrArg (fun k => i ≫ k) eq
  · intro f
    obtain ⟨g, hg⟩ := (projectivize_copower_hom G Y n).2 (H.map p ≫ f)
    change H.map g = H.map p ≫ f at hg
    refine ⟨i ≫ g, ?_⟩
    change H.map (i ≫ g) = f
    rw [H.map_comp, hg, ← Category.assoc, he, Category.id_comp]

private theorem projectivize_copower (G : C) (n : ℕ) :
    Nonempty ((projectivize G).obj (∐ fun _ : Fin n => G) ≅ ModuleCat.of _ (Fin n → (End G)ᵐᵒᵖ)) := by
  let H := projectivize G
  let L : H.obj G ≃ₗ[(End G)ᵐᵒᵖ] (End G)ᵐᵒᵖ := {
    toFun := fun a => MulOpposite.op (End.of a)
    invFun := fun a => a.unop.asHom
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let D : Fin n → C := fun _ => G
  let M : Fin n → ModuleCat (End G)ᵐᵒᵖ := fun _ => H.obj G
  have : H.Additive := additive_coyonedaObj G
  have hpres : PreservesFiniteCoproducts H := Functor.preservesFiniteCoproductsOfAdditive H
  have : PreservesColimitsOfShape (Discrete (Fin n)) H := hpres.preserves _
  have : PreservesColimit (Discrete.functor D) H := inferInstance
  exact ⟨PreservesCoproduct.iso H D ≪≫ (biproduct.isoCoproduct M).symm ≪≫
    ModuleCat.biproductIsoPi M ≪≫ (LinearEquiv.piCongrRight fun _ : Fin n => L).toModuleIso⟩

/-- Proposition 2.18(3). The projective modules of finite type are exactly the projectivized summands. -/
theorem proposition2_18_projective (G : C) :
    (∀ X, AddGenerator G X → Projective ((projectivize G).obj X) ∧
      Module.Finite (End G)ᵐᵒᵖ ((projectivize G).obj X)) ∧
    (∀ (Q : ModuleCat.{0} (End G)ᵐᵒᵖ), Projective Q → Module.Finite (End G)ᵐᵒᵖ Q →
      ∃ X, AddGenerator G X ∧ Nonempty ((projectivize G).obj X ≅ Q)) := by
  let H := projectivize G
  constructor
  · rintro X ⟨n, i, p, hip⟩
    obtain ⟨e⟩ := projectivize_copower G n
    have hP : Projective (H.obj (∐ fun _ : Fin n => G)) :=
      Projective.of_iso e.symm (ModuleCat.projective_of_free (Pi.basisFun (End G)ᵐᵒᵖ (Fin n)))
    have hF : Module.Finite (End G)ᵐᵒᵖ (H.obj (∐ fun _ : Fin n => G)) :=
      Module.Finite.equiv e.symm.toLinearEquiv
    have hr : H.map i ≫ H.map p = 𝟙 (H.obj X) := by rw [← H.map_comp, hip, H.map_id]
    exact ⟨(show Retract (H.obj X) _ from ⟨_, _, hr⟩).projective,
      Module.Finite.of_surjective (H.map p).hom ((ModuleCat.epi_iff_surjective _).mp
        (epi_of_epi_fac hr))⟩
  · intro Q hQ hfin
    obtain ⟨n, q, hq⟩ := Module.Finite.exists_fin' (End G)ᵐᵒᵖ Q
    let U : C := ∐ fun _ : Fin n => G
    obtain ⟨e⟩ := projectivize_copower G n
    let s : H.obj U ⟶ Q := e.hom ≫ ModuleCat.ofHom q
    have : Epi (ModuleCat.ofHom q) := (ModuleCat.epi_iff_surjective _).mpr hq
    have : Epi s := by dsimp only [s]; infer_instance
    obtain ⟨t, ht⟩ := Projective.factors (𝟙 Q) s
    have hU : AddGenerator G U := ⟨n, 𝟙 U, 𝟙 U, Category.id_comp _⟩
    obtain ⟨a, ha⟩ := (proposition2_18_hom G U U hU).2 (s ≫ t)
    change H.map a = s ≫ t at ha
    have haa : a ≫ a = a := (proposition2_18_hom G U U hU).1 (by
      change H.map (a ≫ a) = H.map a
      rw [H.map_comp, ha]
      simp [← Category.assoc, Category.assoc s, ht])
    obtain ⟨X, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split U a haa
    have hm : H.map p ≫ H.map i = s ≫ t := by rw [← H.map_comp, hpi, ha]
    have hn : H.map i ≫ H.map p = 𝟙 (H.obj X) := by rw [← H.map_comp, hip, H.map_id]
    refine ⟨X, addGenerator_of_retract i p hip hU, ⟨⟨H.map i ≫ s, t ≫ H.map p, ?_, ?_⟩⟩⟩
    · calc
        _ = H.map i ≫ (s ≫ t) ≫ H.map p := by simp only [Category.assoc]
        _ = _ := by
          change _ = 𝟙 (H.obj X)
          rw [← hm]
          simp only [← Category.assoc, hn, Category.id_comp]
    · calc
        _ = t ≫ (H.map p ≫ H.map i) ≫ s := by simp only [Category.assoc]
        _ = _ := by rw [hm]; simp [← Category.assoc, ht]

/-- Proposition 2.18(4). An approximation becomes an epimorphism under projectivization. -/
theorem proposition2_18_approximation (G : C) {X Y : C} (hX : AddGenerator G X) (f : X ⟶ Y) :
    Approximation (AddGenerator G) f ↔ Epi ((projectivize G).map f) := by
  rw [ModuleCat.epi_iff_surjective]
  constructor
  · intro hf g
    exact hf.2 G (addGenerator_self G) g
  · intro hf
    refine ⟨hX, ?_⟩
    intro Z hZ g
    obtain ⟨n, i, p, hip⟩ := hZ
    let D : Fin n → C := fun _ => G
    have h : ∀ j : Fin n, ∃ q : G ⟶ X, q ≫ f = Sigma.ι D j ≫ p ≫ g :=
      fun j => hf (show (projectivize G).obj Y from Sigma.ι D j ≫ p ≫ g)
    choose q hq using h
    have hdesc : Sigma.desc q ≫ f = p ≫ g := by
      apply Sigma.hom_ext
      intro j
      simpa using hq j
    exact ⟨i ≫ Sigma.desc q, by rw [Category.assoc, hdesc, ← Category.assoc, hip, Category.id_comp]⟩

open scoped ZeroObject in
private theorem addGenerator_zero (G : C) : AddGenerator G (0 : C) := ⟨0, 0, 0, by simp⟩

private theorem projectivize_tower {k : Type} [Field k] [Linear k C] (G X : C) :
    IsScalarTower k (End G)ᵐᵒᵖ (G ⟶ X) := by
  constructor
  intro r a f
  change (r • a.unop).asHom ≫ f = r • (a.unop.asHom ≫ f)
  rw [End.smul_asHom, Linear.smul_comp]

private theorem projectivize_finite {k : Type} [Field k] [Linear k C] (G X : C)
    (h : Module.Finite k (G ⟶ X)) : Module.Finite (End G)ᵐᵒᵖ ((projectivize G).obj X) := by
  have := projectivize_tower (k := k) G X
  exact Module.Finite.of_restrictScalars_finite k (End G)ᵐᵒᵖ (G ⟶ X)

private theorem projectivize_free_epi (G : C) (Q : ModuleCat (End G)ᵐᵒᵖ)
    (h : Module.Finite (End G)ᵐᵒᵖ Q) :
    ∃ X, AddGenerator G X ∧ ∃ f : (projectivize G).obj X ⟶ Q, Epi f := by
  obtain ⟨n, q, hq⟩ := Module.Finite.exists_fin' (End G)ᵐᵒᵖ Q
  let U : C := ∐ fun _ : Fin n => G
  obtain ⟨e⟩ := projectivize_copower G n
  have : Epi (ModuleCat.ofHom q) := (ModuleCat.epi_iff_surjective _).mpr hq
  exact ⟨U, ⟨n, 𝟙 U, 𝟙 U, Category.id_comp _⟩, e.hom ≫ ModuleCat.ofHom q, epi_comp _ _⟩

private theorem projectivize_exact (G : C) {X Y : C} (f : X ⟶ Y)
    (h : Epi ((projectivize G).map f)) :
    (ShortComplex.mk (kernel.ι ((projectivize G).map f)) ((projectivize G).map f)
      (kernel.condition _)).ShortExact := by
  apply ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel ((projectivize G).map f)) _ h
  change Mono (kernel.ι ((projectivize G).map f))
  infer_instance

private theorem prependResolution {G X Y : C} (f : X ⟶ Y)
    (hf : Approximation (AddGenerator G) f) (d : ℕ)
    (R : ApproximationResolution (AddGenerator G) (kernel f))
    (hR : ∀ j, d < j + 1 → IsZero (R.term j)) :
    ∃ S : ApproximationResolution (AddGenerator G) Y, S.LengthLE d := by
  let S : ApproximationResolution (AddGenerator G) Y := {
    term := fun | 0 => X | j + 1 => R.term j
    syzygy := fun | 0 => Y | j + 1 => R.syzygy j
    start := Iso.refl Y
    map := fun | 0 => f | j + 1 => R.map j
    next := fun | 0 => R.start | j + 1 => R.next j
    approximation := fun | 0 => hf | j + 1 => R.approximation j }
  refine ⟨S, ?_⟩
  intro j hj
  cases j with
  | zero => omega
  | succ j => exact hR j hj

private theorem projectiveDimension_of_resolution (G : C) (d : ℕ) {Y : C}
    (R : ApproximationResolution (AddGenerator G) Y) (hR : R.LengthLE d) :
    HasProjectiveDimensionLE ((projectivize G).obj Y) d := by
  let H := projectivize G
  induction d generalizing Y with
  | zero =>
    have he := (proposition2_18_approximation G (R.approximation 0).1 (R.map 0)).mp (R.approximation 0)
    have hz : IsZero (H.obj (R.syzygy 1)) := by
      have : Epi (H.map (R.map 1)) :=
        (proposition2_18_approximation G (R.approximation 1).1 (R.map 1)).mp (R.approximation 1)
      exact IsZero.of_epi_eq_zero (H.map (R.map 1)) ((H.map_isZero (hR 1 (by omega))).eq_of_src _ _)
    let S := projectivize_exact G (R.map 0) he
    have hp := (proposition2_18_projective G).1 _ (R.approximation 0).1 |>.1
    have : HasProjectiveDimensionLT (H.obj (R.syzygy 0)) 1 :=
      S.hasProjectiveDimensionLT_X₃ 0
        ((hz.of_iso (H.mapIso (R.next 0) ≪≫ PreservesKernel.iso H (R.map 0)).symm).hasProjectiveDimensionLT_zero)
        ((projective_iff_hasProjectiveDimensionLE_zero (H.obj (R.term 0))).mp hp)
    exact hasProjectiveDimensionLT_of_iso (H.mapIso R.start) 1
  | succ d ih =>
    have he := (proposition2_18_approximation G (R.approximation 0).1 (R.map 0)).mp (R.approximation 0)
    have hp := (proposition2_18_projective G).1 _ (R.approximation 0).1 |>.1
    let T : ApproximationResolution (AddGenerator G) (R.syzygy 1) := {
      term := fun j => R.term (j + 1)
      syzygy := fun j => R.syzygy (j + 1)
      start := Iso.refl _
      map := fun j => R.map (j + 1)
      next := fun j => R.next (j + 1)
      approximation := fun j => R.approximation (j + 1) }
    have := ih T (fun j hj => hR (j + 1) (by omega))
    have : HasProjectiveDimensionLT (H.obj (R.syzygy 0)) (d + 2) :=
      ((projectivize_exact G (R.map 0) he).hasProjectiveDimensionLT_X₃_iff d hp).mpr
        (hasProjectiveDimensionLT_of_iso (H.mapIso (R.next 0) ≪≫ PreservesKernel.iso H (R.map 0)) (d + 1))
    exact hasProjectiveDimensionLT_of_iso (H.mapIso R.start) (d + 2)

open scoped ZeroObject in
private theorem resolution_of_projectiveDimension {k : Type} [Field k] [Linear k C]
    (G : C) (hfinite : ∀ X : C, Module.Finite k (G ⟶ X)) (d : ℕ) {Y : C}
    (hd : HasProjectiveDimensionLE ((projectivize G).obj Y) d) :
    ∃ R : ApproximationResolution (AddGenerator G) Y, R.LengthLE d := by
  let H := projectivize G
  induction d generalizing Y with
  | zero =>
    obtain ⟨X, hX, ⟨e⟩⟩ := (proposition2_18_projective G).2 (H.obj Y)
      ((projective_iff_hasProjectiveDimensionLE_zero (H.obj Y)).mpr hd) (projectivize_finite G Y (hfinite Y))
    obtain ⟨f, hf⟩ := (proposition2_18_hom G X Y hX).2 e.hom
    change H.map f = e.hom at hf
    have : IsIso (H.map f) := by rw [hf]; infer_instance
    have : Mono (H.map f) := by rw [hf]; infer_instance
    have happ := (proposition2_18_approximation G hX f).mpr
      (epi_of_epi_fac (IsIso.inv_hom_id (H.map f)))
    have hzero := (isZero_kernel_of_mono (H.map f)).of_iso (PreservesKernel.iso H f)
    have hz (Z : C) (hZ : IsZero (H.obj Z)) : Approximation (AddGenerator G) (0 : (0 : C) ⟶ Z) :=
      (proposition2_18_approximation G (addGenerator_zero G) _).mpr (hZ.epi _)
    let W := kernel f
    let R : ApproximationResolution (AddGenerator G) W := {
      term := fun _ => 0
      syzygy := fun | 0 => W | _ + 1 => 0
      start := Iso.refl _
      map := fun _ => 0
      next := fun | 0 => kernelZeroIsoSource.symm | _ + 1 => kernelZeroIsoSource.symm
      approximation := fun | 0 => hz W hzero | _ + 1 => hz 0 (H.map_isZero (isZero_zero C)) }
    exact prependResolution f happ 0 R (fun _ _ => isZero_zero C)
  | succ d ih =>
    obtain ⟨X, hX, q, hq⟩ := projectivize_free_epi G (H.obj Y) (projectivize_finite G Y (hfinite Y))
    obtain ⟨f, hf⟩ := (proposition2_18_hom G X Y hX).2 q
    change H.map f = q at hf
    have he : Epi (H.map f) := hf ▸ hq
    have hp := (proposition2_18_projective G).1 X hX |>.1
    have : HasProjectiveDimensionLT (kernel (H.map f)) (d + 1) :=
      ((projectivize_exact G f he).hasProjectiveDimensionLT_X₃_iff d hp).mp hd
    obtain ⟨R, hR⟩ := ih (hasProjectiveDimensionLT_of_iso (PreservesKernel.iso H f).symm (d + 1))
    exact prependResolution f ((proposition2_18_approximation G hX f).mpr he) (d + 1) R
      (fun j hj => hR j (by omega))

/-- Proposition 2.18(5). Relative dimension agrees with ordinary dimension after projectivization. -/
theorem proposition2_18_dimension {k : Type} [Field k] [Linear k C]
    (G Y : C) (hfinite : ∀ X : C, Module.Finite k (G ⟶ X)) (d : ℕ) :
    approximationDim (AddGenerator G) Y ≤ d ↔ HasProjectiveDimensionLE ((projectivize G).obj Y) d := by
  constructor
  · intro h
    have hlt : approximationDim (AddGenerator G) Y < ((d + 1 : ℕ) : ℕ∞) :=
      h.trans_lt (by exact_mod_cast Nat.lt_succ_self d)
    obtain ⟨j, hj⟩ := iInf_lt_iff.mp hlt
    obtain ⟨⟨R, hR⟩, hj⟩ := iInf_lt_iff.mp hj
    have hjd : j ≤ d := Nat.le_of_lt_succ (by exact_mod_cast hj)
    exact projectiveDimension_of_resolution G d R (fun i hi => hR i (hjd.trans_lt hi))
  · intro h
    unfold approximationDim
    exact iInf_le_of_le d (iInf_le _ (resolution_of_projectiveDimension G hfinite d h))

private theorem projectivize_reflectsEndIso {G X : C} (hX : AddGenerator G X) (e : X ⟶ X)
    (h : IsIso ((projectivize G).map e)) : IsIso e := by
  let H := projectivize G
  obtain ⟨i, hi⟩ := (proposition2_18_hom G X X hX).2 (inv (H.map e))
  change H.map i = inv (H.map e) at hi
  refine ⟨i, (proposition2_18_hom G X X hX).1 ?_, (proposition2_18_hom G X X hX).1 ?_⟩
  · change H.map (e ≫ i) = H.map (𝟙 X)
    rw [H.map_comp, H.map_id, hi, IsIso.hom_inv_id]
  · change H.map (i ≫ e) = H.map (𝟙 X)
    rw [H.map_comp, H.map_id, hi, IsIso.inv_hom_id]

private theorem minimal_of_projectivizedRange {k : Type} [Field k] [Linear k C]
    (G Y : C) (hfinite : ∀ X : C, Module.Finite k (G ⟶ X))
    (S : Submodule (End G)ᵐᵒᵖ ((projectivize G).obj Y)) :
    ∃ (X : C) (f : X ⟶ Y), AddGenerator G X ∧
      LinearMap.range ((projectivize G).map f).hom = S ∧ RightMinimal f := by
  let H := projectivize G
  let R := (End G)ᵐᵒᵖ
  let P (n : ℕ) := ∃ (X : C) (f : X ⟶ Y), AddGenerator G X ∧
    LinearMap.range (H.map f).hom = S ∧ Module.finrank k (G ⟶ X) = n
  have hN (Z : C) : IsNoetherian R (H.obj Z) := by
    have : IsScalarTower k R (G ⟶ Z) := projectivize_tower (k := k) G Z
    have := hfinite Z
    exact isNoetherian_of_tower k (S := R) (M := G ⟶ Z) inferInstance
  have hex : ∃ n, P n := by
    have := hN Y
    let Q := ModuleCat.of R S
    obtain ⟨X, hX, q, hq⟩ := projectivize_free_epi G Q (by change Module.Finite R S; infer_instance)
    obtain ⟨f, hf⟩ := (proposition2_18_hom G X Y hX).2 (q ≫ ModuleCat.ofHom S.subtype)
    change H.map f = q ≫ ModuleCat.ofHom S.subtype at hf
    refine ⟨_, X, f, hX, ?_, rfl⟩
    rw [hf]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (q z).property
    · intro hx
      obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective q).mp hq ⟨x, hx⟩
      exact ⟨z, congrArg Subtype.val hz⟩
  obtain ⟨X, f, hX, hf, hmin⟩ := Nat.find_spec hex
  refine ⟨X, f, hX, hf, ?_⟩
  intro e he
  by_contra hne
  have := hN X
  have : IsArtinian R (H.obj X) := by
    have : IsScalarTower k R (G ⟶ X) := projectivize_tower (k := k) G X
    have := hfinite X
    exact isArtinian_of_tower k (S := R) (M := G ⟶ X) inferInstance
  let F : Module.End R (H.obj X) := (H.map e).hom
  have hnF : ¬ Function.Surjective F := by
    intro hsur
    let iso := (LinearEquiv.ofBijective F ⟨IsNoetherian.injective_of_surjective_endomorphism F hsur,
      hsur⟩).toModuleIso
    exact hne (projectivize_reflectsEndIso hX e (show IsIso iso.hom from inferInstance))
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (LinearMap.eventually_isCompl_ker_pow_range_pow F)
  let L := LinearMap.range (F ^ (n + 1))
  let K := LinearMap.ker (F ^ (n + 1))
  let hc : IsCompl L K := (hn (n + 1) (Nat.le_succ n)).symm
  let π : H.obj X ⟶ H.obj X := ModuleCat.ofHom (L.projection K hc)
  have hπ (x : H.obj X) : π x ∈ L := Submodule.projection_apply_mem hc x
  have hfix {x : H.obj X} (hx : x ∈ L) : π x = x := Submodule.projection_apply_of_mem_left hc hx
  obtain ⟨p, hp⟩ := (proposition2_18_hom G X X hX).2 π
  change H.map p = π at hp
  have hpp : p ≫ p = p := (proposition2_18_hom G X X hX).1 (by
    change H.map (p ≫ p) = H.map p
    rw [H.map_comp, hp]
    exact ModuleCat.hom_ext (LinearMap.ext (fun x => hfix (hπ x))))
  obtain ⟨X', i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split X p hpp
  have hri' : H.map r ≫ H.map i = π := by rw [← H.map_comp, hri, hp]
  have hi (x : H.obj X') : H.map i x ∈ L := by
    rw [← show π (H.map i x) = H.map i x from by
      calc
        _ = H.map ((i ≫ r) ≫ i) x := by rw [H.map_comp, H.map_comp, Category.assoc, hri']; rfl
        _ = _ := by rw [hir, Category.id_comp]]
    exact hπ _
  have hpow (m : ℕ) (x : H.obj X) : H.map f ((F ^ m) x) = H.map f x := by
    induction m generalizing x with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ, mul_apply_eq_comp, ih]
      change ((show G ⟶ X from x) ≫ e) ≫ f = x ≫ f
      rw [Category.assoc, he]
  have hnew : LinearMap.range (H.map (i ≫ f)).hom = S := by
    rw [← hf, H.map_comp]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨H.map i z, rfl⟩
    · rintro ⟨z, rfl⟩
      let y := (F ^ (n + 1)) z
      refine ⟨H.map r y, ?_⟩
      change H.map f ((H.map r ≫ H.map i) y) = H.map f z
      rw [hri', hfix (LinearMap.mem_range_self _ z)]
      exact hpow _ z
  have hproper : ¬ Function.Surjective (H.map i) := by
    intro hsur
    apply hnF
    intro x
    obtain ⟨z, hz⟩ := hsur x
    obtain ⟨u, hu⟩ := hi z
    rw [pow_succ', mul_apply_eq_comp] at hu
    exact ⟨(F ^ n) u, hu.trans hz⟩
  let I : (G ⟶ X') →ₗ[k] (G ⟶ X) := Linear.rightComp k G i
  have hI : Function.Injective I := by
    intro a b hab
    have eq := congrArg (fun t : G ⟶ X => t ≫ r) hab
    change (a ≫ i) ≫ r = (b ≫ i) ≫ r at eq
    simpa only [Category.assoc, hir, Category.comp_id] using eq
  have hItop : LinearMap.range I ≠ ⊤ := fun hh =>
    hproper (show Function.Surjective I from LinearMap.range_eq_top.mp hh)
  have := hfinite X
  have hlt : Module.finrank k (G ⟶ X') < Nat.find hex := by
    rw [← hmin, ← LinearMap.finrank_range_of_inj hI]
    exact Submodule.finrank_lt hItop
  exact Nat.find_min hex hlt ⟨X', i ≫ f, addGenerator_of_retract i r hir hX, hnew, rfl⟩

/-- Corollary 2.19. Finite Hom spaces give a minimal approximation. -/
theorem corollary2_19 {k : Type} [Field k] [Linear k C] (G Y : C)
    (hfinite : ∀ X Z : C, Module.Finite k (X ⟶ Z)) :
    ∃ (X : C) (f : X ⟶ Y), Approximation (AddGenerator G) f ∧ RightMinimal f := by
  obtain ⟨X, f, hX, hf, hm⟩ := minimal_of_projectivizedRange G Y (hfinite G) ⊤
  exact ⟨X, f, (proposition2_18_approximation G hX f).mpr
    ((ModuleCat.epi_iff_surjective _).mpr (LinearMap.range_eq_top.mp hf)), hm⟩

/-- Corollary 2.19. A minimal approximation is a retract over the target of any approximation. -/
theorem corollary2_19_retract (G : C) {X X' Y : C} (f : X ⟶ Y) (f' : X' ⟶ Y)
    (hf : Approximation (AddGenerator G) f) (hm : RightMinimal f)
    (hf' : Approximation (AddGenerator G) f') :
    ∃ (i : X ⟶ X') (p : X' ⟶ X), i ≫ f' = f ∧ p ≫ f = f' ∧ i ≫ p = 𝟙 X := by
  obtain ⟨i, hi⟩ := hf'.2 X hf.1 f
  obtain ⟨p, hp⟩ := hf.2 X' hf'.1 f'
  have h : (i ≫ p) ≫ f = f := by simp [Category.assoc, hi, hp]
  have := hm _ h
  have hinv : inv (i ≫ p) ≫ f = f := by
    calc
      inv (i ≫ p) ≫ f = inv (i ≫ p) ≫ (i ≫ p) ≫ f := congrArg (fun g => inv (i ≫ p) ≫ g) h.symm
      _ = f := IsIso.inv_hom_id_assoc _ _
  exact ⟨i, p ≫ inv (i ≫ p), hi, by simp [hinv, hp], by simp [← Category.assoc]⟩

/-- Lemma 4.2. A radical approximation has projectivized image equal to the kernel of the simple quotient. -/
theorem lemma4_2 (G : C) {X Y : C} (hX : AddGenerator G X) (hY : AddGenerator G Y) (f : X ⟶ Y) :
    RadicalApproximation (AddGenerator G) f ↔
      LinearMap.range ((projectivize G).map f).hom = projectivizedRadical G Y := by
  let H := projectivize G
  constructor
  · intro hf
    ext g
    rw [mem_projectivizedRadical (show G ⟶ Y from g)]
    constructor
    · rintro ⟨t, rfl⟩
      exact radical_precomp (show G ⟶ X from t) hf.2.2.1
    · intro hg
      obtain ⟨t, ht⟩ := hf.2.2.2 G (addGenerator_self G) g hg
      exact ⟨t, ht⟩
  · intro hr
    have hcomp (t : G ⟶ X) : InRadical (t ≫ f) :=
      (mem_projectivizedRadical _).mp (hr ▸ ⟨t, rfl⟩)
    refine ⟨hX, hY, ?_, ?_⟩
    · obtain ⟨n, i, p, hip⟩ := hX
      let D : Fin n → C := fun _ => G
      have : HasBiproductsOfShape (Fin n) C := (Abelian.hasFiniteBiproducts (C := C)).out n
      let e := biproduct.isoCoproduct D
      have h : InRadical (∑ j : Fin n,
          biproduct.π D j ≫ (Sigma.ι D j ≫ p) ≫ f) := by
        have hsum (s : Finset (Fin n)) : InRadical (∑ j ∈ s,
            biproduct.π D j ≫ (Sigma.ι D j ≫ p) ≫ f) := by
          induction s using Finset.induction_on with
          | empty => simpa using radical_zero (⨁ D) Y
          | insert j s hj hs =>
            rw [Finset.sum_insert hj]
            exact radical_add (radical_precomp _ (hcomp (Sigma.ι D j ≫ p))) hs
        exact hsum Finset.univ
      have h' : InRadical (e.hom ≫ p ≫ f) := by
        have he (j : Fin n) : biproduct.ι D j ≫ e.hom = Sigma.ι D j := by
          simp [e, biproduct.isoCoproduct_hom]
        simpa only [← he, ← Category.assoc, ← Preadditive.sum_comp, biproduct.total,
          Category.id_comp] using h
      convert radical_precomp (i ≫ e.inv) h' using 1
      rw [Category.assoc, e.inv_hom_id_assoc, ← Category.assoc, hip, Category.id_comp]
    · intro Z hZ g hg
      obtain ⟨n, i, p, hip⟩ := hZ
      let D : Fin n → C := fun _ => G
      have h (j : Fin n) : ∃ t : G ⟶ X, t ≫ f = Sigma.ι D j ≫ p ≫ g := by
        have hmem : (show H.obj Y from Sigma.ι D j ≫ p ≫ g) ∈
            LinearMap.range (H.map f).hom := by
          rw [hr, mem_projectivizedRadical]
          exact radical_precomp _ (radical_precomp p hg)
        exact hmem
      choose q hq using h
      have hdesc : Sigma.desc q ≫ f = p ≫ g := by
        apply Sigma.hom_ext
        intro j
        simpa using hq j
      exact ⟨i ≫ Sigma.desc q, by rw [Category.assoc, hdesc, ← Category.assoc, hip,
        Category.id_comp]⟩

/-- Lemma 4.2. A minimal radical approximation exists in the finite additive closure. -/
theorem exists_minimal_radical_approximation {k : Type} [Field k] [Linear k C]
    (G Y : C) (hfinite : ∀ X Z : C, Module.Finite k (X ⟶ Z)) (hY : AddGenerator G Y) :
    ∃ (X : C) (f : X ⟶ Y), MinimalRadicalApproximation (AddGenerator G) f := by
  obtain ⟨X, f, hX, hf, hm⟩ := minimal_of_projectivizedRange G Y (hfinite G) (projectivizedRadical G Y)
  exact ⟨X, f, (lemma4_2 G hX hY f).mpr hf, hm⟩

end P2506_01828

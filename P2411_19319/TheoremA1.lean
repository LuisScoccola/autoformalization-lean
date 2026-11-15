import P2411_19319.Forests

/-!
# 2411.19319, Section 3: zero-dimensional persistent homology and Theorem A(1)

Source: arXiv:2411.19319v2, pages 3 and 11.
-/

open CategoryTheory Limits

noncomputable section

namespace P2411_19319

variable (k : Type) [Field k]

/-- Section 1.2 (p. 3). Zero-dimensional singular homology `H₀(−; k) : top ⥤ vec`. -/
def H0 : TopCat.{0} ⥤ ModuleCat.{0} k :=
  (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} k) 0).obj (ModuleCat.of k k)

/-- Section 3 (p. 11). The path-components functor `π₀ : top ⥤ set`. -/
def pi0 : TopCat.{0} ⥤ Type := TopCat.toSSet ⋙ SSet.π₀Functor


private theorem a1_disc_joined (X : Type) (a b : TopCat.discrete.obj X) (h : Joined a b) :
    a = b := by
  obtain ⟨p⟩ := h
  have h := p.continuous.isConst_of_preconnectedSpace (0 : unitInterval) 1
  exact p.source.symm.trans (h.trans p.target)

private theorem a1_pi0_equiv (Y : TopCat.{0}) (hY : ∀ a b : Y, Joined a b → a = b) :
    ∃ e : (TopCat.toSSet.obj Y).π₀ ≃ Y,
      ∀ a : Y, e (SSet.π₀.mk ((TopCat.toSSetObj₀Equiv (X := Y)).symm a)) = a := by
  refine ⟨{ toFun := SSet.π₀.lift (fun x => TopCat.toSSetObj₀Equiv x) (fun x y h => ?_)
            invFun := fun x => SSet.π₀.mk (TopCat.toSSetObj₀Equiv.symm x)
            left_inv := fun c => ?_
            right_inv := fun x => ?_ }, fun a => ?_⟩
  · obtain ⟨a, rfl⟩ := TopCat.toSSetObj₀Equiv.symm.surjective x
    obtain ⟨b, rfl⟩ := TopCat.toSSetObj₀Equiv.symm.surjective y
    have : a = b := hY a b ⟨TopCat.pathEquiv (TopCat.toSSetObjEdgeEquiv h)⟩
    subst this
    rfl
  · obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    show SSet.π₀.mk (TopCat.toSSetObj₀Equiv.symm (TopCat.toSSetObj₀Equiv x)) = SSet.π₀.mk x
    simp
  · show TopCat.toSSetObj₀Equiv (X := Y) (TopCat.toSSetObj₀Equiv.symm x) = x
    simp
  · show TopCat.toSSetObj₀Equiv (X := Y) (TopCat.toSSetObj₀Equiv.symm a) = a
    simp

private theorem a1_free_iso : Nonempty (ModuleCat.free k ≅ sigmaConst.obj (ModuleCat.of k k)) := by
  let hom : ∀ T : Type, (ModuleCat.free k).obj T ⟶ (sigmaConst.obj (ModuleCat.of k k)).obj T :=
    fun T => ModuleCat.freeDesc (↾fun t => (Sigma.ι (fun _ : T => ModuleCat.of k k) t) (1 : k))
  let inv : ∀ T : Type, (sigmaConst.obj (ModuleCat.of k k)).obj T ⟶ (ModuleCat.free k).obj T :=
    fun T => Sigma.desc (fun t => ModuleCat.ofHom (Finsupp.lsingle (R := k) t))
  have h1 : ∀ (T : Type) (x : T), hom T (ModuleCat.freeMk x) =
      (Sigma.ι (fun _ : T => ModuleCat.of k k) x) (1 : k) := by
    intro T x
    exact ModuleCat.freeDesc_apply _ _
  have h2 : ∀ (T : Type) (x : T), inv T ((Sigma.ι (fun _ : T => ModuleCat.of k k) x) (1 : k)) =
      ModuleCat.freeMk x := by
    intro T x
    have h := ConcreteCategory.congr_hom (Sigma.ι_comp_desc (f := fun _ : T => ModuleCat.of k k)
      (fun t => ModuleCat.ofHom (Finsupp.lsingle (R := k) t)) x) (1 : k)
    exact h
  refine ⟨NatIso.ofComponents (fun T => ⟨hom T, inv T, ?_, ?_⟩) (fun {T U} f => ?_)⟩
  · apply ModuleCat.free_hom_ext
    intro x
    show inv T (hom T (ModuleCat.freeMk x)) = ModuleCat.freeMk x
    rw [h1, h2]
  · apply Sigma.hom_ext
    intro t
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    show hom T (inv T ((Sigma.ι (fun _ : T => ModuleCat.of k k) t) (1 : k))) =
      (Sigma.ι (fun _ : T => ModuleCat.of k k) t) (1 : k)
    rw [h2, h1]
  · apply ModuleCat.free_hom_ext
    intro x
    show hom U ((ModuleCat.free k).map f (ModuleCat.freeMk x)) =
      (sigmaConst.obj (ModuleCat.of k k)).map f (hom T (ModuleCat.freeMk x))
    rw [ModuleCat.free_map_apply, h1, h1]
    have h3 : Sigma.ι (fun _ : T => ModuleCat.of k k) x ≫
        Sigma.map' (fun t : T => f t) (fun _ => 𝟙 (ModuleCat.of k k)) =
        Sigma.ι (fun _ : U => ModuleCat.of k k) (f x) ≫ 𝟙 _ := Sigma.ι_comp_map' _ _ x
    exact (ConcreteCategory.congr_hom h3 (1 : k)).symm

private theorem a1_homology_ext {X : SSet.{0}} {R T : ModuleCat.{0} k}
    (a b : (X.chainComplex R).homology 0 ⟶ T)
    (h : ∀ x : X.obj (Opposite.op (SimplexCategory.mk 0)),
      (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) ≫
        (X.chainComplex R).homologyπ 0 ≫ a =
      (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) ≫
        (X.chainComplex R).homologyπ 0 ≫ b) : a = b := by
  have : IsIso ((X.chainComplex R).iCycles 0) := inferInstance
  rw [← cancel_epi ((X.chainComplex R).homologyπ 0), ← cancel_epi (inv ((X.chainComplex R).iCycles 0))]
  apply SSet.chainComplex_hom_ext
  intro x
  have e : (X.chainComplex R).liftCycles (X.ιChainComplex x) 0 (by simp) (by simp) =
      X.ιChainComplex x ≫ inv ((X.chainComplex R).iCycles 0) := by
    rw [← cancel_mono ((X.chainComplex R).iCycles 0)]
    simp
  have h' := h x
  rw [e] at h'
  simpa only [Category.assoc] using h'

private theorem a1_h0_nat {X Y : SSet.{0}} (f : X ⟶ Y) (R : ModuleCat.{0} k) :
    SSet.homologyMap f R 0 ≫ (Y.homology₀Iso R).hom =
      (X.homology₀Iso R).hom ≫ Sigma.map' (SSet.mapπ₀ f) (fun _ => 𝟙 R) := by
  apply a1_homology_ext
  intro x
  simp [SSet.homologyMap]

private theorem a1_h0_iso : Nonempty (pi0 ⋙ sigmaConst.obj (ModuleCat.of k k) ≅ H0 k) := by
  refine ⟨NatIso.ofComponents
    (fun X => (SSet.homology₀Iso (TopCat.toSSet.obj X) (ModuleCat.of k k)).symm) (fun {X Y} f => ?_)⟩
  have := a1_h0_nat (k := k) (TopCat.toSSet.map f) (ModuleCat.of k k)
  simp only [Iso.symm_hom]
  change Sigma.map' (SSet.mapπ₀ (TopCat.toSSet.map f)) (fun _ => 𝟙 (ModuleCat.of k k)) ≫
      ((TopCat.toSSet.obj Y).homology₀Iso (ModuleCat.of k k)).inv =
    ((TopCat.toSSet.obj X).homology₀Iso (ModuleCat.of k k)).inv ≫
      SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of k k) 0
  rw [Iso.comp_inv_eq, Category.assoc, this, Iso.inv_hom_id_assoc]

/-- Lemma 3.7 (p. 11). `free ∘ π₀ ≅ H₀(−; k)`. The source states it on spaces with finitely many
path components; here it holds on all spaces. Source proof: "standard".
**Gap (typo).** The source writes `π₀ : set → top` for `π₀ : top → set`. -/
theorem lemma3_7 : Nonempty (pi0 ⋙ ModuleCat.free k ≅ H0 k) := by
  obtain ⟨e⟩ := a1_free_iso (k := k)
  obtain ⟨e2⟩ := a1_h0_iso (k := k)
  exact ⟨Functor.isoWhiskerLeft pi0 e ≪≫ e2⟩

/-- Lemma 3.8 (p. 11). `π₀ ∘ disc ≅ id`. The source states it on finite sets; here it holds on all
sets. -/
theorem lemma3_8 : Nonempty (TopCat.discrete ⋙ pi0 ≅ 𝟭 Type) := by
  choose e he using fun X : Type => a1_pi0_equiv (TopCat.discrete.obj X) (a1_disc_joined X)
  refine ⟨NatIso.ofComponents (fun X => Equiv.toIso (e X)) (fun {X Y} f => ?_)⟩
  ext c
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨a, rfl⟩ := (TopCat.toSSetObj₀Equiv (X := TopCat.discrete.obj X)).symm.surjective x
  have nat : (TopCat.toSSet.map (TopCat.discrete.map f)).app (Opposite.op (SimplexCategory.mk 0))
      ((TopCat.toSSetObj₀Equiv (X := TopCat.discrete.obj X)).symm a) =
      (TopCat.toSSetObj₀Equiv (X := TopCat.discrete.obj Y)).symm (f a) := rfl
  show (e Y) (SSet.mapπ₀ _ (SSet.π₀.mk _)) = f ((e X) (SSet.π₀.mk _))
  rw [SSet.mapπ₀_mk, nat, he Y (f a)]
  exact congrArg f (he X a).symm

/-- Section 1.2 (p. 3). `V ∈ rep_{H₀}(Q)`: `V ≅ H₀ ∘ X` for a functor `X : Q ⥤ top` from the path
category of `Q`, where each `X(x)` has finitely many path components. -/
def IsRepH0 {Q : FinQuiver} (V : QRep k Q) : Prop :=
  ∃ X : Paths Q.V ⥤ TopCat.{0}, (∀ x, Finite (ZerothHomotopy (X.obj x))) ∧
    Nonempty (V ≅ X ⋙ H0 k)

/-- Theorem A(1) (p. 3). Over a rooted tree quiver `Q`, `rep_{H₀}(Q)` is the class of finite direct
sums of linearized rooted tree quivers over `Q`. Proof uses Lemmas 2.21, 3.5, 3.6, 3.7, 3.8. -/
theorem theoremA_1 (Q : RTree) (V : QRep k Q.Q) :
    IsRepH0 k V ↔
      ∃ (n : ℕ) (T : Fin n → RTreeOver Q), Nonempty (V ≅ ⨁ fun i => lin k (T i).f) := by
  sorry

end P2411_19319

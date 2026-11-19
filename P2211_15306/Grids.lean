import Persistence.Basic
import Persistence.FinitePresentation

open CategoryTheory CategoryTheory.Limits P2112_11901 P2410_22242 P2208_00300
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2211_15306

variable {n : ℕ} {k : Type} [Field k] {P : Type} [PartialOrder P]

abbrev GridEmbedding (P : Type) [PartialOrder P] (n : ℕ) := P ↪o Grade n

abbrev GridLattice (n : ℕ) := Fin n → ℤ

/-- Section 2, p. 6. Use the same scalar levels in every coordinate. -/
def productGrid {L : Type} [PartialOrder L] (n : ℕ) (a : L ↪o ℝ) :
    GridEmbedding (Fin n → L) n where
  toFun x := fun i => a (x i)
  inj' _ _ h := funext fun i => a.injective (congrFun h i)
  map_rel_iff' := ⟨fun h i => a.le_iff_le.mp (h i), fun h i => a.monotone (h i)⟩

def finiteGrid (n : ℕ) (a : Finset ℝ) : GridEmbedding (Fin n → ↥a) n :=
  productGrid n ⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩

/-- Section 2, p. 6. Integer-indexed levels have no finite accumulation at either end. -/
structure CountableLevels where
  level : ℤ ↪o ℝ
  above : ∀ r : ℝ, ∃ j, r < level j
  below : ∀ r : ℝ, ∃ j, level j ≤ r

def CountableLevels.grid (S : CountableLevels) (n : ℕ) : GridEmbedding (GridLattice n) n :=
  productGrid n S.level

def regularGrid (n : ℕ) (s : ℝ≥0) (hs : 0 < s) : GridEmbedding (GridLattice n) n :=
  productGrid n (OrderEmbedding.ofStrictMono (fun z : ℤ => (s : ℝ) * (z : ℝ))
    (fun _ _ h => mul_lt_mul_of_pos_left (Int.cast_lt.mpr h) (by exact_mod_cast hs)))

def restrict (G : GridEmbedding P n) (M : PM n k) : PMod P k := G.monotone.functor ⋙ M

/-- Section 2, p. 6. The grid extension is the left Kan extension. -/
def extend (G : GridEmbedding P n) : PMod P k ⥤ PM n k :=
  G.monotone.functor.lan

def restrictExtend (G : GridEmbedding P n) (M : PM n k) : PM n k :=
  (extend G).obj (restrict G M)

def IsGridExtension (G : GridEmbedding P n) (M : PM n k) : Prop :=
  ∃ X : PMod P k, Nonempty ((extend G).obj X ≅ M)

def HasGridFloors (G : GridEmbedding P n) : Prop :=
  ∀ r, (∃ p, G p ≤ r) → ∃ p, G p ≤ r ∧ ∀ q, G q ≤ r → q ≤ p

/-- Section 2, p. 6. Finite product grids have a greatest predecessor whenever one exists. -/
theorem finiteGrid_hasFloors (a : Finset ℝ) : HasGridFloors (finiteGrid n a) := by
  rintro r ⟨q, hq⟩
  let S (i : Fin n) := a.filter fun x => x ≤ r i
  have hs (i : Fin n) : (S i).Nonempty := ⟨q i, Finset.mem_filter.mpr ⟨(q i).2, hq i⟩⟩
  have hm (i : Fin n) := Finset.mem_filter.mp ((S i).max'_mem (hs i))
  refine ⟨fun i => ⟨(S i).max' (hs i), (hm i).1⟩, fun i => (hm i).2, ?_⟩
  intro p hp i
  exact (S i).le_max' _ (Finset.mem_filter.mpr ⟨(p i).2, hp i⟩)

/-- Section 2, p. 6. Countable product grids have a greatest predecessor at every grade. -/
theorem countableGrid_floor (S : CountableLevels) (r : Grade n) :
    ∃ p, S.grid n p ≤ r ∧ ∀ q, S.grid n q ≤ r → q ≤ p := by
  have h (i : Fin n) : ∃ p : ℤ, S.level p ≤ r i ∧ ∀ q, S.level q ≤ r i → q ≤ p := by
    obtain ⟨j, hj⟩ := S.above (r i)
    exact Int.exists_greatest_of_bdd
      ⟨j, fun q hq => S.level.le_iff_le.mp (hq.trans hj.le)⟩ (S.below (r i))
  choose p hp hmax using h
  exact ⟨p, hp, fun q hq i => hmax i (q i) (hq i)⟩

/-- Section 2, p. 6. A regular grid has the coordinatewise integer floor. -/
theorem regularGrid_floor (s : ℝ≥0) (hs : 0 < s) (r : Grade n) :
    ∃ p, regularGrid n s hs p ≤ r ∧ ∀ q, regularGrid n s hs q ≤ r → q ≤ p := by
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  refine ⟨fun i => ⌊r i / (s : ℝ)⌋, ?_, ?_⟩
  · intro i
    change (s : ℝ) * (⌊r i / (s : ℝ)⌋ : ℤ) ≤ r i
    rw [mul_comm, ← le_div_iff₀ hs']
    exact Int.floor_le _
  · intro q hq i
    apply Int.le_floor.mpr
    rw [le_div_iff₀ hs', mul_comm]
    exact hq i

/-- Section 2, p. 6. If the grid predecessor exists, its value computes the extension. -/
theorem extend_floor_iso (G : GridEmbedding P n) (X : PMod P k) {p : P} {r : Grade n}
    (h : G p ≤ r) (hp : ∀ q, G q ≤ r → q ≤ p) :
    IsIso (((G.monotone.functor.lanUnit.app X).app p) ≫ step ((extend G).obj X) h) := by
  let F := G.monotone.functor
  let t : CostructuredArrow F r := CostructuredArrow.mk (Y := p) (homOfLE h)
  let u (j : CostructuredArrow F r) : j ⟶ t :=
    CostructuredArrow.homMk (homOfLE (hp j.left (leOfHom j.hom))) (Subsingleton.elim _ _)
  let ht := IsTerminal.ofUniqueHom u
    (fun _ f => CostructuredArrow.hom_ext f _ (Subsingleton.elim _ _))
  exact (F.isPointwiseLeftKanExtensionLeftKanExtensionUnit X r).isIso_ι_app_of_isTerminal t ht

/-- Section 2, p. 6. The extension vanishes below the grid. -/
theorem extend_below_zero (G : GridEmbedding P n) (X : PMod P k) (r : Grade n)
    (h : ¬ ∃ p, G p ≤ r) : IsZero (((extend G).obj X).obj r) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (G.monotone.functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit X r).hom_ext
  intro j
  exact (h ⟨j.left, leOfHom j.hom⟩).elim

/-- Section 2, p. 6. Extension along an order embedding is fully faithful. -/
theorem extend_fullyFaithful (G : GridEmbedding P n) : Nonempty (extend (k := k) G).FullyFaithful := by
  let F := G.monotone.functor
  let hF : F.FullyFaithful :=
    { preimage := fun f => homOfLE (G.le_iff_le.mp (leOfHom f))
      map_preimage := fun _ => Subsingleton.elim _ _
      preimage_map := fun _ => Subsingleton.elim _ _ }
  let _ : F.Full := hF.full
  let _ : F.Faithful := hF.faithful
  exact ⟨(F.lanAdjunction (ModuleCat k)).fullyFaithfulLOfIsIsoUnit⟩

/-- Section 2, p. 6. The counit is invertible on extensions. -/
theorem restrictExtend_iso {G : GridEmbedding P n} {M : PM n k} (hM : IsGridExtension G M) :
    IsIso ((G.monotone.functor.lanAdjunction (ModuleCat.{0} k)).counit.app M) := by
  obtain ⟨X, ⟨e⟩⟩ := hM
  let F := G.monotone.functor
  let hG : (F.lan (H := ModuleCat k)).FullyFaithful := (extend_fullyFaithful (k := k) G).some
  let _ : (F.lan (H := ModuleCat k)).Full := hG.full
  let _ : (F.lan (H := ModuleCat k)).Faithful := hG.faithful
  exact (F.lanAdjunction (ModuleCat k)).isIso_counit_app_of_iso e.symm

/-- Section 4, p. 21. Extending from a grid also gives an extension from any refinement. -/
theorem gridExtension_refine {Q : Type} [PartialOrder Q] {G : GridEmbedding P n} {H : GridEmbedding Q n}
    (h : Set.range G ⊆ Set.range H) {M : PM n k} (hM : IsGridExtension G M) : IsGridExtension H M := by
  have hex (p : P) : ∃ q, H q = G p := h (Set.mem_range_self p)
  choose j hj using hex
  let J : P ⥤ Q := (show Monotone j from fun p q hpq =>
    H.le_iff_le.mp (by rw [hj, hj]; exact G.monotone hpq)).functor
  let K := H.monotone.functor
  let F := G.monotone.functor
  have hcomp : J ⋙ K = F := by
    exact CategoryTheory.Functor.ext hj (fun _ _ _ => Subsingleton.elim _ _)
  let A := (J.lanAdjunction (ModuleCat k)).comp (K.lanAdjunction (ModuleCat k))
  have hR : (Functor.whiskeringLeft _ _ (ModuleCat k)).obj F =
      (Functor.whiskeringLeft _ _ (ModuleCat k)).obj K ⋙
        (Functor.whiskeringLeft _ _ (ModuleCat k)).obj J := by
    rw [← hcomp]
    rfl
  let e := A.leftAdjointUniq ((F.lanAdjunction (ModuleCat k)).ofNatIsoRight (eqToIso hR))
  obtain ⟨X, ⟨i⟩⟩ := hM
  exact ⟨J.lan.obj X, ⟨e.app X ≪≫ i⟩⟩

/-- Section 2, p. 6. Finite presentations give pointwise finite-dimensional modules. -/
theorem finitelyPresented_pfd {M : PM n k} (hM : FinitelyPresented M) : PFD M := by
  obtain ⟨A⟩ := hM
  intro r
  have : Module.Finite k ((free k (Fin A.generators) A.genGrade).obj r) :=
    inferInstanceAs (Module.Finite k (Finsupp.supported k k {i | A.genGrade i ≤ r}))
  exact Module.Finite.of_surjective (A.quotient.app r).hom (A.surjective r)

private theorem free_step_bijective {I : Type} (g : I → Grade n) {s t : Grade n}
    (hst : s ≤ t) (h : ∀ i, g i ≤ t → g i ≤ s) :
    Function.Bijective ((free k I g).map (homOfLE hst)).hom := by
  refine ⟨fun x y hxy => Subtype.ext (congrArg (fun z => z.val) hxy), fun y => ?_⟩
  have hs : {i | g i ≤ t} ⊆ {i | g i ≤ s} := fun i hi => h i hi
  exact ⟨⟨y.val, Finsupp.supported_mono hs y.property⟩, rfl⟩

private theorem free_below_subsingleton {I : Type} (g : I → Grade n) (r : Grade n)
    (h : ∀ i, ¬ g i ≤ r) : Subsingleton ((free k I g).obj r) :=
  ⟨fun x y => Subtype.ext (Finsupp.ext fun i =>
    (((Finsupp.mem_supported' k x.val).mp x.property) i (h i)).trans
      ((((Finsupp.mem_supported' k y.val).mp y.property) i (h i)).symm))⟩

private theorem presentation_step_iso {M : PM n k} (A : Presentation M) {s t : Grade n}
    (hst : s ≤ t) (hg : ∀ i, A.genGrade i ≤ t → A.genGrade i ≤ s)
    (hr : ∀ i, A.relGrade i ≤ t → A.relGrade i ≤ s) : IsIso (step M hst) := by
  have hgen := free_step_bijective (k := k) A.genGrade hst hg
  have hrel := free_step_bijective (k := k) A.relGrade hst hr
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective (M.map (homOfLE hst)).hom
  refine ⟨(injective_iff_map_eq_zero _).mpr ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy⟩ := A.surjective s x
    have hmem : ((free k (Fin A.generators) A.genGrade).map (homOfLE hst)).hom y ∈
        LinearMap.range (A.relation.app t).hom := by
      rw [A.exact t, LinearMap.mem_ker, naturality_apply A.quotient, hy]
      exact hx
    obtain ⟨z, hz⟩ := hmem
    obtain ⟨w, hw⟩ := hrel.2 z
    have hwy : (A.relation.app s).hom w = y := hgen.1 (by
      rw [← naturality_apply A.relation, hw, hz])
    have hymem : y ∈ LinearMap.ker (A.quotient.app s).hom :=
      A.exact s ▸ LinearMap.mem_range.mpr ⟨w, hwy⟩
    exact hy.symm.trans (LinearMap.mem_ker.mp hymem)
  · intro x
    obtain ⟨y, hy⟩ := A.surjective t x
    obtain ⟨z, hz⟩ := hgen.2 y
    exact ⟨(A.quotient.app s).hom z, by rw [← naturality_apply A.quotient, hz, hy]⟩

private theorem grid_counit {M : PM n k} (G : GridEmbedding P n) (hG : HasGridFloors G)
    (hzero : ∀ r, (¬ ∃ p, G p ≤ r) → Subsingleton (M.obj r))
    (hstep : ∀ r p (hp : G p ≤ r), (∀ q, G q ≤ r → q ≤ p) → IsIso (step M hp)) :
    IsIso ((G.monotone.functor.lanAdjunction (ModuleCat.{0} k)).counit.app M) := by
  let F := G.monotone.functor
  apply (F.isIso_lanAdjunction_counit_app_iff M).mpr
  let E := Functor.LeftExtension.mk M (𝟙 (F ⋙ M))
  have hE : E.IsPointwiseLeftKanExtension := by
    intro r
    by_cases hex : ∃ p, G p ≤ r
    · let h := hG r hex
      let p := h.choose
      have hp := h.choose_spec.1
      have hmax := h.choose_spec.2
      let t : CostructuredArrow F r := CostructuredArrow.mk (Y := p) (homOfLE hp)
      haveI : IsIso ((E.coconeAt r).ι.app t) := by
        change IsIso (𝟙 _ ≫ step M hp)
        rw [Category.id_comp]
        exact hstep r p hp hmax
      let u (j : CostructuredArrow F r) : j ⟶ t :=
        CostructuredArrow.homMk (homOfLE (hmax j.left (leOfHom j.hom))) (Subsingleton.elim _ _)
      let ht := IsTerminal.ofUniqueHom u
        (fun _ f => CostructuredArrow.hom_ext f _ (Subsingleton.elim _ _))
      apply IsColimit.ofIsoColimit (colimitOfDiagramTerminal ht _)
      refine Cocone.ext (asIso ((E.coconeAt r).ι.app t)) (fun j => ?_)
      exact (E.coconeAt r).w (ht.from j)
    · letI : Subsingleton (M.obj r) := hzero r hex
      have hz := ModuleCat.isZero_of_subsingleton (M.obj r)
      refine { desc := fun _ => 0, fac := ?_, uniq := fun _ f _ => hz.eq_of_src _ _ }
      intro c j
      exact (hex ⟨j.left, leOfHom j.hom⟩).elim
  exact hE.isLeftKanExtension

private theorem presentation_finite_grid {M : PM n k} (A : Presentation M) :
    ∃ S : Finset ℝ, Nonempty (restrictExtend (finiteGrid n S) M ≅ M) := by
  let S : Finset ℝ := (Finset.univ.image fun ji : Fin A.generators × Fin n => A.genGrade ji.1 ji.2) ∪
    (Finset.univ.image fun ji : Fin A.relations × Fin n => A.relGrade ji.1 ji.2)
  let G := finiteGrid n S
  let g (j : Fin A.generators) (i : Fin n) : ↥S := ⟨A.genGrade j i, Finset.mem_union_left _
    (Finset.mem_image_of_mem (fun ji : Fin A.generators × Fin n => A.genGrade ji.1 ji.2)
      (Finset.mem_univ (j, i)))⟩
  let l (j : Fin A.relations) (i : Fin n) : ↥S := ⟨A.relGrade j i, Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun ji : Fin A.relations × Fin n => A.relGrade ji.1 ji.2)
      (Finset.mem_univ (j, i)))⟩
  have h := grid_counit G (finiteGrid_hasFloors S) (M := M) (by
    intro r hr
    have := free_below_subsingleton (k := k) A.genGrade r (fun j hj => hr ⟨g j, hj⟩)
    exact (A.surjective r).subsingleton) (by
    intro r p hp hmax
    exact presentation_step_iso A hp (fun i hi => G.monotone (hmax (g i) hi))
      (fun i hi => G.monotone (hmax (l i) hi)))
  exact ⟨S, ⟨@asIso _ _ _ _ _ h⟩⟩

private theorem finite_grid_presentation [Fintype P] {M : PM n k} (hM : PFD M)
    (G : GridEmbedding P n) (hG : HasGridFloors G)
    (hzero : ∀ r, (¬ ∃ p, G p ≤ r) → Subsingleton (M.obj r))
    (hstep : ∀ r p (hp : G p ≤ r), (∀ q, G q ≤ r → q ≤ p) → IsIso (step M hp)) :
    FinitelyPresented M := by
  let b (p : P) := letI := hM (G p); Module.finBasis k (M.obj (G p))
  let I := Σ p : P, Fin (Module.finrank k (M.obj (G p)))
  let _ : Fintype I := inferInstanceAs (Fintype (Σ p : P, Fin (Module.finrank k (M.obj (G p)))))
  let e := Fintype.equivFin I
  let g (i : Fin (Fintype.card I)) := G (e.symm i).1
  let x (i : Fin (Fintype.card I)) : M.obj (g i) := b (e.symm i).1 (e.symm i).2
  let q := freeDesc M g x
  let u (i : Fin (Fintype.card I)) (r : Grade n) (h : g i ≤ r) :
      (free k (Fin (Fintype.card I)) g).obj r :=
    ((free k (Fin (Fintype.card I)) g).map (homOfLE h)).hom (gen _ g i)
  let v (p : P) (j : Fin (Module.finrank k (M.obj (G p)))) := e ⟨p, j⟩
  have hv (p : P) (j : Fin (Module.finrank k (M.obj (G p)))) : g (v p j) ≤ G p := by
    simp [g, v]
  let s (p : P) : M.obj (G p) →ₗ[k] (free k (Fin (Fintype.card I)) g).obj (G p) :=
    (b p).constr k (fun j => u (v p j) (G p) (hv p j))
  have hs (p : P) (y : M.obj (G p)) : (q.app (G p)).hom (s p y) = y := by
    have h : (q.app (G p)).hom.comp (s p) = LinearMap.id := by
      apply (b p).ext
      intro j
      change (q.app (G p)).hom ((s p) ((b p) j)) = (b p) j
      rw [show (s p) ((b p) j) = u (v p j) (G p) (hv p j) from (b p).constr_basis _ _ _]
      change (q.app (G p)).hom
        (((free k (Fin (Fintype.card I)) g).map (homOfLE (hv p j))).hom (gen _ g (v p j))) = _
      rw [app_map_gen, freeDesc_gen]
      suffices hh : ∀ (a : I), a = ⟨p, j⟩ → ∀ (ha : G a.1 ≤ G p),
          (M.map (homOfLE ha)).hom ((b a.1) a.2) = (b p) j from
        hh _ (e.symm_apply_apply ⟨p, j⟩) (hv p j)
      intro a ha _
      subst a
      change (M.map (𝟙 (G p))).hom ((b p) j) = (b p) j
      rw [CategoryTheory.Functor.map_id]
      rfl
    exact DFunLike.congr_fun h y
  let R := {a : Fin (Fintype.card I) × P // (e.symm a.1).1 ≤ a.2}
  let _ : Fintype R := Fintype.ofFinite R
  let f := Fintype.equivFin R
  let l (j : Fin (Fintype.card R)) := G (f.symm j).1.2
  let B := free k (Fin (Fintype.card I)) g
  let D (a : R) : B.obj (G a.1.2) :=
    let z := u a.1.1 (G a.1.2) (G.monotone a.2)
    z - s a.1.2 ((q.app (G a.1.2)).hom z)
  let d (j : Fin (Fintype.card R)) : B.obj (l j) := D (f.symm j)
  let w := freeDesc B l d
  have hw : w ≫ q = 0 := by
    apply free_hom_ext
    intro j
    change (q.app (l j)).hom ((w.app (l j)).hom (gen _ l j)) = 0
    rw [freeDesc_gen]
    change (q.app (l j)).hom (_ - s _ ((q.app (l j)).hom _)) = 0
    rw [map_sub, hs, sub_self]
  have hmem (p : P) (z : (free k (Fin (Fintype.card I)) g).obj (G p))
      (hz : (q.app (G p)).hom z = 0) : z ∈ LinearMap.range (w.app (G p)).hom := by
    let T := LinearMap.id - (s p).comp (q.app (G p)).hom
    have hT : T z = z := by simp [T, hz]
    rw [← hT]
    obtain ⟨a, ha⟩ := z
    have hab (i) (hi : a i ≠ 0) : g i ≤ G p := ha (Finsupp.mem_support_iff.mpr hi)
    rw [free_elt_eq_sum g (G p) a hab ha, map_sum]
    apply Submodule.sum_mem
    intro i hi
    rw [map_smul]
    apply Submodule.smul_mem
    let hi' := hab i (Finsupp.mem_support_iff.mp i.2)
    let a' : R := ⟨(i, p), G.le_iff_le.mp hi'⟩
    let j := f a'
    have hj : l j = G p := by simp [l, j, a']
    have hm : T (u i (G p) hi') ∈ LinearMap.range (w.app (G p)).hom := by
      refine ⟨((free k (Fin (Fintype.card R)) l).map (homOfLE hj.le)).hom (gen _ l j), ?_⟩
      rw [app_map_gen, freeDesc_gen]
      suffices hh : ∀ (a : R), a = a' → ∀ (ha : G a.1.2 ≤ G p),
          (B.map (homOfLE ha)).hom (D a) = T (u i (G p) hi') from
        hh _ (f.symm_apply_apply a') hj.le
      intro a ha _
      subst a
      change (B.map (𝟙 (G p))).hom (D a') = T (u i (G p) hi')
      rw [CategoryTheory.Functor.map_id]
      rfl
    exact hm
  refine ⟨⟨Fintype.card I, Fintype.card R, g, l, w, q, ?_, ?_⟩⟩
  · intro r y
    by_cases hr : ∃ p, G p ≤ r
    · obtain ⟨p, hp, hmax⟩ := hG r hr
      obtain ⟨y', hy'⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp (hstep r p hp hmax)).2 y
      refine ⟨((free k (Fin (Fintype.card I)) g).map (homOfLE hp)).hom (s p y'), ?_⟩
      rw [naturality_apply q, hs]
      exact hy'
    · exact ⟨0, (hzero r hr).elim _ _⟩
  · intro r
    apply le_antisymm
    · rintro z ⟨y, rfl⟩
      rw [LinearMap.mem_ker]
      exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (NatTrans.congr_app hw r)) y
    · intro z hz
      rw [LinearMap.mem_ker] at hz
      by_cases hr : ∃ p, G p ≤ r
      · obtain ⟨p, hp, hmax⟩ := hG r hr
        obtain ⟨z', hz'⟩ := (free_step_bijective (k := k) g hp
          (fun i hi => G.monotone (hmax (e.symm i).1 hi))).2 z
        have hz'' : (q.app (G p)).hom z' = 0 := by
          apply ((ConcreteCategory.isIso_iff_bijective _).mp (hstep r p hp hmax)).1
          change (M.map (homOfLE hp)).hom ((q.app (G p)).hom z') =
            (M.map (homOfLE hp)).hom 0
          rw [← naturality_apply q, hz', hz, map_zero]
        obtain ⟨y, hy⟩ := hmem p z' hz''
        exact ⟨((free k (Fin (Fintype.card R)) l).map (homOfLE hp)).hom y, by
          rw [naturality_apply w, hy, hz']⟩
      · have := free_below_subsingleton (k := k) g r (fun i hi => hr ⟨(e.symm i).1, hi⟩)
        exact ⟨0, Subsingleton.elim _ _⟩

private theorem extension_control {M : PM n k} {G : GridEmbedding P n} (hM : IsGridExtension G M) :
    (∀ r, (¬ ∃ p, G p ≤ r) → Subsingleton (M.obj r)) ∧
      (∀ r p (hp : G p ≤ r), (∀ q, G q ≤ r → q ≤ p) → IsIso (step M hp)) := by
  obtain ⟨X, ⟨e⟩⟩ := hM
  constructor
  · intro r hr
    exact ModuleCat.isZero_iff_subsingleton.mp ((extend_below_zero G X r hr).of_iso (e.app r).symm)
  · intro r p hp hmax
    apply (NatIso.isIso_map_iff e (homOfLE hp)).mp
    let L := G.monotone.functor.lan.obj X
    let u : X.obj p ⟶ L.obj (G p) := (G.monotone.functor.lanUnit.app X).app p
    have hu : IsIso u := by
      have h : IsIso (u ≫ L.map (homOfLE (le_refl (G p)))) :=
        extend_floor_iso G X le_rfl (fun _ h => G.le_iff_le.mp h)
      simpa only [homOfLE_refl, CategoryTheory.Functor.map_id, Category.comp_id] using h
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ u (L.map (homOfLE hp)) hu
      (extend_floor_iso G X hp hmax)

/-- Lemma 2.1, p. 6. Finite presentation is equivalent to control by a finite grid. -/
theorem lemma2_1 (hn : 1 ≤ n) (M : PM n k) (hM : PFD M) :
    FinitelyPresented M ↔ ∃ S : Finset ℝ, Nonempty (restrictExtend (finiteGrid n S) M ≅ M) := by
  constructor
  · rintro ⟨A⟩
    exact presentation_finite_grid A
  · rintro ⟨S, ⟨e⟩⟩
    let G := finiteGrid n S
    have h := extension_control (show IsGridExtension G M from ⟨restrict G M, ⟨e⟩⟩)
    exact finite_grid_presentation hM G (finiteGrid_hasFloors S) h.1 h.2

/-- Lemma 2.2, p. 6. Structure maps in the same grid cell are invertible. -/
theorem lemma2_2 {G : GridEmbedding P n} {M : PM n k} (hG : HasGridFloors G)
    (hM : IsGridExtension G M) {a b : Grade n} (hab : a ≤ b)
    (h : ∀ p, G p ≤ b → G p ≤ a) : IsIso (step M hab) := by
  obtain ⟨X, ⟨e⟩⟩ := hM
  apply (NatIso.isIso_map_iff e (homOfLE hab)).mp
  let L := G.monotone.functor.lan.obj X
  change IsIso (L.map (homOfLE hab))
  by_cases hb : ∃ p, G p ≤ b
  · obtain ⟨p, hp, hpmax⟩ := hG b hb
    have ha := h p hp
    let u : X.obj p ⟶ L.obj (G p) := (G.monotone.functor.lanUnit.app X).app p
    have hu : IsIso (u ≫ L.map (homOfLE ha)) :=
      extend_floor_iso G X ha (fun q hq => hpmax q (hq.trans hab))
    have hc : IsIso ((u ≫ L.map (homOfLE ha)) ≫ L.map (homOfLE hab)) := by
      rw [Category.assoc, ← CategoryTheory.Functor.map_comp]
      exact extend_floor_iso G X hp hpmax
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hu hc
  · have za : IsZero (L.obj a) := extend_below_zero G X a (fun ⟨p, hp⟩ => hb ⟨p, hp.trans hab⟩)
    have zb : IsZero (L.obj b) := extend_below_zero G X b hb
    rw [za.eq_of_src (L.map (homOfLE hab)) (za.iso zb).hom]
    infer_instance

/-- Lemma 2.4, p. 7. Restriction preserves indexed direct sums. -/
theorem lemma2_4_restrict (G : GridEmbedding P n) {I : Type} (F : I → PM n k) :
    Nonempty (restrict G (∐ F) ≅ ∐ fun i => restrict G (F i)) := by
  exact ⟨PreservesCoproduct.iso ((Functor.whiskeringLeft _ _ (ModuleCat k)).obj G.monotone.functor) F⟩

/-- Lemma 2.4, p. 7. Extension preserves indexed direct sums. -/
theorem lemma2_4_extend (G : GridEmbedding P n) {I : Type} (F : I → PMod P k) :
    Nonempty ((extend G).obj (∐ F) ≅ ∐ fun i => (extend G).obj (F i)) := by
  exact ⟨PreservesCoproduct.iso (G.monotone.functor.lan (H := ModuleCat k)) F⟩

end P2211_15306

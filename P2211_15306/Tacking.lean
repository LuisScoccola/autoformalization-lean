import P2211_15306.LocalChanges
import P2211_15306.Gadget

open CategoryTheory CategoryTheory.Limits P2112_11901 P2410_22242
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2211_15306

variable {n : ℕ} {k : Type} [Field k]

def gridAxis (i : Fin n) : GridLattice n := fun j => if j = i then 1 else 0

theorem le_add_gridAxis (x : GridLattice n) (i : Fin n) : x ≤ x + gridAxis i := by
  intro j
  change x j ≤ x j + if j = i then 1 else 0
  split <;> omega

/-- Definition 3.13, p. 14. A thin corner is a minimal nonzero grid fiber of dimension one. -/
def ThinCorner (G : GridEmbedding (GridLattice n) n) (A : PM n k) : Prop :=
  IsGridExtension G A ∧ ∃ r : GridLattice n,
    Nonempty (A.obj (G r) ≅ ModuleCat.of k k) ∧ ∀ s : GridLattice n, s < r → IsZero (A.obj (G s))

/-- Definition 3.16, p. 15. An antenna attachment has no predecessor along its axis and no exit along other axes. -/
def Antenna (G : GridEmbedding (GridLattice n) n) (A : PM n k) (i : Fin n) (r : GridLattice n) : Prop :=
  IsGridExtension G A ∧ Nonempty (A.obj (G r) ≅ ModuleCat.of k k) ∧
    (∀ j : ℕ, 0 < j → IsZero (A.obj (G (r - (j : ℤ) • gridAxis i)))) ∧
    (∀ j : Fin n, j ≠ i → step A (G.monotone (le_add_gridAxis r j)) = 0)

private theorem regularFloor_mono (s : ℝ≥0) :
    Monotone (fun (x : Grade n) => (fun i => ⌊x i / (s : ℝ)⌋ : GridLattice n)) :=
  fun _ _ h i => Int.floor_mono (div_le_div_of_nonneg_right (h i) s.property)

private theorem regularFloor_le_iff (s : ℝ≥0) (hs : 0 < s) (x : Grade n) (z : GridLattice n) :
    z ≤ (fun i => ⌊x i / (s : ℝ)⌋ : GridLattice n) ↔ regularGrid n s hs z ≤ x := by
  have h : 0 < (s : ℝ) := NNReal.coe_pos.mpr hs
  constructor <;> intro hv i
  · have hi := Int.le_floor.mp (hv i)
    change (s : ℝ) * (z i : ℝ) ≤ x i
    rw [mul_comm, ← le_div_iff₀ h]
    exact hi
  · apply Int.le_floor.mpr
    rw [le_div_iff₀ h, mul_comm]
    exact hv i

private theorem regularFloor_grid (s : ℝ≥0) (hs : 0 < s) (z : GridLattice n) :
    (fun i => ⌊regularGrid n s hs z i / (s : ℝ)⌋ : GridLattice n) = z := by
  apply le_antisymm
  · apply (regularGrid n s hs).le_iff_le.mp
    exact (regularFloor_le_iff s hs _ _).mp le_rfl
  · exact (regularFloor_le_iff s hs _ _).mpr le_rfl

private theorem gridCellUnion_iff_floor (s : ℝ≥0) (hs : 0 < s) (U : Set (GridLattice n))
    (x : Grade n) : x ∈ gridCellUnion s hs U ↔ (fun i => ⌊x i / (s : ℝ)⌋) ∈ U := by
  have hh : 0 < (s : ℝ) := NNReal.coe_pos.mpr hs
  have heq (z : GridLattice n) : (fun i => ⌊x i / (s : ℝ)⌋) = z ↔
      ∀ i, regularGrid n s hs z i ≤ x i ∧ x i < regularGrid n s hs z i + (s : ℝ) := by
    rw [funext_iff]
    apply forall_congr'
    intro i
    change ⌊x i / (s : ℝ)⌋ = z i ↔
      (s : ℝ) * (z i : ℝ) ≤ x i ∧ x i < (s : ℝ) * (z i : ℝ) + s
    rw [Int.floor_eq_iff, le_div_iff₀ hh, div_lt_iff₀ hh]
    simp only [add_mul, one_mul, mul_comm (z i : ℝ) (s : ℝ)]
  constructor
  · rintro ⟨z, hz, h⟩
    simpa only [(heq z).mpr h] using hz
  · intro h
    exact ⟨fun i => ⌊x i / (s : ℝ)⌋, h, (heq _).mp rfl⟩

private theorem tack_extend_floor_iso {P : Type} [PartialOrder P]
    (G : GridEmbedding P n) {floor : Grade n → P} (hf : Monotone floor)
    (hfloor : ∀ x z, z ≤ floor x ↔ G z ≤ x) (X : PMod P k) :
    Nonempty (hf.functor ⋙ X ≅ (extend G).obj X) := by
  let H := hf.functor
  let Y := (extend G).obj X
  let u : X ⟶ G.monotone.functor ⋙ Y := G.monotone.functor.lanUnit.app X
  let hx (x : Grade n) : G (H.obj x) ≤ x := (hfloor x _).mp le_rfl
  let comp (x : Grade n) : X.obj (H.obj x) ⟶ Y.obj x := u.app (H.obj x) ≫ step Y (hx x)
  have hc (x : Grade n) : IsIso (comp x) :=
    extend_floor_iso G X (hx x) (fun q hq => (hfloor x q).mpr hq)
  refine ⟨NatIso.ofComponents (fun x => @asIso _ _ _ _ (comp x) (hc x)) ?_⟩
  intro x y f
  change X.map (H.map f) ≫ (u.app (H.obj y) ≫ Y.map (homOfLE (hx y))) =
    (u.app (H.obj x) ≫ Y.map (homOfLE (hx x))) ≫ Y.map f
  have hu : X.map (H.map f) ≫ u.app (H.obj y) =
      u.app (H.obj x) ≫ Y.map (G.monotone.functor.map (H.map f)) := u.naturality (H.map f)
  rw [← Category.assoc, hu, Category.assoc, Category.assoc, ← Y.map_comp, ← Y.map_comp] <;> congr 2

private theorem regularExtend_agree (s : ℝ≥0) (hs : 0 < s) (U : Set (GridLattice n))
    {X Y : PMod (GridLattice n) k} (hXY : Nonempty (onSet X Uᶜ ≅ onSet Y Uᶜ)) :
    AgreeOutside ((extend (regularGrid n s hs)).obj X) ((extend (regularGrid n s hs)).obj Y)
      (gridCellUnion s hs U) := by
  obtain ⟨e⟩ := hXY
  let T := (gridCellUnion s hs U)ᶜ
  let F : T ⥤ ↥(Uᶜ : Set (GridLattice n)) :=
    (show Monotone (fun x : T => (⟨fun i => ⌊x.val i / (s : ℝ)⌋,
        fun h => x.property ((gridCellUnion_iff_floor s hs U x.val).mpr h)⟩ : ↥(Uᶜ : Set (GridLattice n))))
      from fun _ _ h => regularFloor_mono s h).functor
  let E (Z : PMod (GridLattice n) k) :=
    (tack_extend_floor_iso (regularGrid n s hs) (regularFloor_mono s) (regularFloor_le_iff s hs) Z).some
  refine ⟨(Functor.isoWhiskerLeft (intoPoset T) (E X).symm) ≪≫ ?_ ≪≫
    (Functor.isoWhiskerLeft (intoPoset T) (E Y))⟩
  exact Functor.isoWhiskerLeft F e

private theorem tack_grid_control {P : Type} [PartialOrder P] {M : PM n k}
    (G : GridEmbedding P n) (hG : HasGridFloors G)
    (hzero : ∀ r, (¬ ∃ p, G p ≤ r) → IsZero (M.obj r))
    (hstep : ∀ r p (hp : G p ≤ r), (∀ q, G q ≤ r → q ≤ p) → IsIso (step M hp)) :
    Nonempty (restrictExtend G M ≅ M) := by
  let F := G.monotone.functor
  have h : IsIso ((F.lanAdjunction (ModuleCat.{0} k)).counit.app M) := by
    apply (F.isIso_lanAdjunction_counit_app_iff M).mpr
    let E := Functor.LeftExtension.mk M (𝟙 (F ⋙ M))
    have hE : E.IsPointwiseLeftKanExtension := by
      intro r
      by_cases hex : ∃ p, G p ≤ r
      · let hh := hG r hex
        let p := hh.choose
        have hp := hh.choose_spec.1
        have hmax := hh.choose_spec.2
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
      · refine { desc := fun _ => 0, fac := ?_, uniq := fun _ f _ => (hzero r hex).eq_of_src _ _ }
        intro c j
        exact (hex ⟨j.left, leOfHom j.hom⟩).elim
    exact hE.isLeftKanExtension
  exact ⟨@asIso _ _ _ _ ((F.lanAdjunction (ModuleCat.{0} k)).counit.app M) h⟩

private theorem tack_finite_patch (hn : 1 ≤ n) (s : ℝ≥0) (hs : 0 < s)
    (U : Finset (GridLattice n)) {A B : PM n k} (hA : FinitelyPresented A) (hB : P2208_00300.PFD B)
    (hBg : IsGridExtension (regularGrid n s hs) B)
    (hAgree : AgreeOutside A B (gridCellUnion s hs (U : Set (GridLattice n)))) :
    FinitelyPresented B := by
  obtain ⟨S, ⟨eS⟩⟩ := (lemma2_1 hn A (finitelyPresented_pfd hA)).mp hA
  let G := regularGrid n s hs
  let W := gridCellUnion s hs (U : Set (GridLattice n))
  obtain ⟨e⟩ := hAgree
  let D := (U.product (Finset.univ : Finset (Fin n))).image (fun zi => G zi.1 zi.2)
  let D' := (U.product (Finset.univ : Finset (Fin n))).image (fun zi => G zi.1 zi.2 + (s : ℝ))
  let T := S ∪ D ∪ D'
  let H := finiteGrid n T
  have hS : S ⊆ T := fun a ha => Finset.mem_union_left _ (Finset.mem_union_left _ ha)
  have hD (z : GridLattice n) (hz : z ∈ U) (i : Fin n) : G z i ∈ T :=
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(z, i), Finset.mem_product.mpr ⟨hz, Finset.mem_univ i⟩, rfl⟩))
  have hD' (z : GridLattice n) (hz : z ∈ U) (i : Fin n) : G z i + (s : ℝ) ∈ T :=
    Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(z, i), Finset.mem_product.mpr ⟨hz, Finset.mem_univ i⟩, rfl⟩)
  have hAgrid : IsGridExtension (finiteGrid n S) A := ⟨restrict (finiteGrid n S) A, ⟨eS⟩⟩
  apply (lemma2_1 hn B hB).mpr
  refine ⟨T, tack_grid_control H (finiteGrid_hasFloors T) ?_ ?_⟩
  · intro r hr
    have hnot : r ∉ W := by
      rintro ⟨z, hz, hzr⟩
      exact hr ⟨fun i => ⟨G z i, hD z hz i⟩, fun i => (hzr i).1⟩
    have hzr : ¬ ∃ q, finiteGrid n S q ≤ r := by
      rintro ⟨q, hq⟩
      exact hr ⟨fun i => ⟨(q i).val, hS (q i).property⟩, hq⟩
    obtain ⟨X, ⟨eX⟩⟩ := hAgrid
    exact ((extend_below_zero (finiteGrid n S) X r hzr).of_iso (eX.app r).symm).of_iso
      (e.app ⟨r, hnot⟩).symm
  · intro r p hp hmax
    have hcut (i : Fin n) (a : ℝ) (ha : a ∈ T) : a ≤ r i ↔ a ≤ H p i := by
      refine ⟨fun har => ?_, fun h => h.trans (hp i)⟩
      let q : Fin n → ↥T := Function.update p i ⟨a, ha⟩
      have hq : H q ≤ r := by
        intro j
        by_cases h : j = i
        · subst j
          change (q i).val ≤ r i
          simpa [q] using har
        · change (q j).val ≤ r j
          simpa [q, Function.update_of_ne h] using (show (p j).val ≤ r j from hp j)
      have h := hmax q hq i
      change (q i).val ≤ (p i).val at h
      change a ≤ (p i).val
      simpa [q] using h
    have hcell (z : GridLattice n) (hz : z ∈ U) :
        (∀ i, G z i ≤ r i ∧ r i < G z i + (s : ℝ)) ↔
          ∀ i, G z i ≤ H p i ∧ H p i < G z i + (s : ℝ) := by
      apply forall_congr'
      intro i
      exact and_congr (hcut i _ (hD z hz i)) (by
        simpa only [not_le] using not_congr (hcut i _ (hD' z hz i)))
    by_cases hw : r ∈ W
    · obtain ⟨z, hz, hzr⟩ := hw
      have hzp := (hcell z hz).mp hzr
      apply lemma2_2 (G := G) (fun x _ => regularGrid_floor s hs x) hBg hp
      intro q hq
      have hqz (i : Fin n) : q i ≤ z i := by
        have hh : 0 < (s : ℝ) := NNReal.coe_pos.mpr hs
        have hi : (s : ℝ) * (q i : ℝ) < (s : ℝ) * ((z i : ℝ) + 1) := calc
          _ < (s : ℝ) * (z i : ℝ) + (s : ℝ) := (hq i).trans_lt (hzr i).2
          _ = _ := by ring
        have hi' : q i < z i + 1 := by exact_mod_cast (mul_lt_mul_iff_right₀ hh).mp hi
        omega
      exact (G.monotone hqz).trans fun i => (hzp i).1
    · have hpw : H p ∉ W := by
        rintro ⟨z, hz, hzp⟩
        exact hw ⟨z, hz, (hcell z hz).mpr hzp⟩
      have hIso : IsIso (step A hp) := by
        apply lemma2_2 (finiteGrid_hasFloors S) hAgrid hp
        intro q hq i
        exact (hcut i (q i).val (hS (q i).property)).mp (hq i)
      let x : ↥Wᶜ := ⟨H p, hpw⟩
      let y : ↥Wᶜ := ⟨r, hw⟩
      exact (NatIso.isIso_map_iff e (homOfLE (show x ≤ y from hp))).mp hIso

/-- Lemma 3.15, pp. 14–15. A local replacement on a half-mesh refinement creates a thin corner. -/
theorem lemma3_15 (hn : 1 ≤ n) (s : ℝ≥0) (hs : 0 < s) {A : PM n k}
    (hA : Indecomposable A) (hfp : FinitelyPresented A) (hgrid : IsGridExtension (regularGrid n s hs) A) :
    ∃ (A' : PM n k) (hhalf : 0 < s / 2), Indecomposable A' ∧ FinitelyPresented A' ∧
      ThinCorner (regularGrid n (s / 2) hhalf) A' ∧
      ∃ U, ThinSet (s / 2) U ∧ AgreeOutside A A' U := by
  sorry

def gadgetEmbedding : GridEmbedding GadgetGrid 2 where
  toFun p i := if i = 0 then (p.1.val : ℝ) else (p.2.val : ℝ)
  inj' p q h := by
    apply Prod.ext
    · apply Fin.ext
      have h₀ := congrFun h (0 : Fin 2)
      simp at h₀
      exact h₀
    · apply Fin.ext
      have h₁ := congrFun h (1 : Fin 2)
      simp at h₁
      exact h₁
  map_rel_iff' := by
    intro p q
    constructor
    · intro h
      have h₀ := h (0 : Fin 2)
      have h₁ := h (1 : Fin 2)
      change (p.1.val : ℝ) ≤ q.1.val at h₀
      change (p.2.val : ℝ) ≤ q.2.val at h₁
      exact ⟨Nat.cast_le.mp h₀, Nat.cast_le.mp h₁⟩
    · intro h i
      fin_cases i
      · change (p.1.val : ℝ) ≤ q.1.val
        exact_mod_cast (show p.1.val ≤ q.1.val from h.1)
      · change (p.2.val : ℝ) ≤ q.2.val
        exact_mod_cast (show p.2.val ≤ q.2.val from h.2)

private theorem step_zero_of_equal {M : PM n k} {x y x' y' : Grade n}
    (ex : x = x') (ey : y = y') (hxy : x ≤ y) (hxy' : x' ≤ y')
    (h : step M hxy = 0) : step M hxy' = 0 := by
  subst x'
  subst y'
  exact h

set_option maxHeartbeats 3000000 in
/-- Example 3.17, p. 15. The unit-grid extension has an antenna on each coordinate axis. -/
theorem example3_17 :
    Antenna (regularGrid 2 1 (by norm_num)) ((extend gadgetEmbedding).obj (gadget k)) 0 ![0, 3] ∧
    Antenna (regularGrid 2 1 (by norm_num)) ((extend gadgetEmbedding).obj (gadget k)) 1 ![3, 0] := by
  let : SmallCategory GadgetGrid := Preorder.smallCategory GadgetGrid
  let Q := gadget k
  let M := (extend gadgetEmbedding).obj Q
  let G := regularGrid 2 1 (by norm_num)
  let lattice (p : GadgetGrid) : GridLattice 2 := ![(p.1.val : ℤ), (p.2.val : ℤ)]
  have unit_grade (z : GridLattice 2) (i : Fin 2) : G z i = (z i : ℝ) := by
    change (1 : ℝ) * (z i : ℝ) = (z i : ℝ)
    exact one_mul _
  have emb (p : GadgetGrid) : gadgetEmbedding p = G (lattice p) := by
    funext i
    fin_cases i
    · change (p.1.val : ℝ) = (1 : ℝ) * ((p.1.val : ℤ) : ℝ)
      simp
    · change (p.2.val : ℝ) = (1 : ℝ) * ((p.2.val : ℤ) : ℝ)
      simp
  have href : Set.range gadgetEmbedding ⊆ Set.range G := by
    rintro _ ⟨p, rfl⟩
    exact ⟨lattice p, (emb p).symm⟩
  let F := gadgetEmbedding.monotone.functor
  let unit (p : GadgetGrid) : Q.obj p ⟶ M.obj (gadgetEmbedding p) := (F.lanUnit.app Q).app p
  have unit_iso (p : GadgetGrid) : IsIso (unit p) := by
    have h := extend_floor_iso gadgetEmbedding Q (le_refl (gadgetEmbedding p))
      (fun q hq => gadgetEmbedding.le_iff_le.mp hq)
    change IsIso (unit p ≫ M.map (𝟙 (gadgetEmbedding p))) at h
    simpa only [M.map_id, Category.comp_id] using h
  have gadget_step_zero {p q : GadgetGrid} (hpq : p ≤ q) (h : Q.map (homOfLE hpq) = 0) :
      step M (gadgetEmbedding.monotone hpq) = 0 := by
    have hnat : Q.map (homOfLE hpq) ≫ unit q = unit p ≫ step M (gadgetEmbedding.monotone hpq) :=
      (F.lanUnit.app Q).naturality (homOfLE hpq)
    rw [← cancel_epi (unit p), ← hnat, h, zero_comp, comp_zero]
  have zero_map (p q : GadgetGrid) (hpq : p ≤ q) (h : gadgetMatrix k p q = 0) :
      Q.map (homOfLE hpq) = 0 := by
    change ModuleCat.ofHom (gadgetMatrix k p q).mulVecLin = 0
    rw [h, Matrix.mulVecLin_zero] <;> rfl
  have gadget_zero_below {x : Grade 2} (i : Fin 2) (hx : x i < 0) : IsZero (M.obj x) := by
    apply extend_below_zero
    rintro ⟨p, hp⟩
    have hp' : 0 ≤ gadgetEmbedding p i := by
      fin_cases i
      · change 0 ≤ (p.1.val : ℝ)
        positivity
      · change 0 ≤ (p.2.val : ℝ)
        positivity
    exact (not_le_of_gt hx) (hp'.trans (hp i))
  let gadgetLineIso (p : GadgetGrid) (h : gadgetDimension p = 1) : Q.obj p ≅ ModuleCat.of k k := by
    change ModuleCat.of k (Fin (gadgetDimension p) → k) ≅ ModuleCat.of k k
    rw [h]
    let e : (Fin 1 → k) ≃ₗ[k] k :=
      { toFun := fun f => f 0
        invFun := fun a _ => a
        left_inv := fun f => funext fun i => congrArg f (Subsingleton.elim 0 i)
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact e.toModuleIso
  have hgrid : IsGridExtension G M := gridExtension_refine href ⟨Q, ⟨Iso.refl M⟩⟩
  constructor
  · refine ⟨hgrid, ?_, ?_, ?_⟩
    · exact ⟨(eqToIso (congrArg M.obj (emb (0, 3)).symm)) ≪≫
        (asIso (unit (0, 3))).symm ≪≫ gadgetLineIso (0, 3) (by decide)⟩
    · intro j hj
      have hx : ((![0, 3] - (j : ℤ) • gridAxis 0 : GridLattice 2)) 0 = -(j : ℤ) := by
        simp [gridAxis, zsmul_eq_mul, Pi.mul_apply]
      have hh : G (![0, 3] - (j : ℤ) • gridAxis 0) 0 < 0 := by
        rw [unit_grade, hx, Int.cast_neg, Int.cast_natCast]
        exact neg_neg_of_pos (Nat.cast_pos.mpr hj)
      exact gadget_zero_below (x := G (![0, 3] - (j : ℤ) • gridAxis 0)) 0 hh
    · intro j hj
      have hj' : j = 1 := by fin_cases j <;> simp_all
      subst j
      have h := gadget_step_zero (p := (0, 3)) (q := (0, 4)) (by decide)
        (zero_map _ _ (by decide) (by funext i j; rfl))
      have ep : gadgetEmbedding (0, 3) = G ![0, 3] := emb (0, 3)
      have eq : gadgetEmbedding (0, 4) = G (![0, 3] + gridAxis 1) :=
        (emb (0, 4)).trans (congrArg G (by funext j; fin_cases j <;> rfl))
      exact step_zero_of_equal ep eq _ _ h
  · refine ⟨hgrid, ?_, ?_, ?_⟩
    · exact ⟨(eqToIso (congrArg M.obj (emb (3, 0)).symm)) ≪≫
        (asIso (unit (3, 0))).symm ≪≫ gadgetLineIso (3, 0) (by decide)⟩
    · intro j hj
      have hx : ((![3, 0] - (j : ℤ) • gridAxis 1 : GridLattice 2)) 1 = -(j : ℤ) := by
        simp [gridAxis, zsmul_eq_mul, Pi.mul_apply]
      have hh : G (![3, 0] - (j : ℤ) • gridAxis 1) 1 < 0 := by
        rw [unit_grade, hx, Int.cast_neg, Int.cast_natCast]
        exact neg_neg_of_pos (Nat.cast_pos.mpr hj)
      exact gadget_zero_below (x := G (![3, 0] - (j : ℤ) • gridAxis 1)) 1 hh
    · intro j hj
      have hj' : j = 0 := by fin_cases j <;> simp_all
      subst j
      have h := gadget_step_zero (p := (3, 0)) (q := (4, 0)) (by decide)
        (zero_map _ _ (by decide) (by funext i j; rfl))
      have ep : gadgetEmbedding (3, 0) = G ![3, 0] := emb (3, 0)
      have eq : gadgetEmbedding (4, 0) = G (![3, 0] + gridAxis 0) :=
        (emb (4, 0)).trans (congrArg G (by funext j; fin_cases j <;> rfl))
      exact step_zero_of_equal ep eq _ _ h

private theorem regularGrid_refine_nat (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t)
    (m : ℕ) (hm : s = t * m) :
    Set.range (regularGrid n s hs) ⊆ Set.range (regularGrid n t ht) := by
  rintro _ ⟨z, rfl⟩
  refine ⟨fun i => (m : ℤ) * z i, ?_⟩
  funext i
  change (t : ℝ) * ((((m : ℤ) * z i : ℤ)) : ℝ) = (s : ℝ) * (z i : ℝ)
  rw [hm]
  push_cast
  ring

/-- Lemma 3.18, pp. 15–16. On the fifth refinement, preserve the coarse cell top. Use the gadget on
[0,3]² in the chosen axes, its terminal maps on positive transverse layers, and zero on negative layers. -/
theorem lemma3_18 (hn : 1 ≤ n) (s : ℝ≥0) (hs : 0 < s) (i : Fin n) {A : PM n k}
    (hA : Indecomposable A) (hfp : FinitelyPresented A) (hcorner : ThinCorner (regularGrid n s hs) A) :
    ∃ (A' : PM n k) (hfifth : 0 < s / 5) (r : GridLattice n),
      Indecomposable A' ∧ FinitelyPresented A' ∧ Antenna (regularGrid n (s / 5) hfifth) A' i r ∧
      ∃ U, ThinSet s U ∧ AgreeOutside A A' U := by
  by_cases hn' : n = 1
  · subst n
    obtain ⟨hgrid, r, ⟨e⟩, hpred⟩ := hcorner
    have hp : 0 < s / 5 := div_pos hs (by norm_num)
    let G := regularGrid 1 s hs
    let H := regularGrid 1 (s / 5) hp
    let r' : GridLattice 1 := fun j => 5 * r j
    have href : Set.range G ⊆ Set.range H :=
      regularGrid_refine_nat s (s / 5) hs hp 5 (by push_cast; exact (div_mul_cancel₀ s (by norm_num)).symm)
    have hr' : H r' = G r := by
      funext j
      change (((s / 5 : ℝ≥0) : ℝ)) * ((5 * r j : ℤ) : ℝ) = (s : ℝ) * (r j : ℝ)
      push_cast
      ring
    refine ⟨A, hp, r', hA, hfp, ⟨gridExtension_refine href hgrid, ?_, ?_, ?_⟩, ∅, ?_, ?_⟩
    · change Nonempty (A.obj (H r') ≅ ModuleCat.of k k)
      rw [hr']
      exact ⟨e⟩
    · intro j hj
      let x := H (r' - (j : ℤ) • gridAxis i)
      have hlt : x i < G r i := by
        rw [← hr']
        change (((s / 5 : ℝ≥0) : ℝ) * (((r' - (j : ℤ) • gridAxis i) i : ℤ) : ℝ)) <
          (((s / 5 : ℝ≥0) : ℝ) * (r' i : ℝ))
        have hj' : (0 : ℤ) < (j : ℤ) := by exact_mod_cast hj
        apply mul_lt_mul_of_pos_left _ (NNReal.coe_pos.mpr hp)
        exact_mod_cast (show (r' - (j : ℤ) • gridAxis i) i < r' i by
          simp [gridAxis, zsmul_eq_mul, Pi.mul_apply]
          omega)
      have hxr : x ≤ G r := fun l => by
        rw [Subsingleton.elim l i]
        exact hlt.le
      obtain ⟨q, hq, hmax⟩ := regularGrid_floor s hs x
      have hqr : q < r := lt_of_le_of_ne (G.le_iff_le.mp (hq.trans hxr)) (fun he => by
        subst q
        exact (not_le_of_gt hlt) (hq i))
      have hi : IsIso (step A hq) :=
        lemma2_2 (fun z _ => regularGrid_floor s hs z) hgrid hq (fun q' hq' => G.monotone (hmax q' hq'))
      exact (hpred q hqr).of_iso (@asIso _ _ _ _ (step A hq) hi).symm
    · intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro x hx
      exact hx.elim
    · exact ⟨Iso.refl _⟩
  · sorry

def lastAntennaAxis (n : ℕ) (hn : 0 < n) : Fin n :=
  if n % 2 = 0 then ⟨0, hn⟩ else ⟨n - 1, Nat.sub_lt hn (by decide)⟩

/-- Lemma 3.19, pp. 16–17. Alternating directions move an antenna to a prescribed grid point. -/
theorem lemma3_19 (hn : 2 ≤ n) (hpos : 0 < n) (s : ℝ≥0) (hs : 0 < s)
    {A : PM n k} {r t : GridLattice n} (hA : Indecomposable A) (hfp : FinitelyPresented A)
    (hattach : Antenna (regularGrid n s hs) A ⟨0, hpos⟩ r)
    (hmove : ∀ i : Fin n, if i.val % 2 = 0 then t i < r i else r i < t i)
    (hzero : ∀ x : GridLattice n, x ⟨0, hpos⟩ ≤ t ⟨0, hpos⟩ → IsZero (A.obj (regularGrid n s hs x))) :
    ∃ A' : PM n k, Indecomposable A' ∧ FinitelyPresented A' ∧
      Antenna (regularGrid n s hs) A' (lastAntennaAxis n hpos) t ∧
      ∃ U, ThinSet s U ∧ AgreeOutside A A' U := by
  sorry

/-- Lemma 3.20, pp. 17–19. Join adjacent aligned antennas with the gadget enlarged by the two lower
vertices (3,-1) and (4,-1). Their upward maps are identities, and their horizontal map is zero. -/
theorem lemma3_20 (s : ℝ≥0) (hs : 0 < s) {i j : Fin n} (hij : i ≠ j)
    {A B : PM n k} {r : GridLattice n} (hA : Indecomposable A) (hB : Indecomposable B)
    (hfpA : FinitelyPresented A) (hfpB : FinitelyPresented B)
    (hattachA : Antenna (regularGrid n s hs) A i r)
    (hattachB : Antenna (regularGrid n s hs) B i (r - gridAxis j)) :
    ∃ M : PM n k, Indecomposable M ∧ FinitelyPresented M ∧ IsGridExtension (regularGrid n s hs) M ∧
      ∃ U, ThinSet (5 * s) U ∧ AgreeOutside M (A ⊞ B) U := by
  sorry

private theorem presented_grid_zero_below {A : PM n k} (hA : FinitelyPresented A)
    (s : ℝ≥0) (hs : 0 < s) (i : Fin n) :
    ∃ c : ℤ, ∀ x : GridLattice n, x i ≤ c → IsZero (A.obj (regularGrid n s hs x)) := by
  obtain ⟨P⟩ := hA
  obtain ⟨b, hb⟩ : BddBelow (Set.range fun j => P.genGrade j i) := Finite.bddBelow_range _
  have hs' : 0 < (s : ℝ) := NNReal.coe_pos.mpr hs
  refine ⟨⌊b / (s : ℝ)⌋ - 1, fun x hx => ?_⟩
  let p := regularGrid n s hs x
  have hx' : (x i : ℝ) < (⌊b / (s : ℝ)⌋ : ℤ) := by exact_mod_cast (show x i < _ by omega)
  have hpi : p i < b := by
    change (s : ℝ) * (x i : ℝ) < b
    rw [mul_comm, ← lt_div_iff₀ hs']
    exact hx'.trans_le (Int.floor_le _)
  have hgen (j : Fin P.generators) : ¬ P.genGrade j ≤ p := fun hj =>
    (not_le_of_gt hpi) ((hb (Set.mem_range_self j)).trans (hj i))
  let : Subsingleton ((free k (Fin P.generators) P.genGrade).obj p) :=
    ⟨fun x y => Subtype.ext (Finsupp.ext fun j =>
      (((Finsupp.mem_supported' k x.val).mp x.property) j (hgen j)).trans
        ((((Finsupp.mem_supported' k y.val).mp y.property) j (hgen j)).symm))⟩
  let : Subsingleton (A.obj p) := ⟨fun x y => by
    obtain ⟨a, rfl⟩ := P.surjective p x
    obtain ⟨b, rfl⟩ := P.surjective p y
    rw [Subsingleton.elim a b]⟩
  exact ModuleCat.isZero_of_subsingleton _

private theorem tack_interleaved_agree {A B : PM n k} {s : ℝ≥0} (hs : 0 < s)
    (h : ∃ U, ThinSet s U ∧ AgreeOutside A B U) : Interleaved A B s := by
  obtain ⟨U, hU, hAB⟩ := h
  exact lemma3_11 hs hU hAB

private theorem tack_distance_bound {A B : PM n k} {s : ℝ≥0} (h : Interleaved A B s) :
    interleavingDist A B ≤ (s : ℝ≥0∞) :=
  iInf_le_of_le s (iInf_le _ h)

private theorem tack_biprod_distance {A B C D : PM n k} {s : ℝ≥0}
    (hAB : Interleaved A B s) (hCD : Interleaved C D s) :
    interleavingDist (A ⊞ C) (B ⊞ D) ≤ (s : ℝ≥0∞) := by
  have ha : 0 ≤ diagonal n s := fun _ => s.property
  have hs : ∀ i, Interleaved (pairFunction A C i) (pairFunction B D i) s := by
    intro i
    cases i
    · exact hAB
    · exact hCD
  have hi : Interleaved (⨁ pairFunction A C) (⨁ pairFunction B D) s :=
    asymInterleaving_biproduct _ _ _ _ ha ha hs
  have e (X Y : PM n k) : X ⊞ Y ≅ ⨁ pairFunction X Y :=
    (biprod.uniqueUpToIso X Y
      ((Bicone.toBinaryBiconeIsBilimit _).symm (biproduct.isBilimit (pairFunction X Y)))).symm
  exact tack_distance_bound (interleaved_of_iso (e A C).symm (e B D).symm hi)

/-- Lemma 3.1, pp. 8 and 19. Two common-grid indecomposables can be tacked on a regular refinement. -/
theorem lemma3_1 (hn : 2 ≤ n) (s : ℝ≥0) (hs : 0 < s) {A B : PM n k}
    (hA : Indecomposable A) (hB : Indecomposable B)
    (hfpA : FinitelyPresented A) (hfpB : FinitelyPresented B)
    (hgridA : IsGridExtension (regularGrid n s hs) A) (hgridB : IsGridExtension (regularGrid n s hs) B)
    (δ : ℝ≥0) (hδ : 0 < δ) :
    ∃ (t : ℝ≥0) (ht : 0 < t) (M : PM n k),
      Set.range (regularGrid n s hs) ⊆ Set.range (regularGrid n t ht) ∧
      Indecomposable M ∧ FinitelyPresented M ∧ IsGridExtension (regularGrid n t ht) M ∧
      interleavingDist M (A ⊞ B) ≤ (δ : ℝ≥0∞) := by
  have hδ' : 0 < (δ : ℝ) := NNReal.coe_pos.mpr hδ
  obtain ⟨m, hm⟩ := exists_nat_gt ((s : ℝ) / ((δ : ℝ) / 4))
  have hδ4 : 0 < (δ : ℝ) / 4 := by positivity
  have hmpos : 0 < (m : ℝ) := (div_pos (NNReal.coe_pos.mpr hs) hδ4).trans hm
  have hmpos' : (0 : ℝ≥0) < m := by exact_mod_cast hmpos
  let ε : ℝ≥0 := s / (m : ℝ≥0)
  have hε : 0 < ε := div_pos hs hmpos'
  have hεsmall : (ε : ℝ) < (δ : ℝ) / 4 := by
    change (s : ℝ) / (m : ℝ) < (δ : ℝ) / 4
    rw [div_lt_iff₀ hmpos, mul_comm]
    exact (div_lt_iff₀ hδ4).mp hm
  have href := regularGrid_refine_nat (n := n) s ε hs hε m
    (div_mul_cancel₀ s (ne_of_gt hmpos')).symm
  have hn₁ : 1 ≤ n := by omega
  have hn₀ : 0 < n := by omega
  let i₀ : Fin n := ⟨0, hn₀⟩
  let j : Fin n := ⟨1, hn⟩
  have hji : j ≠ i₀ := by intro e; cases Fin.ext_iff.mp e
  have hij : lastAntennaAxis n hn₀ ≠ j := by
    intro e
    have hv := congrArg Fin.val e
    change _ = 1 at hv
    unfold lastAntennaAxis at hv
    split at hv <;> simp at hv
    omega
  obtain ⟨A₁, hhalf, ha₁, hfa₁, hca, hda₁⟩ :=
    lemma3_15 hn₁ ε hε hA hfpA (gridExtension_refine href hgridA)
  obtain ⟨B₁, _, hb₁, hfb₁, hcb, hdb₁⟩ :=
    lemma3_15 hn₁ ε hε hB hfpB (gridExtension_refine href hgridB)
  obtain ⟨A₂, hh, α, ha₂, hfa₂, hta, hda₂⟩ :=
    lemma3_18 hn₁ (ε / 2) hhalf i₀ ha₁ hfa₁ hca
  obtain ⟨B₂, _, β, hb₂, hfb₂, htb, hdb₂⟩ :=
    lemma3_18 hn₁ (ε / 2) hhalf i₀ hb₁ hfb₁ hcb
  let h : ℝ≥0 := (ε / 2) / 5
  obtain ⟨ca, za⟩ := presented_grid_zero_below hfa₂ h hh i₀
  obtain ⟨cb, zb⟩ := presented_grid_zero_below hfb₂ h hh i₀
  let u : GridLattice n := fun i =>
    if i.val % 2 = 0 then min (min (α i) (β i)) (min ca cb) - 2 else max (α i) (β i) + 2
  let r : GridLattice n := u + gridAxis j
  have hud (i : Fin n) (he : i.val % 2 = 0) : u i = min (min (α i) (β i)) (min ca cb) - 2 :=
    ite_eq_left he
  have huu (i : Fin n) (he : i.val % 2 ≠ 0) : u i = max (α i) (β i) + 2 := ite_eq_right he
  have hrd (i : Fin n) : r i ≤ u i + 1 := by
    change u i + (if i = j then 1 else 0) ≤ u i + 1
    split <;> omega
  have hru (i : Fin n) : u i ≤ r i := le_add_gridAxis u j i
  have hr₀ : r i₀ = u i₀ := by simp [r, gridAxis, hji.symm]
  have hmA (i : Fin n) : if i.val % 2 = 0 then r i < α i else α i < r i := by
    split_ifs with he
    · have hl : min (min (α i) (β i)) (min ca cb) ≤ α i := min_le_left _ _ |>.trans (min_le_left _ _)
      have hd := hrd i
      rw [hud i he] at hd
      omega
    · have hl : α i ≤ max (α i) (β i) := le_max_left _ _
      have hu := hru i
      rw [huu i he] at hu
      omega
  have hmB (i : Fin n) : if i.val % 2 = 0 then u i < β i else β i < u i := by
    split_ifs with he
    · have hl : min (min (α i) (β i)) (min ca cb) ≤ β i := min_le_left _ _ |>.trans (min_le_right _ _)
      rw [hud i he]
      omega
    · have hl : β i ≤ max (α i) (β i) := le_max_right _ _
      rw [huu i he]
      omega
  have hu₀ : u i₀ ≤ min ca cb := by
    rw [hud i₀ rfl]
    have := min_le_right (min (α i₀) (β i₀)) (min ca cb)
    omega
  have hzA (x : GridLattice n) (hx : x i₀ ≤ r i₀) :
      IsZero (A₂.obj (regularGrid n h hh x)) := za x (hx.trans (hr₀.le.trans (hu₀.trans (min_le_left _ _))))
  have hzB (x : GridLattice n) (hx : x i₀ ≤ u i₀) :
      IsZero (B₂.obj (regularGrid n h hh x)) := zb x (hx.trans (hu₀.trans (min_le_right _ _)))
  obtain ⟨A₃, ha₃, hfa₃, hta₃, hda₃⟩ := lemma3_19 hn hn₀ h hh ha₂ hfa₂ hta hmA hzA
  obtain ⟨B₃, hb₃, hfb₃, htb₃, hdb₃⟩ := lemma3_19 hn hn₀ h hh hb₂ hfb₂ htb hmB hzB
  have htb₃' : Antenna (regularGrid n h hh) B₃ (lastAntennaAxis n hn₀) (r - gridAxis j) := by
    rw [show r - gridAxis j = u from add_sub_cancel_right u (gridAxis j)]
    exact htb₃
  obtain ⟨M, hM, hfM, hgM, hdM⟩ := lemma3_20 h hh hij ha₃ hb₃ hfa₃ hfb₃ hta₃ htb₃'
  have hεh : ε = h * (10 : ℕ) := by dsimp [h]; ring
  refine ⟨h, hh, M, href.trans (regularGrid_refine_nat ε h hε hh 10 hεh), hM, hfM, hgM, ?_⟩
  have db₁ := tack_biprod_distance (tack_interleaved_agree hhalf hda₁) (tack_interleaved_agree hhalf hdb₁)
  have db₂ := tack_biprod_distance (tack_interleaved_agree hhalf hda₂) (tack_interleaved_agree hhalf hdb₂)
  have db₃ := tack_biprod_distance (tack_interleaved_agree hh hda₃) (tack_interleaved_agree hh hdb₃)
  have hdM := tack_distance_bound (tack_interleaved_agree (show 0 < 5 * h by positivity) hdM)
  have hd₁ := (interleavingDist_triangle (A ⊞ B) (A₁ ⊞ B₁) (A₂ ⊞ B₂)).trans (add_le_add db₁ db₂)
  have hd₂ := (interleavingDist_triangle (A ⊞ B) (A₂ ⊞ B₂) (A₃ ⊞ B₃)).trans (add_le_add hd₁ db₃)
  rw [interleavingDist_dissimilarity.2 (A ⊞ B) (A₃ ⊞ B₃)] at hd₂
  refine (interleavingDist_triangle M (A₃ ⊞ B₃) (A ⊞ B)).trans ((add_le_add hdM hd₂).trans ?_)
  rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_le_coe]
  apply NNReal.coe_le_coe.mp
  push_cast
  change (5 : ℝ) * (((ε : ℝ) / 2) / 5) +
    ((ε : ℝ) / 2 + (ε : ℝ) / 2 + ((ε : ℝ) / 2) / 5) ≤ (δ : ℝ)
  linarith

end P2211_15306

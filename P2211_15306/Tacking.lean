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

private theorem tack_minimal_grid_grade {A : PM n k} (s : ℝ≥0) (hs : 0 < s) (hA : ¬ IsZero A)
    (hgrid : IsGridExtension (regularGrid n s hs) A)
    (hzero : ∀ i : Fin n, ∃ c : ℤ, ∀ x : GridLattice n,
      x i ≤ c → IsZero (A.obj (regularGrid n s hs x))) :
    ∃ r : GridLattice n, ¬ IsZero (A.obj (regularGrid n s hs r)) ∧
      ∀ q : GridLattice n, q < r → IsZero (A.obj (regularGrid n s hs q)) := by
  let G := regularGrid n s hs
  let S : Set (GridLattice n) := {q | ¬ IsZero (A.obj (G q))}
  have hp : S.Nonempty := by
    by_contra h
    apply hA
    apply Functor.isZero A
    intro x
    obtain ⟨q, hq, hmax⟩ := regularGrid_floor s hs x
    have hz : IsZero (A.obj (G q)) := by
      by_contra hqz
      exact h ⟨q, hqz⟩
    have hi : IsIso (step A hq) := lemma2_2 (fun z _ => regularGrid_floor s hs z) hgrid hq
      (fun q' hq' => G.monotone (hmax q' hq'))
    exact hz.of_iso (@asIso _ _ _ _ (step A hq) hi).symm
  obtain ⟨p, hp⟩ := hp
  choose c hc using hzero
  have hlower {q : GridLattice n} (hq : q ∈ S) : c ≤ q := fun i => by
    by_contra hn
    exact hq (hc i q (le_of_lt (lt_of_not_ge hn)))
  let T : Set (GridLattice n) := S ∩ Set.Iic p
  have hfin : T.Finite := (Set.finite_Icc c p).subset (fun q hq => ⟨hlower hq.1, hq.2⟩)
  obtain ⟨r, hr, hmin⟩ := hfin.exists_minimal ⟨p, hp, Set.mem_Iic.mpr le_rfl⟩
  refine ⟨r, hr.1, fun q hqr => ?_⟩
  by_contra hq
  exact (not_le_of_gt hqr) (hmin ⟨hq, Set.mem_Iic.mpr (hqr.le.trans hr.2)⟩ hqr.le)

private theorem tack_splice {P : Type} [PartialOrder P] {S : Set P}
    (X : PMod P k) (Y : PMod S k)
    (hc : ∀ {x y z : P}, x ∈ S → z ∈ S → x ≤ y → y ≤ z → y ∈ S)
    (exit : ∀ {x y : P} (hx : x ∈ S) (_ : y ∉ S) (_ : x ≤ y), Y.obj ⟨x, hx⟩ ⟶ X.obj y)
    (hei : ∀ {x y z : P} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∉ S) (hxy : x ≤ y) (hyz : y ≤ z),
      Y.map (homOfLE (show (⟨x, hx⟩ : S) ≤ ⟨y, hy⟩ from hxy)) ≫ exit hy hz hyz =
        exit hx hz (hxy.trans hyz))
    (hee : ∀ {x y z : P} (hx : x ∈ S) (hy : y ∉ S) (hz : z ∉ S) (hxy : x ≤ y) (hyz : y ≤ z),
      exit hx hy hxy ≫ X.map (homOfLE hyz) = exit hx hz (hxy.trans hyz))
    (hzero : ∀ {x y z : P}, x ∉ S → y ∈ S → z ∉ S → x ≤ y → y ≤ z →
      ∀ h : x ≤ z, X.map (homOfLE h) = 0) :
    ∃ (L : PMod P k) (eI : onSet L S ≅ Y) (eE : onSet L Sᶜ ≅ onSet X Sᶜ),
      ∀ {x y : P} (hx : x ∈ S) (hy : y ∉ S) (hxy : x ≤ y),
        L.map (homOfLE hxy) ≫ eE.hom.app ⟨y, hy⟩ = eI.hom.app ⟨x, hx⟩ ≫ exit hx hy hxy := by
  let obj (x : P) := if hx : x ∈ S then Y.obj ⟨x, hx⟩ else X.obj x
  let eI (x : P) (hx : x ∈ S) : obj x ≅ Y.obj ⟨x, hx⟩ := eqToIso (dite_eq_left hx)
  let eE (x : P) (hx : x ∉ S) : obj x ≅ X.obj x := eqToIso (dite_eq_right hx)
  let map {x y : P} (f : x ⟶ y) : obj x ⟶ obj y :=
    if hx : x ∈ S then
      if hy : y ∈ S then
        (eI x hx).hom ≫ Y.map (homOfLE (show (⟨x, hx⟩ : S) ≤ ⟨y, hy⟩ from leOfHom f)) ≫ (eI y hy).inv
      else
        (eI x hx).hom ≫ exit hx hy (leOfHom f) ≫ (eE y hy).inv
    else if hy : y ∈ S then 0
      else (eE x hx).hom ≫ X.map f ≫ (eE y hy).inv
  let L : PMod P k := {
    obj := obj
    map := map
    map_id := by
      intro x
      by_cases hx : x ∈ S
      · simp only [map, dite_eq_left hx]
        let p : S := ⟨x, hx⟩
        let f : p ⟶ p := homOfLE (leOfHom (𝟙 x))
        have hm : Y.map f = 𝟙 (Y.obj p) :=
          (congrArg (fun g : p ⟶ p => Y.map g) (Subsingleton.elim f (𝟙 p))).trans (Y.map_id p)
        exact (congrArg (fun g : Y.obj p ⟶ Y.obj p => (eI x hx).hom ≫ g ≫ (eI x hx).inv) hm).trans
          ((congrArg ((eI x hx).hom ≫ ·) (Category.id_comp (eI x hx).inv)).trans (eI x hx).hom_inv_id)
      · simp only [map, dite_eq_right hx]
        rw [X.map_id, Category.id_comp, Iso.hom_inv_id]
    map_comp := by
      intro x y z f g
      have hxy : x ≤ y := leOfHom f
      have hyz : y ≤ z := leOfHom g
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> by_cases hz : z ∈ S
      · simp only [map, dite_eq_left hx, dite_eq_left hy, dite_eq_left hz, Category.assoc, Iso.inv_hom_id_assoc]
        congr 1
        rw [← Functor.map_comp_assoc]
        congr 2
      · simp only [map, dite_eq_left hx, dite_eq_left hy, dite_eq_right hz, Category.assoc, Iso.inv_hom_id_assoc]
        rw [← Category.assoc (Y.map _) (exit hy hz hyz), hei hx hy hz hxy hyz]
      · exact (hy (hc hx hz hxy hyz)).elim
      · simp only [map, dite_eq_left hx, dite_eq_right hy, dite_eq_right hz, Category.assoc, Iso.inv_hom_id_assoc]
        rw [← Category.assoc (exit hx hy hxy) (X.map g)]
        exact congrArg (fun f => (eI x hx).hom ≫ f ≫ (eE z hz).inv) (hee hx hy hz hxy hyz).symm
      · simp only [map, dite_eq_right hx, dite_eq_left hy, dite_eq_left hz, zero_comp]
      · simp only [map, dite_eq_right hx, dite_eq_left hy, dite_eq_right hz, zero_comp]
        rw [show X.map (f ≫ g) = 0 by exact hzero hx hy hz hxy hyz (leOfHom (f ≫ g)), zero_comp, comp_zero]
      · simp only [map, dite_eq_right hx, dite_eq_right hy, dite_eq_left hz, comp_zero]
      · simp only [map, dite_eq_right hx, dite_eq_right hy, dite_eq_right hz, Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp] }
  refine ⟨L, NatIso.ofComponents (fun x => eI x.val x.property) ?_,
    NatIso.ofComponents (fun x => eE x.val x.property) ?_, ?_⟩
  · intro x y f
    change map (x := x.val) (y := y.val) ((intoPoset S).map f) ≫ (eI y.val y.property).hom = (eI x.val x.property).hom ≫ Y.map f
    simp only [map, dite_eq_left x.property, dite_eq_left y.property, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact congrArg (fun g => (eI x.val x.property).hom ≫ Y.map g) (Subsingleton.elim _ f)
  · intro x y f
    change map (x := x.val) (y := y.val) ((intoPoset Sᶜ).map f) ≫ (eE y.val y.property).hom =
      (eE x.val x.property).hom ≫ X.map ((intoPoset Sᶜ).map f)
    have hx : x.val ∉ S := x.property
    have hy : y.val ∉ S := y.property
    simp only [map, dite_eq_right hx, dite_eq_right hy, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  · intro x y hx hy hxy
    change map (homOfLE hxy) ≫ (eE y hy).hom = (eI x hx).hom ≫ exit hx hy hxy
    simp only [map, dite_eq_left hx, dite_eq_right hy, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem tack_monic_cover {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (F : Q ⥤ P) (M : PMod P k) (h : Indecomposable (F ⋙ M))
    (hc : ∀ x : P, ∃ y : Q,
      (∃ f : x ⟶ F.obj y, Mono (M.map f)) ∨ (∃ f : F.obj y ⟶ x, Epi (M.map f))) :
    Indecomposable M := by
  let R := (Functor.whiskeringLeft Q P (ModuleCat.{0} k)).obj F
  refine ⟨fun hz => h.1 (Functor.isZero _ (fun y => hz.obj (F.obj y))), ?_⟩
  have peel (U V : PMod P k) (e : M ≅ U ⊞ V) (hz : IsZero (F ⋙ U)) : IsZero U := by
    let i : U ⟶ M := biprod.inl ≫ e.inv
    let p : M ⟶ U := e.hom ≫ biprod.fst
    have hp : i ≫ p = 𝟙 U := by simp [i, p]
    apply Functor.isZero U
    intro x
    obtain ⟨y, hxy | hyx⟩ := hc x
    · obtain ⟨f, hf⟩ := hxy
      let : Mono (M.map f) := hf
      have hz' : IsZero (U.obj (F.obj y)) := hz.obj y
      have hi : i.app x = 0 := by
        apply (cancel_mono (M.map f)).mp
        rw [← i.naturality f, hz'.eq_of_src (i.app (F.obj y)) 0, comp_zero, zero_comp]
      apply (IsZero.iff_id_eq_zero _).mpr
      have heq := congrArg (fun t : U ⟶ U => t.app x) hp
      change i.app x ≫ p.app x = 𝟙 (U.obj x) at heq
      rw [hi, zero_comp] at heq
      exact heq.symm
    · obtain ⟨f, hf⟩ := hyx
      let : Epi (M.map f) := hf
      have hz' : IsZero (U.obj (F.obj y)) := hz.obj y
      have hp' : p.app x = 0 := by
        apply (cancel_epi (M.map f)).mp
        rw [p.naturality f, hz'.eq_of_tgt (p.app (F.obj y)) 0, zero_comp, comp_zero]
      apply (IsZero.iff_id_eq_zero _).mpr
      have heq := congrArg (fun t : U ⟶ U => t.app x) hp
      change i.app x ≫ p.app x = 𝟙 (U.obj x) at heq
      rw [hp', comp_zero] at heq
      exact heq.symm
  intro U V e
  letI : PreservesBinaryBiproduct U V R := preservesBinaryBiproduct_of_preservesBinaryProduct R
  rcases h.2 (F ⋙ U) (F ⋙ V) (R.mapIso e ≪≫ Functor.mapBiprod R U V) with hU | hV
  · exact Or.inl (peel U V e hU)
  · exact Or.inr (peel V U (e ≪≫ biprod.braiding U V) hV)

private theorem tack_iso_indecomposable {P : Type} [PartialOrder P] {X Y : PMod P k}
    (e : X ≅ Y) (h : Indecomposable X) : Indecomposable Y := by
  refine ⟨fun hY => h.1 (hY.of_iso e), fun U V hY => h.2 U V (e ≪≫ hY)⟩

private theorem tack_grid_step_iso {A : PM n k} (s : ℝ≥0) (hs : 0 < s)
    (hgrid : IsGridExtension (regularGrid n s hs) A) {x y : Grade n} (hxy : x ≤ y)
    (h : (fun i => ⌊x i / (s : ℝ)⌋ : GridLattice n) = (fun i => ⌊y i / (s : ℝ)⌋)) :
    IsIso (step A hxy) := by
  apply lemma2_2 (fun r _ => regularGrid_floor s hs r) hgrid hxy
  intro p hp
  exact (regularFloor_le_iff s hs x p).mp (h ▸ (regularFloor_le_iff s hs y p).mpr hp)

private theorem tack_cell_iff (s : ℝ≥0) (hs : 0 < s) (x : Grade n) (z : GridLattice n) :
    (fun i => ⌊x i / (s : ℝ)⌋ : GridLattice n) = z ↔
      ∀ i, regularGrid n s hs z i ≤ x i ∧ x i < regularGrid n s hs z i + s := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  change ⌊x i / (s : ℝ)⌋ = z i ↔
    (s : ℝ) * (z i : ℝ) ≤ x i ∧ x i < (s : ℝ) * (z i : ℝ) + s
  have h := NNReal.coe_pos.mpr hs
  rw [Int.floor_eq_iff, le_div_iff₀ h, div_lt_iff₀ h]
  simp only [add_mul, one_mul, mul_comm (z i : ℝ) (s : ℝ)]

private theorem tack_refined_cell (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t)
    (m : ℕ) (hst : s = t * m) (z q : GridLattice n) :
    (fun i => ⌊(regularGrid n t ht z) i / (s : ℝ)⌋ : GridLattice n) = q ↔
      ∀ i, (m : ℤ) * q i ≤ z i ∧ z i < (m : ℤ) * q i + (m : ℤ) := by
  rw [tack_cell_iff s hs]
  apply forall_congr'
  intro i
  have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  change (s : ℝ) * (q i : ℝ) ≤ (t : ℝ) * (z i : ℝ) ∧
    (t : ℝ) * (z i : ℝ) < (s : ℝ) * (q i : ℝ) + s ↔ _
  have he : (s : ℝ) = (t : ℝ) * (m : ℝ) := by exact_mod_cast hst
  rw [he, mul_assoc, ← mul_add, mul_le_mul_iff_right₀ ht', mul_lt_mul_iff_right₀ ht']
  constructor <;> intro h <;> exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

private theorem tack_map_between {P Q : Type} [PartialOrder P] [PartialOrder Q] {M : PMod P k}
    (F H : Q ⥤ P) (hf : ∀ y, F.obj y ≤ H.obj y) (hi : ∀ y, IsIso (M.map (homOfLE (hf y)))) :
    Nonempty (F ⋙ M ≅ H ⋙ M) := by
  refine ⟨NatIso.ofComponents (fun y => @asIso _ _ _ _ (M.map (homOfLE (hf y))) (hi y)) ?_⟩
  intro a b f
  change M.map (F.map f) ≫ M.map (homOfLE (hf b)) = M.map (homOfLE (hf a)) ≫ M.map (H.map f)
  rw [← M.map_comp, ← M.map_comp]
  congr 1

private theorem tack_sample_cover {A : PM n k} (s t : ℝ≥0) (hs : 0 < s) (ht : 0 < t)
    (m : ℕ) (hm : 0 < m) (hst : s = t * m)
    (hgrid : IsGridExtension (regularGrid n s hs) A) :
    let _ : SmallCategory (GridLattice n) := Preorder.smallCategory (GridLattice n)
    ∃ (u : Grade n → GridLattice n) (hu : Monotone u),
      (∀ x i, u x i = (m : ℤ) * ⌊x i / (s : ℝ)⌋ + ((m : ℤ) - 1)) ∧
      Nonempty (hu.functor ⋙ restrict (regularGrid n t ht) A ≅ A) ∧
      ∀ z : GridLattice n, ∃ h : z ≤ u (regularGrid n t ht z),
        IsIso ((restrict (regularGrid n t ht) A).map (homOfLE h)) := by
  let : SmallCategory (GridLattice n) := Preorder.smallCategory (GridLattice n)
  let G := regularGrid n s hs
  let H := regularGrid n t ht
  let q (x : Grade n) : GridLattice n := fun i => ⌊x i / (s : ℝ)⌋
  let u (x : Grade n) : GridLattice n := fun i => (m : ℤ) * q x i + ((m : ℤ) - 1)
  have hu : Monotone u := fun _ _ h i =>
    add_le_add_left (mul_le_mul_of_nonneg_left (regularFloor_mono s h i) (Int.natCast_nonneg _)) _
  have hq (x : Grade n) : q (H (u x)) = q x := by
    apply (tack_refined_cell s t hs ht m hst _ _).mpr
    intro i
    have hm' : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
    change (m : ℤ) * q x i ≤ (m : ℤ) * q x i + ((m : ℤ) - 1) ∧
      (m : ℤ) * q x i + ((m : ℤ) - 1) < (m : ℤ) * q x i + (m : ℤ)
    omega
  have hb (x : Grade n) : G (q x) ≤ x := (regularFloor_le_iff s hs x _).mp le_rfl
  have hc (x : Grade n) : G (q x) ≤ H (u x) :=
    (regularFloor_le_iff s hs _ _).mp (show q x ≤ q (H (u x)) by rw [hq x])
  let F := ((regularFloor_mono (n := n) s).functor ⋙ G.monotone.functor)
  let E := (hu.functor ⋙ H.monotone.functor)
  have h1 (x : Grade n) : IsIso (A.map (homOfLE (show F.obj x ≤ x from hb x))) :=
    tack_grid_step_iso s hs hgrid (hb x) (regularFloor_grid s hs (q x))
  have h2 (x : Grade n) : IsIso (A.map (homOfLE (show F.obj x ≤ E.obj x from hc x))) :=
    tack_grid_step_iso s hs hgrid (hc x) ((regularFloor_grid s hs (q x)).trans (hq x).symm)
  obtain ⟨e1⟩ := tack_map_between (M := A) F (𝟭 _) hb h1
  obtain ⟨e2⟩ := tack_map_between (M := A) F E hc h2
  refine ⟨u, hu, fun _ _ => rfl, ⟨e2.symm ≪≫ e1⟩, fun z => ?_⟩
  have h (i : Fin n) : z i < (m : ℤ) * q (H z) i + (m : ℤ) :=
    ((tack_refined_cell s t hs ht m hst z _).mp rfl i).2
  have hle : z ≤ u (H z) := fun i => by
    change z i ≤ (m : ℤ) * q (H z) i + ((m : ℤ) - 1)
    have hi := h i
    omega
  exact ⟨hle, tack_grid_step_iso s hs hgrid (H.monotone hle) (hq (H z)).symm⟩

private theorem tack_grid_unit_iso {P : Type} [PartialOrder P] (G : GridEmbedding P n) (X : PMod P k) :
    IsIso (G.monotone.functor.lanUnit.app X) := by
  let F := G.monotone.functor
  let hF : F.FullyFaithful := {
    preimage := fun f => homOfLE (G.le_iff_le.mp (leOfHom f))
    map_preimage := fun _ => Subsingleton.elim _ _
    preimage_map := fun _ => Subsingleton.elim _ _ }
  let : F.Full := hF.full
  let : F.Faithful := hF.faithful
  exact inferInstanceAs (IsIso (F.lanUnit.app X))

private theorem tack_extend_indecomposable (s : ℝ≥0) (hs : 0 < s) {X : PMod (GridLattice n) k}
    (hX : Indecomposable X) : Indecomposable ((extend (regularGrid n s hs)).obj X) := by
  let : SmallCategory (GridLattice n) := Preorder.smallCategory (GridLattice n)
  let G := regularGrid n s hs
  let Y := (extend G).obj X
  let u : X ⟶ G.monotone.functor ⋙ Y := G.monotone.functor.lanUnit.app X
  let : IsIso u := tack_grid_unit_iso G X
  let e := asIso u
  apply tack_monic_cover G.monotone.functor Y (tack_iso_indecomposable e hX)
  intro x
  obtain ⟨z, hz, hm⟩ := regularGrid_floor s hs x
  have h : IsIso (step Y hz) := lemma2_2 (fun r _ => regularGrid_floor s hs r) ⟨X, ⟨Iso.refl _⟩⟩
    hz (fun p hp => G.monotone (hm p hp))
  exact ⟨z, Or.inr ⟨homOfLE hz, by change Epi (step Y hz); infer_instance⟩⟩

private theorem tack_unit_iso (s : ℝ≥0) (hs : 0 < s) (X : PMod (GridLattice n) k) (x : GridLattice n) :
    let _ : SmallCategory (GridLattice n) := Preorder.smallCategory (GridLattice n)
    Nonempty (X.obj x ≅ ((extend (regularGrid n s hs)).obj X).obj (regularGrid n s hs x)) := by
  let : SmallCategory (GridLattice n) := Preorder.smallCategory (GridLattice n)
  let G := regularGrid n s hs
  let Y := (extend G).obj X
  let u : X ⟶ G.monotone.functor ⋙ Y := G.monotone.functor.lanUnit.app X
  let : IsIso u := tack_grid_unit_iso G X
  exact ⟨(asIso u).app x⟩

private theorem tack_pfd_extend (s : ℝ≥0) (hs : 0 < s) {X : PMod (GridLattice n) k}
    (hX : P2208_00300.PFD X) : P2208_00300.PFD ((extend (regularGrid n s hs)).obj X) := by
  let : SmallCategory (GridLattice n) := Preorder.smallCategory (GridLattice n)
  obtain ⟨e⟩ := tack_extend_floor_iso (regularGrid n s hs) (regularFloor_mono s) (regularFloor_le_iff s hs) X
  intro x
  let : Module.Finite k (((regularFloor_mono (n := n) s).functor ⋙ X).obj x) := hX _
  exact Module.Finite.of_injective (e.inv.app x).hom ((ModuleCat.mono_iff_injective _).mp inferInstance)


/-- Lemma 3.15, pp. 14–15. A local replacement on a half-mesh refinement creates a thin corner. -/
theorem lemma3_15 (hn : 1 ≤ n) (s : ℝ≥0) (hs : 0 < s) {A : PM n k}
    (hA : Indecomposable A) (hfp : FinitelyPresented A) (hgrid : IsGridExtension (regularGrid n s hs) A) :
    ∃ (A' : PM n k) (hhalf : 0 < s / 2), Indecomposable A' ∧ FinitelyPresented A' ∧
      ThinCorner (regularGrid n (s / 2) hhalf) A' ∧
      ∃ U, ThinSet (s / 2) U ∧ AgreeOutside A A' U := by
  let : SmallCategory (GridLattice n) := Preorder.smallCategory (GridLattice n)
  have ht : 0 < s / 2 := div_pos hs (by norm_num)
  let t := s / 2
  let G := regularGrid n s hs
  let H := regularGrid n t ht
  let X := restrict H A
  have hst : s = t * (2 : ℕ) := by norm_num [t]
  obtain ⟨r, hr, hpred⟩ := tack_minimal_grid_grade s hs hA.1 hgrid (presented_grid_zero_below hfp s hs)
  let a : GridLattice n := fun i => 2 * r i
  have har : H a = G r := by
    funext i
    change (((s / 2 : ℝ≥0) : ℝ)) * ((2 * r i : ℤ) : ℝ) = (s : ℝ) * (r i : ℝ)
    push_cast
    ring
  have ha : ¬ IsZero (X.obj a) := by
    change ¬ IsZero (A.obj (H a))
    rwa [har]
  have hstrict (z : GridLattice n) (hz : z < a) : IsZero (X.obj z) := by
    let q : GridLattice n := fun i => ⌊H z i / (s : ℝ)⌋
    have hq : G q ≤ H z := (regularFloor_le_iff s hs _ _).mp le_rfl
    have hqr : q ≤ r := G.le_iff_le.mp (hq.trans ((H.monotone hz.le).trans (le_of_eq har)))
    have hlt : q < r := lt_of_le_of_ne hqr (fun he => by
      have hmem := (tack_refined_cell s t hs ht 2 hst z r).mp he
      exact (not_le_of_gt hz) (fun i => (hmem i).1))
    have hm : IsIso (step A hq) := tack_grid_step_iso s hs hgrid hq (regularFloor_grid s hs q)
    exact (hpred q hlt).of_iso (@asIso _ _ _ _ (step A hq) hm).symm
  have hv : ∃ v : X.obj a, v ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (ModuleCat.isZero_iff_subsingleton.mpr ⟨fun x y => (h x).trans (h y).symm⟩)
  obtain ⟨v, hv⟩ := hv
  let η : ModuleCat.of k k ⟶ X.obj a := ModuleCat.ofHom ((LinearMap.id : k →ₗ[k] k).smulRight v)
  have hη : Mono η := (ModuleCat.mono_iff_injective _).mpr (smul_left_injective k hv)
  let S : Set (GridLattice n) := {a}
  let Y : PMod S k := (Functor.const S).obj (ModuleCat.of k k)
  let exit {x y : GridLattice n} (hx : x ∈ S) (_ : y ∉ S) (hxy : x ≤ y) :
      Y.obj ⟨x, hx⟩ ⟶ X.obj y :=
    η ≫ X.map (homOfLE ((show x = a from hx) ▸ hxy))
  obtain ⟨L, eI, eE, he⟩ := tack_splice X Y (exit := @exit) (by
      intro x y z hx hz hxy hyz
      have ex : x = a := hx
      have ez : z = a := hz
      exact le_antisymm (hyz.trans (le_of_eq ez)) ((le_of_eq ex.symm).trans hxy)) (by
      intro x y z hx hy hz hxy hyz
      change 𝟙 _ ≫ _ = _
      rw [Category.id_comp]) (by
      intro x y z hx hy hz hxy hyz
      dsimp only [exit]
      rw [Category.assoc, ← X.map_comp]
      congr 2) (by
      intro x y z hx hy hz hxy hyz h
      have ey : y = a := hy
      have hx' : x ≠ a := hx
      exact (hstrict x (lt_of_le_of_ne (ey ▸ hxy) hx')).eq_of_src _ _)
  obtain ⟨u, hu, hu', ⟨eU⟩, htop⟩ := tack_sample_cover s t hs ht 2 (by decide) hst hgrid
  let i : Fin n := ⟨0, hn⟩
  have houts (x : Grade n) : u x ∉ S := by
    intro hz
    have eq : u x = a := hz
    have hh := congrFun eq i
    rw [hu'] at hh
    change (2 : ℤ) * ⌊x i / (s : ℝ)⌋ + ((2 : ℤ) - 1) = 2 * r i at hh
    omega
  let E : Grade n ⥤ ↥Sᶜ :=
    (show Monotone (fun x => (⟨u x, houts x⟩ : ↥Sᶜ)) from fun _ _ h => hu h).functor
  have hL : Indecomposable L := by
    have hL' : Indecomposable (hu.functor ⋙ L) :=
      tack_iso_indecomposable (eU.symm ≪≫ (Functor.isoWhiskerLeft E eE).symm) hA
    apply tack_monic_cover hu.functor L hL'
    intro z
    obtain ⟨hz, hi⟩ := htop z
    refine ⟨H z, Or.inl ⟨homOfLE hz, ?_⟩⟩
    by_cases hz' : z ∈ S
    · have ez : z = a := hz'
      subst z
      let : Mono η := hη
      let : IsIso (X.map (homOfLE hz)) := hi
      have ht' := he (show a ∈ S from rfl) (houts (H a)) hz
      have hm : Mono (L.map (homOfLE hz) ≫ eE.hom.app ⟨u (H a), houts (H a)⟩) := by
        rw [ht']
        change Mono (eI.hom.app _ ≫ η ≫ X.map (homOfLE hz))
        infer_instance
      let : Mono _ := hm
      exact mono_of_mono_fac (rfl : L.map (homOfLE hz) ≫ eE.hom.app ⟨u (H a), houts (H a)⟩ = _)
    · have h := (NatIso.isIso_map_iff eE
        (homOfLE (show (⟨z, hz'⟩ : ↥Sᶜ) ≤ ⟨u (H z), houts (H z)⟩ from hz))).mpr hi
      let : IsIso (L.map (homOfLE hz)) := h
      infer_instance
  let B := (extend H).obj L
  have hBg : IsGridExtension H B := ⟨L, ⟨Iso.refl _⟩⟩
  have hB : Indecomposable B := tack_extend_indecomposable t ht hL
  have hPFDL : P2208_00300.PFD L := by
    intro z
    by_cases hz : z ∈ S
    · let : Module.Finite k (Y.obj ⟨z, hz⟩) := inferInstanceAs (Module.Finite k k)
      exact Module.Finite.of_injective (eI.hom.app ⟨z, hz⟩).hom
        ((ModuleCat.mono_iff_injective _).mp inferInstance)
    · let : Module.Finite k ((onSet X Sᶜ).obj ⟨z, hz⟩) := finitelyPresented_pfd hfp (H z)
      exact Module.Finite.of_injective (eE.hom.app ⟨z, hz⟩).hom
        ((ModuleCat.mono_iff_injective _).mp inferInstance)
  have hPFDB : P2208_00300.PFD B := tack_pfd_extend t ht hPFDL
  have href : Set.range G ⊆ Set.range H := by
    rintro _ ⟨z, rfl⟩
    refine ⟨fun i => 2 * z i, ?_⟩
    funext j
    change (((s / 2 : ℝ≥0) : ℝ)) * ((2 * z j : ℤ) : ℝ) = (s : ℝ) * (z j : ℝ)
    push_cast
    ring
  let counit := (H.monotone.functor.lanAdjunction (ModuleCat.{0} k)).counit.app A
  let eA := @asIso _ _ _ _ counit (restrictExtend_iso (gridExtension_refine href hgrid))
  let D : Finset (GridLattice n) := {a}
  have hDS : (D : Set (GridLattice n)) = S := by ext; simp [D, S]
  let U := gridCellUnion t ht S
  have hAB : AgreeOutside A B U := by
    obtain ⟨ee⟩ := regularExtend_agree t ht S ⟨eE.symm⟩
    change AgreeOutside A B (gridCellUnion t ht S)
    exact ⟨(Functor.isoWhiskerLeft (intoPoset Uᶜ) eA.symm) ≪≫ ee⟩
  have hfpB := tack_finite_patch hn t ht D hfp hPFDB hBg (by simpa only [hDS] using hAB)
  have hthin : ThinSet t U := by
    suffices hthin : ThinSet (1 * t) U by simpa only [one_mul] using hthin
    apply lemma3_9 t ht S 1
    intro z hz hz'
    have ez : z = a := hz
    have ez' : z + (fun _ => (1 : ℤ)) = a := hz'
    have hn₀ := congrFun (ez'.trans ez.symm) i
    change z i + 1 = z i at hn₀
    omega
  refine ⟨B, ht, hB, hfpB, ⟨hBg, a, ?_, ?_⟩, U, hthin, hAB⟩
  · exact ⟨((tack_unit_iso t ht L a).some).symm ≪≫ eI.app ⟨a, rfl⟩⟩
  · intro z hz
    have hzo : z ∉ S := ne_of_lt hz
    exact (hstrict z hz).of_iso (((tack_unit_iso t ht L z).some).symm ≪≫ eE.app ⟨z, hzo⟩)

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

private theorem tack_two_cover {P : Type} [PartialOrder P] (L : PMod P k) {S T : Set P}
    (hST : ∀ x : P, x ∈ S ∨ x ∈ T) (hS : Indecomposable (onSet L S))
    (hT : Indecomposable (onSet L T)) {p : P} (hpS : p ∈ S) (hpT : p ∈ T)
    (hp : ¬ IsZero (L.obj p)) : Indecomposable L := by
  refine ⟨fun hz => hp (hz.obj p), ?_⟩
  have split (U : Set P) (X Y : PMod P k) (e : L ≅ X ⊞ Y) :
      Nonempty (onSet L U ≅ onSet X U ⊞ onSet Y U) := by
    let R := (Functor.whiskeringLeft U P (ModuleCat.{0} k)).obj (intoPoset U)
    let : PreservesBinaryBiproduct X Y R := preservesBinaryBiproduct_of_preservesBinaryProduct R
    exact ⟨R.mapIso e ≪≫ R.mapBiprod X Y⟩
  have peel (X Y : PMod P k) (e : L ≅ X ⊞ Y) (hX : IsZero (onSet X S)) : IsZero X := by
    rcases hT.2 _ _ (split T X Y e).some with hXT | hYT
    · exact Functor.isZero _ fun x => (hST x).elim (fun hx => hX.obj ⟨x, hx⟩) (fun hx => hXT.obj ⟨x, hx⟩)
    · exfalso
      let R := (evaluation P (ModuleCat.{0} k)).obj p
      let : PreservesBinaryBiproduct X Y R := preservesBinaryBiproduct_of_preservesBinaryProduct R
      apply hp
      change IsZero (R.obj L)
      apply IsZero.of_iso _ (R.mapIso e ≪≫ R.mapBiprod X Y)
      rw [IsZero.iff_id_eq_zero]
      apply biprod.hom_ext'
      · exact (hX.obj ⟨p, hpS⟩).eq_of_src _ _
      · exact (hYT.obj ⟨p, hpT⟩).eq_of_src _ _
  intro X Y e
  rcases hS.2 _ _ (split S X Y e).some with hX | hY
  · exact Or.inl (peel X Y e hX)
  · exact Or.inr (peel Y X (e ≪≫ biprod.braiding X Y) hY)

private theorem tack_splice_terminal {P : Type} [PartialOrder P] {a b c : P}
    (hab : a ≤ b) (hbc : b ≤ c) (hnb : ¬ c ≤ b)
    (X : PMod P k) (Y : PMod (Set.Icc a c) k)
    (hX : ∀ {x y : P}, x ≤ y → y ∈ Set.Icc a b → x ∉ Set.Icc a b → IsZero (X.obj x))
    (hY : ∀ (x : Set.Icc a c), x.val ∉ Set.Icc a b →
      IsIso (Y.map (homOfLE (show x ≤ ⟨c, hab.trans hbc, le_rfl⟩ from x.property.2))))
    (hIso : ∀ x : Set.Icc a c, IsIso (X.map (homOfLE x.property.1)))
    (e : Y.obj ⟨c, hab.trans hbc, le_rfl⟩ ≅ X.obj a) :
    ∃ (L : PMod P k) (eE : onSet L (Set.Icc a b)ᶜ ≅ onSet X (Set.Icc a b)ᶜ)
      (eT : onSet L (Set.Icc a c) ≅ Y),
      ∀ {x y : P} (hx : x ∈ Set.Icc a b) (hy : y ∉ Set.Icc a b) (hxy : x ≤ y),
        L.map (homOfLE hxy) ≫ eE.hom.app ⟨y, hy⟩ =
          eT.hom.app ⟨x, hx.1, hx.2.trans hbc⟩ ≫
          Y.map (homOfLE (show (⟨x, hx.1, hx.2.trans hbc⟩ : Set.Icc a c) ≤ ⟨c, hab.trans hbc, le_rfl⟩ from hx.2.trans hbc)) ≫
          e.hom ≫ X.map (homOfLE (hx.1.trans hxy)) := by
  let S := Set.Icc a b
  let T := Set.Icc a c
  let top : T := ⟨c, hab.trans hbc, le_rfl⟩
  let F : S ⥤ T := (show Monotone (fun x : S => (⟨x.val, x.property.1, x.property.2.trans hbc⟩ : T)) from
    fun _ _ h => h).functor
  let t (x : T) : Y.obj x ⟶ Y.obj top := Y.map (homOfLE x.property.2)
  let u (x : T) : X.obj a ⟶ X.obj x.val := X.map (homOfLE x.property.1)
  have ht {x y : T} (f : x ⟶ y) : Y.map f ≫ t y = t x := by
    dsimp only [t]
    rw [← Y.map_comp]
    congr 1
  have hu {x y : T} (f : x ⟶ y) : u x ≫ X.map (homOfLE (show x.val ≤ y.val from leOfHom f)) = u y := by
    dsimp only [u]
    rw [← X.map_comp]
    congr 1
  let exit {x y : P} (hx : x ∈ S) (_ : y ∉ S) (hxy : x ≤ y) :
      (F ⋙ Y).obj ⟨x, hx⟩ ⟶ X.obj y :=
    t (F.obj ⟨x, hx⟩) ≫ e.hom ≫ X.map (homOfLE (hx.1.trans hxy))
  obtain ⟨L, eI, eE, he⟩ := tack_splice X (F ⋙ Y) (exit := @exit) (by
    intro x y z hx hz hxy hyz
    exact ⟨hx.1.trans hxy, hyz.trans hz.2⟩) (by
    intro x y z hx hy hz hxy hyz
    change Y.map (F.map (homOfLE hxy)) ≫ _ = _
    simp only [exit, ← Category.assoc, ht]) (by
    intro x y z hx hy hz hxy hyz
    simp only [exit, Category.assoc, ← X.map_comp]
    congr 3) (by
    intro x y z hx hy hz hxy hyz h
    exact (hX hxy hy hx).eq_of_src _ _)
  let et (x : T) : L.obj x.val ≅ Y.obj x := if hx : x.val ∈ S then
    eI.app ⟨x.val, hx⟩
    else eE.app ⟨x.val, hx⟩ ≪≫ (@asIso _ _ _ _ (u x) (hIso x)).symm ≪≫ e.symm ≪≫
      (@asIso _ _ _ _ (t x) (hY x hx)).symm
  have hpos (x : T) (hx : x.val ∈ S) : (et x).hom = (eI.app ⟨x.val, hx⟩).hom := by
    exact congrArg Iso.hom (dite_eq_left hx)
  have heta (x : T) (hx : x.val ∉ S) : (et x).hom ≫ t x ≫ e.hom ≫ u x = eE.hom.app ⟨x.val, hx⟩ := by
    let v := @asIso _ _ _ _ (u x) (hIso x)
    let w := @asIso _ _ _ _ (t x) (hY x hx)
    have hh : et x = eE.app ⟨x.val, hx⟩ ≪≫ v.symm ≪≫ e.symm ≪≫ w.symm := dite_eq_right hx
    let ee : L.obj x.val ⟶ X.obj x.val := eE.hom.app ⟨x.val, hx⟩
    change (et x).hom ≫ t x ≫ e.hom ≫ u x = ee
    have h₁ : (et x).hom ≫ t x ≫ e.hom ≫ u x = ee ≫ v.inv ≫ e.inv ≫ w.inv ≫ w.hom ≫ e.hom ≫ v.hom :=
      (congrArg (fun f : L.obj x.val ⟶ Y.obj x => f ≫ t x ≫ e.hom ≫ u x) (congrArg Iso.hom hh)).trans
        (by simp only [Iso.trans_hom]; rfl)
    have h₂ : ee ≫ v.inv ≫ e.inv ≫ w.inv ≫ w.hom ≫ e.hom ≫ v.hom = ee ≫ v.inv ≫ v.hom := by
      simp only [Iso.inv_hom_id_assoc]
    have h₃ : ee ≫ v.inv ≫ v.hom = ee :=
      (congrArg (ee ≫ ·) v.inv_hom_id).trans (Category.comp_id ee)
    exact h₁.trans (h₂.trans h₃)
  have hcancel (y : T) (hy : y.val ∉ S) {W : ModuleCat k} {f g : W ⟶ Y.obj y}
      (h : f ≫ t y ≫ e.hom ≫ u y = g ≫ t y ≫ e.hom ≫ u y) : f = g := by
    let : IsIso (t y) := hY y hy
    let : IsIso (u y) := hIso y
    exact (cancel_mono _).mp h
  refine ⟨L, eE, NatIso.ofComponents et ?_, ?_⟩
  · intro x y f
    have hxy : x.val ≤ y.val := leOfHom f
    change L.map (homOfLE hxy) ≫ (et y).hom = (et x).hom ≫ Y.map f
    by_cases hx : x.val ∈ S <;> by_cases hy : y.val ∈ S
    · have eₓ := hpos x hx
      have eᵧ := hpos y hy
      rw [eₓ, eᵧ]
      exact eI.hom.naturality (homOfLE (show (⟨x.val, hx⟩ : S) ≤ ⟨y.val, hy⟩ from hxy))
    · apply hcancel y hy
      let m : L.obj x.val ⟶ L.obj y.val := L.map (homOfLE hxy)
      let ey : L.obj y.val ⟶ X.obj y.val := eE.hom.app ⟨y.val, hy⟩
      have hm : m ≫ ey = (et x).hom ≫ t x ≫ e.hom ≫ u y :=
        (he hx hy hxy).trans (congrArg (fun v : L.obj x.val ⟶ Y.obj x => v ≫ t x ≫ e.hom ≫ u y) (hpos x hx).symm)
      calc
        _ = m ≫ ey := Eq.trans (Category.assoc m _ _) (congrArg (m ≫ ·) (heta y hy))
        _ = _ := hm.trans (by
          rw [Category.assoc (et x).hom (Y.map f), ← Category.assoc (Y.map f), ht])
    · exact (hx ⟨x.property.1, hxy.trans hy.2⟩).elim
    · apply hcancel y hy
      let m : L.obj x.val ⟶ L.obj y.val := L.map (homOfLE hxy)
      let ex : L.obj x.val ⟶ X.obj x.val := eE.hom.app ⟨x.val, hx⟩
      let ey : L.obj y.val ⟶ X.obj y.val := eE.hom.app ⟨y.val, hy⟩
      let g : X.obj x.val ⟶ X.obj y.val := X.map (homOfLE hxy)
      have hm : m ≫ ey = ex ≫ g :=
        eE.hom.naturality (homOfLE (show (⟨x.val, hx⟩ : ↥Sᶜ) ≤ ⟨y.val, hy⟩ from hxy))
      have ha : ex ≫ g = (et x).hom ≫ t x ≫ e.hom ≫ u y := by
        have heq : (u x) ≫ g = u y := hu f
        change eE.hom.app ⟨x.val, hx⟩ ≫ g = _
        exact (congrArg (fun v : L.obj x.val ⟶ X.obj x.val => v ≫ g) (heta x hx).symm).trans
          (by simp only [Category.assoc, heq])
      calc
        _ = m ≫ ey := Eq.trans (Category.assoc m _ _) (congrArg (m ≫ ·) (heta y hy))
        _ = _ := hm.trans (ha.trans (by
          rw [Category.assoc (et x).hom (Y.map f), ← Category.assoc (Y.map f), ht]))
  · intro x y hx hy hxy
    change _ = (et ⟨x, hx.1, hx.2.trans hbc⟩).hom ≫ _
    rw [hpos _ hx]
    exact he hx hy hxy

private theorem tack_gadget_line (p : GadgetGrid) (hp : gadgetDimension p = 1) :
    let _ : SmallCategory GadgetGrid := Preorder.smallCategory GadgetGrid
    Nonempty ((gadget k).obj p ≅ ModuleCat.of k k) := by
  let : SmallCategory GadgetGrid := Preorder.smallCategory GadgetGrid
  let e := (LinearEquiv.funCongrLeft k k (finCongr hp).symm).trans (LinearEquiv.funUnique (Fin 1) k k)
  exact ⟨e.toModuleIso⟩

private theorem tack_gadget_terminal_iso (p : GadgetGrid) (hp : p.1 = 4 ∨ p.2 = 4)
    (h : p ≤ ((4, 4) : GadgetGrid)) :
    let _ : SmallCategory GadgetGrid := Preorder.smallCategory GadgetGrid
    IsIso ((gadget k).map (homOfLE h)) := by
  let : SmallCategory GadgetGrid := Preorder.smallCategory GadgetGrid
  have hdim : gadgetDimension p = 1 := by simp only [gadgetDimension, ite_eq_left hp]
  have ht : gadgetDimension (4, 4) = 1 := by decide
  let j : Fin (gadgetDimension p) := ⟨0, by omega⟩
  let i₀ : Fin (gadgetDimension (4, 4)) := ⟨0, by omega⟩
  have hj (j' : Fin (gadgetDimension p)) : j' = j := by
    apply Fin.ext
    have hh := j'.isLt
    change j'.val = 0
    omega
  have hm (u : Fin (gadgetDimension p) → k) (i : Fin (gadgetDimension (4, 4))) :
      (gadgetMatrix k p (4, 4)).mulVecLin u i = u j := by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
    · have he : p = (4, 4) ∨ p.1 = 4 ∨ p.2 = 4 ∨ p = (1, 2) :=
        Or.inr (hp.elim Or.inl (fun h => Or.inr (Or.inl h)))
      simp only [gadgetMatrix, hdim, ht, Nat.reduceEqDiff, false_and, if_false, ite_eq_left he, one_mul]
    · intro j' _ hj'
      exact (hj' (hj j')).elim
    · simp
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective (gadgetMatrix k p (4, 4)).mulVecLin
  constructor
  · intro u v h'
    funext j'
    rw [hj j']
    simpa only [hm] using congrFun h' i₀
  · intro u
    refine ⟨fun _ => u i₀, ?_⟩
    funext i
    rw [hm]
    congr 1
    apply Fin.ext
    have hh := i.isLt
    change 0 = i.val
    omega

private theorem tack_gadget_axis_rectangle {i j : Fin n} (hij : i ≠ j) (a : GridLattice n) :
    let b : GridLattice n := fun l => if l = i ∨ l = j then a l + 4 else a l
    ∃ e : ↥(Set.Icc a b) ≃o GadgetGrid,
      ∀ x : Set.Icc a b, (e x).1.val = (x.val i - a i).toNat ∧ (e x).2.val = (x.val j - a j).toNat := by
  let b : GridLattice n := fun l => if l = i ∨ l = j then a l + 4 else a l
  let axis (l : Fin n) (hl : l = i ∨ l = j) (x : ↥(Set.Icc a b)) : Fin 5 :=
    ⟨(x.val l - a l).toNat, by
      have h := x.property.2 l
      change x.val l ≤ (if l = i ∨ l = j then a l + 4 else a l) at h
      rw [if_pos hl] at h
      omega⟩
  let f (x : ↥(Set.Icc a b)) : GadgetGrid := (axis i (Or.inl rfl) x, axis j (Or.inr rfl) x)
  let v (p : GadgetGrid) : GridLattice n := fun l =>
    if l = i then a l + (p.1.val : ℤ) else if l = j then a l + (p.2.val : ℤ) else a l
  let g (p : GadgetGrid) : ↥(Set.Icc a b) := ⟨v p, by
    constructor <;> intro l
    · change a l ≤ v p l
      by_cases hi : l = i <;> by_cases hj : l = j <;> simp [v, hi, hj, hij.symm]
    · change v p l ≤ b l
      have h₁ := p.1.isLt
      have h₂ := p.2.isLt
      by_cases hi : l = i <;> by_cases hj : l = j <;> simp [v, b, hi, hj] <;> omega⟩
  have hcoord (x : ↥(Set.Icc a b)) (l : Fin n) (hl : l = i ∨ l = j) :
      (axis l hl x).val = (x.val l - a l).toNat := rfl
  have hconst (x : ↥(Set.Icc a b)) (l : Fin n) (hi : l ≠ i) (hj : l ≠ j) : x.val l = a l := by
    apply le_antisymm _ (x.property.1 l)
    have h := x.property.2 l
    change x.val l ≤ b l at h
    simpa only [b, hi, hj, or_self, if_false] using h
  refine ⟨⟨⟨f, g, ?_, ?_⟩, ?_⟩, fun _ => ⟨rfl, rfl⟩⟩
  · intro x
    apply Subtype.ext
    funext l
    change v (f x) l = x.val l
    by_cases hi : l = i
    · subst l
      simp only [v, f, if_pos rfl, hcoord]
      have h : a i ≤ x.val i := x.property.1 i
      omega
    · by_cases hj : l = j
      · subst l
        have h : a j ≤ x.val j := x.property.1 j
        simp [v, f, hij.symm, hcoord, Int.toNat_of_nonneg (sub_nonneg.mpr h)]
      · simpa only [v, if_neg hi, if_neg hj] using (hconst x l hi hj).symm
  · intro p
    apply Prod.ext <;> apply Fin.ext
    · change (axis i (Or.inl rfl) (g p)).val = p.1.val
      simp [hcoord, g, v]
    · change (axis j (Or.inr rfl) (g p)).val = p.2.val
      simp [hcoord, g, v, hij.symm]
  · intro x y
    have hlow (z : ↥(Set.Icc a b)) (l : Fin n) : a l ≤ z.val l := z.property.1 l
    constructor
    · intro h l
      by_cases hi : l = i
      · subst l
        have hh : (f x).1.val ≤ (f y).1.val := h.1
        change (x.val i - a i).toNat ≤ (y.val i - a i).toNat at hh
        exact show x.val i ≤ y.val i by have h₁ := hlow x i; have h₂ := hlow y i; omega
      · by_cases hj : l = j
        · subst l
          have hh : (f x).2.val ≤ (f y).2.val := h.2
          change (x.val j - a j).toNat ≤ (y.val j - a j).toNat at hh
          exact show x.val j ≤ y.val j by have h₁ := hlow x j; have h₂ := hlow y j; omega
        · exact show x.val l ≤ y.val l by rw [hconst x l hi hj, hconst y l hi hj]
    · intro h
      exact ⟨Int.toNat_le_toNat (sub_le_sub_right (h i) _), Int.toNat_le_toNat (sub_le_sub_right (h j) _)⟩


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
  · let : SmallCategory (GridLattice n) := Preorder.smallCategory (GridLattice n)
    let : SmallCategory GadgetGrid := Preorder.smallCategory GadgetGrid
    obtain ⟨hgrid, r, ⟨eline⟩, hpred⟩ := hcorner
    have ht : 0 < s / 5 := div_pos hs (by norm_num)
    let t := s / 5
    let G := regularGrid n s hs
    let H := regularGrid n t ht
    let X := restrict H A
    have hst : s = t * (5 : ℕ) := by norm_num [t]
    have hne : ∃ j : Fin n, i ≠ j := by
      by_contra h
      push Not at h
      have hc : Fintype.card (Fin n) ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr ⟨fun x y => (h x).symm.trans (h y)⟩
      simp at hc
      omega
    obtain ⟨j, hij⟩ := hne
    let a : GridLattice n := fun l => 5 * r l
    let b : GridLattice n := fun l => if l = i ∨ l = j then a l + 3 else a l
    let c : GridLattice n := fun l => if l = i ∨ l = j then a l + 4 else a l
    let S := Set.Icc a b
    let T := Set.Icc a c
    have hab : a ≤ b := fun l => by change a l ≤ b l; simp only [b]; split <;> omega
    have hbc : b ≤ c := fun l => by change b l ≤ c l; simp only [b, c]; split <;> omega
    have hcb : ¬ c ≤ b := fun h => by
      have hh := h i
      change c i ≤ b i at hh
      simp [b, c] at hh
    have ha : H a = G r := by
      funext l
      change (((s / 5 : ℝ≥0) : ℝ)) * ((5 * r l : ℤ) : ℝ) = (s : ℝ) * (r l : ℝ)
      push_cast
      ring
    have same (z : T) : IsIso (X.map (homOfLE z.property.1)) := by
      apply tack_grid_step_iso s hs hgrid (H.monotone z.property.1)
      rw [ha, regularFloor_grid]
      symm
      apply (tack_refined_cell s t hs ht 5 hst _ _).mpr
      intro l
      have hlo := z.property.1 l
      have hhi := z.property.2 l
      change a l ≤ z.val l ∧ z.val l < a l + 5
      change z.val l ≤ c l at hhi
      refine ⟨hlo, ?_⟩
      dsimp only [c] at hhi
      split at hhi <;> omega
    have pred (x y : GridLattice n) (hxy : x ≤ y) (hy : y ∈ S) (hx : x ∉ S) : IsZero (X.obj x) := by
      let q : GridLattice n := fun l => ⌊H x l / (s : ℝ)⌋
      have hyT : y ∈ T := ⟨hy.1, hy.2.trans hbc⟩
      have hqy : (fun l => ⌊H y l / (s : ℝ)⌋ : GridLattice n) = r := by
        apply (tack_refined_cell s t hs ht 5 hst _ _).mpr
        intro l
        have hlo := hyT.1 l
        have hhi := hyT.2 l
        change a l ≤ y l ∧ y l < a l + 5
        change y l ≤ c l at hhi
        refine ⟨hlo, ?_⟩
        dsimp only [c] at hhi
        split at hhi <;> omega
      have hqr : q ≤ r := hqy ▸ regularFloor_mono s (H.monotone hxy)
      have hqlt : q < r := lt_of_le_of_ne hqr (fun he =>
        hx ⟨fun l => ((tack_refined_cell s t hs ht 5 hst _ _).mp he l).1, hxy.trans hy.2⟩)
      have hq : G q ≤ H x := (regularFloor_le_iff s hs _ _).mp le_rfl
      exact (hpred q hqlt).of_iso (@asIso _ _ _ _ (step A hq)
        (tack_grid_step_iso s hs hgrid hq (regularFloor_grid s hs q))).symm
    obtain ⟨p, hp⟩ := tack_gadget_axis_rectangle hij a
    let Y : PMod T k := p.monotone.functor ⋙ gadget k
    let top : T := ⟨c, hab.trans hbc, le_rfl⟩
    have htop : p top = (4, 4) := by
      apply Prod.ext <;> apply Fin.ext
      · rw [(hp top).1]
        change (c i - a i).toNat = 4
        simp [c]
      · rw [(hp top).2]
        change (c j - a j).toNat = 4
        simp [c]
    have hout (z : T) (hz : z.val ∉ S) : (p z).1 = 4 ∨ (p z).2 = 4 := by
      by_contra hc
      push Not at hc
      apply hz
      refine ⟨z.property.1, ?_⟩
      intro l
      have hlo := z.property.1 l
      have hhi := z.property.2 l
      by_cases hi : l = i
      · subst l
        have hh := (hp z).1
        have heen : (p z).1.val ≠ 4 := fun h => hc.1 (Fin.ext h)
        have hm := (p z).1.isLt
        change z.val i ≤ b i
        simp [b]
        omega
      · by_cases hj : l = j
        · subst l
          have hh := (hp z).2
          have heen : (p z).2.val ≠ 4 := fun h => hc.2 (Fin.ext h)
          have hm := (p z).2.isLt
          change z.val j ≤ b j
          simp [b]
          omega
        · change z.val l ≤ c l at hhi
          change z.val l ≤ b l
          simpa [b, c, hi, hj] using hhi
    have hY (z : T) (hz : z.val ∉ S) : IsIso (Y.map (homOfLE (show z ≤ top from z.property.2))) := by
      change IsIso ((gadget k).map (homOfLE (p.monotone z.property.2)))
      have hh (q : GadgetGrid) (hq : q = (4, 4)) (h : p z ≤ q) : IsIso ((gadget k).map (homOfLE h)) := by
        subst q
        exact tack_gadget_terminal_iso (k := k) (p z) (hout z hz) h
      exact hh (p top) htop (p.monotone z.property.2)
    have htd : gadgetDimension (p top) = 1 := by rw [htop]; decide
    let e : Y.obj top ≅ X.obj a := (tack_gadget_line (p top) htd).some ≪≫ eline.symm ≪≫
      eqToIso (congrArg A.obj ha.symm)
    obtain ⟨L, eE, eT, he⟩ := tack_splice_terminal hab hbc hcb X Y (fun h hy hx => pred _ _ h hy hx) hY same e
    obtain ⟨u, hu, hu', ⟨eU⟩, huIso⟩ := tack_sample_cover s t hs ht 5 (by decide) hst hgrid
    have huout (x : Grade n) : u x ∉ S := by
      intro hx
      have hlo := hx.1 i
      have hhi := hx.2 i
      rw [hu'] at hlo hhi
      change 5 * r i ≤ _ at hlo
      change _ ≤ b i at hhi
      simp [b, a] at hhi
      omega
    let E : Grade n ⥤ ↥Sᶜ :=
      (show Monotone (fun x => (⟨u x, huout x⟩ : ↥Sᶜ)) from fun _ _ h => hu h).functor
    have hE : Indecomposable (onSet L Sᶜ) := by
      apply tack_monic_cover E _ (tack_iso_indecomposable (eU.symm ≪≫ (Functor.isoWhiskerLeft E eE).symm) hA)
      intro z
      obtain ⟨hz, hi⟩ := huIso z.val
      let f : z ⟶ E.obj (H z.val) := homOfLE hz
      have h : IsIso ((onSet L Sᶜ).map f) := (NatIso.isIso_map_iff eE f).mpr hi
      let : IsIso ((onSet L Sᶜ).map f) := h
      exact ⟨H z.val, Or.inl ⟨f, inferInstance⟩⟩
    have hT : Indecomposable (onSet L T) := by
      apply tack_iso_indecomposable eT.symm
      have hg : Indecomposable (gadget k) := lemma3_12
      let F := p.symm.monotone.functor
      have hF (z : T) : z = F.obj (p z) := (p.symm_apply_apply z).symm
      have hY' : Indecomposable (F ⋙ Y) :=
        tack_iso_indecomposable ((Functor.isoWhiskerRight p.equivalence.counitIso (gadget k) ≪≫
          Functor.leftUnitor (gadget k)).symm) hg
      apply tack_monic_cover F Y hY'
      intro z
      refine ⟨p z, Or.inl ⟨eqToHom (hF z), ?_⟩⟩
      infer_instance
    have hL : Indecomposable L := tack_two_cover L (S := Sᶜ) (T := T) (fun x => (em (x ∈ S)).elim
      (fun h => Or.inr ⟨h.1, h.2.trans hbc⟩) Or.inl) hE hT (p := c)
      (fun h => hcb h.2) top.property (fun h => by
        have hz := (h.of_iso (eT.app top).symm).of_iso (tack_gadget_line (p top) htd).some.symm
        exact one_ne_zero ((ModuleCat.isZero_iff_subsingleton.mp hz).elim (1 : k) 0))
    let B := (extend H).obj L
    have hBg : IsGridExtension H B := ⟨L, ⟨Iso.refl _⟩⟩
    have hB : Indecomposable B := tack_extend_indecomposable t ht hL
    have hPFDL : P2208_00300.PFD L := by
      intro z
      by_cases hz : z ∈ S
      · let hz' : z ∈ T := ⟨hz.1, hz.2.trans hbc⟩
        let : Module.Finite k (Y.obj ⟨z, hz'⟩) := by
          change Module.Finite k (Fin (gadgetDimension (p ⟨z, hz'⟩)) → k)
          infer_instance
        exact Module.Finite.of_injective (eT.hom.app ⟨z, hz'⟩).hom ((ModuleCat.mono_iff_injective _).mp inferInstance)
      · let : Module.Finite k ((onSet X Sᶜ).obj ⟨z, hz⟩) := finitelyPresented_pfd hfp (H z)
        exact Module.Finite.of_injective (eE.hom.app ⟨z, hz⟩).hom ((ModuleCat.mono_iff_injective _).mp inferInstance)
    have hPFDB : P2208_00300.PFD B := tack_pfd_extend t ht hPFDL
    let D : Finset (GridLattice n) := Finset.Icc a b
    have hDS : (D : Set (GridLattice n)) = S := by ext; simp [D, S]
    let U := gridCellUnion t ht S
    let counit := (H.monotone.functor.lanAdjunction (ModuleCat.{0} k)).counit.app A
    let eA := @asIso _ _ _ _ counit (restrictExtend_iso (gridExtension_refine (regularGrid_refine_nat s t hs ht 5 hst) hgrid))
    have hAB : AgreeOutside A B U := by
      obtain ⟨ee⟩ := regularExtend_agree t ht S ⟨eE.symm⟩
      exact ⟨(Functor.isoWhiskerLeft (intoPoset Uᶜ) eA.symm) ≪≫ ee⟩
    have hfpB := tack_finite_patch hn t ht D hfp hPFDB hBg (by simpa only [hDS] using hAB)
    have hthin : ThinSet s U := by
      rw [hst, mul_comm]
      push_cast
      apply lemma3_9 t ht S 5
      intro z hz hw
      have hlo := hz.1 i
      have hhi := hw.2 i
      change a i ≤ z i at hlo
      change z i + 5 ≤ b i at hhi
      simp [b] at hhi
      omega
    let w : GridLattice n := fun l => if l = j then a l + 3 else a l
    have hw : w ∈ S := by
      constructor <;> intro l
      · change a l ≤ w l
        simp only [w]
        split <;> omega
      · change w l ≤ b l
        by_cases hj : l = j
        · simp [w, b, hj]
        · simp only [w, b, ite_eq_right hj]
          split <;> omega
    let wT : T := ⟨w, hw.1, hw.2.trans hbc⟩
    have hwp : p wT = (0, 3) := by
      apply Prod.ext <;> apply Fin.ext
      · rw [(hp wT).1]
        change (w i - a i).toNat = 0
        simp [w, hij]
      · rw [(hp wT).2]
        change (w j - a j).toNat = 3
        simp [w]
    have hwline : Nonempty (B.obj (H w) ≅ ModuleCat.of k k) := by
      have hd : gadgetDimension (p wT) = 1 := by rw [hwp]; decide
      exact ⟨(tack_unit_iso t ht L w).some.symm ≪≫ eT.app wT ≪≫ (tack_gadget_line (p wT) hd).some⟩
    have hwzero (d : ℕ) (hd : 0 < d) : IsZero (B.obj (H (w - (d : ℤ) • gridAxis i))) := by
      let x := w - (d : ℤ) • gridAxis i
      have hxi : x i < a i := by
        have hd' : (0 : ℤ) < d := by exact_mod_cast hd
        simp [x, w, gridAxis, hij, zsmul_eq_mul, Pi.mul_apply]
        omega
      have hx : x ∉ S := fun hx => (not_le_of_gt hxi) (hx.1 i)
      have hle : x ≤ w := fun l => by
        change w l - ((d : ℤ) • gridAxis i) l ≤ w l
        have hd' : (0 : ℤ) ≤ (d : ℤ) := Int.natCast_nonneg d
        by_cases hl : l = i <;> simp [gridAxis, hl, hd']
      exact ((pred x w hle hw hx).of_iso (eE.app ⟨x, hx⟩)).of_iso (tack_unit_iso t ht L x).some.symm
    have hGzero (h : p wT ≤ p top) : (gadget k).map (homOfLE h) = 0 := by
      have hz : gadgetMatrix k (p wT) (p top) = 0 := by
        rw [hwp, htop]
        funext a b
        rfl
      change ModuleCat.ofHom (gadgetMatrix k (p wT) (p top)).mulVecLin = 0
      rw [hz, Matrix.mulVecLin_zero]
      rfl
    have hwexit (l : Fin n) (hl : l ≠ i) : step B (H.monotone (le_add_gridAxis w l)) = 0 := by
      let z := w + gridAxis l
      have hz : z ∉ S := by
        intro hz
        have hh := hz.2 l
        change z l ≤ b l at hh
        by_cases hj : l = j
        · subst l
          simp [z, w, b, gridAxis] at hh
        · simp [z, w, b, gridAxis, hl, hj] at hh
      have hle : w ≤ z := le_add_gridAxis w l
      let f : w ⟶ z := homOfLE hle
      have hLzero : L.map f = 0 := by
        let ee : L.obj z ⟶ X.obj z := eE.hom.app ⟨z, hz⟩
        let : IsIso ee := inferInstanceAs (IsIso (eE.hom.app ⟨z, hz⟩))
        apply (cancel_mono ee).mp
        rw [zero_comp]
        have heq := he hw hz hle
        change L.map f ≫ ee = _ at heq
        refine heq.trans ?_
        change _ ≫ (gadget k).map (homOfLE (p.monotone wT.property.2)) ≫ _ = 0
        rw [hGzero, zero_comp, comp_zero]
      let uB : L ⟶ H.monotone.functor ⋙ B := H.monotone.functor.lanUnit.app L
      let : IsIso uB := tack_grid_unit_iso H L
      apply (cancel_epi (uB.app w)).mp
      rw [comp_zero]
      exact (uB.naturality f).symm.trans (by rw [hLzero, zero_comp])
    exact ⟨B, ht, w, hB, hfpB, ⟨hBg, hwline, hwzero, hwexit⟩, U, hthin, hAB⟩

def lastAntennaAxis (n : ℕ) (hn : 0 < n) : Fin n :=
  if n % 2 = 0 then ⟨0, hn⟩ else ⟨n - 1, Nat.sub_lt hn (by decide)⟩

private theorem tack_indecomp_idempotent {P : Type} [PartialOrder P] {M : PMod P k} (hM : Indecomposable M)
    (e : M ⟶ M) (he : e ≫ e = e) : e = 0 ∨ e = 𝟙 M := by
  let f := 𝟙 M - e
  let i := kernel.ι f
  let r := kernel.lift f e (by simp [f, Preadditive.comp_sub, he])
  have hri : r ≫ i = e := kernel.lift_ι _ _ _
  have hie : i ≫ e = i := by
    have h := kernel.condition f
    change i ≫ (𝟙 M - e) = 0 at h
    exact (sub_eq_zero.mp (by simpa only [Preadditive.comp_sub, Category.comp_id] using h)).symm
  have hir : i ≫ r = 𝟙 _ := by
    apply (cancel_mono i).mp
    simpa only [Category.assoc, Category.id_comp, hri] using hie
  letI : IsSplitMono i := IsSplitMono.mk' ⟨r, hir⟩
  have hb := isBilimitBinaryBiconeOfIsSplitMonoOfCokernel (cokernelIsCokernel i)
  rcases hM.2 _ _ (biprod.uniqueUpToIso _ _ hb) with h | h
  · left
    rw [← hri]
    have hr : r = 0 := h.eq_of_tgt _ _
    simp [hr]
  · right
    haveI : Epi i := Preadditive.epi_of_isZero_cokernel i h
    apply (cancel_epi i).mp
    simpa only [Category.comp_id] using hie

private theorem tack_onset_indecomp {P : Type} [PartialOrder P] {X : PMod P k}
    (hX : Indecomposable X) {S : Set P} (hz : ∀ x, x ∉ S → IsZero (X.obj x)) :
    Indecomposable (onSet X S) := by
  refine ⟨fun h => hX.1 (Functor.isZero X (fun x => if hx : x ∈ S then h.obj ⟨x, hx⟩ else hz x hx)), ?_⟩
  intro U V e
  let E := onSet X S
  change E ≅ U ⊞ V at e
  let a : E ⟶ E := e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv
  have ha : a ≫ a = a := by simp [a, Category.assoc]
  let F (x : P) : X.obj x ⟶ X.obj x := if hx : x ∈ S then a.app ⟨x, hx⟩ else 0
  have hF (x : P) (hx : x ∈ S) : F x = a.app ⟨x, hx⟩ := dite_eq_left hx
  let b : X ⟶ X := {
    app := F
    naturality := by
      intro x y f
      change X.map f ≫ F y = F x ≫ X.map f
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
      · calc
          _ = X.map f ≫ (show X.obj y ⟶ X.obj y from a.app ⟨y, hy⟩) := congrArg (X.map f ≫ ·) (hF y hy)
          _ = (show X.obj x ⟶ X.obj x from a.app ⟨x, hx⟩) ≫ X.map f :=
            a.naturality (homOfLE (show (⟨x, hx⟩ : S) ≤ ⟨y, hy⟩ from leOfHom f))
          _ = _ := congrArg (· ≫ X.map f) (hF x hx).symm
      · exact (hz y hy).eq_of_tgt _ _
      · exact (hz x hx).eq_of_src _ _
      · exact (hz x hx).eq_of_src _ _ }
  have hb : b ≫ b = b := by
    apply NatTrans.ext
    funext x
    change F x ≫ F x = F x
    by_cases hx : x ∈ S
    · let ax : X.obj x ⟶ X.obj x := a.app ⟨x, hx⟩
      have h : F x = ax := hF x hx
      rw [h]
      exact congrArg (fun f : E ⟶ E => f.app ⟨x, hx⟩) ha
    · exact (hz x hx).eq_of_src _ _
  have hrest (x : S) : b.app x.val = a.app x := hF x.val x.property
  rcases tack_indecomp_idempotent hX b hb with h | h
  · left
    have ha' : a = 0 := NatTrans.ext (funext fun x => (hrest x).symm.trans
      (congrArg (fun f : X ⟶ X => f.app x.val) h))
    apply (IsZero.iff_id_eq_zero U).mpr
    have hc := congrArg (fun f : E ⟶ E => (biprod.inl : U ⟶ U ⊞ V) ≫ e.inv ≫ f ≫ e.hom ≫ biprod.fst) ha'
    simpa [a, Category.assoc] using hc
  · right
    have ha' : a = 𝟙 E := NatTrans.ext (funext fun x => (hrest x).symm.trans
      (congrArg (fun f : X ⟶ X => f.app x.val) h))
    apply (IsZero.iff_id_eq_zero V).mpr
    have hc := congrArg (fun f : E ⟶ E => (biprod.inr : V ⟶ U ⊞ V) ≫ e.inv ≫ f ≫ e.hom ≫ biprod.snd) ha'
    simpa [a, Category.assoc] using hc.symm

private theorem tack_zigzag_cover {P : Type} [PartialOrder P] (L : PMod P k) {S : Set P}
    (hS : Indecomposable (onSet L S))
    (hc : ∀ x : P, ∃ y : S, Relation.EqvGen
      (fun u v : P => ∃ f : u ⟶ v, IsIso (L.map f)) x y.val) : Indecomposable L := by
  refine ⟨fun hz => hS.1 (Functor.isZero _ (fun x => hz.obj x.val)), ?_⟩
  have split (X Y : PMod P k) (e : L ≅ X ⊞ Y) : Nonempty (onSet L S ≅ onSet X S ⊞ onSet Y S) := by
    let R := (Functor.whiskeringLeft S P (ModuleCat.{0} k)).obj (intoPoset S)
    let : PreservesBinaryBiproduct X Y R := preservesBinaryBiproduct_of_preservesBinaryProduct R
    exact ⟨R.mapIso e ≪≫ R.mapBiprod X Y⟩
  have peel (X Y : PMod P k) (e : L ≅ X ⊞ Y) (hX : IsZero (onSet X S)) : IsZero X := by
    let i : X ⟶ L := biprod.inl ≫ e.inv
    let p : L ⟶ X := e.hom ≫ biprod.fst
    have hi : i ≫ p = 𝟙 X := by simp [i, p]
    have edge {u v : P} (f : u ⟶ v) (hf : IsIso (L.map f)) :
        IsZero (X.obj u) ↔ IsZero (X.obj v) := by
      letI := hf
      have hu (x : P) : i.app x ≫ p.app x = 𝟙 (X.obj x) :=
        congrArg (fun t : X ⟶ X => t.app x) hi
      constructor <;> intro hz
      · have hn : p.app v = 0 := (cancel_epi (L.map f)).mp (by
          rw [p.naturality f, hz.eq_of_tgt (p.app u) 0, zero_comp, comp_zero])
        exact (IsZero.iff_id_eq_zero _).mpr (by rw [← hu v, hn, comp_zero])
      · have hn : i.app u = 0 := (cancel_mono (L.map f)).mp (by
          rw [← i.naturality f, hz.eq_of_src (i.app v) 0, comp_zero, zero_comp])
        exact (IsZero.iff_id_eq_zero _).mpr (by rw [← hu u, hn, zero_comp])
    have along {u v : P} (h : Relation.EqvGen (fun u v : P => ∃ f : u ⟶ v, IsIso (L.map f)) u v) :
        IsZero (X.obj u) ↔ IsZero (X.obj v) := by
      induction h with
      | rel _ _ h => obtain ⟨f, hf⟩ := h; exact edge f hf
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    apply Functor.isZero X
    intro x
    obtain ⟨y, hy⟩ := hc x
    exact (along hy).mpr (hX.obj y)
  intro X Y e
  rcases hS.2 _ _ (split X Y e).some with hX | hY
  · exact Or.inl (peel X Y e hX)
  · exact Or.inr (peel Y X (e ≪≫ biprod.braiding X Y) hY)

private theorem tack_legs_comparable {r t : GridLattice n}
    (hm : ∀ i : Fin n, if i.val % 2 = 0 then t i < r i else r i < t i)
    (leg : Fin n → GridLattice n → Prop)
    (hl : ∀ i x, leg i x ↔ (∀ j, j < i → x j = t j) ∧
      (∀ j, i < j → x j = r j) ∧ min (r i) (t i) ≤ x i ∧ x i ≤ max (r i) (t i))
    {x y : GridLattice n} (hx : ∃ i, leg i x) (hy : ∃ i, leg i y) (hxy : x ≤ y ∨ y ≤ x) :
    ∃ i, leg i x ∧ leg i y := by
  have two {i j : Fin n} {u v : GridLattice n} (hij : i < j)
      (hu : leg i u) (hv : leg j v) (h : u ≤ v ∨ v ≤ u) : ∃ a, leg a u ∧ leg a v := by
    obtain ⟨hup, hus, hul, huu⟩ := (hl i u).mp hu
    obtain ⟨hvp, hvs, hvl, hvu⟩ := (hl j v).mp hv
    have hne (a : Fin n) : r a ≠ t a := by specialize hm a; split at hm <;> omega
    have opp (a b : Fin n) (hab : a.val + 1 = b.val)
        (ha : ¬ u a = v a) (hb : ¬ u b = v b)
        (hau : min (r a) (t a) ≤ u a) (hav : v a ≤ max (r a) (t a))
        (ha' : u a = r a ∨ v a = t a)
        (hau' : u a ≤ max (r a) (t a)) (hav' : min (r a) (t a) ≤ v a)
        (hbu : min (r b) (t b) ≤ u b) (hbv : v b ≤ max (r b) (t b))
        (hb' : u b = r b ∨ v b = t b)
        (hbu' : u b ≤ max (r b) (t b)) (hbv' : min (r b) (t b) ≤ v b) : False := by
      have hma := hm a
      have hmb := hm b
      by_cases hp : a.val % 2 = 0
      · have hq : b.val % 2 ≠ 0 := by omega
        simp [hp, hq] at hma hmb
        simp only [min_eq_right hma.le, max_eq_left hma.le] at hau hav hau' hav'
        simp only [min_eq_left hmb.le, max_eq_right hmb.le] at hbu hbv hbu' hbv'
        rcases h with hh | hh
        · have hha : u a ≤ v a := hh a
          rcases ha' with hh' | hh' <;> omega
        · have hhb : v b ≤ u b := hh b
          rcases hb' with hh' | hh' <;> omega
      · have hq : b.val % 2 = 0 := by omega
        simp [hp, hq] at hma hmb
        simp only [min_eq_left hma.le, max_eq_right hma.le] at hau hav hau' hav'
        simp only [min_eq_right hmb.le, max_eq_left hmb.le] at hbu hbv hbu' hbv'
        rcases h with hh | hh
        · have hhb : u b ≤ v b := hh b
          rcases hb' with hh' | hh' <;> omega
        · have hha : v a ≤ u a := hh a
          rcases ha' with hh' | hh' <;> omega
    have hbounds (a : Fin n) (w : ℤ) (hw : w = r a ∨ w = t a) :
        min (r a) (t a) ≤ w ∧ w ≤ max (r a) (t a) := by
      rcases hw with rfl | rfl
      · exact ⟨min_le_left _ _, le_max_left _ _⟩
      · exact ⟨min_le_right _ _, le_max_right _ _⟩
    have ban (a b : Fin n) (ha : i ≤ a) (hb : b ≤ j) (hab : a.val + 1 = b.val)
        (ha' : u a ≠ v a) (hb' : u b ≠ v b) : False := by
      have hab' : a < b := by change a.val < b.val; omega
      have ha'' := lt_of_lt_of_le hab' hb
      have hb'' := lt_of_le_of_lt ha hab'
      have huv := hus b hb''
      have hvv := hvp a ha''
      have hua : min (r a) (t a) ≤ u a ∧ u a ≤ max (r a) (t a) := by
        rcases eq_or_lt_of_le ha with rfl | hlt
        · exact ⟨hul, huu⟩
        · exact hbounds _ _ (Or.inl (hus _ hlt))
      have hvb : min (r b) (t b) ≤ v b ∧ v b ≤ max (r b) (t b) := by
        rcases eq_or_lt_of_le hb with rfl | hlt
        · exact ⟨hvl, hvu⟩
        · exact hbounds _ _ (Or.inr (hvp _ hlt))
      have hva := hbounds a _ (Or.inr hvv)
      have hub := hbounds b _ (Or.inl huv)
      exact opp a b hab ha' hb' hua.1 hva.2 (Or.inr hvv) hua.2 hva.1 hub.1 hvb.2
        (Or.inl huv) hub.2 hvb.1
    have hij' : i.val < j.val := hij
    let a : Fin n := ⟨i.val + 1, by omega⟩
    have hia : i < a := by change i.val < i.val + 1; omega
    have hae : a ≤ j := by change i.val + 1 ≤ j.val; omega
    have short : j.val ≤ i.val + 2 := by
      by_contra! hz
      let b : Fin n := ⟨i.val + 2, by omega⟩
      have hab : a.val + 1 = b.val := by simp [a, b]
      have hbj : b < j := hz
      have hab' : a < b := by change i.val + 1 < i.val + 2; omega
      apply ban a b hia.le hbj.le hab
      · rw [hus a hia, hvp a (hab'.trans hbj)]; exact hne a
      · rw [hus b (hia.trans hab'), hvp b hbj]; exact hne b
    rcases eq_or_lt_of_le hae with hej | haj
    · have hva : leg a v := hej ▸ hv
      have hvpa : ∀ l, l < a → v l = t l := (hl a v).mp hva |>.1
      have hvsa : ∀ l, a < l → v l = r l := (hl a v).mp hva |>.2.1
      by_cases he : u i = t i
      · refine ⟨a, (hl a u).mpr ⟨?_, ?_, ?_⟩, hva⟩
        · intro l hla
          have hli : l ≤ i := by change l.val ≤ i.val; change l.val < i.val + 1 at hla; omega
          rcases eq_or_lt_of_le hli with rfl | hlt
          · exact he
          · exact hup l hlt
        · exact fun l hlt => hus l (hia.trans hlt)
        · exact hbounds _ _ (Or.inl (hus _ hia))
      · have hv' : v a = r a := by
          by_contra hh
          apply ban i a le_rfl hae rfl
          · simpa only [hvpa i hia] using he
          · rw [hus a hia]; exact Ne.symm hh
        refine ⟨i, hu, (hl i v).mpr ⟨fun l hlt => hvpa l (hlt.trans hia), ?_, ?_⟩⟩
        · intro l hil
          have hal : a ≤ l := by change i.val + 1 ≤ l.val; exact hil
          rcases eq_or_lt_of_le hal with heq | hlt
          · simpa only [← heq] using hv'
          · exact hvsa l hlt
        · exact hbounds _ _ (Or.inr (hvpa _ hia))
    · have haj' : a.val + 1 = j.val := by change i.val + 1 < j.val at haj; change i.val + 2 = j.val; omega
      have he : u i = t i := by
        by_contra hh
        apply ban i a le_rfl haj.le rfl
        · simpa only [hvp i hij] using hh
        · rw [hus a hia, hvp a haj]; exact hne a
      have he' : v j = r j := by
        by_contra hh
        apply ban a j hia.le le_rfl haj'
        · rw [hus a hia, hvp a haj]; exact hne a
        · rw [hus j hij]; exact Ne.symm hh
      refine ⟨a, (hl a u).mpr ⟨?_, fun l hlt => hus l (hia.trans hlt), hbounds _ _ (Or.inl (hus _ hia))⟩,
        (hl a v).mpr ⟨fun l hlt => hvp l (hlt.trans haj), ?_, hbounds _ _ (Or.inr (hvp _ haj))⟩⟩
      · intro l hla
        have hli : l ≤ i := by change l.val ≤ i.val; change l.val < i.val + 1 at hla; omega
        rcases eq_or_lt_of_le hli with rfl | hlt
        · exact he
        · exact hup l hlt
      · intro l hal
        have hjl : j ≤ l := by change j.val ≤ l.val; change a.val < l.val at hal; omega
        rcases eq_or_lt_of_le hjl with rfl | hlt
        · exact he'
        · exact hvs l hlt
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact two hij hi hj hxy
  · exact ⟨i, hi, hj⟩
  · obtain ⟨a, hya, hxa⟩ := two hij hj hi (hxy.elim Or.inr Or.inl)
    exact ⟨a, hxa, hya⟩

private theorem tack_leg_convex {r t : GridLattice n} (leg : Fin n → GridLattice n → Prop)
    (hl : ∀ i x, leg i x ↔ (∀ j, j < i → x j = t j) ∧
      (∀ j, i < j → x j = r j) ∧ min (r i) (t i) ≤ x i ∧ x i ≤ max (r i) (t i))
    {i : Fin n} {x y z : GridLattice n} (hx : leg i x) (hz : leg i z) (hxy : x ≤ y) (hyz : y ≤ z) :
    leg i y := by
  obtain ⟨hxp, hxs, hxl, hxu⟩ := (hl i x).mp hx
  obtain ⟨hzp, hzs, hzl, hzu⟩ := (hl i z).mp hz
  refine (hl i y).mpr ⟨?_, ?_, hxl.trans (hxy i), (hyz i).trans hzu⟩
  · intro j hj
    exact le_antisymm ((hyz j).trans_eq (hzp j hj)) ((hxp j hj).symm.le.trans (hxy j))
  · intro j hj
    exact le_antisymm ((hyz j).trans_eq (hzs j hj)) ((hxs j hj).symm.le.trans (hxy j))

private theorem tack_legs_connected {r t : GridLattice n}
    (leg : Fin n → GridLattice n → Prop)
    (hl : ∀ i x, leg i x ↔ (∀ j, j < i → x j = t j) ∧
      (∀ j, i < j → x j = r j) ∧ min (r i) (t i) ≤ x i ∧ x i ≤ max (r i) (t i))
    {R : GridLattice n → GridLattice n → Prop}
    (hr : ∀ i x y, leg i x → leg i y → R x y) :
    ∀ x, (∃ i, leg i x) → Relation.EqvGen R x r := by
  let p (q : ℕ) : GridLattice n := fun j => if j.val < q then t j else r j
  have hends (i : Fin n) : leg i (p i.val) ∧ leg i (p (i.val + 1)) := by
    constructor <;> apply (hl i _).mpr
    · refine ⟨fun j hj => ite_eq_left hj, fun j hj => ite_eq_right (not_lt_of_ge hj.le), ?_, ?_⟩
      · simp [p]
      · simp [p]
    · refine ⟨fun j hj => ite_eq_left (by change j.val < i.val at hj; omega), ?_, ?_, ?_⟩
      · intro j hj
        exact ite_eq_right (by change i.val < j.val at hj; omega)
      · simp [p]
      · simp [p]
  have hz : p 0 = r := by funext j; simp [p]
  have hreach (m : ℕ) (h : m ≤ n) : Relation.EqvGen R (p m) r := by
    induction m with
    | zero => rw [hz]; exact .refl _
    | succ m ih =>
      let i : Fin n := ⟨m, by omega⟩
      exact .trans _ _ _ (.rel _ _ (hr i _ _ (hends i).2 (hends i).1)) (ih (by omega))
  rintro x ⟨i, hi⟩
  exact .trans _ _ _ (.rel _ _ (hr i _ _ hi (hends i).1)) (hreach i.val i.isLt.le)

private theorem tack_leg_order {r t : GridLattice n} (leg : Fin n → GridLattice n → Prop)
    (hl : ∀ i x, leg i x ↔ (∀ j, j < i → x j = t j) ∧
      (∀ j, i < j → x j = r j) ∧ min (r i) (t i) ≤ x i ∧ x i ≤ max (r i) (t i))
    {i : Fin n} {x y : GridLattice n} (hx : leg i x) (hy : leg i y) : x ≤ y ∨ y ≤ x := by
  obtain ⟨hxp, hxs, _, _⟩ := (hl i x).mp hx
  obtain ⟨hyp, hys, _, _⟩ := (hl i y).mp hy
  have he (j : Fin n) (hji : j ≠ i) : x j = y j := by
    rcases lt_or_gt_of_ne hji with h | h
    · exact (hxp j h).trans (hyp j h).symm
    · exact (hxs j h).trans (hys j h).symm
  rcases le_total (x i) (y i) with h | h
  · exact Or.inl fun j => by
      by_cases hj : j = i
      · simpa [hj] using h
      · exact (he j hj).le
  · exact Or.inr fun j => by
      by_cases hj : j = i
      · simpa [hj] using h
      · exact (he j hj).ge

/-- Lemma 3.19, pp. 16–17. Alternating directions move an antenna to a prescribed grid point. -/
theorem lemma3_19 (hn : 2 ≤ n) (hpos : 0 < n) (s : ℝ≥0) (hs : 0 < s)
    {A : PM n k} {r t : GridLattice n} (hA : Indecomposable A) (hfp : FinitelyPresented A)
    (hattach : Antenna (regularGrid n s hs) A ⟨0, hpos⟩ r)
    (hmove : ∀ i : Fin n, if i.val % 2 = 0 then t i < r i else r i < t i)
    (hzero : ∀ x : GridLattice n, x ⟨0, hpos⟩ ≤ t ⟨0, hpos⟩ → IsZero (A.obj (regularGrid n s hs x))) :
    ∃ A' : PM n k, Indecomposable A' ∧ FinitelyPresented A' ∧
      Antenna (regularGrid n s hs) A' (lastAntennaAxis n hpos) t ∧
      ∃ U, ThinSet s U ∧ AgreeOutside A A' U := by
  let : SmallCategory (GridLattice n) := Preorder.smallCategory (GridLattice n)
  let G := regularGrid n s hs
  let X := restrict G A
  let i₀ : Fin n := ⟨0, hpos⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let ℓ : Fin n := ⟨n - 1, Nat.sub_lt hpos (by decide)⟩
  let K := ModuleCat.of k k
  let leg (i : Fin n) (x : GridLattice n) : Prop :=
    (∀ j, j < i → x j = t j) ∧ (∀ j, i < j → x j = r j) ∧
      min (r i) (t i) ≤ x i ∧ x i ≤ max (r i) (t i)
  let S : Set (GridLattice n) := {x | (∃ i, leg i x) ∧ x ≠ r}
  let Y : PMod S k := (Functor.const S).obj K
  have hl (i : Fin n) (x : GridLattice n) : leg i x ↔ _ := Iff.rfl
  have hzeroIdx (i : Fin n) (hi : i ≠ i₀) : i₀ < i := by
    change 0 < i.val
    by_contra! h
    apply hi
    apply Fin.ext
    change i.val = 0
    omega
  have ht₀ : t i₀ < r i₀ := by simpa [i₀] using hmove i₀
  have ht₁ : r i₁ < t i₁ := by simpa [i₁] using hmove i₁
  have hl0 (x : GridLattice n) : leg i₀ x ↔
      (∀ j, j ≠ i₀ → x j = r j) ∧ t i₀ ≤ x i₀ ∧ x i₀ ≤ r i₀ := by
    change ((∀ j, j < i₀ → _) ∧ (∀ j, i₀ < j → _) ∧ _ ∧ _) ↔ _
    simp only [min_eq_right ht₀.le, max_eq_left ht₀.le]
    constructor
    · intro h
      exact ⟨fun j hj => h.2.1 j (hzeroIdx j hj), h.2.2⟩
    · intro h
      refine ⟨?_, fun j hj => h.1 j hj.ne', h.2⟩
      intro j hj
      exact (Nat.not_lt_zero _ hj).elim
  have hr0 : leg i₀ r := (hl0 r).mpr ⟨fun _ _ => rfl, ht₀.le, le_rfl⟩
  have hr : r ∉ S := fun h => h.2 rfl
  have hr_ne (i : Fin n) (hi : leg i r) : i = i₀ := by
    by_contra he
    exact ht₀.ne' (hi.1 _ (hzeroIdx _ he))
  have hS0 (x : GridLattice n) (hx : x ∈ S) : t i₀ ≤ x i₀ ∧ x i₀ < r i₀ := by
    obtain ⟨⟨i, hi⟩, hxr⟩ := hx
    by_cases he : i = i₀
    · subst i
      obtain ⟨hf, hb, hc⟩ := (hl0 x).mp hi
      refine ⟨hb, lt_of_le_of_ne hc ?_⟩
      intro h
      apply hxr
      funext j
      by_cases he : j = i₀
      · simpa [he] using h
      · exact hf _ he
    · rw [hi.1 _ (hzeroIdx _ he)]
      exact ⟨le_rfl, ht₀⟩
  have hfirst {x : GridLattice n} (hx : x ∈ S) (hxr : x ≤ r) : leg i₀ x := by
    obtain ⟨i, hxi, hri⟩ := tack_legs_comparable hmove leg hl hx.1 ⟨i₀, hr0⟩ (Or.inl hxr)
    rwa [hr_ne i hri] at hxi
  have hc {x y z : GridLattice n} (hx : x ∈ S) (hz : z ∈ S) (hxy : x ≤ y) (hyz : y ≤ z) : y ∈ S := by
    obtain ⟨i, hxi, hzi⟩ := tack_legs_comparable hmove leg hl hx.1 hz.1 (Or.inl (hxy.trans hyz))
    exact ⟨⟨i, tack_leg_convex leg hl hxi hzi hxy hyz⟩, fun he => (hS0 z hz).2.not_ge (he ▸ hyz i₀)⟩
  have hSX (x : GridLattice n) (hx : x ∈ S) : IsZero (X.obj x) := by
    by_cases h : x i₀ ≤ t i₀
    · exact hzero x h
    have hlt := (hS0 x hx).2
    obtain ⟨⟨i, hi⟩, _⟩ := hx
    have he : i = i₀ := by
      by_contra he
      exact h (hi.1 _ (hzeroIdx _ he)).le
    subst i
    let d := (r i₀ - x i₀).toNat
    have hd' : (d : ℤ) = r i₀ - x i₀ := Int.toNat_of_nonneg (by omega)
    have hd : 0 < d := by omega
    have hx' : x = r - (d : ℤ) • gridAxis i₀ := by
      funext j
      change x j = r j - (d : ℤ) * gridAxis i₀ j
      by_cases hej : j = i₀
      · subst j
        simp [gridAxis]
        omega
      · simp [gridAxis, hej, (hl0 x).mp hi |>.1 j hej]
    rw [hx']
    exact hattach.2.2.1 d hd
  have horig {z : GridLattice n} (hrz : r ≤ z) (j : Fin n) (hj : j ≠ i₀) (h : r j < z j) :
      X.map (homOfLE hrz) = 0 := by
    have hle : r + gridAxis j ≤ z := by
      intro l
      change r l + (if l = j then 1 else 0) ≤ z l
      by_cases hl' : l = j
      · subst l
        simp
        omega
      · simpa [hl'] using hrz l
    rw [← homOfLE_comp (le_add_gridAxis r j) hle, X.map_comp]
    have hh : X.map (homOfLE (le_add_gridAxis r j)) = 0 := hattach.2.2.2 j hj
    rw [hh, zero_comp]
  have witness {y : GridLattice n} (hy : ¬ y ≤ r)
      (hy0 : y i₀ ≤ r i₀) : ∃ j : Fin n, j ≠ i₀ ∧ r j < y j := by
    by_contra! hn'
    apply hy
    intro j
    by_cases he : j = i₀
    · simpa [he] using hy0
    · exact hn' j he
  have witnessExt {x y : GridLattice n} (hx : leg i₀ x) (hxy : x ≤ y) (hy : y ∉ S)
      (hyr : ¬ r ≤ y) : ∃ j : Fin n, j ≠ i₀ ∧ r j < y j := by
    by_contra! hn'
    have hfix (j : Fin n) (hj : j ≠ i₀) : y j = r j :=
      le_antisymm (hn' j hj) (((hl0 x).mp hx |>.1 j hj).ge.trans (hxy j))
    have hy0 : y i₀ < r i₀ := by
      by_contra! hn'
      apply hyr
      intro j
      by_cases h : j = i₀
      · simpa [h] using hn'
      · exact (hfix j h).ge
    exact hy ⟨⟨i₀, (hl0 y).mpr ⟨hfix, ((hl0 x).mp hx |>.2.1).trans (hxy _), hy0.le⟩⟩,
      fun h => hy0.ne (congrFun h i₀)⟩
  let eR : X.obj r ≅ K := hattach.2.1.some
  let exit {x y : GridLattice n} (hx : x ∈ S) (_ : y ∉ S) (_ : x ≤ y) :
      Y.obj ⟨x, hx⟩ ⟶ X.obj y :=
    if h : r ≤ y then if x ≤ r then eR.inv ≫ X.map (homOfLE h) else 0 else 0
  have hei {x y z : GridLattice n} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∉ S)
      (hxy : x ≤ y) (hyz : y ≤ z) :
      Y.map (homOfLE (show (⟨x, hx⟩ : S) ≤ ⟨y, hy⟩ from hxy)) ≫ exit hy hz hyz =
        exit hx hz (hxy.trans hyz) := by
    change 𝟙 K ≫ exit hy hz hyz = exit hx hz (hxy.trans hyz)
    rw [Category.id_comp]
    by_cases hrz : r ≤ z
    · by_cases hyr : y ≤ r
      · simp [exit, hrz, hyr, hxy.trans hyr]
      · by_cases hxr : x ≤ r
        · obtain ⟨j, hj, hj'⟩ := witness hyr (hS0 y hy).2.le
          simp [exit, hrz, hyr, hxr, horig hrz j hj (hj'.trans_le (hyz j))]
        · simp [exit, hrz, hyr, hxr]
    · simp [exit, hrz]
  have hee {x y z : GridLattice n} (hx : x ∈ S) (hy : y ∉ S) (hz : z ∉ S)
      (hxy : x ≤ y) (hyz : y ≤ z) :
      exit hx hy hxy ≫ X.map (homOfLE hyz) = exit hx hz (hxy.trans hyz) := by
    by_cases hxr : x ≤ r
    · by_cases hry : r ≤ y
      · simp only [exit, dite_eq_left hry, ite_eq_left hxr, dite_eq_left (hry.trans hyz), Category.assoc,
          ← X.map_comp, homOfLE_comp]
      · by_cases hrz : r ≤ z
        · obtain ⟨j, hj, hj'⟩ := witnessExt (hfirst hx hxr) hxy hy hry
          simp [exit, hxr, hry, hrz, horig hrz j hj (hj'.trans_le (hyz j))]
        · simp [exit, hry, hrz]
    · by_cases hry : r ≤ y <;> by_cases hrz : r ≤ z <;> simp [exit, hxr, hry, hrz]
  obtain ⟨L, eI, eE, he⟩ := tack_splice X Y hc exit hei hee (by
    intro x y z _ hy _ hxy hyz h
    rw [← homOfLE_comp hxy hyz, X.map_comp, (hSX y hy).eq_of_tgt (X.map (homOfLE hxy)) 0, zero_comp])
  let c : (extend G).obj X ⟶ A := (G.monotone.functor.lanAdjunction (ModuleCat.{0} k)).counit.app A
  let eC : (extend G).obj X ≅ A := @asIso _ _ _ _ c (restrictExtend_iso hattach.1)
  have hXX : Indecomposable X := by
    let F := (regularFloor_mono (n := n) s).functor
    have hFA : Nonempty (F ⋙ X ≅ A) :=
      ⟨(tack_extend_floor_iso G (regularFloor_mono s) (regularFloor_le_iff s hs) X).some ≪≫ eC⟩
    apply tack_monic_cover F X (tack_iso_indecomposable hFA.some.symm hA)
    intro x
    have h : F.obj (G x) = x := regularFloor_grid s hs x
    exact ⟨G x, Or.inl ⟨eqToHom h.symm, inferInstance⟩⟩
  have hE : Indecomposable (onSet L Sᶜ) := tack_iso_indecomposable eE.symm
    (tack_onset_indecomp hXX (fun x hx => hSX x (by simpa using hx)))
  let R (u v : GridLattice n) := ∃ f : u ⟶ v, IsIso (L.map f)
  have hIsoI {x y : GridLattice n} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≤ y) :
      IsIso (L.map (homOfLE hxy)) := by
    let f : (⟨x, hx⟩ : S) ⟶ ⟨y, hy⟩ := homOfLE hxy
    let ex : L.obj x ≅ K := eI.app ⟨x, hx⟩
    let ey : L.obj y ≅ K := eI.app ⟨y, hy⟩
    have h : L.map (homOfLE hxy) ≫ ey.hom = ex.hom ≫ 𝟙 K := eI.hom.naturality f
    let : IsIso (L.map (homOfLE hxy) ≫ ey.hom) := by rw [h, Category.comp_id]; infer_instance
    exact IsIso.of_isIso_comp_right _ ey.hom
  have hIsoR {x : GridLattice n} (hx : x ∈ S) (hxr : x ≤ r) :
      IsIso (L.map (homOfLE hxr)) := by
    let ex : L.obj x ≅ K := eI.app ⟨x, hx⟩
    let ey : L.obj r ≅ X.obj r := eE.app ⟨r, hr⟩
    let exi : K ⟶ X.obj r := exit hx hr hxr
    have h : L.map (homOfLE hxr) ≫ ey.hom = ex.hom ≫ exi := he hx hr hxr
    have hh : exi = eR.inv := by simp [exi, exit, hxr]
    let : IsIso (L.map (homOfLE hxr) ≫ ey.hom) := by rw [h, hh]; infer_instance
    exact IsIso.of_isIso_comp_right _ ey.hom
  have hL : Indecomposable L := by
    apply tack_zigzag_cover L hE
    have hedge (i : Fin n) (x y : GridLattice n) (hx : leg i x) (hy : leg i y) :
        Relation.EqvGen R x y := by
      have ordered {u v : GridLattice n} (hu : leg i u) (hv : leg i v) (huv : u ≤ v) : R u v := by
        by_cases hur : u = r
        · subst u
          by_cases hvr : v = r
          · subst v; exact ⟨𝟙 _, by rw [L.map_id]; infer_instance⟩
          · exact ((hS0 v ⟨⟨i, hv⟩, hvr⟩).2.not_ge (huv i₀)).elim
        · have huS : u ∈ S := ⟨⟨i, hu⟩, hur⟩
          by_cases hvr : v = r
          · subst v; exact ⟨homOfLE huv, hIsoR huS huv⟩
          · exact ⟨homOfLE huv, hIsoI huS ⟨⟨i, hv⟩, hvr⟩ huv⟩
      rcases tack_leg_order leg hl hx hy with h | h
      · exact .rel _ _ (ordered hx hy h)
      · exact .symm _ _ (.rel _ _ (ordered hy hx h))
    have flatten {u v : GridLattice n} (h : Relation.EqvGen (Relation.EqvGen R) u v) :
        Relation.EqvGen R u v := by
      induction h with
      | rel _ _ h => exact h
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
    intro x
    by_cases hx : x ∈ S
    · exact ⟨⟨r, hr⟩, flatten (tack_legs_connected leg hl hedge x hx.1)⟩
    · exact ⟨⟨x, hx⟩, .refl _⟩
  have hfin : S.Finite := by
    apply (Set.finite_Icc (a := fun i => min (r i) (t i)) (b := fun i => max (r i) (t i))).subset
    rintro x ⟨⟨i, hi⟩, _⟩
    constructor <;> intro j
    · rcases lt_trichotomy j i with h | rfl | h
      · rw [hi.1 j h]; exact min_le_right _ _
      · exact hi.2.2.1
      · rw [hi.2.1 j h]; exact min_le_left _ _
    · rcases lt_trichotomy j i with h | rfl | h
      · rw [hi.1 j h]; exact le_max_right _ _
      · exact hi.2.2.2
      · rw [hi.2.1 j h]; exact le_max_left _ _
  have hThin : ThinSet s (gridCellUnion s hs S) := by
    convert lemma3_9 s hs S 1 ?_ using 1
    · simp
    · intro z hz hw
      have hle : z ≤ z + (fun _ => (1 : ℤ)) := fun j => by change z j ≤ z j + 1; omega
      obtain ⟨i, hi, hi'⟩ := tack_legs_comparable hmove leg hl hz.1 hw.1 (Or.inl hle)
      obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ i := by
        by_cases h : i = i₀
        · exact ⟨i₁, fun he => by have hh := congrArg Fin.val (he.trans h); contradiction⟩
        · exact ⟨i₀, Ne.symm h⟩
      have he : z j = (z + (fun _ => (1 : ℤ)) : GridLattice n) j := by
        rcases lt_or_gt_of_ne hj with h | h
        · exact (hi.1 j h).trans (hi'.1 j h).symm
        · exact (hi.2.1 j h).trans (hi'.2.1 j h).symm
      change z j = z j + 1 at he
      omega
  let A' := (extend G).obj L
  have hAg : IsGridExtension G A' := ⟨L, ⟨Iso.refl _⟩⟩
  have hA' : Indecomposable A' := tack_extend_indecomposable s hs hL
  have hPFD : P2208_00300.PFD L := by
    intro x
    have lift {V W : ModuleCat.{0} k} (e : V ≅ W) [Module.Finite k W] : Module.Finite k V :=
      Module.Finite.of_injective e.hom.hom ((ModuleCat.mono_iff_injective _).mp inferInstance)
    by_cases hx : x ∈ S
    · let e : L.obj x ≅ K := eI.app ⟨x, hx⟩
      let : Module.Finite k K := inferInstanceAs (Module.Finite k k)
      exact lift e
    · let e : L.obj x ≅ X.obj x := eE.app ⟨x, hx⟩
      let : Module.Finite k (X.obj x) := finitelyPresented_pfd hfp (G x)
      exact lift e
  have hAgree : AgreeOutside A A' (gridCellUnion s hs S) := by
    obtain ⟨e⟩ := regularExtend_agree s hs S (X := X) (Y := L) ⟨eE.symm⟩
    exact ⟨Functor.isoWhiskerLeft _ eC.symm ≪≫ e⟩
  have hFP : FinitelyPresented A' := by
    apply tack_finite_patch (by omega : 1 ≤ n) s hs hfin.toFinset hfp (tack_pfd_extend s hs hPFD) hAg
    simpa using hAgree
  have hℓ (j : Fin n) (hj : j ≠ ℓ) : j < ℓ := by
    have hlt := j.isLt
    have hne : j.val ≠ n - 1 := fun he => hj (Fin.ext he)
    change j.val < n - 1
    omega
  have i0ℓ : i₀ ≠ ℓ := by
    intro h
    have hh := congrArg Fin.val h
    change 0 = n - 1 at hh
    omega
  have hℓne : t ℓ ≠ r ℓ := by
    have h := hmove ℓ
    split at h <;> omega
  have htleg : leg ℓ t := ⟨fun _ _ => rfl, fun j hj => False.elim (hj.not_ge ((le_of_lt (hℓ j hj.ne')))),
    min_le_right _ _, le_max_right _ _⟩
  have htS : t ∈ S := ⟨⟨ℓ, htleg⟩, fun h => ht₀.ne (congrFun h i₀)⟩
  have htR : ¬ t ≤ r := fun h => ht₁.not_ge (h i₁)
  have last_slice {x : GridLattice n} (hx : ∃ j, leg j x) (he : x ℓ ≠ r ℓ) : leg ℓ x := by
    obtain ⟨j, hj⟩ := hx
    by_cases hj' : j = ℓ
    · simpa only [hj'] using hj
    · exact (he (hj.2.1 _ (hℓ _ hj'))).elim
  have hext (d : ℕ) (hd : 0 < d) :
      let p := t - (d : ℤ) • gridAxis (lastAntennaAxis n hpos)
      p ∉ S ∧ IsZero (X.obj p) := by
    have hd' : (0 : ℤ) < d := by exact_mod_cast hd
    dsimp only
    unfold lastAntennaAxis
    split
    · let p := t - (d : ℤ) • gridAxis i₀
      change p ∉ S ∧ IsZero (X.obj p)
      have hpℓ : p ℓ = t ℓ := by simp [p, gridAxis, i0ℓ.symm]
      have hp0 : p i₀ = t i₀ - d := by simp [p, gridAxis]
      refine ⟨?_, hzero p (show p i₀ ≤ t i₀ by rw [hp0]; omega)⟩
      intro hp
      have hh := (last_slice hp.1 (hpℓ.trans_ne hℓne)).1 i₀ (hℓ _ i0ℓ)
      rw [hp0] at hh
      omega
    · let p := t - (d : ℤ) • gridAxis ℓ
      change p ∉ S ∧ IsZero (X.obj p)
      rename_i hnodd
      have hlEven : ℓ.val % 2 = 0 := by change (n - 1) % 2 = 0; omega
      have ht' : t ℓ < r ℓ := by simpa only [hlEven, ite_eq_left] using hmove ℓ
      have hpℓ : p ℓ = t ℓ - d := by simp [p, gridAxis]
      have hp0 : p i₀ = t i₀ := by simp [p, gridAxis, i0ℓ]
      refine ⟨?_, hzero p hp0.le⟩
      intro hp
      have he : p ℓ ≠ r ℓ := by rw [hpℓ]; omega
      have hh := (last_slice hp.1 he).2.2.1
      rw [min_eq_right ht'.le, hpℓ] at hh
      omega
  have hside (j : Fin n) (hj : j ≠ lastAntennaAxis n hpos) : t + gridAxis j ∉ S := by
    let p := t + gridAxis j
    change p ∉ S
    intro hp
    by_cases hj' : j = ℓ
    · subst j
      have hnEven : n % 2 = 0 := by
        by_contra h
        exact hj (by simp [lastAntennaAxis, h, ℓ])
      have hlOdd : ℓ.val % 2 ≠ 0 := by change (n - 1) % 2 ≠ 0; omega
      have ht' : r ℓ < t ℓ := by simpa [hlOdd] using hmove ℓ
      have hpℓ : p ℓ = t ℓ + 1 := by simp [p, gridAxis]
      have he : p ℓ ≠ r ℓ := by rw [hpℓ]; omega
      have hh := (last_slice hp.1 he).2.2.2
      rw [max_eq_right ht'.le, hpℓ] at hh
      omega
    · have hpℓ : p ℓ = t ℓ := by simp [p, gridAxis, Ne.symm hj']
      have hh := (last_slice hp.1 (hpℓ.trans_ne hℓne)).1 j (hℓ _ hj')
      have hpj : p j = t j + 1 := by simp [p, gridAxis]
      rw [hpj] at hh
      omega
  let u : L ⟶ G.monotone.functor ⋙ A' := G.monotone.functor.lanUnit.app L
  let : IsIso u := tack_grid_unit_iso G L
  refine ⟨A', hA', hFP, ?_, gridCellUnion s hs S, hThin, hAgree⟩
  refine ⟨hAg, ⟨((asIso u).app t).symm ≪≫ eI.app ⟨t, htS⟩⟩, ?_, ?_⟩
  · intro d hd
    obtain ⟨hp, hpZ⟩ := hext d hd
    exact (hpZ.of_iso (eE.app ⟨_, hp⟩)).of_iso ((asIso u).app _).symm
  · intro j hj
    let z := t + gridAxis j
    let f : t ⟶ z := homOfLE (le_add_gridAxis t j)
    have hz : z ∉ S := hside j hj
    have hLzero : L.map f = 0 := by
      let ex : L.obj t ≅ K := eI.app ⟨t, htS⟩
      let ey : L.obj z ≅ X.obj z := eE.app ⟨z, hz⟩
      let exi : K ⟶ X.obj z := exit htS hz (le_add_gridAxis t j)
      have h : L.map f ≫ ey.hom = ex.hom ≫ exi := he htS hz (le_add_gridAxis t j)
      have hh : exi = 0 := by simp [exi, exit, htR]
      exact (cancel_mono ey.hom).mp (by rw [h, hh, comp_zero, zero_comp])
    apply (cancel_epi (u.app t)).mp
    rw [comp_zero]
    exact (u.naturality f).symm.trans (by rw [hLzero, zero_comp])

private theorem tack_five_thin {i j : Fin n} {a b c : ℤ} (hbc : c < b)
    (U : Set (GridLattice n))
    (hU : ∀ x ∈ U, (x i ≤ a - 1 ∧ b ≤ x j ∧ x j ≤ b + 4) ∨
      (a - 2 ≤ x i ∧ x i ≤ a - 1 ∧ c ≤ x j ∧ x j ≤ b - 1) ∨
      (a - 2 ≤ x i ∧ c - 1 ≤ x j ∧ x j ≤ c)) :
    ∀ x ∈ U, x + (fun _ => (5 : ℤ)) ∉ U := by
  intro x hx hy
  let y : GridLattice n := x + (fun _ => (5 : ℤ))
  have hi : y i = x i + 5 := rfl
  have hj : y j = x j + 5 := rfl
  rcases hU x hx with h | h | h <;> rcases hU y hy with h' | h' | h' <;> omega

private theorem tack_rail {i j : Fin n} (hij : i ≠ j) {a b : ℤ} {r : GridLattice n}
    (ha : a < r i) (_hb : r j ≤ b) :
    let _ : SmallCategory (GridLattice n) := Preorder.smallCategory (GridLattice n)
    ∀ (X : PMod (GridLattice n) k) (hX : Indecomposable X)
    (hline : Nonempty (X.obj r ≅ ModuleCat.of k k))
    (hpred : ∀ d : ℕ, 0 < d → IsZero (X.obj (r - (d : ℤ) • gridAxis i)))
    (hside : ∀ l : Fin n, l ≠ i → X.map (homOfLE (le_add_gridAxis r l)) = 0)
    (hleft : ∀ x : GridLattice n, x i ≤ a → IsZero (X.obj x)),
    let p := Function.update r i a
    let q := Function.update p j b
    let S : Set (GridLattice n) := (Set.Icc p r ∪ Set.Icc p q) \ {r}
    let Y : PMod S k := (Functor.const S).obj (ModuleCat.of k k)
    ∃ L : PMod (GridLattice n) k, Indecomposable L ∧ ∃ (eI : onSet L S ≅ Y)
      (eE : onSet L Sᶜ ≅ onSet X Sᶜ),
      ∀ {x y : GridLattice n} (hx : x ∈ S) (hy : y ∉ S) (hxy : x ≤ y),
        L.map (homOfLE hxy) ≫ eE.hom.app ⟨y, hy⟩ = eI.hom.app ⟨x, hx⟩ ≫
          (if h : r ≤ y then if x ≤ r then hline.some.inv ≫ X.map (homOfLE h) else 0 else 0) := by
  dsimp only
  let : SmallCategory (GridLattice n) := Preorder.smallCategory (GridLattice n)
  intro X hX hline hpred hside hleft
  let p := Function.update r i a
  let q := Function.update p j b
  let S : Set (GridLattice n) := (Set.Icc p r ∪ Set.Icc p q) \ {r}
  let K := ModuleCat.of k k
  let Y : PMod S k := (Functor.const S).obj K
  have hp_i : p i = a := Function.update_self _ _ _
  have hp_ne (l : Fin n) (hl : l ≠ i) : p l = r l := Function.update_of_ne hl _ _
  have hq_i : q i = a := (Function.update_of_ne hij _ _).trans hp_i
  have hpr : p ≤ r := fun l => by
    by_cases h : l = i
    · subst l; exact hp_i.le.trans ha.le
    · exact (hp_ne l h).le
  have hpS : p ∈ S := ⟨Or.inl ⟨le_rfl, hpr⟩, fun hp => ha.ne (hp_i.symm.trans (congrFun hp i))⟩
  have hrS : r ∉ S := fun hr => hr.2 rfl
  have hfloor {x : GridLattice n} (hx : x ∈ S) : p ≤ x := hx.1.elim And.left And.left
  have hceil {x : GridLattice n} (hx : x ∈ S) : x i < r i := by
    rcases hx.1 with hr | hq
    · refine lt_of_le_of_ne (hr.2 i) ?_
      intro h
      apply hx.2
      funext l
      by_cases he : l = i
      · simpa [he] using h
      · exact le_antisymm (hr.2 l) ((hp_ne l he).ge.trans (hr.1 l))
    · exact (hq.2 i).trans_lt (hq_i.le.trans_lt ha)
  have hc {x y z : GridLattice n} (hx : x ∈ S) (hz : z ∈ S) (hxy : x ≤ y) (hyz : y ≤ z) : y ∈ S := by
    refine ⟨?_, fun h => (hceil hz).not_ge (h ▸ hyz i)⟩
    have hpy := (hfloor hx).trans hxy
    exact hz.1.elim (fun hr => Or.inl ⟨hpy, hyz.trans hr.2⟩) (fun hq => Or.inr ⟨hpy, hyz.trans hq.2⟩)
  have hSX (x : GridLattice n) (hx : x ∈ S) : IsZero (X.obj x) := by
    rcases hx.1 with hr | hq
    · let d := (r i - x i).toNat
      have hlt := hceil hx
      have hd' : (d : ℤ) = r i - x i := Int.toNat_of_nonneg (by omega)
      have hd : 0 < d := by omega
      have he : x = r - (d : ℤ) • gridAxis i := by
        funext l
        change x l = r l - (d : ℤ) * gridAxis i l
        by_cases hl : l = i
        · subst l; simp [gridAxis]; omega
        · have hh : x l = r l := le_antisymm (hr.2 l) ((hp_ne l hl).ge.trans (hr.1 l))
          simp [gridAxis, hl, hh]
      rw [he]
      exact hpred d hd
    · exact hleft x ((hq.2 i).trans_eq hq_i)
  have horig {z : GridLattice n} (hrz : r ≤ z) (l : Fin n) (hl : l ≠ i) (h : r l < z l) :
      X.map (homOfLE hrz) = 0 := by
    have hle : r + gridAxis l ≤ z := fun u => by
      change r u + (if u = l then 1 else 0) ≤ z u
      by_cases hu : u = l
      · subst u; simp; omega
      · simpa [hu] using hrz u
    rw [← homOfLE_comp (le_add_gridAxis r l) hle, X.map_comp, hside l hl, zero_comp]
  have witnessExt {y : GridLattice n} (hpy : p ≤ y) (hy : y ∉ S) (hyr : ¬ r ≤ y) :
      ∃ l : Fin n, l ≠ i ∧ r l < y l := by
    by_contra! hn
    have hfix (l : Fin n) (hl : l ≠ i) : y l = r l :=
      le_antisymm (hn l hl) ((hp_ne l hl).ge.trans (hpy l))
    have hi : y i < r i := by
      by_contra! hn'
      apply hyr
      intro l
      by_cases hl : l = i
      · simpa [hl] using hn'
      · exact (hfix l hl).ge
    have hyr' : y ≤ r := fun l => by
      by_cases hl : l = i
      · simpa [hl] using hi.le
      · exact (hfix l hl).le
    exact hy ⟨Or.inl ⟨hpy, hyr'⟩, fun h => hi.ne (congrFun h i)⟩
  let exit {x y : GridLattice n} (hx : x ∈ S) (_ : y ∉ S) (_ : x ≤ y) : Y.obj ⟨x, hx⟩ ⟶ X.obj y :=
    if h : r ≤ y then if x ≤ r then hline.some.inv ≫ X.map (homOfLE h) else 0 else 0
  have hei {x y z : GridLattice n} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∉ S)
      (hxy : x ≤ y) (hyz : y ≤ z) :
      Y.map (homOfLE (show (⟨x, hx⟩ : S) ≤ ⟨y, hy⟩ from hxy)) ≫ exit hy hz hyz =
        exit hx hz (hxy.trans hyz) := by
    change 𝟙 K ≫ exit hy hz hyz = exit hx hz (hxy.trans hyz)
    rw [Category.id_comp]
    by_cases hrz : r ≤ z
    · by_cases hyr : y ≤ r
      · simp [exit, hrz, hyr, hxy.trans hyr]
      · by_cases hxr : x ≤ r
        · have h : ∃ l : Fin n, l ≠ i ∧ r l < y l := by
            by_contra! hn
            apply hyr
            intro l
            by_cases hl : l = i
            · simpa [hl] using (hceil hy).le
            · exact hn l hl
          obtain ⟨l, hl, hl'⟩ := h
          simp [exit, hrz, hyr, hxr, horig hrz l hl (hl'.trans_le (hyz l))]
        · simp [exit, hrz, hyr, hxr]
    · simp [exit, hrz]
  have hee {x y z : GridLattice n} (hx : x ∈ S) (hy : y ∉ S) (hz : z ∉ S)
      (hxy : x ≤ y) (hyz : y ≤ z) :
      exit hx hy hxy ≫ X.map (homOfLE hyz) = exit hx hz (hxy.trans hyz) := by
    by_cases hxr : x ≤ r
    · by_cases hry : r ≤ y
      · simp only [exit, dite_eq_left hry, ite_eq_left hxr, dite_eq_left (hry.trans hyz), Category.assoc,
          ← X.map_comp, homOfLE_comp]
      · by_cases hrz : r ≤ z
        · obtain ⟨l, hl, hl'⟩ := witnessExt ((hfloor hx).trans hxy) hy hry
          simp [exit, hxr, hry, hrz, horig hrz l hl (hl'.trans_le (hyz l))]
        · simp [exit, hry, hrz]
    · by_cases hry : r ≤ y <;> by_cases hrz : r ≤ z <;> simp [exit, hxr, hry, hrz]
  obtain ⟨L, eI, eE, he⟩ := tack_splice X Y hc exit hei hee (by
    intro x y z _ hy _ hxy hyz h
    rw [← homOfLE_comp hxy hyz, X.map_comp, (hSX y hy).eq_of_tgt (X.map (homOfLE hxy)) 0, zero_comp])
  refine ⟨L, ?_, eI, eE, he⟩
  have hE : Indecomposable (onSet L Sᶜ) := tack_iso_indecomposable eE.symm
    (tack_onset_indecomp hX (fun x hx => hSX x (by simpa using hx)))
  let ep : L.obj p ≅ K := eI.app ⟨p, hpS⟩
  let er : L.obj r ≅ X.obj r := eE.app ⟨r, hrS⟩
  have hIsoR : IsIso (L.map (homOfLE hpr)) := by
    let exi : K ⟶ X.obj r := exit hpS hrS hpr
    have h : L.map (homOfLE hpr) ≫ er.hom = ep.hom ≫ exi := he hpS hrS hpr
    have hh : exi = hline.some.inv := by simp [exi, exit, hpr]
    let : IsIso (L.map (homOfLE hpr) ≫ er.hom) := by rw [h, hh]; infer_instance
    exact IsIso.of_isIso_comp_right _ er.hom
  apply tack_zigzag_cover L hE
  intro x
  by_cases hx : x ∈ S
  · let f : (⟨p, hpS⟩ : S) ⟶ ⟨x, hx⟩ := homOfLE (hfloor hx)
    let ex : L.obj x ≅ K := eI.app ⟨x, hx⟩
    have h : L.map (homOfLE (hfloor hx)) ≫ ex.hom = ep.hom ≫ 𝟙 K := eI.hom.naturality f
    let : IsIso (L.map (homOfLE (hfloor hx)) ≫ ex.hom) := by rw [h, Category.comp_id]; infer_instance
    have hg : IsIso (L.map (homOfLE (hfloor hx))) := IsIso.of_isIso_comp_right _ ex.hom
    exact ⟨⟨r, hrS⟩, .trans _ _ _ (.symm _ _ (.rel _ _ ⟨homOfLE (hfloor hx), hg⟩))
      (.rel _ _ ⟨homOfLE hpr, hIsoR⟩)⟩
  · exact ⟨⟨x, hx⟩, .refl _⟩

private theorem tack_glue_over_iso {P : Type} [PartialOrder P] {U V : Set P} (h : GlueCover U V)
    (M : PMod U k) (N : PMod V k) (e : onLeftOverlap (V := V) M ≅ onRightOverlap (U := U) N) :
    ∃ (L : PMod P k), Nonempty (onSet L U ≅ M) ∧ Nonempty (onSet L V ≅ N) := by
  let obj (x : V) : ModuleCat k := if hx : x.val ∈ U then M.obj ⟨x.val, hx⟩ else N.obj x
  let ec (x : V) (hx : x.val ∈ U) : obj x = M.obj ⟨x.val, hx⟩ := dite_eq_left hx
  let q (x : V) (hx : x.val ∈ U) : M.obj ⟨x.val, hx⟩ ≅ N.obj x := e.app ⟨x.val, hx, x.property⟩
  let u (x : V) : obj x ≅ N.obj x :=
    if hx : x.val ∈ U then eqToIso (ec x hx) ≪≫ q x hx else eqToIso (dite_eq_right hx)
  let N' : PMod V k := {
    obj := obj
    map := fun {x y} f => (u x).hom ≫ N.map f ≫ (u y).inv
    map_id := by intro x; simp
    map_comp := by intro x y z f g; simp [Category.assoc] }
  let eu : N' ≅ N := NatIso.ofComponents u (by
    intro x y f
    change ((u x).hom ≫ N.map f ≫ (u y).inv) ≫ (u y).hom = (u x).hom ≫ N.map f
    simp [Category.assoc])
  let vl (x : ↥(U ∩ V)) : V := ⟨x.val, x.property.2⟩
  let ul (x : ↥(U ∩ V)) : U := ⟨x.val, x.property.1⟩
  have eqObj (x : ↥(U ∩ V)) : (onLeftOverlap (V := V) M).obj x = (onRightOverlap (U := U) N').obj x :=
    (ec (vl x) x.property.1).symm
  have eqD (x : ↥(U ∩ V)) : u (vl x) = eqToIso (ec (vl x) x.property.1) ≪≫ q (vl x) x.property.1 :=
    dite_eq_left x.property.1
  have he : onLeftOverlap (V := V) M = onRightOverlap (U := U) N' := by
    refine CategoryTheory.Functor.ext eqObj (fun x y f => ?_)
    let fV : vl x ⟶ vl y := homOfLE (leOfHom f)
    let fU : ul x ⟶ ul y := homOfLE (leOfHom f)
    change M.map fU = eqToHom (ec (vl x) x.property.1).symm ≫
      ((u (vl x)).hom ≫ N.map fV ≫ (u (vl y)).inv) ≫ eqToHom (ec (vl y) y.property.1)
    rw [eqD x, eqD y]
    simp only [Iso.trans_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have hc : M.map fU ≫ (q (vl y) y.property.1).hom = (q (vl x) x.property.1).hom ≫ N.map fV :=
      e.hom.naturality f
    apply (cancel_mono (q (vl y) y.property.1).hom).mp
    simpa [Category.assoc] using hc
  obtain ⟨L, ⟨h1, h2⟩, _⟩ := lemma3_3 h M N' he
  exact ⟨L, ⟨eqToIso h1⟩, ⟨eqToIso h2 ≪≫ eu⟩⟩

private theorem tack_zero_exterior_indecomp {P : Type} [PartialOrder P] {X : PMod P k}
    {S : Set P} (hS : Indecomposable (onSet X S)) (hz : ∀ x ∉ S, IsZero (X.obj x)) : Indecomposable X := by
  refine ⟨fun h => hS.1 (Functor.isZero _ (fun x => h.obj x.val)), ?_⟩
  have peel (U V : PMod P k) (e : X ≅ U ⊞ V) (hU : IsZero (onSet U S)) : IsZero U := by
    let a : U ⟶ X := biprod.inl ≫ e.inv
    let b : X ⟶ U := e.hom ≫ biprod.fst
    have h : a ≫ b = 𝟙 U := by simp [a, b]
    apply Functor.isZero U
    intro x
    by_cases hx : x ∈ S
    · exact hU.obj ⟨x, hx⟩
    · apply (IsZero.iff_id_eq_zero (U.obj x)).mpr
      have heq : a.app x ≫ b.app x = 𝟙 (U.obj x) := congrArg (fun f : U ⟶ U => f.app x) h
      rw [← heq, (hz x hx).eq_of_tgt (a.app x) 0, zero_comp]
  intro U V e
  let F := (Functor.whiskeringLeft S P (ModuleCat.{0} k)).obj (intoPoset S)
  let : PreservesBinaryBiproduct U V F := preservesBinaryBiproduct_of_preservesBinaryProduct F
  rcases hS.2 _ _ (F.mapIso e ≪≫ F.mapBiprod U V) with hU | hV
  · exact Or.inl (peel U V e hU)
  · exact Or.inr (peel V U (e ≪≫ biprod.braiding U V) hV)

private theorem tack_gadget_ports {i j : Fin n} (hij : i ≠ j) (a : GridLattice n) :
    let _ : SmallCategory (GridLattice n) := Preorder.smallCategory (GridLattice n)
    let b : GridLattice n := fun l => if l = i ∨ l = j then a l + 4 else a l
    let T := Set.Icc (a - gridAxis j) b
    let p (d : ℤ) : GridLattice n := fun l => if l = i then a l + d else if l = j then a l - 1 else a l
    ∃ W : PMod (GridLattice n) k, Indecomposable W ∧ P2208_00300.PFD W ∧
      (∀ x ∉ T, IsZero (W.obj x)) ∧
      (∀ x ∈ T, x j < a j → x i < a i + 3 → IsZero (W.obj x)) ∧
      Nonempty (W.obj (p 3) ≅ ModuleCat.of k k) ∧ Nonempty (W.obj (p 4) ≅ ModuleCat.of k k) ∧
      (∀ h : p 3 ≤ p 4, W.map (homOfLE h) = 0) := by
  dsimp only
  let : SmallCategory (GridLattice n) := Preorder.smallCategory (GridLattice n)
  let : SmallCategory GadgetGrid := Preorder.smallCategory GadgetGrid
  let b : GridLattice n := fun l => if l = i ∨ l = j then a l + 4 else a l
  let T := Set.Icc (a - gridAxis j) b
  let V := Set.Icc a b
  let p (d : ℤ) : GridLattice n := fun l => if l = i then a l + d else if l = j then a l - 1 else a l
  have haB : a ≤ b := fun l => by change a l ≤ ite _ _ _; split <;> omega
  have hsub : V ⊆ T := fun x hx => ⟨(show a - gridAxis j ≤ a from fun l => by
    change a l - (if l = j then 1 else 0) ≤ a l
    split <;> omega).trans hx.1, hx.2⟩
  obtain ⟨e, he⟩ := tack_gadget_axis_rectangle hij a
  let z (x : T) : V := ⟨x.val ⊔ a, le_sup_right, sup_le x.property.2 haB⟩
  let q : T → GadgetGrid := e ∘ z
  have hzmono : Monotone z := fun x y h => show x.val ⊔ a ≤ y.val ⊔ a from
    sup_le_sup_right (show x.val ≤ y.val from h) a
  have hq : Monotone q := e.monotone.comp hzmono
  let C := hq.functor
  let Y := C ⋙ gadget k
  let f (v : GadgetGrid) : T := ⟨(e.symm v).val, hsub (e.symm v).property⟩
  have hf : Monotone f := fun _ _ hv => e.symm.monotone hv
  let F := hf.functor
  have hsec (v : GadgetGrid) : q (f v) = v := by
    have hh : z (f v) = e.symm v := Subtype.ext (sup_eq_left.mpr (e.symm v).property.1)
    change e (z (f v)) = v
    rw [hh, e.apply_symm_apply]
  have hFC : F ⋙ C = 𝟭 GadgetGrid := CategoryTheory.Functor.ext hsec (fun _ _ _ => Subsingleton.elim _ _)
  have hFY : F ⋙ Y = gadget k := by
    change (F ⋙ C) ⋙ gadget k = gadget k
    rw [hFC]
    rfl
  have hY : Indecomposable Y := by
    apply tack_monic_cover F Y (tack_iso_indecomposable (eqToIso hFY.symm) (lemma3_12 (k := k)))
    intro x
    let v := q x
    have hh : e.symm v = z x := e.symm_apply_apply (z x)
    have h : x ≤ f v := by change x.val ≤ (e.symm v).val; rw [hh]; exact le_sup_left
    have hmap : C.map (homOfLE h) =
        @eqToHom GadgetGrid (Preorder.smallCategory GadgetGrid).toCategoryStruct (C.obj x) (C.obj (f v)) (hsec v).symm :=
      Subsingleton.elim _ _
    refine ⟨v, Or.inl ⟨homOfLE h, ?_⟩⟩
    change Mono ((gadget k).map (C.map (homOfLE h)))
    rw [hmap]
    infer_instance
  have hT {x y z : GridLattice n} (hx : x ∈ T) (hz : z ∈ T) (hxy : x ≤ y) (hyz : y ≤ z) : y ∈ T :=
    ⟨hx.1.trans hxy, hyz.trans hz.2⟩
  obtain ⟨W, eI, eE, _⟩ := tack_splice (0 : PMod (GridLattice n) k) Y hT
    (fun _ _ _ => 0) (by intros; simp) (by intros; simp) (by intros; simp)
  have hZ (x : GridLattice n) (hx : x ∉ T) : IsZero (W.obj x) :=
    (((Functor.isZero_iff _).mp (isZero_zero (PMod (GridLattice n) k))) x).of_iso (eE.app ⟨x, hx⟩)
  have hW := tack_zero_exterior_indecomp (tack_iso_indecomposable eI.symm hY) hZ
  have hWF : P2208_00300.PFD W := by
    intro x
    by_cases hx : x ∈ T
    · let u : W.obj x ≅ (gadget k).obj (q ⟨x, hx⟩) := eI.app ⟨x, hx⟩
      let : Module.Finite k ((gadget k).obj (q ⟨x, hx⟩)) := inferInstanceAs
        (Module.Finite k (Fin (gadgetDimension (q ⟨x, hx⟩)) → k))
      exact Module.Finite.of_injective u.hom.hom ((ModuleCat.mono_iff_injective _).mp inferInstance)
    · let u : W.obj x ≅ ModuleCat.of k PUnit := (hZ x hx).iso (ModuleCat.isZero_of_subsingleton _)
      exact Module.Finite.of_injective u.hom.hom ((ModuleCat.mono_iff_injective _).mp inferInstance)
  have hqcoord (x : T) : (q x).1.val = (x.val i - a i).toNat ∧ (q x).2.val = (max (x.val j) (a j) - a j).toNat := by
    have hx : a i ≤ x.val i := by
      have hh := x.property.1 i
      simpa [gridAxis, hij] using hh
    refine ⟨?_, (he (z x)).2⟩
    change (e (z x)).1.val = _
    rw [(he (z x)).1]
    change (max (x.val i) (a i) - a i).toNat = _
    rw [max_eq_left hx]
  have hp (d : ℤ) (hd₁ : 0 ≤ d) (hd₂ : d ≤ 4) : p d ∈ T := by
    constructor <;> intro l
    · change a l - gridAxis j l ≤ p d l
      by_cases hi : l = i <;> by_cases hj : l = j <;> simp [p, gridAxis, hi, hj, hij, hij.symm, hd₁]
    · change p d l ≤ b l
      by_cases hi : l = i <;> by_cases hj : l = j <;> simp [p, b, hi, hj, hij, hij.symm, hd₂] <;> omega
  have hp₃ : p 3 ∈ T := hp 3 (by decide) (by decide)
  have hp₄ : p 4 ∈ T := hp 4 (by decide) (by decide)
  have hpq (d : ℤ) (h : p d ∈ T) : (q ⟨p d, h⟩).1.val = d.toNat ∧ (q ⟨p d, h⟩).2.val = 0 := by
    have hc := hqcoord ⟨p d, h⟩
    simpa [p, hij, hij.symm] using hc
  have h₃ : q ⟨p 3, hp₃⟩ = ((3, 0) : GadgetGrid) :=
    Prod.ext (Fin.ext (hpq 3 hp₃).1) (Fin.ext (hpq 3 hp₃).2)
  have h₄ : q ⟨p 4, hp₄⟩ = ((4, 0) : GadgetGrid) :=
    Prod.ext (Fin.ext (hpq 4 hp₄).1) (Fin.ext (hpq 4 hp₄).2)
  have hport (x : T) (hd : gadgetDimension (q x) = 1) : Nonempty (W.obj x.val ≅ ModuleCat.of k k) :=
    ⟨eI.app x ≪≫ (tack_gadget_line (q x) hd).some⟩
  refine ⟨W, hW, hWF, hZ, ?_, hport ⟨p 3, hp₃⟩ (by rw [h₃]; decide), hport ⟨p 4, hp₄⟩ (by rw [h₄]; decide), ?_⟩
  · intro x hx hxj hxi
    let u : T := ⟨x, hx⟩
    obtain ⟨h1, h2⟩ := hqcoord u
    have h2' : (q u).2.val = 0 := by rw [h2, max_eq_right hxj.le]; simp
    have h1' : (q u).1.val < 3 := by
      change (q u).1.val = (x i - a i).toNat at h1
      omega
    have hd : gadgetDimension (q u) = 0 := by
      unfold gadgetDimension
      have hne₁ : (q u).1 ≠ 4 := fun heq => by have hh := congrArg Fin.val heq; change (q u).1.val = 4 at hh; omega
      have hne₂ : (q u).2 ≠ 4 := fun heq => by have hh := congrArg Fin.val heq; change (q u).2.val = 4 at hh; omega
      simp [hne₁, hne₂, h2', h1']
    have hzero : IsZero ((gadget k).obj (q u)) := by
      change IsZero (ModuleCat.of k (Fin (gadgetDimension (q u)) → k))
      rw [hd]
      exact ModuleCat.isZero_of_subsingleton _
    exact hzero.of_iso (eI.app u)
  · intro h
    let f : (⟨p 3, hp₃⟩ : T) ⟶ ⟨p 4, hp₄⟩ := homOfLE h
    let e₃ : W.obj (p 3) ≅ (gadget k).obj (q ⟨p 3, hp₃⟩) := eI.app ⟨p 3, hp₃⟩
    let e₄ : W.obj (p 4) ≅ (gadget k).obj (q ⟨p 4, hp₄⟩) := eI.app ⟨p 4, hp₄⟩
    have hm : (gadget k).map (C.map f) = 0 := by
      have hm' : gadgetMatrix k (q ⟨p 3, hp₃⟩) (q ⟨p 4, hp₄⟩) = 0 := by
        rw [h₃, h₄]
        funext l u
        rfl
      change ModuleCat.ofHom (gadgetMatrix k (q ⟨p 3, hp₃⟩) (q ⟨p 4, hp₄⟩)).mulVecLin = 0
      rw [hm', Matrix.mulVecLin_zero]
      rfl
    have heq : W.map (homOfLE h) ≫ e₄.hom = e₃.hom ≫ (gadget k).map (C.map f) := eI.hom.naturality f
    apply (cancel_mono e₄.hom).mp
    rw [heq, hm, comp_zero, zero_comp]

private theorem tack_grid_endpoint_le (u v : ℤ) : gridEndpoint u ≤ gridEndpoint v ↔ u ≤ v :=
  Iff.trans WithBot.coe_le_coe WithTop.coe_le_coe

private theorem tack_shell_geometry {i j : Fin n} (hij : i ≠ j) (a : GridLattice n) :
    let b : GridLattice n := fun l => if l = i ∨ l = j then a l + 4 else a l
    let R : GridRectangle n := ⟨fun l => gridEndpoint (a l), fun l => gridEndpoint (b l),
      fun l => (tack_grid_endpoint_le _ _).2 (by dsimp [b]; split <;> omega)⟩
    let T := Set.Icc (a - gridAxis j) b
    let p (d : ℤ) : GridLattice n := fun l => if l = i then a l + d else if l = j then a l - 1 else a l
    R.carrier = Set.Icc a b ∧ T ⊆ R.expanded ∧
      (∀ x ∈ R.expanded, x i ≤ a i + 5 ∧ a j - 1 ≤ x j) ∧
      (∀ x ∈ T, x ∉ R.carrier → x j = a j - 1) ∧
      (∀ d : ℤ, 0 ≤ d → d ≤ 4 → p d ∈ R.expanded ∩ R.carrierᶜ) ∧
      (∀ (r : GridLattice n) (d : ℤ), 0 ≤ d → d ≤ 4 → a i + d < r i → r j < a j - 1 →
        (∀ l, l ≠ i → l ≠ j → r l = a l) →
        let p' := Function.update r i (a i + d)
        let q' := Function.update p' j (a j - 1)
        let S := (Set.Icc p' r ∪ Set.Icc p' q') \ {r}
        (∀ x ∈ S, x ∉ R.carrier) ∧ (∀ x ∈ S, x ∈ R.expanded → x = p d) ∧ p d ∈ S ∧
        ∀ x ∈ S, (x i = a i + d ∧ r j ≤ x j ∧ x j ≤ a j - 1) ∨
          (a i + d ≤ x i ∧ x j = r j)) := by
  dsimp only
  let b : GridLattice n := fun l => if l = i ∨ l = j then a l + 4 else a l
  let R : GridRectangle n := ⟨fun l => gridEndpoint (a l), fun l => gridEndpoint (b l),
    fun l => (tack_grid_endpoint_le _ _).2 (by dsimp [b]; split <;> omega)⟩
  let T := Set.Icc (a - gridAxis j) b
  let p (d : ℤ) : GridLattice n := fun l => if l = i then a l + d else if l = j then a l - 1 else a l
  have hcar : R.carrier = Set.Icc a b := by
    ext x
    change (∀ l, gridEndpoint (a l) ≤ gridEndpoint (x l) ∧ gridEndpoint (x l) ≤ gridEndpoint (b l)) ↔ a ≤ x ∧ x ≤ b
    simp only [tack_grid_endpoint_le]
    exact ⟨fun h => ⟨fun l => (h l).1, fun l => (h l).2⟩, fun h l => ⟨h.1 l, h.2 l⟩⟩
  have hT : T ⊆ R.expanded := by
    intro x hx
    right
    intro l
    have hh := hx.1 l
    change a l - (if l = j then 1 else 0) ≤ x l at hh
    exact ⟨(tack_grid_endpoint_le _ _).2 (by split at hh <;> omega), (tack_grid_endpoint_le _ _).2 (hx.2 l)⟩
  have hExp (x : GridLattice n) (hx : x ∈ R.expanded) : x i ≤ a i + 5 ∧ a j - 1 ≤ x j := by
    have hb : b i = a i + 4 := by simp [b]
    rcases hx with h | h
    · have hi := (tack_grid_endpoint_le _ _).1 (h i).2
      have hj := (tack_grid_endpoint_le _ _).1 (h j).1
      omega
    · have hi := (tack_grid_endpoint_le _ _).1 (h i).2
      have hj := (tack_grid_endpoint_le _ _).1 (h j).1
      omega
  have hbot (x : GridLattice n) (hx : x ∈ T) (hn : x ∉ R.carrier) : x j = a j - 1 := by
    rw [hcar] at hn
    have hj := hx.1 j
    change a j - gridAxis j j ≤ x j at hj
    simp [gridAxis] at hj
    by_contra h
    apply hn
    refine ⟨fun l => ?_, hx.2⟩
    by_cases hl : l = j
    · subst l; change a j ≤ x j; omega
    · have hle := hx.1 l
      change a l - gridAxis j l ≤ x l at hle
      simpa [gridAxis, hl] using hle
  have hp (d : ℤ) (h0 : 0 ≤ d) (h4 : d ≤ 4) : p d ∈ R.expanded ∩ R.carrierᶜ := by
    refine ⟨hT ?_, ?_⟩
    · constructor <;> intro l
      · change a l - gridAxis j l ≤ p d l
        by_cases hi : l = i <;> by_cases hj : l = j <;> simp [p, gridAxis, hi, hj, h0] <;> omega
      · change p d l ≤ b l
        by_cases hi : l = i <;> by_cases hj : l = j <;> simp [p, b, hi, hj, h4] <;> omega
    · rw [Set.mem_compl_iff, hcar]
      intro h
      have hh := h.1 j
      simp [p, hij.symm] at hh
  refine ⟨hcar, hT, hExp, hbot, hp, ?_⟩
  intro r d h0 h4 hi hj he
  let u := Function.update r i (a i + d)
  let v := Function.update u j (a j - 1)
  let S := (Set.Icc u r ∪ Set.Icc u v) \ {r}
  have hui : u i = a i + d := Function.update_self _ _ _
  have huj : u j = r j := Function.update_of_ne hij.symm _ _
  have hvi : v i = a i + d := (Function.update_of_ne hij _ _).trans hui
  have hvj : v j = a j - 1 := Function.update_self _ _ _
  have hpc : v = p d := by
    funext l
    by_cases hli : l = i
    · subst l; simpa [p] using hvi
    · by_cases hlj : l = j
      · subst l; simpa [p, hli] using hvj
      · simp [v, u, p, hli, hlj, he l hli hlj]
  have hcoord (x : GridLattice n) (hx : x ∈ S) :
      (x i = a i + d ∧ r j ≤ x j ∧ x j ≤ a j - 1) ∨ (a i + d ≤ x i ∧ x j = r j) := by
    rcases hx.1 with h | h
    · exact Or.inr ⟨hui ▸ h.1 i, le_antisymm (h.2 j) (huj ▸ h.1 j)⟩
    · exact Or.inl ⟨le_antisymm (hvi ▸ h.2 i) (hui ▸ h.1 i), huj ▸ h.1 j, hvj ▸ h.2 j⟩
  refine ⟨?_, ?_, ?_, hcoord⟩
  · intro x hx hxc
    rw [hcar] at hxc
    have hz : a j ≤ x j := hxc.1 j
    rcases hcoord x hx with h | h <;> omega
  · intro x hx hxe
    change x = p d
    have hz := (hExp x hxe).2
    rcases hx.1 with h | h
    · have hh := h.2 j
      change x j ≤ r j at hh
      omega
    · rw [← hpc]
      apply le_antisymm h.2
      intro l
      by_cases hl : l = j
      · subst l; change v j ≤ x j; exact hvj.symm ▸ hz
      · exact (Function.update_of_ne hl _ _).le.trans (h.1 l)
  · change p d ∈ S
    rw [← hpc]
    refine ⟨Or.inr ⟨fun l => ?_, le_rfl⟩, fun h => ?_⟩
    · by_cases hl : l = j
      · subst l
        change u j ≤ v j
        exact (huj.trans_le hj.le).trans_eq hvj.symm
      · exact (Function.update_of_ne hl _ _).ge
    · have hh : v i = r i := congrFun h i
      omega

private theorem tack_biprod_obj {P : Type} [PartialOrder P] (X Y : PMod P k) (x : P) :
    Nonempty ((X ⊞ Y).obj x ≅ X.obj x ⊞ Y.obj x) := by
  let F := (evaluation P (ModuleCat.{0} k)).obj x
  let : PreservesBinaryBiproduct X Y F := preservesBinaryBiproduct_of_preservesBinaryProduct F
  exact ⟨F.mapBiprod X Y⟩

private theorem tack_biprod_zero_map {P : Type} [PartialOrder P] (X Y : PMod P k) {x y : P}
    (f : x ⟶ y) (hX : X.map f = 0) (hY : Y.map f = 0) : (X ⊞ Y).map f = 0 := by
  let F := (evaluation P (ModuleCat.{0} k)).obj y
  let : PreservesBinaryBiproduct X Y F := preservesBinaryBiproduct_of_preservesBinaryProduct F
  let e : (X ⊞ Y).obj y ≅ X.obj y ⊞ Y.obj y := F.mapBiprod X Y
  apply (cancel_mono e.hom).mp
  apply biprod.hom_ext <;> simp only [Category.assoc, zero_comp]
  · have eq : e.hom ≫ biprod.fst = (biprod.fst : X ⊞ Y ⟶ X).app y := biprod.lift_fst _ _
    rw [eq, (biprod.fst : X ⊞ Y ⟶ X).naturality, hX, comp_zero]
  · have eq : e.hom ≫ biprod.snd = (biprod.snd : X ⊞ Y ⟶ Y).app y := biprod.lift_snd _ _
    rw [eq, (biprod.snd : X ⊞ Y ⟶ Y).naturality, hY, comp_zero]

private theorem tack_biprod_pfd {P : Type} [PartialOrder P] {X Y : PMod P k}
    (hX : P2208_00300.PFD X) (hY : P2208_00300.PFD Y) : P2208_00300.PFD (X ⊞ Y) := by
  intro x
  let _ : Module.Finite k (X.obj x) := hX x
  let _ : Module.Finite k (Y.obj x) := hY x
  let e := (tack_biprod_obj X Y x).some ≪≫ ModuleCat.biprodIsoProd (X.obj x) (Y.obj x)
  exact Module.Finite.of_injective e.hom.hom ((ModuleCat.mono_iff_injective _).mp inferInstance)

private theorem tack_biprod_fp {A B : PM n k} (hA : FinitelyPresented A) (hB : FinitelyPresented B) :
    FinitelyPresented (A ⊞ B) := by
  let F := pairFunction A B
  have hF (i : WalkingPair) : FinitelyPresented (F i) := by
    cases i
    · exact hA
    · exact hB
  let e : (∐ F) ≅ A ⊞ B := (biprod.isoCoprod A B).symm
  obtain ⟨T⟩ := finitelyPresented_coproduct F hF
  refine ⟨⟨T.generators, T.relations, T.genGrade, T.relGrade, T.relation, T.quotient ≫ e.hom, ?_, ?_⟩⟩
  · intro p
    exact (ConcreteCategory.bijective_of_isIso (e.hom.app p)).2.comp (T.surjective p)
  · intro p
    rw [T.exact p]
    ext v
    change (T.quotient.app p).hom v = 0 ↔ (e.hom.app p).hom ((T.quotient.app p).hom v) = 0
    rw [← map_zero (e.hom.app p).hom, (ConcreteCategory.bijective_of_isIso (e.hom.app p)).1.eq_iff]

private theorem tack_two_port_iso {Q : Type} [PartialOrder Q] (W X Y : PMod Q k) {p q : Q} (hpq : p ≠ q)
    (hW : ∀ x, x ≠ p → x ≠ q → IsZero (W.obj x)) (hX : ∀ x, x ≠ p → IsZero (X.obj x))
    (hY : ∀ x, x ≠ q → IsZero (Y.obj x)) (hWp : Nonempty (W.obj p ≅ ModuleCat.of k k))
    (hWq : Nonempty (W.obj q ≅ ModuleCat.of k k)) (hXp : Nonempty (X.obj p ≅ ModuleCat.of k k))
    (hYq : Nonempty (Y.obj q ≅ ModuleCat.of k k)) (hWmap : ∀ f : p ⟶ q, W.map f = 0) (hn : ¬ q ≤ p) :
    Nonempty (W ≅ X ⊞ Y) := by
  let e (x : Q) : (X ⊞ Y).obj x ≅ X.obj x ⊞ Y.obj x := (tack_biprod_obj X Y x).some
  have ep : X.obj p ⊞ Y.obj p ≅ X.obj p := {
    hom := biprod.fst
    inv := biprod.inl
    hom_inv_id := by
      apply biprod.hom_ext
      · simp
      · apply (hY p hpq).eq_of_tgt
    inv_hom_id := by simp }
  have eq : X.obj q ⊞ Y.obj q ≅ Y.obj q := {
    hom := biprod.snd
    inv := biprod.inr
    hom_inv_id := by
      apply biprod.hom_ext
      · apply (hX q hpq.symm).eq_of_tgt
      · simp
    inv_hom_id := by simp }
  let I (x : Q) : W.obj x ≅ (X ⊞ Y).obj x :=
    if hx : x = p then eqToIso (congrArg W.obj hx) ≪≫ hWp.some ≪≫ hXp.some.symm ≪≫ ep.symm ≪≫
      (e p).symm ≪≫ eqToIso (congrArg (X ⊞ Y).obj hx.symm) else
    if hy : x = q then eqToIso (congrArg W.obj hy) ≪≫ hWq.some ≪≫ hYq.some.symm ≪≫ eq.symm ≪≫
      (e q).symm ≪≫ eqToIso (congrArg (X ⊞ Y).obj hy.symm) else
    (hW x hx hy).iso (((biprod_isZero_iff _ _).mpr ⟨hX x hx, hY x hy⟩).of_iso (e x))
  refine ⟨NatIso.ofComponents I (fun {x y} f => ?_)⟩
  by_cases hh : x = y
  · subst y
    have hf : f = 𝟙 x := Subsingleton.elim _ _
    simp [hf]
  · have hXZ : X.map f = 0 := by
      by_cases hxp : x = p
      · exact (hX y (fun hy => hh (hxp.trans hy.symm))).eq_of_tgt _ _
      · exact (hX x hxp).eq_of_src _ _
    have hYZ : Y.map f = 0 := by
      by_cases hxq : x = q
      · exact (hY y (fun hy => hh (hxq.trans hy.symm))).eq_of_tgt _ _
      · exact (hY x hxq).eq_of_src _ _
    rw [tack_biprod_zero_map X Y f hXZ hYZ, comp_zero]
    suffices W.map f = 0 by rw [this, zero_comp]
    by_cases hxp : x = p
    · by_cases hyq : y = q
      · subst x; subst y; exact hWmap f
      · exact (hW y (fun h => hh (hxp.trans h.symm)) hyq).eq_of_tgt _ _
    · by_cases hxq : x = q
      · by_cases hyp : y = p
        · subst x; subst y; exact (hn (leOfHom f)).elim
        · exact (hW y hyp (fun h => hh (hxq.trans h.symm))).eq_of_tgt _ _
      · exact (hW x hxp hxq).eq_of_src _ _

private theorem tack_combine_rails {P : Type} [PartialOrder P] {U V : Set P} (h : GlueCover V U)
    (W X Y : PMod P k) (hW : Indecomposable (onSet W V))
    (hX : Indecomposable (onSet X U)) (hY : Indecomposable (onSet Y U))
    (hWF : P2208_00300.PFD W) (hXF : P2208_00300.PFD X) (hYF : P2208_00300.PFD Y)
    (p q : ↥(V ∩ U)) (hpq : p ≠ q) (hn : ¬ q ≤ p)
    (hWa : ∀ x : ↥(V ∩ U), x ≠ p → x ≠ q → IsZero (W.obj x.val))
    (hXa : ∀ x : ↥(V ∩ U), x ≠ p → IsZero (X.obj x.val))
    (hYa : ∀ x : ↥(V ∩ U), x ≠ q → IsZero (Y.obj x.val))
    (hWp : Nonempty (W.obj p.val ≅ ModuleCat.of k k)) (hWq : Nonempty (W.obj q.val ≅ ModuleCat.of k k))
    (hXp : Nonempty (X.obj p.val ≅ ModuleCat.of k k)) (hYq : Nonempty (Y.obj q.val ≅ ModuleCat.of k k))
    (hWmap : ∀ f : p.val ⟶ q.val, W.map f = 0) :
    ∃ L : PMod P k, Indecomposable L ∧ P2208_00300.PFD L ∧ Nonempty (onSet L U ≅ onSet (X ⊞ Y) U) := by
  let Z := X ⊞ Y
  let R := (Functor.whiskeringLeft ↥(V ∩ U) P (ModuleCat.{0} k)).obj (intoPoset (V ∩ U))
  let : PreservesBinaryBiproduct X Y R := preservesBinaryBiproduct_of_preservesBinaryProduct R
  have eO : Nonempty (R.obj W ≅ R.obj X ⊞ R.obj Y) :=
    tack_two_port_iso _ _ _ hpq hWa hXa hYa hWp hWq hXp hYq (fun f => hWmap ((intoPoset _).map f)) hn
  have eO' : onLeftOverlap (V := U) (onSet W V) ≅ onRightOverlap (U := V) (onSet Z U) :=
    eO.some ≪≫ (R.mapBiprod X Y).symm
  obtain ⟨L, ⟨eV⟩, ⟨eU⟩⟩ := tack_glue_over_iso h (onSet W V) (onSet Z U) eO'
  have hZF := tack_biprod_pfd hXF hYF
  have hLF : P2208_00300.PFD L := by
    intro x
    have hx : x ∈ V ∪ U := by rw [h.1]; trivial
    rcases hx with hx | hx
    · let e : L.obj x ≅ W.obj x := eV.app ⟨x, hx⟩
      let := hWF x
      exact Module.Finite.of_injective e.hom.hom ((ModuleCat.mono_iff_injective _).mp inferInstance)
    · let e : L.obj x ≅ Z.obj x := eU.app ⟨x, hx⟩
      let := hZF x
      exact Module.Finite.of_injective e.hom.hom ((ModuleCat.mono_iff_injective _).mp inferInstance)
  let O := (Functor.whiskeringLeft U P (ModuleCat.{0} k)).obj (intoPoset U)
  let : PreservesBinaryBiproduct X Y O := preservesBinaryBiproduct_of_preservesBinaryProduct O
  let F := pairFunction (onSet X U) (onSet Y U)
  let eF : (∐ F) ≅ onSet X U ⊞ onSet Y U := (biprod.isoCoprod (onSet X U) (onSet Y U)).symm
  let D : IndecomposableDecomposition (onSet L U) := {
    Index := WalkingPair
    summand := F
    indecomposable := fun t => by cases t <;> first | exact hX | exact hY
    decomposition := ⟨eU ≪≫ O.mapBiprod X Y ≪≫ eF.symm⟩ }
  refine ⟨L, ?_, hLF, ⟨eU⟩⟩
  apply lemma3_4 (show U ∪ V = Set.univ by rw [Set.union_comm, h.1]) ⟨p.val, p.property.2, p.property.1⟩
    L hLF (tack_iso_indecomposable eV.symm hW) D
  intro t hz
  cases t
  · have hp : IsZero (X.obj p.val) := hz.obj ⟨p.val, p.property.2, p.property.1⟩
    exact one_ne_zero ((ModuleCat.isZero_iff_subsingleton.mp (hp.of_iso hXp.some.symm)).elim (1 : k) 0)
  · have hq : IsZero (Y.obj q.val) := hz.obj ⟨q.val, q.property.2, q.property.1⟩
    exact one_ne_zero ((ModuleCat.isZero_iff_subsingleton.mp (hq.of_iso hYq.some.symm)).elim (1 : k) 0)

private theorem tack_regular_descend (s : ℝ≥0) (hs : 0 < s) {A : PM n k}
    (hA : Indecomposable A) (hg : IsGridExtension (regularGrid n s hs) A) :
    let _ : SmallCategory (GridLattice n) := Preorder.smallCategory (GridLattice n)
    let X := (regularGrid n s hs).monotone.functor ⋙ A
    Indecomposable X ∧ Nonempty ((regularFloor_mono (n := n) s).functor ⋙ X ≅ A) := by
  dsimp only
  let : SmallCategory (GridLattice n) := Preorder.smallCategory (GridLattice n)
  let G := regularGrid n s hs
  let F := (regularFloor_mono (n := n) s).functor
  let X := G.monotone.functor ⋙ A
  let c : (extend G).obj X ⟶ A := (G.monotone.functor.lanAdjunction (ModuleCat.{0} k)).counit.app A
  let eC : (extend G).obj X ≅ A := @asIso _ _ _ _ c (restrictExtend_iso hg)
  have eX : F ⋙ X ≅ A := (tack_extend_floor_iso G (regularFloor_mono s) (regularFloor_le_iff s hs) X).some ≪≫ eC
  refine ⟨?_, ⟨eX⟩⟩
  apply tack_monic_cover F X (tack_iso_indecomposable eX.symm hA)
  intro x
  have h : F.obj (G x) = x := regularFloor_grid s hs x
  exact ⟨G x, Or.inl ⟨eqToHom h.symm, inferInstance⟩⟩

private theorem tack_rail_pfd {P : Type} [PartialOrder P] {S : Set P} {L X : PMod P k}
    (eI : onSet L S ≅ (Functor.const S).obj (ModuleCat.of k k))
    (eE : onSet L Sᶜ ≅ onSet X Sᶜ) (hX : P2208_00300.PFD X) : P2208_00300.PFD L := by
  intro x
  by_cases hx : x ∈ S
  · let e : L.obj x ≅ ModuleCat.of k k := eI.app ⟨x, hx⟩
    exact Module.Finite.of_injective e.hom.hom ((ModuleCat.mono_iff_injective _).mp inferInstance)
  · let e : L.obj x ≅ X.obj x := eE.app ⟨x, hx⟩
    let _ := hX x
    exact Module.Finite.of_injective e.hom.hom ((ModuleCat.mono_iff_injective _).mp inferInstance)

private theorem tack_port_row {i j : Fin n} (_hij : i ≠ j) (a : GridLattice n) {x : GridLattice n}
    (hx : x ∈ Set.Icc (a - gridAxis j) (fun l => if l = i ∨ l = j then a l + 4 else a l))
    (hj : x j = a j - 1) :
    x i < a i + 3 ∨ x = (fun l => if l = i then a l + 3 else if l = j then a l - 1 else a l) ∨
      x = (fun l => if l = i then a l + 4 else if l = j then a l - 1 else a l) := by
  have hI := hx.2 i
  change x i ≤ (if i = i ∨ i = j then a i + 4 else a i) at hI
  simp at hI
  have he (d : ℤ) (hd : x i = a i + d) :
      x = (fun l => if l = i then a l + d else if l = j then a l - 1 else a l) := by
    funext l
    by_cases hl : l = i
    · subst l; simpa using hd
    · by_cases hl' : l = j
      · subst l; simpa [hl] using hj
      · have hb := hx.1 l
        change a l - gridAxis j l ≤ x l at hb
        have hu := hx.2 l
        change x l ≤ (if l = i ∨ l = j then a l + 4 else a l) at hu
        simp [gridAxis, hl'] at hb
        simp [hl, hl'] at hu ⊢
        exact le_antisymm hu hb
  by_cases hi : x i < a i + 3
  · exact Or.inl hi
  · by_cases h3 : x i = a i + 3
    · exact Or.inr (Or.inl (he 3 h3))
    · exact Or.inr (Or.inr (he 4 (by omega)))

private theorem tack_rail_agree {P : Type} [PartialOrder P] {R S T : Set P} (X Y X' Y' : PMod P k)
    (eX : onSet X' Sᶜ ≅ onSet X Sᶜ) (eY : onSet Y' Tᶜ ≅ onSet Y Tᶜ)
    (hS : R ⊆ Sᶜ) (hT : R ⊆ Tᶜ) : Nonempty (onSet (X' ⊞ Y') R ≅ onSet (X ⊞ Y) R) := by
  let F := (Functor.whiskeringLeft R P (ModuleCat.{0} k)).obj (intoPoset R)
  let : PreservesBinaryBiproduct X' Y' F := preservesBinaryBiproduct_of_preservesBinaryProduct F
  let : PreservesBinaryBiproduct X Y F := preservesBinaryBiproduct_of_preservesBinaryProduct F
  have u : F.obj X' ≅ F.obj X := Functor.isoWhiskerLeft (inclusion hS) eX
  have v : F.obj Y' ≅ F.obj Y := Functor.isoWhiskerLeft (inclusion hT) eY
  exact ⟨F.mapBiprod X' Y' ≪≫ biprod.mapIso u v ≪≫ (F.mapBiprod X Y).symm⟩

private theorem tack_rail_fin {i j : Fin n} {r : GridLattice n} (a b : ℤ) :
    let p := Function.update r i a
    let q := Function.update p j b
    ((Set.Icc p r ∪ Set.Icc p q) \ {r}).Finite := by
  dsimp only
  exact ((Set.finite_Icc _ _).union (Set.finite_Icc _ _)).subset Set.sdiff_subset

/-- Lemma 3.20, pp. 17–19. Join adjacent aligned antennas with the gadget enlarged by the two lower
vertices (3,-1) and (4,-1). Their upward maps are identities, and their horizontal map is zero. -/
theorem lemma3_20 (s : ℝ≥0) (hs : 0 < s) {i j : Fin n} (hij : i ≠ j)
    {A B : PM n k} {r : GridLattice n} (hA : Indecomposable A) (hB : Indecomposable B)
    (hfpA : FinitelyPresented A) (hfpB : FinitelyPresented B)
    (hattachA : Antenna (regularGrid n s hs) A i r)
    (hattachB : Antenna (regularGrid n s hs) B i (r - gridAxis j)) :
    ∃ M : PM n k, Indecomposable M ∧ FinitelyPresented M ∧ IsGridExtension (regularGrid n s hs) M ∧
      ∃ U, ThinSet (5 * s) U ∧ AgreeOutside M (A ⊞ B) U := by
  let : SmallCategory (GridLattice n) := Preorder.smallCategory (GridLattice n)
  let G := regularGrid n s hs
  let F := (regularFloor_mono (n := n) s).functor
  let X := G.monotone.functor ⋙ A
  let Y := G.monotone.functor ⋙ B
  let r' := r - gridAxis j
  obtain ⟨cA, hA₀⟩ := presented_grid_zero_below hfpA s hs i
  obtain ⟨cB, hB₀⟩ := presented_grid_zero_below hfpB s hs i
  let c := min (min cA cB) (r i - 1)
  let a : GridLattice n := fun l => if l = i then c - 5 else if l = j then r l + 2 else r l
  let b : GridLattice n := fun l => if l = i ∨ l = j then a l + 4 else a l
  let R : GridRectangle n := ⟨fun l => gridEndpoint (a l), fun l => gridEndpoint (b l),
    fun l => (tack_grid_endpoint_le _ _).2 (by dsimp [b]; split <;> omega)⟩
  let T := Set.Icc (a - gridAxis j) b
  let p (d : ℤ) : GridLattice n := fun l => if l = i then a l + d else if l = j then a l - 1 else a l
  have hci : c ≤ r i - 1 := min_le_right _ _
  have hcA : c ≤ cA := (min_le_left _ _).trans (min_le_left _ _)
  have hcB : c ≤ cB := (min_le_left _ _).trans (min_le_right _ _)
  have hai : a i = c - 5 := by simp [a]
  have haj : a j = r j + 2 := by simp [a, hij.symm]
  have hr'i : r' i = r i := by simp [r', gridAxis, hij]
  have hr'j : r' j = r j - 1 := by simp [r', gridAxis]
  have hrflat (l : Fin n) (hi : l ≠ i) (hj : l ≠ j) : r l = a l := by simp [a, hi, hj]
  have hr'flat (l : Fin n) (hi : l ≠ i) (hj : l ≠ j) : r' l = a l := by simp [r', gridAxis, a, hi, hj]
  have hcutX (x : GridLattice n) (hx : x i ≤ c) : IsZero (X.obj x) := hA₀ x (hx.trans hcA)
  have hcutY (x : GridLattice n) (hx : x i ≤ c) : IsZero (Y.obj x) := hB₀ x (hx.trans hcB)
  obtain ⟨hX, ⟨eX⟩⟩ := tack_regular_descend s hs hA hattachA.1
  obtain ⟨hY, ⟨eY⟩⟩ := tack_regular_descend s hs hB hattachB.1
  have hAι : a i + 4 < r i := by omega
  have hBι : a i + 3 < r' i := by omega
  have hAj : r j < a j - 1 := by omega
  have hBj : r' j < a j - 1 := by omega
  let u := Function.update r i (a i + 4)
  let v := Function.update r' i (a i + 3)
  let S := (Set.Icc u r ∪ Set.Icc u (Function.update u j (a j - 1))) \ {r}
  let S' := (Set.Icc v r' ∪ Set.Icc v (Function.update v j (a j - 1))) \ {r'}
  obtain ⟨X', hX', eXI, eXE, _⟩ := tack_rail hij hAι hAj.le X hX hattachA.2.1 hattachA.2.2.1
    hattachA.2.2.2 (fun x hx => hcutX x (by omega))
  obtain ⟨Y', hY', eYI, eYE, _⟩ := tack_rail hij hBι hBj.le Y hY hattachB.2.1 hattachB.2.2.1
    hattachB.2.2.2 (fun x hx => hcutY x (by omega))
  obtain ⟨hR, hT, hExp, hbot, hp, hgeom⟩ := tack_shell_geometry hij a
  obtain ⟨hSv, hSp, hpS, hSb⟩ := hgeom r 4 (by decide) (by decide) hAι hAj hrflat
  obtain ⟨hS'v, hS'p, hpS', hS'b⟩ := hgeom r' 3 (by decide) (by decide) hBι hBj hr'flat
  have hxz (x : GridLattice n) (hx : x ∉ S) (hi : x i ≤ c) : IsZero (X'.obj x) :=
    (hcutX x hi).of_iso (eXE.app ⟨x, hx⟩)
  have hyz (x : GridLattice n) (hx : x ∉ S') (hi : x i ≤ c) : IsZero (Y'.obj x) :=
    (hcutY x hi).of_iso (eYE.app ⟨x, hx⟩)
  have hcarr (x : GridLattice n) (hx : x ∈ R.carrier) : x i ≤ c := by
    rw [hR] at hx
    have hh := hx.2 i
    change x i ≤ b i at hh
    simp [b] at hh
    omega
  have hX'R : Indecomposable (onSet X' R.carrierᶜ) := tack_onset_indecomp hX' (fun x hx => by
    have hxR : x ∈ R.carrier := by simpa using hx
    exact hxz x (fun h => hSv x h hxR) (hcarr x hxR))
  have hY'R : Indecomposable (onSet Y' R.carrierᶜ) := tack_onset_indecomp hY' (fun x hx => by
    have hxR : x ∈ R.carrier := by simpa using hx
    exact hyz x (fun h => hS'v x h hxR) (hcarr x hxR))
  have hX'F := tack_rail_pfd eXI eXE (fun x => finitelyPresented_pfd hfpA (G x))
  have hY'F := tack_rail_pfd eYI eYE (fun x => finitelyPresented_pfd hfpB (G x))
  obtain ⟨W, hW, hWF, hWZ, hWz, hW3, hW4, hWmap⟩ := tack_gadget_ports (k := k) hij a
  have hWR : Indecomposable (onSet W R.expanded) := tack_onset_indecomp hW
    (fun x hx => hWZ x (fun h => hx (hT h)))
  let O := R.expanded ∩ R.carrierᶜ
  let p3 : O := ⟨p 3, hp 3 (by decide) (by decide)⟩
  let p4 : O := ⟨p 4, hp 4 (by decide) (by decide)⟩
  have hh43 : ¬ p4 ≤ p3 := by
    intro h
    have hi : p 4 i ≤ p 3 i := h i
    simp [p] at hi
  have hh34 : p3 ≠ p4 := fun h => hh43 (le_of_eq h.symm)
  have hW' (x : O) (h3 : x ≠ p3) (h4 : x ≠ p4) : IsZero (W.obj x.val) := by
    by_cases hx : x.val ∈ T
    · have hj := hbot x.val hx x.property.2
      rcases tack_port_row hij a hx hj with hi | hi | hi
      · exact hWz x.val hx (by omega) hi
      · exact (h3 (Subtype.ext hi)).elim
      · exact (h4 (Subtype.ext hi)).elim
    · exact hWZ x.val hx
  have hX'' (x : O) (h4 : x ≠ p4) : IsZero (X'.obj x.val) :=
    hxz x.val (fun h => h4 (Subtype.ext (hSp x.val h x.property.1))) (by have := (hExp x.val x.property.1).1; omega)
  have hY'' (x : O) (h3 : x ≠ p3) : IsZero (Y'.obj x.val) :=
    hyz x.val (fun h => h3 (Subtype.ext (hS'p x.val h x.property.1))) (by have := (hExp x.val x.property.1).1; omega)
  have hX4 : Nonempty (X'.obj (p 4) ≅ ModuleCat.of k k) := ⟨eXI.app ⟨p 4, hpS⟩⟩
  have hY3 : Nonempty (Y'.obj (p 3) ≅ ModuleCat.of k k) := ⟨eYI.app ⟨p 3, hpS'⟩⟩
  obtain ⟨L, hL, hLF, ⟨eL⟩⟩ := tack_combine_rails (corollary3_6 R) W Y' X' hWR hY'R hX'R hWF hY'F hX'F
    p3 p4 hh34 hh43 hW' hY'' hX'' hW3 hW4 hY3 hX4 (fun f => hWmap (leOfHom f))
  let E := R.carrier ∪ S ∪ S'
  have hEF : E.Finite := by
    change (R.carrier ∪ S ∪ S').Finite
    rw [hR]
    exact ((Set.finite_Icc a b).union (tack_rail_fin (i := i) (j := j) (r := r) _ _)).union
      (tack_rail_fin (i := i) (j := j) (r := r') _ _)
  have hThin : ThinSet (5 * s) (gridCellUnion s hs E) := by
    apply lemma3_9 s hs E 5
    apply tack_five_thin (i := i) (j := j) (a := c) (b := a j) (c := r j) (by omega) E
    intro x hx
    rcases hx with (hx | hx) | hx
    · rw [hR] at hx
      have hi := hx.2 i
      have hj := hx.2 j
      change x i ≤ b i at hi
      change x j ≤ b j at hj
      simp [b] at hi hj
      exact Or.inl ⟨by omega, hx.1 j, hj⟩
    · rcases hSb x hx with h | h
      · exact Or.inr (Or.inl ⟨by omega, by omega, h.2.1, h.2.2⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega, h.2.le⟩)
    · rcases hS'b x hx with h | h
      · by_cases hh : r j ≤ x j
        · exact Or.inr (Or.inl ⟨by omega, by omega, hh, h.2.2⟩)
        · exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
  have hER : Eᶜ ⊆ R.carrierᶜ := fun _ hx hr => hx (Or.inl (Or.inl hr))
  have hES : Eᶜ ⊆ Sᶜ := fun _ hx hs => hx (Or.inl (Or.inr hs))
  have hES' : Eᶜ ⊆ S'ᶜ := fun _ hx hs => hx (Or.inr hs)
  have eGrid : Nonempty (onSet L Eᶜ ≅ onSet (X ⊞ Y) Eᶜ) := by
    have e₁ : onSet L Eᶜ ≅ onSet (Y' ⊞ X') Eᶜ := Functor.isoWhiskerLeft (inclusion hER) eL
    have e₂ := (tack_rail_agree Y X Y' X' eYE eXE hES' hES).some
    have e₃ := Functor.isoWhiskerLeft (intoPoset Eᶜ) (biprod.braiding Y X)
    exact ⟨e₁ ≪≫ e₂ ≪≫ e₃⟩
  let V := (extend G).obj L
  let Z := X ⊞ Y
  let W' := (extend G).obj Z
  let H := (Functor.whiskeringLeft (Grade n) (GridLattice n) (ModuleCat.{0} k)).obj F
  let : PreservesBinaryBiproduct X Y H := preservesBinaryBiproduct_of_preservesBinaryProduct H
  have eW : W' ≅ A ⊞ B := (tack_extend_floor_iso G (regularFloor_mono s) (regularFloor_le_iff s hs) Z).some.symm ≪≫
    H.mapBiprod X Y ≪≫ biprod.mapIso eX eY
  have hAgree : AgreeOutside V (A ⊞ B) (gridCellUnion s hs E) := by
    obtain ⟨e⟩ := regularExtend_agree s hs E (X := L) (Y := Z) eGrid
    exact ⟨e ≪≫ Functor.isoWhiskerLeft _ eW⟩
  have hV : IsGridExtension G V := ⟨L, ⟨Iso.refl _⟩⟩
  have hVFp : FinitelyPresented V := by
    apply tack_finite_patch (by omega : 1 ≤ n) s hs hEF.toFinset (tack_biprod_fp hfpA hfpB)
      (tack_pfd_extend s hs hLF) hV
    simpa using (show AgreeOutside (A ⊞ B) V (gridCellUnion s hs E) from ⟨hAgree.some.symm⟩)
  exact ⟨V, tack_extend_indecomposable s hs hL, hVFp, hV, gridCellUnion s hs E, hThin, hAgree⟩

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

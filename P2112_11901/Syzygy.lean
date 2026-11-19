import P2112_11901.SyzygyGrid

open CategoryTheory P2410_22242

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

structure RealGrid (m : Fin n → ℕ) where
  coord : ∀ i, Fin (m i + 1) ↪o ℝ

def RealGrid.grade {m : Fin n → ℕ} (G : RealGrid m) (g : GridGrade m) : Grade n :=
  fun i => G.coord i (g i)

def RealGrid.restrict {m : Fin n → ℕ} (G : RealGrid m) (M : PM n k) :
    PMod (GridGrade m) k :=
  (show Monotone G.grade from fun _ _ h i => (G.coord i).monotone (h i)).functor ⋙ M

structure RealGrid.Controls {m : Fin n → ℕ} (G : RealGrid m) (M : PM n k) : Prop where
  below : ∀ r, (¬ ∃ g : GridGrade m, G.grade g ≤ r) → Subsingleton (M.obj r)
  constant : ∀ r (g : GridGrade m) (hgr : G.grade g ≤ r),
    (∀ t : GridGrade m, G.grade t ≤ r → t ≤ g) → IsIso (step M hgr)

private theorem free_obj_subsingleton {P I : Type} [PartialOrder P] (a : I → P) (r : P)
    (h : ∀ i, ¬ a i ≤ r) : Subsingleton ((free k I a).obj r) := by
  refine ⟨fun x y => Subtype.ext (Finsupp.ext fun i => ?_)⟩
  exact (((Finsupp.mem_supported' k x.val).mp x.property) i (h i)).trans
    ((((Finsupp.mem_supported' k y.val).mp y.property) i (h i)).symm)

private theorem free_map_bijective {P I : Type} [PartialOrder P] (a : I → P) {s t : P}
    (hst : s ≤ t) (h : ∀ i, a i ≤ t → a i ≤ s) :
    Function.Bijective ((free k I a).map (homOfLE hst)).hom := by
  refine ⟨fun x y hxy => Subtype.ext (congrArg (fun z => z.val) hxy), fun y => ?_⟩
  have hs : {i | a i ≤ t} ⊆ {i | a i ≤ s} := fun i hi => h i hi
  exact ⟨⟨y.val, Finsupp.supported_mono hs y.property⟩, rfl⟩

private theorem presentation_step_isIso {M : PM n k} (A : Presentation M) {s t : Grade n}
    (hst : s ≤ t) (hg : ∀ i, A.genGrade i ≤ t → A.genGrade i ≤ s)
    (hr : ∀ i, A.relGrade i ≤ t → A.relGrade i ≤ s) : IsIso (step M hst) := by
  have hgen := free_map_bijective (k := k) A.genGrade hst hg
  have hrel := free_map_bijective (k := k) A.relGrade hst hr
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

/-- Sections 2 and 7.1, pp. 7 and 17–18. Every finite presentation is controlled by the
coordinate values of its generator and relation grades. Results used: the pointwise cokernel
and the active basis of each free module. -/
theorem finitelyPresented_grid {M : PM n k} (hM : FinitelyPresented M) :
    PointwiseFinite M ∧ ∃ (m : Fin n → ℕ) (G : RealGrid m), G.Controls M := by
  classical
  obtain ⟨A⟩ := hM
  refine ⟨?_, ?_⟩
  · intro r
    have hfin : Module.Finite k ((free k (Fin A.generators) A.genGrade).obj r) := by
      change Module.Finite k (Finsupp.supported k k {j | A.genGrade j ≤ r})
      infer_instance
    exact Module.Finite.of_surjective _ (A.surjective r)
  let S (i : Fin n) : Finset ℝ := insert 0
    ((Finset.univ.image fun j => A.genGrade j i) ∪ (Finset.univ.image fun j => A.relGrade j i))
  have hpos (i : Fin n) : 0 < (S i).card := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self _ _⟩
  let m (i : Fin n) := (S i).card - 1
  have hc (i : Fin n) : (S i).card = m i + 1 := (Nat.sub_add_cancel (hpos i)).symm
  let G : RealGrid m := ⟨fun i => (S i).orderEmbOfFin (hc i)⟩
  have grade_mem (a : Grade n) (ha : ∀ i, a i ∈ S i) : ∃ g : GridGrade m, G.grade g = a := by
    have hi (i : Fin n) : a i ∈ Set.range (G.coord i) := by
      change a i ∈ Set.range ((S i).orderEmbOfFin (hc i))
      rw [Finset.range_orderEmbOfFin]
      exact ha i
    choose g hg using hi
    exact ⟨g, funext hg⟩
  have hgen (j : Fin A.generators) : ∃ g : GridGrade m, G.grade g = A.genGrade j :=
    grade_mem _ fun i => Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have hrel (j : Fin A.relations) : ∃ g : GridGrade m, G.grade g = A.relGrade j :=
    grade_mem _ fun i => Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  refine ⟨m, G, ?_, ?_⟩
  · intro r h
    have : Subsingleton ((free k (Fin A.generators) A.genGrade).obj r) :=
      free_obj_subsingleton A.genGrade r fun i hi =>
        h (let ⟨g, hg⟩ := hgen i; ⟨g, hg.symm ▸ hi⟩)
    exact (A.surjective r).subsingleton
  · intro r g hgr hmax
    have hb (a : Grade n) (ha : ∃ t : GridGrade m, G.grade t = a) (har : a ≤ r) :
        a ≤ G.grade g := by
      obtain ⟨t, rfl⟩ := ha
      exact fun i => (G.coord i).monotone (hmax t har i)
    exact presentation_step_isIso A hgr (fun i => hb _ (hgen i)) (fun i => hb _ (hrel i))

private theorem grid_floor {m : Fin n → ℕ} (G : RealGrid m) (r : Grade n)
    (h : ∃ g : GridGrade m, G.grade g ≤ r) :
    ∃ g : GridGrade m, G.grade g ≤ r ∧ ∀ t : GridGrade m, G.grade t ≤ r → t ≤ g := by
  classical
  obtain ⟨g₀, hg₀⟩ := h
  let S (i : Fin n) := Finset.univ.filter fun j : Fin (m i + 1) => G.coord i j ≤ r i
  have hs (i : Fin n) : (S i).Nonempty := ⟨g₀ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg₀ i⟩⟩
  let g : GridGrade m := fun i => (S i).max' (hs i)
  refine ⟨g, fun i => (Finset.mem_filter.mp (Finset.max'_mem (S i) (hs i))).2, ?_⟩
  exact fun t ht i => Finset.le_max' (S i) (t i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht i⟩)

private theorem grid_grade_le {m : Fin n → ℕ} (G : RealGrid m) {a b : GridGrade m} :
    G.grade a ≤ G.grade b ↔ a ≤ b :=
  ⟨fun h i => (G.coord i).le_iff_le.mp (h i), fun h i => (G.coord i).monotone (h i)⟩

private theorem exact_of_eval {A B D A' B' D' : Type} [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [AddCommGroup D] [Module k D]
    [AddCommGroup A'] [Module k A'] [AddCommGroup B'] [Module k B'] [AddCommGroup D'] [Module k D']
    {f : A →ₗ[k] B} {d : B →ₗ[k] D} {f' : A' →ₗ[k] B'} {d' : B' →ₗ[k] D'}
    {u : A →ₗ[k] A'} {v : B →ₗ[k] B'} {w : D →ₗ[k] D'}
    (hu : Function.Surjective u) (hv : Function.Bijective v) (hw : Function.Injective w)
    (hf : ∀ x, f' (u x) = v (f x)) (hd : ∀ x, d' (v x) = w (d x))
    (h : LinearMap.range f = LinearMap.ker d) : LinearMap.range f' = LinearMap.ker d' := by
  ext x
  obtain ⟨y, rfl⟩ := hv.2 x
  rw [LinearMap.mem_ker, hd]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨t, rfl⟩ := hu z
    rw [hf] at hz
    have hy : y ∈ LinearMap.range f := ⟨t, hv.1 hz⟩
    rw [h, LinearMap.mem_ker] at hy
    rw [hy, map_zero]
  · intro hy
    have hz : y ∈ LinearMap.ker d := LinearMap.mem_ker.mpr (hw (hy.trans (map_zero w).symm))
    obtain ⟨t, ht⟩ := h.symm ▸ hz
    exact ⟨u t, (hf t).trans (congrArg v ht)⟩

/-- Sections 2 and 7.1, pp. 7 and 17–18. Free resolutions extend exactly from a controlling grid.
Results used: the greatest grid point below each real grade, the active bases, and zero below the grid. -/
theorem grid_resolution_extends {m : Fin n → ℕ} {G : RealGrid m} {M : PM n k}
    (hG : G.Controls M) {L : ℕ} (R : Resolution (G.restrict M)) (hR : FreeLengthAtMost R L) :
    ∃ R' : Resolution M, FreeLengthAtMost R' L := by
  let evalFree {I : Type} (a : I → GridGrade m) {g : GridGrade m} {r : Grade n}
      (hgr : G.grade g ≤ r) : (free k I a).obj g →ₗ[k] (free k I (G.grade ∘ a)).obj r :=
    Submodule.inclusion (Finsupp.supported_mono
      (show {i | a i ≤ g} ⊆ {i | (G.grade ∘ a) i ≤ r} from
        fun _ hi => ((grid_grade_le G).2 hi).trans hgr))
  have evalBijective {I : Type} (a : I → GridGrade m) {g : GridGrade m} {r : Grade n}
      (hgr : G.grade g ≤ r) (hmax : ∀ t : GridGrade m, G.grade t ≤ r → t ≤ g) :
      Function.Bijective (evalFree a hgr) := by
    refine ⟨Submodule.inclusion_injective _, fun y => ?_⟩
    have hs : {i | (G.grade ∘ a) i ≤ r} ⊆ {i | a i ≤ g} := fun i hi => hmax (a i) hi
    exact ⟨⟨y.val, Finsupp.supported_mono hs y.property⟩, rfl⟩
  let compareFree {I : Type} (a : I → GridGrade m) :
      free k I a ⟶ G.restrict (free k I (G.grade ∘ a)) := {
    app g := ModuleCat.ofHom (evalFree a (r := G.grade g) le_rfl)
    naturality _ _ _ := by
      apply ModuleCat.hom_ext
      ext x
      exact Subtype.ext rfl }
  let lift {I : Type} {a : I → GridGrade m} {X : PM n k}
      (f : free k I a ⟶ G.restrict X) : free k I (G.grade ∘ a) ⟶ X :=
    freeDesc X (G.grade ∘ a) (fun i => (f.app (a i)).hom (gen I a i))
  have liftRestrict {I : Type} {a : I → GridGrade m} {X : PM n k}
      (f : free k I a ⟶ G.restrict X) :
      compareFree a ≫ Functor.whiskerLeft _ (lift f) = f := by
    apply free_hom_ext
    intro i
    change ((lift f).app (G.grade (a i))).hom (gen I (G.grade ∘ a) i) = _
    exact freeDesc_gen X (G.grade ∘ a) _ i
  have liftEval {I : Type} {a : I → GridGrade m} {X : PM n k} (f : free k I a ⟶ G.restrict X)
      {g : GridGrade m} {r : Grade n} (hgr : G.grade g ≤ r) (x : (free k I a).obj g) :
      ((lift f).app r).hom (evalFree a hgr x) = (step X hgr).hom ((f.app g).hom x) := by
    let y := evalFree a (g := g) (r := G.grade g) le_rfl x
    have hf := comp_eq_apply (liftRestrict f) g x
    change ((lift f).app (G.grade g)).hom y = (f.app g).hom x at hf
    exact (naturality_apply (lift f) (homOfLE hgr) y).trans (congrArg ((step X hgr).hom) hf)
  let R' : Resolution M :=
    ⟨R.I, fun i => G.grade ∘ R.g i, lift R.ε, fun i => lift (R.d i ≫ compareFree (R.g i))⟩
  have hd (i : ℕ) {g : GridGrade m} {r : Grade n} (hgr : G.grade g ≤ r)
      (x : (free k (R.I (i + 1)) (R.g (i + 1))).obj g) :
      ((R'.d i).app r).hom (evalFree (R.g (i + 1)) hgr x) =
        evalFree (R.g i) hgr (((R.d i).app g).hom x) :=
    liftEval (R.d i ≫ compareFree (R.g i)) hgr x
  refine ⟨R', ?_, hR.2⟩
  intro j
  refine ⟨(hR.1 j).1, ?_, ?_⟩
  · intro r y
    by_cases h : ∃ g : GridGrade m, G.grade g ≤ r
    · obtain ⟨g, hgr, hmax⟩ := grid_floor G r h
      have hb := (ConcreteCategory.isIso_iff_bijective (step M hgr)).mp (hG.constant r g hgr hmax)
      obtain ⟨z, hz⟩ := hb.2 y
      obtain ⟨x, hx⟩ := (hR.1 j).2.1 g z
      exact ⟨evalFree (R.g 0) hgr x, (liftEval R.ε hgr x).trans (by rw [hx, hz])⟩
    · have := hG.below r h
      exact ⟨0, Subsingleton.elim _ _⟩
  · intro i hi r
    by_cases h : ∃ g : GridGrade m, G.grade g ≤ r
    · obtain ⟨g, hgr, hmax⟩ := grid_floor G r h
      have hb (a : ℕ) := evalBijective (R.g a) hgr hmax
      have hc := (hR.1 j).2.2 i hi g
      cases i with
      | zero =>
        have hm := (ConcreteCategory.isIso_iff_bijective (step M hgr)).mp (hG.constant r g hgr hmax)
        exact exact_of_eval (hb 1).2 (hb 0) hm.1 (hd 0 hgr) (liftEval R.ε hgr) hc
      | succ i =>
        exact exact_of_eval (hb (i + 2)).2 (hb (i + 1)) (hb i).1 (hd (i + 1) hgr) (hd i hgr) hc
    · have : Subsingleton ((free k (R.I i) (G.grade ∘ R.g i)).obj r) :=
        free_obj_subsingleton _ r fun x hx => h ⟨R.g i x, hx⟩
      have hsub (x : (free k (R.I i) (G.grade ∘ R.g i)).obj r) : x = 0 := Subsingleton.elim _ _
      ext x
      rw [hsub x]
      exact ⟨fun _ => (R'.kerAt i r).zero_mem, fun _ => (LinearMap.range ((R'.d i).app r).hom).zero_mem⟩

private theorem empty_stage_of_comparison {M : PM n k} {C R : Resolution M} {i : ℕ}
    (hC : C.IsMinRes i) (hR : R.IsRes i) (h : IsEmpty (R.I i)) : IsEmpty (C.I i) := by
  refine ⟨fun x => ?_⟩
  have := hC.1 i le_rfl
  have hle := Resolution.fiberCard_le_of_isMinRes hC hR i le_rfl (C.g i x)
  have hz : fiberCard (R.g i) (C.g i x) = 0 := by
    have : IsEmpty {y // R.g i y = C.g i x} := ⟨fun y => h.false y.val⟩
    exact Nat.card_of_isEmpty
  have hp : 0 < fiberCard (C.g i) (C.g i x) :=
    Nat.card_pos_iff.mpr ⟨⟨⟨x, rfl⟩⟩, inferInstance⟩
  omega

private theorem empty_stage_min_cover {P : Type} [PartialOrder P] {A B : Type}
    {a : A → P} {b : B → P} (f : free k A a ⟶ free k B b)
    (hA : IsEmpty A) (hB : IsEmpty B) (N : ∀ r, Submodule k ((free k B b).obj r)) :
    IsMinCover f N := by
  refine ⟨inferInstance, ?_, fun J _ _ _ _ => ?_⟩
  · intro r
    have : Subsingleton ((free k B b).obj r) := free_obj_subsingleton b r fun i _ => hB.false i
    ext x
    rw [show x = 0 from Subsingleton.elim _ _]
    exact ⟨fun _ => (N r).zero_mem, fun _ => (LinearMap.range (f.app r).hom).zero_mem⟩
  · rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

private theorem cut_is_minimal {M : PM n k} {C : Resolution M} {L : ℕ}
    (h : C.IsMinRes L) (he : IsEmpty (C.I L)) :
    ∃ C' : Resolution M, MinimalResolution C' ∧ ∀ i, L ≤ i → IsEmpty (C'.I i) := by
  let Stage := Σ I : Type, I → Grade n
  let stage (i : ℕ) : Stage := if i ≤ L then ⟨C.I i, C.g i⟩ else ⟨Empty, Empty.elim⟩
  have stageEq {i : ℕ} (hi : i ≤ L) : stage i = ⟨C.I i, C.g i⟩ := ite_eq_left hi
  let stageFree (A : Stage) : PM n k := free k A.1 A.2
  let moveHom {A B : Stage} {X : PM n k} (e : A = B) (f : stageFree B ⟶ X) :
      stageFree A ⟶ X := e.symm ▸ f
  let moveDiff {A B D E : Stage} (e : A = B) (e' : D = E)
      (f : stageFree B ⟶ stageFree E) : stageFree A ⟶ stageFree D := e'.symm ▸ moveHom e f
  have moveCover {A B : Stage} (e : A = B) (f : stageFree B ⟶ M) (hf : IsCover f) :
      IsCover (moveHom e f) := by
    cases e
    exact hf
  have moveMinCover {A A' B B' : Stage} {X : PM n k} (e : A = A') (e' : B = B')
      (f : stageFree A' ⟶ stageFree B') (d : stageFree B' ⟶ X)
      (hf : IsMinCover f (fun r => LinearMap.ker (d.app r).hom)) :
      IsMinCover (moveDiff e e' f) (fun r => LinearMap.ker ((moveHom e' d).app r).hom) := by
    cases e
    cases e'
    exact hf
  have moveMinCoverDiff {A A' B B' D D' : Stage} (e : A = A') (e' : B = B') (e'' : D = D')
      (f : stageFree A' ⟶ stageFree B') (d : stageFree B' ⟶ stageFree D')
      (hf : IsMinCover f (fun r => LinearMap.ker (d.app r).hom)) :
      IsMinCover (moveDiff e e' f) (fun r => LinearMap.ker ((moveDiff e' e'' d).app r).hom) := by
    cases e
    cases e'
    cases e''
    exact hf
  let C' : Resolution M := {
    I i := (stage i).1
    g i := (stage i).2
    ε := moveHom (stageEq (Nat.zero_le L)) C.ε
    d i := if hi : i < L then moveDiff (stageEq (Nat.succ_le_of_lt hi)) (stageEq hi.le) (C.d i)
      else 0 }
  have diffEq (i : ℕ) (hi : i < L) :
      C'.d i = moveDiff (stageEq (Nat.succ_le_of_lt hi)) (stageEq hi.le) (C.d i) := dite_eq_left hi
  have emptyTail (i : ℕ) (hi : L ≤ i) : IsEmpty (C'.I i) := by
    change IsEmpty (stage i).1
    by_cases hj : i ≤ L
    · obtain rfl := le_antisymm hj hi
      rw [stageEq hj]
      exact he
    · have hs : stage i = ⟨Empty, Empty.elim⟩ := ite_eq_right hj
      rw [hs]
      infer_instance
  refine ⟨C', ?_, emptyTail⟩
  intro j
  refine ⟨?_, moveCover (stageEq (Nat.zero_le L)) C.ε h.2.1, ?_⟩
  · intro i _
    by_cases hi : i ≤ L
    · change Finite (stage i).1
      rw [stageEq hi]
      exact h.1 i hi
    · have := emptyTail i (Nat.le_of_lt (Nat.lt_of_not_ge hi))
      infer_instance
  · intro i _
    by_cases hi : i < L
    · have hm := h.2.2 i hi
      cases i with
      | zero =>
        change IsMinCover (C'.d 0) (fun r => LinearMap.ker (C'.ε.app r).hom)
        rw [diffEq 0 hi]
        exact moveMinCover (stageEq (Nat.succ_le_of_lt hi)) (stageEq (Nat.zero_le L)) (C.d 0) C.ε hm
      | succ i =>
        change IsMinCover (C'.d (i + 1)) (fun r => LinearMap.ker ((C'.d i).app r).hom)
        rw [diffEq (i + 1) hi, diffEq i (Nat.lt_of_succ_lt hi)]
        exact moveMinCoverDiff (stageEq (Nat.succ_le_of_lt hi)) (stageEq hi.le)
          (stageEq (Nat.lt_of_succ_lt hi).le) (C.d (i + 1)) (C.d i) hm
    · have hi' : L ≤ i := Nat.le_of_not_gt hi
      exact empty_stage_min_cover _ (emptyTail (i + 1) (hi'.trans (Nat.le_succ i))) (emptyTail i hi') _

/-- Theorem 2.1, p. 7. A finite presentation has a minimal free resolution of length at most `n`.
Results used: `finitelyPresented_grid`, `grid_free_resolution`, `grid_resolution_extends`, and
existence and degreewise minimality of projective covers. -/
theorem minimalResolution_exists {M : PM n k} (hM : FinitelyPresented M) :
    ∃ C : Resolution M, MinimalResolution C ∧ FreeLengthAtMost C n := by
  obtain ⟨hpt, m, G, hG⟩ := finitelyPresented_grid hM
  obtain ⟨Rg, hRg⟩ := grid_free_resolution m (G.restrict M) (fun g => hpt (G.grade g))
  obtain ⟨R, hR⟩ := grid_resolution_extends hG Rg hRg
  obtain ⟨C, hC⟩ := exists_min_res R (hR.1 (n + 1))
  have he := empty_stage_of_comparison hC (hR.1 (n + 1)) (hR.2 (n + 1) (Nat.lt_succ_self n))
  obtain ⟨C', hm, ht⟩ := cut_is_minimal hC he
  exact ⟨C', hm, fun i => isRes_of_isMinRes (hm i), fun i hi => ht i hi⟩

/-- Theorem 2.1, p. 7. Any minimal resolution vanishes above the number of parameters.
Results used: `minimalResolution_exists` and degreewise minimality of free covers. -/
theorem theorem2_1 {M : PM n k} (hM : FinitelyPresented M) (C : Resolution M)
    (hC : MinimalResolution C) : FreeLengthAtMost C n := by
  obtain ⟨R, _, hR⟩ := minimalResolution_exists hM
  exact ⟨fun i => isRes_of_isMinRes (hC i),
    fun i hi => empty_stage_of_comparison (hC i) (hR.1 i) (hR.2 i hi)⟩

end P2112_11901

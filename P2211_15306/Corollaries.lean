import P2211_15306.Density
import P2211_15306.Matching
import P2211_15306.Openness

open CategoryTheory CategoryTheory.Limits P2112_11901 P2410_22242
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2211_15306

variable {n : ℕ} {k : Type} [Field k]

def familySums (F : Set (FiniteModuleSpace n k)) : Set (FiniteModuleSpace n k) :=
  {x | ∃ (M : PM n k) (hM : FinitelyPresented M) (r : ℕ) (A : Fin r → PM n k),
    moduleClass M hM = x ∧ (∃ hA : ∀ i, FinitelyPresented (A i), ∀ i, moduleClass (A i) (hA i) ∈ F) ∧
      Nonempty (M ≅ ∐ A)}

def boundedPointwiseDimension (F : Set (FiniteModuleSpace n k)) : Prop :=
  ∃ C : ℕ, ∀ (M : PM n k) (hM : FinitelyPresented M), moduleClass M hM ∈ F →
    ∀ p : Grade n, Module.finrank k (M.obj p) ≤ C

private theorem corIndecompIso {A B : PM n k} (e : A ≅ B) (h : Indecomposable A) :
    Indecomposable B := by
  exact ⟨fun hz => h.1 (hz.of_iso e), fun X Y f => h.2 X Y (e.trans f)⟩

private theorem corSupportIso {I : Type} (F : I → PM n k) (p : I → Prop)
    (hz : ∀ i, ¬ p i → IsZero (F i)) : Nonempty ((∐ F) ≅ ∐ fun i : Subtype p => F i.val) := by
  let G (i : Subtype p) := F i.val
  let f (i : I) : F i ⟶ ∐ G := if hi : p i then Sigma.ι G ⟨i, hi⟩ else 0
  let g (i : Subtype p) : G i ⟶ ∐ F := Sigma.ι F i.val
  refine ⟨⟨Sigma.desc f, Sigma.desc g, ?_, ?_⟩⟩
  · apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_comp_desc_assoc, Category.comp_id]
    by_cases hi : p i
    · rw [show f i = Sigma.ι G ⟨i, hi⟩ from dite_eq_left hi]
      exact Sigma.ι_comp_desc g ⟨i, hi⟩
    · exact (hz i hi).eq_of_src _ _
  · apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_comp_desc_assoc, Category.comp_id]
    change Sigma.ι F i.val ≫ Sigma.desc f = Sigma.ι G i
    rw [Sigma.ι_comp_desc]
    simp [f, i.property]

private theorem corSupport {I : Type} {M : PM n k} (F : I → PM n k) (e : M ≅ ∐ F) :
    Nonempty (M ≅ ∐ fun i : {i : I // ¬ IsZero (F i)} => F i.val) :=
  ⟨e.trans (corSupportIso F (fun i => ¬ IsZero (F i)) (fun _ hi => not_not.mp hi)).some⟩

private theorem corNonzeroDist {M : PM n k} (hM : FinitelyPresented M) (h : ¬ IsZero M) :
    0 < interleavingDist M (0 : PM n k) := by
  refine pos_iff_ne_zero.mpr fun hd => h ?_
  have hz : FinitelyPresented (0 : PM n k) := by
    exact ⟨⟨0, 0, Fin.elim0, Fin.elim0, 0, 0,
      fun _ => (ModuleCat.epi_iff_surjective _).mp (((isZero_zero (PM n k)).obj _).epi _),
      fun r => by
        rw [NatTrans.app_zero, NatTrans.app_zero, ModuleCat.hom_zero, ModuleCat.hom_zero,
          LinearMap.range_zero, LinearMap.ker_zero]
        let _ : Subsingleton ((free k (Fin 0) Fin.elim0).obj r) :=
          ⟨fun a b => Subtype.ext (Finsupp.ext fun i => Fin.elim0 i)⟩
        exact Subsingleton.elim _ _⟩⟩
  obtain ⟨e⟩ := (finitelyPresented_interleavingDist_zero hM hz).mp hd
  exact (isZero_zero _).of_iso e

private theorem corInterleavedBound {A B : PM n k} {ε : ℝ≥0} (h : Interleaved A B ε) :
    interleavingDist A B ≤ (ε : ℝ≥0∞) := iInf_le_of_le ε (iInf_le _ h)

private theorem corMatchBound {A B : PM n k} {ε : ℝ≥0} (m : Matching A B ε) :
    bottleneckDist A B ≤ (ε : ℝ≥0∞) := sInf_le ⟨ε, rfl, ⟨m⟩⟩

private theorem corAllZeroSum {I : Type} (F : I → PM n k) (h : ∀ i, IsZero (F i)) :
    IsZero (∐ F) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply Sigma.hom_ext
  intro i
  exact (h i).eq_of_src _ _

private theorem corOptionSum {I : Type} (A : PM n k) (F : I → PM n k) :
    Nonempty (A ⊞ (∐ F) ≅ ∐ (fun i : Option I => i.elim A F)) := by
  let G (i : Option I) := i.elim A F
  let z₀ : A ⟶ ∐ G := Sigma.ι G none
  let z (i : I) : F i ⟶ ∐ G := Sigma.ι G (some i)
  let f : A ⊞ (∐ F) ⟶ ∐ G := biprod.desc z₀ (Sigma.desc z)
  let t (i : Option I) : G i ⟶ A ⊞ (∐ F) :=
    match i with
    | none => biprod.inl
    | some j => Sigma.ι F j ≫ biprod.inr
  let g : (∐ G) ⟶ A ⊞ (∐ F) := Sigma.desc t
  have fl : biprod.inl ≫ f = z₀ := biprod.inl_desc _ _
  have fr : biprod.inr ≫ f = Sigma.desc z := biprod.inr_desc _ _
  have hg (i : Option I) : Sigma.ι G i ≫ g = t i := Sigma.ι_comp_desc _ _
  have hgn : z₀ ≫ g = biprod.inl := hg none
  have hgs (i : I) : z i ≫ g = Sigma.ι F i ≫ biprod.inr := hg (some i)
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · apply biprod.hom_ext'
    · rw [← Category.assoc, fl, hgn, Category.comp_id]
    · rw [← Category.assoc, fr, Category.comp_id]
      apply Sigma.hom_ext
      intro i
      rw [Sigma.ι_comp_desc_assoc, hgs]
  · apply Sigma.hom_ext
    intro i
    rw [← Category.assoc, hg, Category.comp_id]
    cases i with
    | none => exact fl
    | some i =>
        change (Sigma.ι F i ≫ biprod.inr) ≫ f = z i
        rw [Category.assoc, fr, Sigma.ι_comp_desc]

private theorem corNearOfIndecomp {M : PM n k} (h : Indecomposable M) {ε : ℝ≥0} (hε : 0 < ε) :
    IsNearlyIndecomposable ε M := by
  refine ⟨M, 0, h, ⟨0, hε, ?_⟩, ⟨isoBiprodZero (isZero_zero _)⟩⟩
  exact (isZero_zero _).eq_of_src _ _

/-- Corollary 1.1, p. 22. Nearly indecomposable classes are open and dense. -/
theorem corollary1_1 (hn : 2 ≤ n) {ε : ℝ≥0} (hε : 0 < ε) :
    IsOpen (nearlyIndecomposableClasses (n := n) (k := k) ε) ∧
      Dense (nearlyIndecomposableClasses (n := n) (k := k) ε) := by
  refine ⟨theoremB (by omega) hε, (theoremA hn).mono ?_⟩
  rintro x ⟨M, hM, rfl, hI⟩
  exact ⟨M, hM, rfl, corNearOfIndecomp hI hε⟩

private theorem corDecompSmall {M : PM n k} (A : IndecomposableDecomposition M)
    (h : Subsingleton A.Index) : Indecomposable M ∨ IsZero M := by
  cases isEmpty_or_nonempty A.Index with
  | inl hE =>
      exact Or.inr ((corAllZeroSum A.summand fun i => (hE.false i).elim).of_iso A.decomposition.some)
  | inr hN =>
      let _ : Unique A.Index := ⟨⟨hN.some⟩, fun i => @Subsingleton.elim _ h i hN.some⟩
      exact Or.inl (corIndecompIso ((A.decomposition.some.trans (coproductUniqueIso A.summand)).symm)
        (A.indecomposable default))

private theorem corNoSmallMatch (hn : 1 ≤ n) {M : PM n k} (hM : FinitelyPresented M)
    (h : ¬ (Indecomposable M ∨ IsZero M)) : ∃ ε : ℝ≥0, 0 < ε ∧
      ∀ N : PM n k, FinitelyPresented N → Indecomposable N → ¬ bottleneckDist M N < (ε : ℝ≥0∞) := by
  obtain ⟨A, _, hA⟩ := lemma2_5 hn hM
  have hsub : ¬ Subsingleton A.Index := fun hs => h (corDecompSmall A hs)
  obtain ⟨i, j, hij⟩ := not_subsingleton_iff_nontrivial.mp hsub |>.exists_pair_ne
  have hpos := lt_min (corNonzeroDist (hA i) (A.indecomposable i).1)
    (corNonzeroDist (hA j) (A.indecomposable j).1)
  obtain ⟨ε, hε, hmin⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpos
  refine ⟨ε, ENNReal.coe_pos.mp hε, ?_⟩
  intro N hN hNi hd
  obtain ⟨r, hr, hm⟩ := exists_matching_lt hd
  obtain ⟨m, _⟩ := matching_finite hn hM hN hm
  let L : IndecomposableDecomposition M := ⟨{i : m.Index // ¬ IsZero (m.left i)},
    fun i => m.left i.val, fun i => (m.left_indecomposable_or_zero i.val).resolve_right i.property,
    corSupport m.left m.left_iso.some⟩
  let R : IndecomposableDecomposition N := ⟨{i : m.Index // ¬ IsZero (m.right i)},
    fun i => m.right i.val, fun i => (m.right_indecomposable_or_zero i.val).resolve_right i.property,
    corSupport m.right m.right_iso.some⟩
  obtain ⟨u, hu⟩ := theorem2_1_unique M (finitelyPresented_pfd hM) A L
  have hmz (l : A.Index) (hεl : (ε : ℝ≥0∞) < interleavingDist (A.summand l) 0) :
      ¬ IsZero (m.right (u l).val) := by
    intro hz
    have he : (A.summand l) ≅ m.left (u l).val := (hu l).some
    have hf : m.right (u l).val ≅ (0 : PM n k) := hz.iso (isZero_zero _)
    have hb := corInterleavedBound (interleaved_of_iso he.symm hf (m.interleaved (u l).val))
    exact (not_lt_of_ge (hb.trans (ENNReal.coe_le_coe.mpr hr.le))) hεl
  have hi := hmz i (hmin.trans_le (min_le_left _ _))
  have hj := hmz j (hmin.trans_le (min_le_right _ _))
  let S : IndecomposableDecomposition N := ⟨Unit, fun _ => N, fun _ => hNi,
    ⟨(coproductUniqueIso (fun _ : Unit => N)).symm⟩⟩
  obtain ⟨v, _⟩ := theorem2_1_unique N (finitelyPresented_pfd hN) R S
  have hv : v ⟨(u i).val, hi⟩ = v ⟨(u j).val, hj⟩ := Subsingleton.elim _ _
  apply hij
  apply u.injective
  apply Subtype.ext
  exact congrArg (fun a : R.Index => a.val) (v.injective hv)

private theorem corMatchWithTail (hn : 1 ≤ n) {M N A B : PM n k}
    (hM : Indecomposable M) (hA : Indecomposable A) (hB : FinitelyPresented B)
    (e : N ≅ A ⊞ B) {ε : ℝ≥0} (hMA : interleavingDist M A < (ε : ℝ≥0∞))
    (hBz : interleavingDist (0 : PM n k) B < (ε : ℝ≥0∞)) :
    bottleneckDist M N < (ε : ℝ≥0∞) := by
  obtain ⟨s, hs, hMA⟩ := exists_interleaving_lt hMA
  obtain ⟨t, ht, ⟨m⟩⟩ := exists_matching_lt ((bottleneckDist_zero hn hB).trans_lt hBz)
  have hz (i : m.Index) : IsZero (m.left i) := by
    let iM := Sigma.ι m.left i
    let p := Sigma.desc fun j : m.Index => if hij : j = i then eqToHom (congrArg m.left hij) else 0
    apply (IsZero.iff_id_eq_zero _).mpr
    have hip : iM ≫ p = 𝟙 _ := by simp [iM, p]
    have hs : IsZero (∐ m.left) := m.left_iso.some.isZero_iff.mp (isZero_zero _)
    rw [← hip, hs.eq_of_tgt iM 0, zero_comp]
  let L (i : Option m.Index) := i.elim M m.left
  let R (i : Option m.Index) := i.elim A m.right
  let m' : Matching M N (max s t) :=
    { Index := Option m.Index
      left := L
      right := R
      left_indecomposable_or_zero := fun i => i.rec (Or.inl hM) m.left_indecomposable_or_zero
      right_indecomposable_or_zero := fun i => i.rec (Or.inl hA) m.right_indecomposable_or_zero
      left_iso := ⟨(isoBiprodZero (corAllZeroSum m.left hz)).trans (corOptionSum M m.left).some⟩
      right_iso := ⟨e.trans ((biprod.mapIso (Iso.refl A) m.right_iso.some).trans (corOptionSum A m.right).some)⟩
      interleaved := fun i => i.rec (interleaved_mono hMA (le_max_left _ _))
        (fun j => interleaved_mono (m.interleaved j) (le_max_right _ _)) }
  exact (corMatchBound m').trans_lt (ENNReal.coe_lt_coe.mpr (max_lt hs ht))

private theorem corStableIndecomp (hn : 1 ≤ n) {M : PM n k} (hM : FinitelyPresented M)
    (hI : Indecomposable M) : StructurallyStable M := by
  refine ⟨hM, fun ε hε => ?_⟩
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨δ, hδ, hnear⟩ := nearlyIndecomposable_neighbor hn hhalf hM (corNearOfIndecomp hI hhalf)
  refine ⟨min δ (ε / 2), lt_min hδ hhalf, fun N hN hd => ?_⟩
  have hdδ : interleavingDist M N < (δ : ℝ≥0∞) := hd.trans_le
    (ENNReal.coe_le_coe.mpr (min_le_left _ _))
  have hdε : interleavingDist M N < ((ε / 2 : ℝ≥0) : ℝ≥0∞) := hd.trans_le
    (ENNReal.coe_le_coe.mpr (min_le_right _ _))
  obtain ⟨A, B, hA, ht, ⟨e⟩⟩ := hnear N (finitelyPresented_pfd hN) hdδ
  have ht' := (strictlyTrivial_iff_dist_zero _ _).mp ht
  have hBlt : interleavingDist B (0 : PM n k) < ((ε / 2 : ℝ≥0) : ℝ≥0∞) :=
    ht'.trans_le (ENNReal.coe_le_coe.mpr (div_le_self zero_le (by norm_num)))
  have hdNA : interleavingDist N A ≤ interleavingDist B (0 : PM n k) := by
    rw [interleavingDist_congr (e.trans (biprod.braiding A B)) (isoZeroBiprod (isZero_zero _))]
    exact lemma3_2 _ _ _
  have hMA : interleavingDist M A < (ε : ℝ≥0∞) := by
    have hh := ENNReal.add_lt_add hdε (hdNA.trans_lt hBlt)
    rw [← ENNReal.coe_add, show ε / 2 + ε / 2 = ε by ring] at hh
    exact (interleavingDist_triangle M N A).trans_lt hh
  refine corMatchWithTail hn hI hA (finitelyPresented_summands hN ⟨e⟩).2 e hMA ?_
  rw [interleavingDist_dissimilarity.2 (0 : PM n k) B]
  exact hBlt.trans_le (ENNReal.coe_le_coe.mpr (div_le_self zero_le (by norm_num)))

/-- Corollary 1.2, pp. 22–23. Only indecomposable modules and zero are structurally stable. -/
theorem corollary1_2 (hn : 2 ≤ n) {M : PM n k} (hM : FinitelyPresented M) :
    StructurallyStable M ↔ Indecomposable M ∨ IsZero M := by
  have hn' : 1 ≤ n := by omega
  constructor
  · intro hS
    by_contra h
    obtain ⟨ε, hε, hno⟩ := corNoSmallMatch hn' hM h
    obtain ⟨δ, hδ, hSδ⟩ := hS.2 ε hε
    obtain ⟨N, hNind, hN, hd⟩ := indecomposable_approximation hn M hM δ hδ
    exact hno N hN hNind (hSδ N hN hd)
  · rintro (hI | hZ)
    · exact corStableIndecomp hn' hM hI
    · refine ⟨hM, fun ε hε => ⟨ε, hε, fun N hN hd => ?_⟩⟩
      let e := hZ.iso (isZero_zero (PM n k))
      rw [interleavingDist_congr e (Iso.refl N)] at hd
      obtain ⟨s, hs, ⟨m⟩⟩ := exists_matching_lt ((bottleneckDist_zero hn' hN).trans_lt hd)
      let m' : Matching M N s :=
        { Index := m.Index, left := m.left, right := m.right,
          left_indecomposable_or_zero := m.left_indecomposable_or_zero,
          right_indecomposable_or_zero := m.right_indecomposable_or_zero,
          left_iso := ⟨e.trans m.left_iso.some⟩, right_iso := m.right_iso, interleaved := m.interleaved }
      exact (corMatchBound m').trans_lt (ENNReal.coe_lt_coe.mpr hs)

private theorem corFamilySubset (F : Set (FiniteModuleSpace n k)) : F ⊆ familySums F := by
  intro x hx
  refine Quotient.inductionOn x (fun M h => ?_) hx
  have hE : Unique (Fin 1) := inferInstance
  exact ⟨M.val, M.property, 1, fun _ => M.val, rfl, ⟨fun _ => M.property, fun _ => h⟩,
    ⟨(coproductUniqueIso (fun _ : Fin 1 => M.val)).symm⟩⟩

private theorem corIndecompOfClass {M : PM n k} (hM : FinitelyPresented M)
    (h : moduleClass M hM ∈ indecomposableClasses) : Indecomposable M := by
  obtain ⟨A, hA, he, hI⟩ := h
  have hh : Nonempty (A ≅ M) := @Quotient.exact _ (finiteModuleIso n k) ⟨A, hA⟩ ⟨M, hM⟩ he
  exact corIndecompIso hh.some hI

/-- Lemma 5.1, p. 23. Indecomposable limits of family sums are limits of the family itself. -/
theorem lemma5_1 (hn : 1 ≤ n) {F : Set (FiniteModuleSpace n k)} (hF : F ⊆ indecomposableClasses)
    {x : FiniteModuleSpace n k} (hx : x ∈ indecomposableClasses)
    (hclosure : x ∈ closure (familySums F)) : x ∈ closure F := by
  obtain ⟨M, hM, rfl, hI⟩ := hx
  apply EMetric.mem_closure_iff.mpr
  intro d hd
  have hpos := lt_min hd (corNonzeroDist hM hI.1)
  obtain ⟨ε, hε, hεd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpos
  obtain ⟨δ, hδ, hstab⟩ := (corStableIndecomp hn hM hI).2 ε (ENNReal.coe_pos.mp hε)
  obtain ⟨y, hy, hdy⟩ := EMetric.mem_closure_iff.mp hclosure δ (ENNReal.coe_pos.mpr hδ)
  obtain ⟨N, hN, r, A, rfl, ⟨hA, hAF⟩, ⟨e⟩⟩ := hy
  obtain ⟨t, ht, hm⟩ := exists_matching_lt (hstab N hN hdy)
  obtain ⟨m, _⟩ := matching_finite hn hM hN hm
  let L : IndecomposableDecomposition M := ⟨{i : m.Index // ¬ IsZero (m.left i)},
    fun i => m.left i.val, fun i => (m.left_indecomposable_or_zero i.val).resolve_right i.property,
    corSupport m.left m.left_iso.some⟩
  let R : IndecomposableDecomposition N := ⟨{i : m.Index // ¬ IsZero (m.right i)},
    fun i => m.right i.val, fun i => (m.right_indecomposable_or_zero i.val).resolve_right i.property,
    corSupport m.right m.right_iso.some⟩
  let S : IndecomposableDecomposition M := ⟨Unit, fun _ => M, fun _ => hI,
    ⟨(coproductUniqueIso (fun _ : Unit => M)).symm⟩⟩
  let AR : IndecomposableDecomposition N := ⟨Fin r, A,
    fun i => corIndecompOfClass (hA i) (hF (hAF i)), ⟨e⟩⟩
  obtain ⟨u, hu⟩ := theorem2_1_unique M (finitelyPresented_pfd hM) S L
  let j := u ()
  have ej : M ≅ m.left j.val := (hu ()).some
  have hJ : ¬ IsZero (m.right j.val) := by
    intro hz
    have hh := corInterleavedBound (interleaved_of_iso ej.symm (hz.iso (isZero_zero _)) (m.interleaved j.val))
    exact (lt_irrefl _) (hh.trans_lt ((ENNReal.coe_lt_coe.mpr ht).trans
      (hεd.trans_le (min_le_right _ _))))
  obtain ⟨v, hv⟩ := theorem2_1_unique N (finitelyPresented_pfd hN) R AR
  let z : R.Index := ⟨j.val, hJ⟩
  let i := v z
  have ei : m.right j.val ≅ A i := (hv z).some
  refine ⟨moduleClass (A i) (hA i), hAF i, ?_⟩
  rw [edist_moduleClass]
  exact (corInterleavedBound (interleaved_of_iso ej.symm ei (m.interleaved j.val))).trans_lt
    ((ENNReal.coe_lt_coe.mpr ht).trans (hεd.trans_le (min_le_left _ _)))

/-- Corollary 1.3, p. 23. Forming finite sums does not enlarge the interior of the closure. -/
theorem corollary1_3 (hn : 2 ≤ n) (F : Set (FiniteModuleSpace n k)) (hF : F ⊆ indecomposableClasses) :
    interior (closure (familySums F)) = interior (closure F) := by
  apply le_antisymm ?_ (interior_mono (closure_mono (corFamilySubset F)))
  apply interior_maximal ?_ isOpen_interior
  intro x hx
  by_contra hxF
  let U := interior (closure (familySums F)) ∩ (closure F)ᶜ
  have hU : IsOpen U := isOpen_interior.inter isClosed_closure.isOpen_compl
  obtain ⟨δ, hδ, hball⟩ := EMetric.isOpen_iff.mp hU x ⟨hx, hxF⟩
  obtain ⟨y, hyI, hyBall⟩ := (theoremA (k := k) hn).exists_mem_open Metric.isOpen_eball
    ⟨x, Metric.mem_eball_self hδ⟩
  have hyU := hball hyBall
  exact hyU.2 (lemma5_1 (by omega) hF hyI (interior_subset hyU.1))

/-- Corollary 1.3, p. 23. If a family's finite sums are dense, then the family is dense. -/
theorem corollary1_3_dense (hn : 2 ≤ n) (F : Set (FiniteModuleSpace n k)) (hF : F ⊆ indecomposableClasses)
    (h : Dense (familySums F)) : Dense F := by
  rw [dense_iff_closure_eq] at h ⊢
  apply Set.eq_univ_of_forall
  intro x
  apply interior_subset
  rw [← corollary1_3 hn F hF, h, interior_univ]
  exact Set.mem_univ _

private theorem corFPOfIso {A B : PM n k} (hA : FinitelyPresented A) (e : A ≅ B) :
    FinitelyPresented B := by
  obtain ⟨P⟩ := hA
  refine ⟨⟨P.generators, P.relations, P.genGrade, P.relGrade, P.relation, P.quotient ≫ e.hom, ?_, ?_⟩⟩
  · intro x
    exact (ConcreteCategory.bijective_of_isIso (e.hom.app x)).2.comp (P.surjective x)
  · intro x
    rw [P.exact x]
    ext y
    change (P.quotient.app x).hom y = 0 ↔ (e.hom.app x).hom ((P.quotient.app x).hom y) = 0
    rw [← map_zero (e.hom.app x).hom, (ConcreteCategory.bijective_of_isIso (e.hom.app x)).1.eq_iff]

private theorem corFPBiprod {A B : PM n k} (hA : FinitelyPresented A) (hB : FinitelyPresented B) :
    FinitelyPresented (A ⊞ B) := by
  let F (_ : Unit) := B
  let G (i : Option Unit) := i.elim A F
  have hG (i : Option Unit) : FinitelyPresented (G i) := i.rec hA (fun _ => hB)
  exact corFPOfIso (finitelyPresented_coproduct G hG)
    ((biprod.mapIso (Iso.refl A) (coproductUniqueIso F).symm).trans (corOptionSum A F).some).symm

private theorem corTransient (p : Grade n) (C : ℕ) (r : ℝ≥0) :
    ∃ Q : PM n k, FinitelyPresented Q ∧ IsTrivial (r + r + r + r) Q ∧
      ∀ (x y : Grade n) (hxy : x ≤ y), p - diagonal n (r + r) ≤ x →
        ¬ p + diagonal n (r + r) ≤ y →
        ∃ j : (Fin C →₀ k) →ₗ[k] Q.obj x, Function.Injective ((step Q hxy).hom.comp j) := by
  let b := p - diagonal n (r + r)
  let d := p + diagonal n (r + r)
  let g (_ : Fin C) := b
  let h (_ : Fin C) := d
  let G := free k (Fin C) g
  let H := free k (Fin C) h
  have hbd : b ≤ d := by
    intro i
    change p i - ((r + r : ℝ≥0) : ℝ) ≤ p i + ((r + r : ℝ≥0) : ℝ)
    linarith [NNReal.coe_nonneg (r + r)]
  let f : H ⟶ G :=
    { app := fun x => ModuleCat.ofHom <|
        Submodule.inclusion (Finsupp.supported_mono fun i hi => hbd.trans hi)
      naturality := by
        intro x y u
        apply ModuleCat.hom_ext
        ext v
        rfl }
  let Q := cokernel f
  let q := cokernel.π f
  have hsurj (x : Grade n) : Function.Surjective (q.app x).hom := by
    let E := (evaluation (Grade n) (ModuleCat k)).obj x
    exact (ModuleCat.epi_iff_surjective (E.map q)).mp inferInstance
  have hex (x : Grade n) : LinearMap.range (f.app x).hom = LinearMap.ker (q.app x).hom := by
    let E := (evaluation (Grade n) (ModuleCat k)).obj x
    exact ((ShortComplex.exact_cokernel f).map E).moduleCat_range_eq_ker
  refine ⟨Q, ⟨⟨C, C, g, h, f, q, hsurj, hex⟩⟩, ?_, ?_⟩
  · apply NatTrans.ext
    funext x
    let y := x + diagonal n (r + r + r + r)
    have hxy : x ≤ y := le_add_of_nonneg_right (fun _ => (r + r + r + r).property)
    change step Q hxy = 0
    by_cases hx : b ≤ x
    · have hdy : d ≤ y := by
        intro i
        have hi := hx i
        change p i - ((r + r : ℝ≥0) : ℝ) ≤ x i at hi
        change p i + ((r + r : ℝ≥0) : ℝ) ≤ x i + ((r + r + r + r : ℝ≥0) : ℝ)
        push_cast at hi ⊢
        linarith
      have hf : Function.Surjective (f.app y).hom := fun z =>
        ⟨⟨z.val, (Finsupp.mem_supported' k _).2 (fun i hi => (hi hdy).elim)⟩, Subtype.ext rfl⟩
      let _ : Subsingleton (Q.obj y) := ⟨fun u v => by
        obtain ⟨s, rfl⟩ := hsurj y u
        obtain ⟨t, rfl⟩ := hsurj y v
        have hz (w : G.obj y) : (q.app y).hom w = 0 :=
          LinearMap.mem_ker.mp ((hex y) ▸ (show w ∈ LinearMap.range (f.app y).hom from hf w))
        exact (hz s).trans (hz t).symm⟩
      exact (ModuleCat.isZero_of_subsingleton (Q.obj y)).eq_of_tgt _ _
    · let _ : Subsingleton (G.obj x) := ⟨fun u v => Subtype.ext (Finsupp.ext fun i =>
        (((Finsupp.mem_supported' k u.val).mp u.property) i hx).trans
          ((((Finsupp.mem_supported' k v.val).mp v.property) i hx).symm))⟩
      let _ : Subsingleton (Q.obj x) := ⟨fun u v => by
        obtain ⟨s, rfl⟩ := hsurj x u
        obtain ⟨t, rfl⟩ := hsurj x v
        exact congrArg (q.app x).hom (Subsingleton.elim s t)⟩
      exact (ModuleCat.isZero_of_subsingleton (Q.obj x)).eq_of_src _ _
  · intro x y hxy hx hy
    let j : (Fin C →₀ k) →ₗ[k] G.obj x :=
      { toFun := fun z => ⟨z, (Finsupp.mem_supported' k _).2 (fun i hi => (hi hx).elim)⟩
        map_add' := fun _ _ => Subtype.ext rfl
        map_smul' := fun _ _ => Subtype.ext rfl }
    refine ⟨(q.app x).hom.comp j, ?_⟩
    have hqi : Function.Injective (q.app y).hom := by
      apply LinearMap.ker_eq_bot.mp
      rw [← hex]
      apply le_antisymm ?_ bot_le
      rintro _ ⟨w, rfl⟩
      have hw : w = 0 := Subtype.ext (Finsupp.ext fun i =>
        ((Finsupp.mem_supported' k w.val).mp w.property) i hy)
      rw [hw, map_zero]
      exact Submodule.zero_mem _
    intro a a' haa'
    change (Q.map (homOfLE hxy)).hom ((q.app x).hom (j a)) =
      (Q.map (homOfLE hxy)).hom ((q.app x).hom (j a')) at haa'
    rw [← naturality_apply q (homOfLE hxy), ← naturality_apply q (homOfLE hxy)] at haa'
    exact congrArg Subtype.val (hqi haa')

/-- Corollary 1.4, p. 23. Interior in the closure requires arbitrarily large fibers at each fixed grade. -/
theorem familySums_interior_dimension (hn : 2 ≤ n) {F : Set (FiniteModuleSpace n k)}
    (hF : F ⊆ indecomposableClasses) (h : (interior (closure (familySums F))).Nonempty) :
    ∀ (p : Grade n) (C : ℕ), ∃ (M : PM n k) (hM : FinitelyPresented M),
      moduleClass M hM ∈ F ∧ C ≤ Module.finrank k (M.obj p) := by
  intro p C
  rw [corollary1_3 hn F hF] at h
  obtain ⟨x₀, hx₀⟩ := h
  revert hx₀
  refine Quotient.inductionOn x₀ fun A hA => ?_
  change moduleClass A.val A.property ∈ interior (closure F) at hA
  obtain ⟨d, hd, hball⟩ := EMetric.isOpen_iff.mp isOpen_interior _ hA
  obtain ⟨s, hs, hsd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hd
  let r := s / 2
  have hr : 0 < r := div_pos (ENNReal.coe_pos.mp hs) (by norm_num)
  obtain ⟨Q, hQ, htriv, hQinj⟩ := corTransient (k := k) p C r
  let W := Q ⊞ A.val
  have hW := corFPBiprod hQ A.property
  have hclose : interleavingDist W A.val < d := by
    calc
      interleavingDist W A.val = interleavingDist W ((0 : PM n k) ⊞ A.val) :=
        interleavingDist_congr (Iso.refl _) (isoZeroBiprod (isZero_zero _))
      _ ≤ interleavingDist Q (0 : PM n k) := lemma3_2 _ _ _
      _ ≤ (s : ℝ≥0∞) := by
        apply (corInterleavedBound ((trivial_iff_interleaved_zero _ _).mp htriv)).trans
        exact ENNReal.coe_le_coe.mpr (le_of_eq (show (r + r + r + r) / 2 = s by dsimp [r]; ring))
      _ < d := hsd
  have hWF : moduleClass W hW ∈ closure F := interior_subset (hball (show
    edist (moduleClass W hW) (moduleClass A.val A.property) < d from hclose))
  obtain ⟨z, hz, hWz⟩ := EMetric.mem_closure_iff.mp hWF r (ENNReal.coe_pos.mpr hr)
  revert hz hWz
  refine Quotient.inductionOn z fun N hN hWN => ?_
  change interleavingDist W N.val < (r : ℝ≥0∞) at hWN
  obtain ⟨u, hu, hi⟩ := exists_interleaving_lt hWN
  obtain ⟨I⟩ := interleaved_mono hi hu.le
  let a := diagonal n r
  let x := p - a
  let y := x + a + a
  have hxy : x ≤ y := (le_add_of_nonneg_right I.nonnegLeft).trans (le_add_of_nonneg_right I.nonnegRight)
  have hxa : x + a = p := sub_add_cancel _ _
  have hb : p - diagonal n (r + r) ≤ x := by
    intro i
    change p i - ((r + r : ℝ≥0) : ℝ) ≤ p i - (r : ℝ)
    push_cast
    linarith [r.property]
  have hy : ¬ p + diagonal n (r + r) ≤ y := by
    intro h
    have he := h ⟨0, by omega⟩
    change p _ + ((r + r : ℝ≥0) : ℝ) ≤ p _ - (r : ℝ) + (r : ℝ) + (r : ℝ) at he
    push_cast at he
    linarith [NNReal.coe_pos.mpr hr]
  obtain ⟨j, hj⟩ := hQinj x y hxy hb hy
  let f : (Fin C →₀ k) →ₗ[k] N.val.obj (x + a) :=
    (I.forward.app x).hom.comp (((biprod.inl : Q ⟶ W).app x).hom.comp j)
  have hf : Function.Injective f := by
    intro z z' he
    apply hj
    have h := congrArg (I.backward.app (x + a)).hom he
    change (I.backward.app (x + a)).hom ((I.forward.app x).hom (((biprod.inl : Q ⟶ W).app x).hom (j z))) =
      (I.backward.app (x + a)).hom ((I.forward.app x).hom (((biprod.inl : Q ⟶ W).app x).hom (j z'))) at h
    have htrip : I.forward.app x ≫ I.backward.app (x + a) = W.map (homOfLE hxy) :=
      I.forward_backward x
    have hstep (v : W.obj x) : (I.backward.app (x + a)).hom ((I.forward.app x).hom v) =
        (W.map (homOfLE hxy)).hom v := by
      change (I.forward.app x ≫ I.backward.app (x + a)).hom v = _
      rw [htrip]
      rfl
    rw [hstep, hstep] at h
    rw [← naturality_apply (biprod.inl : Q ⟶ W) (homOfLE hxy),
      ← naturality_apply (biprod.inl : Q ⟶ W) (homOfLE hxy)] at h
    have hinj : Function.Injective ((biprod.inl : Q ⟶ W).app y).hom :=
      Function.LeftInverse.injective fun v => comp_eq_apply biprod.inl_fst y v
    exact hinj h
  have := finitelyPresented_pfd N.property (x + a)
  have hdim := LinearMap.finrank_le_finrank_of_injective hf
  have hC : Module.finrank k (Fin C →₀ k) = C := by simp
  rw [hC, hxa] at hdim
  exact ⟨N.val, N.property, hN, hdim⟩

/-- Corollary 1.4, p. 23. Finite sums from a family with bounded pointwise dimension are nowhere dense. -/
theorem corollary1_4 (hn : 2 ≤ n) (F : Set (FiniteModuleSpace n k)) (hF : F ⊆ indecomposableClasses)
    (hbound : boundedPointwiseDimension F) : IsNowhereDense (familySums F) := by
  rw [IsNowhereDense, ← Set.not_nonempty_iff_eq_empty]
  intro h
  obtain ⟨C, hC⟩ := hbound
  obtain ⟨M, hM, hMF, hp⟩ := familySums_interior_dimension hn hF h 0 (C + 1)
  exact (Nat.not_succ_le_self C) (hp.trans (hC M hM hMF 0))

/-- Remark 1.5, pp. 3–4. Indecomposability is equivalent to nearly indecomposability at every positive scale. -/
theorem remark1_5 {M : PM n k} (hn : 1 ≤ n) (hM : FinitelyPresented M) :
    Indecomposable M ↔ ∀ ε : ℝ≥0, 0 < ε → IsNearlyIndecomposable ε M := by
  refine ⟨fun h _ hε => corNearOfIndecomp h hε, fun h => ?_⟩
  by_contra hI
  have hNZ : ¬ IsZero M := by
    intro hz
    obtain ⟨A, B, hA, _, ⟨e⟩⟩ := h 1 zero_lt_one
    have hAB := e.isZero_iff.mp hz
    apply hA.1
    apply (IsZero.iff_id_eq_zero _).mpr
    rw [← biprod.inl_fst (X := A) (Y := B), hAB.eq_of_tgt biprod.inl 0, zero_comp]
  obtain ⟨ε, hε, hno⟩ := corNoSmallMatch hn hM (not_or.mpr ⟨hI, hNZ⟩)
  obtain ⟨A, B, hA, ht, ⟨e⟩⟩ := h ε hε
  obtain ⟨hAfp, hBfp⟩ := finitelyPresented_summands hM ⟨e⟩
  have hAA : interleavingDist A A < (ε : ℝ≥0∞) := by
    rw [interleavingDist_dissimilarity.1]
    exact ENNReal.coe_pos.mpr hε
  have hz : interleavingDist (0 : PM n k) B < (ε : ℝ≥0∞) := by
    rw [interleavingDist_dissimilarity.2 (0 : PM n k) B]
    exact ((strictlyTrivial_iff_dist_zero _ _).mp ht).trans_le
      (ENNReal.coe_le_coe.mpr (div_le_self zero_le (by norm_num)))
  obtain ⟨t, ht, ⟨m⟩⟩ := exists_matching_lt (corMatchWithTail hn hA hA hBfp e hAA hz)
  let m' : Matching M A t :=
    { Index := m.Index, left := m.right, right := m.left,
      left_indecomposable_or_zero := m.right_indecomposable_or_zero,
      right_indecomposable_or_zero := m.left_indecomposable_or_zero,
      left_iso := m.right_iso, right_iso := m.left_iso,
      interleaved := fun i => by
        obtain ⟨j⟩ := m.interleaved i
        exact ⟨⟨j.nonnegRight, j.nonnegLeft, j.backward, j.forward,
          j.backward_forward, j.forward_backward⟩⟩ }
  exact hno A hAfp hA ((corMatchBound m').trans_lt (ENNReal.coe_lt_coe.mpr ht))

end P2211_15306

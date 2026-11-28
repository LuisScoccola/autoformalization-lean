import P2112_11901.Hilbert
import Mathlib.Algebra.Homology.Functor
import P2112_11901.PresentationDistance
import P2112_11901.OneParameter

open CategoryTheory CategoryTheory.Limits P2410_22242
open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace P2112_11901

variable {n : ℕ} {k : Type} [Field k]

def GridFunction.displacement {I : Type} [Fintype I] (X : GridFunction n)
    (g : I → Grade n) : ℝ≥0 := ∑ i, l1 (g i) (X.apply (g i))

def GridFunction.mapLabels {rows cols : ℕ} (X : GridFunction n) (f : Labels n rows cols) :
    Labels n rows cols := ⟨X.apply ∘ f.row, X.apply ∘ f.col⟩

private theorem gradeAdj (X : GridFunction n) (a r : Grade n) :
    X.apply a ≤ r ↔ a ≤ X.pullback r :=
  ⟨fun h i => (X.adjunction i (a i) (r i)).mp (h i),
    fun h i => (X.adjunction i (a i) (r i)).mpr (h i)⟩

private theorem freeRegrade (X : GridFunction n) {I : Type} (a : I → Grade n) :
    ∃ e : free k I (X.apply ∘ a) ≅ X.regrade (free k I a),
      ∀ r y, ((e.hom.app r).hom y).val = y.val := by
  refine ⟨NatIso.ofComponents (fun r =>
    { hom := ModuleCat.ofHom (Submodule.inclusion (Finsupp.supported_mono
        (fun i hi => (gradeAdj X (a i) r).mp hi)))
      inv := ModuleCat.ofHom (Submodule.inclusion (Finsupp.supported_mono
        (fun i hi => (gradeAdj X (a i) r).mpr hi)))
      hom_inv_id := by ext y; exact Subtype.ext rfl
      inv_hom_id := by ext y; exact Subtype.ext rfl }) (by
      intro r s f
      ext y
      exact Subtype.ext rfl), fun _ _ => rfl⟩

private theorem relationRegrade {rows cols : ℕ} (X : GridFunction n)
    (f : Labels n rows cols) (A : Matrix (Fin rows) (Fin cols) k)
    (H : f.Homogeneous A) (H' : (X.mapLabels f).Homogeneous A)
    (e : free k (Fin rows) (X.apply ∘ f.row) ≅ X.regrade (free k (Fin rows) f.row))
    (d : free k (Fin cols) (X.apply ∘ f.col) ≅ X.regrade (free k (Fin cols) f.col))
    (he : ∀ r y, ((e.hom.app r).hom y).val = y.val)
    (hd : ∀ r y, ((d.hom.app r).hom y).val = y.val) :
    (X.mapLabels f).relation A H' ≫ e.hom = d.hom ≫ X.regradeMap (f.relation A H) := by
  apply free_hom_ext
  intro j
  let r := X.apply (f.col j)
  have ha : f.col j ≤ X.pullback r := (gradeAdj X _ _).mp le_rfl
  have hi : (d.hom.app r).hom (gen (Fin cols) (X.apply ∘ f.col) j) =
      ((free k (Fin cols) f.col).map (homOfLE ha)).hom (gen (Fin cols) f.col j) :=
    Subtype.ext (hd r _)
  have hh := app_map_gen (f.relation A H) j ha
  change (e.hom.app r).hom
      ((((X.mapLabels f).relation A H').app r).hom (gen _ (X.apply ∘ f.col) j)) =
    ((f.relation A H).app (X.pullback r)).hom ((d.hom.app r).hom (gen _ (X.apply ∘ f.col) j))
  rw [hi, hh]
  unfold Labels.relation freeMap
  erw [freeDesc_gen, freeDesc_gen]
  exact Subtype.ext (he r _)

/-- Definition 6.8, p. 15. Regrading a presented module changes only the labels.
Results used: the order adjunction, active basis vectors, and pointwise exactness. -/
theorem regrade_presents {rows cols : ℕ} (X : GridFunction n) (f : Labels n rows cols)
    (A : Matrix (Fin rows) (Fin cols) k) {M : PM n k} (h : f.Presents A M) :
    (X.mapLabels f).Presents A (X.regrade M) := by
  obtain ⟨H, π, hs, he⟩ := h
  have H' : (X.mapLabels f).Homogeneous A :=
    fun i j hij d => (X.coord d).monotone (H i j hij d)
  obtain ⟨e, he'⟩ := freeRegrade (k := k) X f.row
  obtain ⟨d, hd⟩ := freeRegrade (k := k) X f.col
  refine ⟨H', e.hom ≫ X.regradeMap π, ?_, ?_⟩
  · intro r
    exact (hs (X.pullback r)).comp (e.app r).toLinearEquiv.surjective
  · intro r
    let er := (e.app r).toLinearEquiv
    let dr := (d.app r).toLinearEquiv
    have hc (x : (free k (Fin cols) (X.apply ∘ f.col)).obj r) :
        er ((((X.mapLabels f).relation A H').app r).hom x) =
          ((f.relation A H).app (X.pullback r)).hom (dr x) :=
      LinearMap.congr_fun (congrArg (fun α => (α.app r).hom)
        (relationRegrade X f A H H' e d he' hd)) x
    ext y
    change (∃ x, (((X.mapLabels f).relation A H').app r).hom x = y) ↔
      (π.app (X.pullback r)).hom (er y) = 0
    constructor
    · rintro ⟨x, rfl⟩
      erw [hc x]
      have hmem : ((f.relation A H).app (X.pullback r)).hom (dr x) ∈
          LinearMap.range ((f.relation A H).app (X.pullback r)).hom := ⟨dr x, rfl⟩
      exact LinearMap.mem_ker.mp (he (X.pullback r) ▸ hmem)
    · intro hy
      have hmem : er y ∈ LinearMap.ker (π.app (X.pullback r)).hom := hy
      rw [← he (X.pullback r)] at hmem
      obtain ⟨x, hx⟩ := hmem
      obtain ⟨z, rfl⟩ := dr.surjective x
      exact ⟨z, er.injective ((hc z).trans hx)⟩

private theorem kernelExact {U V : PM n k} (f : U ⟶ V) :
    IsInj (kernel.ι f) ∧ ExactAt (kernel.ι f) f := by
  constructor
  · intro r
    exact (ModuleCat.mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 inferInstance r)
  · intro r
    let E := (evaluation (Grade n) (ModuleCat k)).obj r
    let e := PreservesKernel.iso E f ≪≫ ModuleCat.kernelIsoKer (f.app r)
    have he : e.inv ≫ (kernel.ι f).app r = ModuleCat.ofHom (LinearMap.ker (f.app r).hom).subtype := by
      change e.inv ≫ E.map (kernel.ι f) = _
      simp only [e, Iso.trans_inv, Category.assoc, PreservesKernel.iso_inv_ι]
      exact ModuleCat.kernelIsoKer_inv_kernel_ι (f.app r)
    apply le_antisymm
    · rintro x ⟨y, rfl⟩
      exact LinearMap.mem_ker.mpr (comp_eq_apply (kernel.condition f) r y)
    · intro x hx
      exact ⟨e.inv ⟨x, hx⟩, congrArg (fun u : ModuleCat.of k _ ⟶ U.obj r => u ⟨x, hx⟩) he⟩

private theorem cokernelExact {U V : PM n k} (f : U ⟶ V) :
    IsSurj (cokernel.π f) ∧ ExactAt f (cokernel.π f) := by
  constructor
  · intro r
    exact (ModuleCat.epi_iff_surjective _).mp ((NatTrans.epi_iff_epi_app _).mp inferInstance r)
  · intro r
    let ev := (evaluation (Grade n) (ModuleCat k)).obj r
    exact ((ShortComplex.cokernelSequence_exact f).map ev).moduleCat_range_eq_ker

private theorem cokernelPresented {I J : Type} [Finite I] [Finite J] {g : I → Grade n}
    {h : J → Grade n} (f : free k I g ⟶ free k J h) : FinitelyPresented (cokernel f) := by
  obtain ⟨i, a, ⟨e⟩⟩ := isProjFin_free (k := k) g
  obtain ⟨j, b, ⟨d⟩⟩ := isProjFin_free (k := k) h
  let q := cokernel.π f
  refine ⟨⟨j, i, b, a, e.inv ≫ f ≫ d.hom, d.inv ≫ q, ?_, ?_⟩⟩
  · intro r
    exact ((cokernelExact f).1 r).comp (d.app r).symm.toLinearEquiv.surjective
  · intro r
    ext y
    let dr := (d.app r).toLinearEquiv
    let er := (e.app r).toLinearEquiv
    change (∃ x, dr ((f.app r).hom (er.symm x)) = y) ↔ (q.app r).hom (dr.symm y) = 0
    constructor
    · rintro ⟨x, rfl⟩
      rw [LinearEquiv.symm_apply_apply]
      exact comp_eq_apply (cokernel.condition f) r (er.symm x)
    · intro hy
      have hy' : dr.symm y ∈ LinearMap.ker (q.app r).hom := hy
      rw [← (cokernelExact f).2 r] at hy'
      obtain ⟨x, hx⟩ := hy'
      exact ⟨er x, by rw [LinearEquiv.symm_apply_apply, hx, LinearEquiv.apply_symm_apply]⟩

private theorem exactCompZero {U V W : PM n k} {u : U ⟶ V} {v : V ⟶ W}
    (h : ExactAt u v) : u ≫ v = 0 := by
  ext r x
  change (v.app r).hom ((u.app r).hom x) = 0
  exact LinearMap.mem_ker.mp (h r ▸ LinearMap.mem_range_self (u.app r).hom x)

private theorem liftExactFree {I J : Type} {a : I → Grade n} {b : J → Grade n} {V W : PM n k}
    {d : free k J b ⟶ V} {p : V ⟶ W} (he : ExactAt d p) (f : free k I a ⟶ V) (hf : f ≫ p = 0) :
    ∃ u : free k I a ⟶ free k J b, u ≫ d = f :=
  lift_through_cover (f := d) (N := fun r => LinearMap.ker (p.app r).hom)
    he f (fun r x => LinearMap.mem_ker.mpr (comp_eq_apply hf r x))

private theorem freePairRetract {Y : PM n k} {U V : Type} [Finite U] [Finite V]
    {a : U → Grade n} {b : V → Grade n}
    (i : Y ⟶ free k U a) (j : Y ⟶ free k V b)
    (u : free k U a ⟶ Y) (v : free k V b ⟶ Y) (h : i ≫ u + j ≫ v = 𝟙 Y) : IsProjFin Y := by
  let c := Sum.elim a b
  let x : ∀ w, Y.obj (c w) := Sum.rec
    (fun w => (u.app (a w)).hom (gen U a w)) (fun w => (v.app (b w)).hom (gen V b w))
  let p := freeDesc Y c x
  let l := freeDesc (free k (U ⊕ V) c) a (fun w => gen _ c (.inl w))
  let r := freeDesc (free k (U ⊕ V) c) b (fun w => gen _ c (.inr w))
  have hl : l ≫ p = u := by
    apply free_hom_ext
    intro w
    change (p.app (a w)).hom ((l.app (a w)).hom (gen U a w)) = _
    erw [show (l.app (a w)).hom (gen U a w) = gen (U ⊕ V) c (.inl w) from
      freeDesc_gen _ a (fun w => gen _ c (.inl w)) w]
    exact freeDesc_gen Y c x (.inl w)
  have hr : r ≫ p = v := by
    apply free_hom_ext
    intro w
    change (p.app (b w)).hom ((r.app (b w)).hom (gen V b w)) = _
    erw [show (r.app (b w)).hom (gen V b w) = gen (U ⊕ V) c (.inr w) from
      freeDesc_gen _ b (fun w => gen _ c (.inr w)) w]
    exact freeDesc_gen Y c x (.inr w)
  have hp : (i ≫ l + j ≫ r) ≫ p = 𝟙 Y := by
    rw [Preadditive.add_comp, Category.assoc, Category.assoc, hl, hr, h]
  obtain ⟨L, a', q, hq⟩ := exists_isMinCover (fun _ => ⊤) p (fun s =>
    LinearMap.range_eq_top.mpr (fun y => ⟨((i ≫ l + j ≫ r).app s).hom y, comp_eq_apply hp s y⟩))
  have := hq.1
  have hsur : IsSurj q := fun s => LinearMap.range_eq_top.mp (hq.2.1 s)
  obtain ⟨u', hu'⟩ := lemma2_4 q hsur a u
  obtain ⟨v', hv'⟩ := lemma2_4 q hsur b v
  let s := i ≫ u' + j ≫ v'
  have hs : s ≫ q = 𝟙 Y := by
    rw [show s = i ≫ u' + j ≫ v' from rfl, Preadditive.add_comp, Category.assoc,
      Category.assoc, hu', hv', h]
  have : IsIso (q ≫ s) := isIso_of_comp_eq hq _ (by simp [hs])
  have hq' : q ≫ s = 𝟙 _ := (cancel_epi (q ≫ s)).mp (by
    rw [Category.comp_id, Category.assoc, ← Category.assoc s, hs, Category.id_comp])
  obtain ⟨m, d, ⟨e⟩⟩ := isProjFin_free (k := k) a'
  exact ⟨m, d, ⟨(⟨s, q, hs, hq'⟩ : Y ≅ free k L a') ≪≫ e⟩⟩

private theorem kernelFreeSmall (hn : n ≤ 2) {I J : Type} [Finite I] [Finite J]
    {g : I → Grade n} {h : J → Grade n} (f : free k I g ⟶ free k J h) : IsProjFin (kernel f) := by
  let q := cokernel.π f
  obtain ⟨C, _, hC⟩ := minimalResolution_exists (cokernelPresented f)
  have hs : IsSurj C.ε := (hC.1 0).2.1
  have he₀ := finiteResolution_exactAugmentation C hC
  have he₁ := finiteResolution_exactDifferential C hC 0
  have he₂ := finiteResolution_exactDifferential C hC 1
  have := (hC.1 2).1 2 le_rfl
  obtain ⟨a₀, ha₀⟩ := lemma2_4 C.ε hs h q
  obtain ⟨b₀, hb₀⟩ := lemma2_4 q (cokernelExact f).1 (C.g 0) C.ε
  obtain ⟨a₁, ha₁⟩ := liftExactFree he₀ (f ≫ a₀) (by
    rw [Category.assoc, ha₀]; exact cokernel.condition f)
  obtain ⟨b₁, hb₁⟩ := liftExactFree (cokernelExact f).2 (C.d 0 ≫ b₀) (by
    rw [Category.assoc, hb₀]; exact exactCompZero he₀)
  obtain ⟨s, hs'⟩ := liftExactFree (cokernelExact f).2 (𝟙 _ - a₀ ≫ b₀) (by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hb₀, ha₀, sub_self])
  let w := 𝟙 (free k I g) - a₁ ≫ b₁ - f ≫ s
  have hw : w ≫ f = 0 := by
    dsimp only [w]
    rw [Preadditive.sub_comp, Preadditive.sub_comp, Category.id_comp, Category.assoc, hb₁,
      ← Category.assoc a₁, ha₁, Category.assoc, Category.assoc, hs', Preadditive.comp_sub,
      Category.comp_id]
    abel
  let v := kernel.lift f w hw
  have hvanish : C.d 2 = 0 := (finiteResolution_terminal C hC 3 (by omega)).eq_of_src _ _
  have hinj : IsInj (C.d 1) := by
    intro r
    apply LinearMap.ker_eq_bot.mp
    rw [← he₂ r, hvanish]
    exact LinearMap.range_zero
  let j := kernel.lift (C.d 0) (C.d 1) (exactCompZero he₁)
  have hj : j ≫ kernel.ι (C.d 0) = C.d 1 := kernel.lift_ι _ _ _
  have : IsIso j := by
    apply (NatTrans.isIso_iff_isIso_app j).mpr
    intro r
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    constructor
    · intro x y hxy
      apply hinj r
      rw [← comp_eq_apply hj r x, ← comp_eq_apply hj r y, hxy]
    · intro x
      have hx : ((kernel.ι (C.d 0)).app r).hom x ∈ LinearMap.ker ((C.d 0).app r).hom :=
        LinearMap.mem_ker.mpr (comp_eq_apply (kernel.condition (C.d 0)) r x)
      rw [← he₁ r] at hx
      obtain ⟨y, hy⟩ := hx
      exact ⟨y, (kernelExact (C.d 0)).1 r ((comp_eq_apply hj r y).trans hy)⟩
  let i := kernel.ι f
  let r := kernel.lift (C.d 0) (i ≫ a₁) (by
    rw [Category.assoc, ha₁, ← Category.assoc, kernel.condition, zero_comp]) ≫ inv j
  have hr : r ≫ C.d 1 = i ≫ a₁ := by
    rw [← hj, Category.assoc, ← Category.assoc (inv j), IsIso.inv_hom_id, Category.id_comp,
      kernel.lift_ι]
  let u := kernel.lift f (C.d 1 ≫ b₁) (by
    rw [Category.assoc, hb₁, ← Category.assoc, exactCompZero he₁, zero_comp])
  have hu : u ≫ i = C.d 1 ≫ b₁ := kernel.lift_ι _ _ _
  have hv : v ≫ i = w := kernel.lift_ι _ _ _
  apply freePairRetract r i u v
  apply (cancel_mono i).mp
  rw [Preadditive.add_comp, Category.assoc r u i, Category.assoc i v i, hu, hv,
    ← Category.assoc r, hr, Category.assoc, Category.id_comp]
  dsimp only [w]
  rw [Preadditive.comp_sub, Preadditive.comp_sub, Category.comp_id, ← Category.assoc i f,
    kernel.condition, zero_comp, sub_zero]
  abel

/-- Section 6.3, p. 16. A kernel between finite free bipersistence modules is finite free.
Source: arXiv:2106.13589, Lemma 5.3. Results used: a common splitting of the two coordinate
filtrations on the kernel of the coefficient map. -/
theorem kernel_free_two {I J : Type} [Finite I] [Finite J] {g : I → Grade 2} {h : J → Grade 2}
    (f : free k I g ⟶ free k J h) : IsProjFin (kernel f) :=
  kernelFreeSmall le_rfl f

/-- Section 6.3, pp. 15–16. Source: arXiv:2106.13589, Proposition 2.25.
A kernel basis regrades to a basis of the kernel of the regraded map. -/
theorem regrade_kernel_basis {I J K : Type} [Fintype K]
    {g : I → Grade n} {h : J → Grade n} {b : K → Grade n}
    (f : free k I g ⟶ free k J h) (e : kernel f ≅ free k K b) (X : GridFunction n) :
    Nonempty (kernel (X.regradeMap f) ≅ free k K (X.apply ∘ b)) := by
  let F := (Functor.whiskeringLeft (Grade n) (Grade n) (ModuleCat k)).obj
    X.pullback.monotone.functor
  obtain ⟨u, _⟩ := freeRegrade (k := k) X b
  exact ⟨(PreservesKernel.iso F f).symm ≪≫ F.mapIso e ≪≫ u.symm⟩

private theorem coordinateMultiplicity {I J K : Type} [Fintype I] [Fintype K]
    {g : I → Grade n} {h : J → Grade n} {b : K → Grade n}
    (f : free k I g ⟶ free k J h) (e : kernel f ≅ free k K b) (c : Fin n) (t : ℝ) :
    Fintype.card {j // b j c = t} ≤ Fintype.card {i // g i c = t} := by
  classical
  have upper (d : Fin n) : ∃ u : ℝ, (∀ i, g i d ≤ u) ∧ ∀ j, b j d ≤ u := by
    obtain ⟨u, hu⟩ := ((Set.finite_range (fun i => g i d)).union
      (Set.finite_range (fun j => b j d))).bddAbove
    exact ⟨u, fun i => hu (Or.inl (Set.mem_range_self i)),
      fun j => hu (Or.inr (Set.mem_range_self j))⟩
  choose U hG hB using upper
  let s := insert (t - 1)
    ((Finset.univ.image (fun i => g i c) ∪ Finset.univ.image (fun j => b j c)).filter (· < t))
  have hs : s.Nonempty := ⟨t - 1, Finset.mem_insert_self _ _⟩
  let a := s.max' hs
  have hat : a < t := by
    have hm := Finset.max'_mem s hs
    rcases Finset.mem_insert.mp hm with hh | hh
    · change a = t - 1 at hh
      linarith
    · exact (Finset.mem_filter.mp hh).2
  have hg (i : I) (hi : g i c < t) : g i c ≤ a :=
    Finset.le_max' s _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hi⟩))
  let p : Grade n := fun d => if d = c then t else U d
  let q : Grade n := fun d => if d = c then a else U d
  have hp : p c = t := by simp [p]
  have hq : q c = a := by simp [q]
  have hqp : q ≤ p := by
    intro d
    by_cases hd : d = c <;> simp [p, q, hd, hat.le]
  let S := Finsupp.supported k k {j | b j c = t}
  have hS : S ≤ Finsupp.supported k k {j | b j ≤ p} := by
    apply Finsupp.supported_mono
    intro j hj d
    by_cases hd : d = c
    · subst d
      exact (show b j c = t from hj).le.trans hp.ge
    · simpa [p, hd] using hB d j
  let inc : S →ₗ[k] (free k K b).obj p := Submodule.inclusion hS
  let u := e.inv ≫ kernel.ι f
  let proj : (I →₀ k) →ₗ[k] ({i // g i c = t} → k) :=
    LinearMap.pi fun i : {i // g i c = t} => Finsupp.lapply i.val
  let L : S →ₗ[k] ({i // g i c = t} → k) :=
    proj.comp ((Finsupp.supported k k {i | g i ≤ p}).subtype.comp ((u.app p).hom.comp inc))
  have hu (r : Grade n) : Function.Injective (u.app r).hom :=
    ((kernelExact f).1 r).comp (e.app r).symm.toLinearEquiv.injective
  have hzeroL (x : S) (hx : L x = 0) : x = 0 := by
    let y := (u.app p).hom (inc x)
    have hyS : y.val ∈ Finsupp.supported k k {i | g i ≤ q} := by
      intro i hi d
      by_cases hd : d = c
      · subst d
        rw [hq]
        have hle : g i c ≤ t := (y.property hi c).trans hp.le
        apply hg i (lt_of_le_of_ne hle ?_)
        intro heq
        have hz : y.val i = 0 := congrFun hx ⟨i, heq⟩
        exact (Finsupp.mem_support_iff.mp hi) hz
      · simpa [q, hd] using hG d i
    let yq : (free k I g).obj q := ⟨y.val, hyS⟩
    have hmap : ((free k I g).map (homOfLE hqp)).hom yq = y := Subtype.ext rfl
    have hzero : (f.app q).hom yq = 0 := by
      have hin : Function.Injective ((free k J h).map (homOfLE hqp)).hom := by
        intro x z hh
        apply Subtype.ext
        simpa only [free_map_val] using congrArg (fun a : (free k J h).obj p => a.val) hh
      apply hin
      rw [← naturality_apply, hmap, map_zero]
      exact comp_eq_apply (show u ≫ f = 0 by simp [u]) p (inc x)
    have hyq : yq ∈ LinearMap.range ((kernel.ι f).app q).hom := by
      rw [(kernelExact f).2 q]
      exact hzero
    obtain ⟨w, hw⟩ := hyq
    let z := ((e.app q).toLinearEquiv) w
    have hz : (u.app q).hom z = yq := by
      change ((kernel.ι f).app q).hom ((e.app q).toLinearEquiv.symm z) = yq
      rw [show z = (e.app q).toLinearEquiv w from rfl, LinearEquiv.symm_apply_apply, hw]
    have hz' : ((free k K b).map (homOfLE hqp)).hom z = inc x := by
      apply hu p
      rw [naturality_apply, hz, hmap]
    have hxz : z.val = x.val := congrArg Subtype.val hz'
    apply Subtype.ext
    ext j
    by_cases ht : b j c = t
    · rw [← hxz]
      change z.val j = 0
      by_contra hj
      have hle : b j c ≤ a := (z.property (Finsupp.mem_support_iff.mpr hj) c).trans hq.le
      exact (not_le_of_gt hat) (ht ▸ hle)
    · change x.val j = 0
      by_contra hj
      exact ht (x.property (Finsupp.mem_support_iff.mpr hj))
  have hL : Function.Injective L := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hzeroL
    rw [map_sub, hxy, sub_self]
  have hd := LinearMap.finrank_le_finrank_of_injective hL
  change Module.finrank k (Finsupp.supported k k {j | b j c = t}) ≤
    Module.finrank k ({i // g i c = t} → k) at hd
  rw [(Finsupp.supportedEquivFinsupp (M := k) (R := k) {j | b j c = t}).finrank_eq,
    Module.finrank_finsupp_self, Module.finrank_pi_fintype, Module.finrank_self] at hd
  change Fintype.card {j // b j c = t} ≤ ∑ i : {i // g i c = t}, (1 : ℕ) at hd
  simpa using hd

private theorem weightedFiberLe {I K : Type} [Fintype I] [Fintype K]
    (u : I → ℝ) (v : K → ℝ) (w : ℝ → ℝ≥0)
    (h : ∀ t, Fintype.card {j // v j = t} ≤ Fintype.card {i // u i = t}) :
    (∑ j, w (v j)) ≤ ∑ i, w (u i) := by
  classical
  let R := Finset.univ.image u ∪ Finset.univ.image v
  have hg (i : I) : u i ∈ R := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hb (j : K) : v j ∈ R := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  rw [← Finset.sum_fiberwise_of_maps_to (fun j _ => hb j),
    ← Finset.sum_fiberwise_of_maps_to (fun i _ => hg i)]
  apply Finset.sum_le_sum
  intro t _
  have hU : (∑ i ∈ Finset.univ.filter (fun i => u i = t), w (u i)) =
      Fintype.card {i // u i = t} • w t := by
    rw [Fintype.card_subtype, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun i hi => congrArg w (Finset.mem_filter.mp hi).2
  have hV : (∑ j ∈ Finset.univ.filter (fun j => v j = t), w (v j)) =
      Fintype.card {j // v j = t} • w t := by
    rw [Fintype.card_subtype, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun j hj => congrArg w (Finset.mem_filter.mp hj).2
  rw [hU, hV]
  gcongr
  exact h t

private theorem coordinateDisplacement {I K : Type} [Fintype I] [Fintype K]
    {g : I → Grade n} {b : K → Grade n} (X : GridFunction n)
    (h : ∀ c t, Fintype.card {j // b j c = t} ≤ Fintype.card {i // g i c = t}) :
    X.displacement b ≤ X.displacement g := by
  unfold GridFunction.displacement l1
  calc
    (∑ j, ∑ c, nndist (b j c) (X.apply (b j) c)) =
        ∑ c, ∑ j, nndist (b j c) (X.apply (b j) c) := Finset.sum_comm
    _ ≤ ∑ c, ∑ i, nndist (g i c) (X.apply (g i) c) := Finset.sum_le_sum fun c _ =>
      weightedFiberLe (fun i => g i c) (fun j => b j c) (fun t => nndist t (X.coord c t)) (h c)
    _ = ∑ i, ∑ c, nndist (g i c) (X.apply (g i) c) := Finset.sum_comm

/-- Lemma 6.10, pp. 15–16. Regrading the kernel basis costs at most regrading the domain
basis. Source: arXiv:2106.13589, Lemma 5.9(ii). Results used: comparison of the dimension jumps
in each coordinate filtration. -/
theorem lemma6_10 {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {g : I → Grade 2} {h : J → Grade 2} {b : K → Grade 2}
    (f : free k I g ⟶ free k J h) (e : kernel f ≅ free k K b) (X : GridFunction 2) :
    X.displacement b ≤ X.displacement g :=
  coordinateDisplacement X (coordinateMultiplicity f e)

private theorem presentationFinitelyPresented {rows cols : ℕ} {f : Labels n rows cols}
    {A : Matrix (Fin rows) (Fin cols) k} {M : PM n k} (h : f.Presents A M) :
    FinitelyPresented M := by
  obtain ⟨H, π, hs, he⟩ := h
  exact ⟨⟨rows, cols, f.row, f.col, f.relation A H, π, hs, he⟩⟩

private theorem barcodeHilbertAdd (A B : Barcode n) (r : Grade n) :
    barcodeHilbert (A + B) r = barcodeHilbert A r + barcodeHilbert B r := by
  simp [barcodeHilbert, Multiset.filter_add]

private theorem barcodeHilbertFree {I : Type} [Fintype I] (a : I → Grade n) (r : Grade n) :
    barcodeHilbert (barcode a) r = hilbert (free k I a) r := by
  change ((Multiset.filter (fun s => s ≤ r) (Finset.univ.val.map a)).card : ℤ) =
    (Module.finrank k (Finsupp.supported k k {i | a i ≤ r}) : ℤ)
  rw [Multiset.filter_map, Multiset.card_map,
    (Finsupp.supportedEquivFinsupp (M := k) (R := k) {i | a i ≤ r}).finrank_eq,
    Module.finrank_finsupp_self, Fintype.card_subtype]
  rfl

private theorem presentationHilbert {rows cols : ℕ} {f : Labels n rows cols}
    {A : Matrix (Fin rows) (Fin cols) k} (H : f.Homogeneous A) {M : PM n k}
    {π : free k (Fin rows) f.row ⟶ M} (hs : IsSurj π) (he : ExactAt (f.relation A H) π)
    {I : Type} [Fintype I] {b : I → Grade n}
    (e : kernel (f.relation A H) ≅ free k I b) :
    signedHilbert ⟨barcode f.row + barcode b, barcode f.col⟩ = hilbert M := by
  funext r
  let d := f.relation A H
  have hC : Module.Finite k ((free k (Fin cols) f.col).obj r) := by
    change Module.Finite k (Finsupp.supported k k {i | f.col i ≤ r})
    infer_instance
  have hR : Module.Finite k ((free k (Fin rows) f.row).obj r) := by
    change Module.Finite k (Finsupp.supported k k {i | f.row i ≤ r})
    infer_instance
  have hc := (d.app r).hom.finrank_range_add_finrank_ker
  have hr := (π.app r).hom.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (hs r), finrank_top, ← he r] at hr
  have hk : Module.finrank k (LinearMap.ker (d.app r).hom) =
      Module.finrank k ((free k I b).obj r) := by
    rw [← (kernelExact d).2 r,
      LinearMap.finrank_range_of_inj ((kernelExact d).1 r)]
    exact (e.app r).toLinearEquiv.finrank_eq
  change barcodeHilbert (barcode f.row + barcode b) r - barcodeHilbert (barcode f.col) r = hilbert M r
  rw [barcodeHilbertAdd, barcodeHilbertFree (k := k), barcodeHilbertFree (k := k),
    barcodeHilbertFree (k := k)]
  unfold hilbert
  rw [hk] at hc
  dsimp only [d] at hc
  omega

private theorem barcodeMap {I : Type} [Fintype I] (a : I → Grade n) (X : GridFunction n) :
    barcode (X.apply ∘ a) = (barcode a).map X.apply := by
  simp [barcode, Multiset.map_map]

private theorem regradedHilbertData {rows cols : ℕ} (hn : n ≤ 2) (f : Labels n rows cols)
    (A : Matrix (Fin rows) (Fin cols) k) {M N : PM n k} (X : GridFunction n)
    (hM : f.Presents A M) (hN : (X.mapLabels f).Presents A N) :
    ∃ (m : ℕ) (b : Fin m → Grade n),
      (∀ c t, Fintype.card {j // b j c = t} ≤ Fintype.card {i // f.col i c = t}) ∧
      signedHilbert ⟨barcode f.row + barcode b, barcode f.col⟩ = hilbert M ∧
      signedHilbert ⟨(barcode f.row).map X.apply + (barcode b).map X.apply,
        (barcode f.col).map X.apply⟩ = hilbert N := by
  obtain ⟨H, π, hπ, hπe⟩ := hM
  obtain ⟨H', q, hq, hqe⟩ := hN
  obtain ⟨m, b, ⟨e⟩⟩ := kernelFreeSmall hn (f.relation A H)
  obtain ⟨e'⟩ := regrade_kernel_basis (f.relation A H) e X
  obtain ⟨r, hr⟩ := freeRegrade (k := k) X f.row
  obtain ⟨c, hc⟩ := freeRegrade (k := k) X f.col
  let d := kernel.mapIso _ _ c r (relationRegrade X f A H H' r c hr hc)
  refine ⟨m, b, coordinateMultiplicity _ e, presentationHilbert H hπ hπe e, ?_⟩
  have hn := presentationHilbert H' hq hqe (d ≪≫ e')
  change signedHilbert ⟨barcode (X.apply ∘ f.row) + barcode (X.apply ∘ b),
    barcode (X.apply ∘ f.col)⟩ = hilbert N at hn
  simpa only [barcodeMap] using hn

private theorem compatibleMap {rows cols : ℕ} {f g : Labels n rows cols} (hfg : Compatible f.all g.all) :
    ∃ X : GridFunction n, X.mapLabels f = g := by
  obtain ⟨X, hX⟩ := lemma6_9 hfg
  refine ⟨X, ?_⟩
  cases f
  cases g
  simp only [GridFunction.mapLabels, Labels.mk.injEq]
  exact ⟨funext fun i => hX (.inl i), funext fun j => hX (.inr j)⟩

private theorem replaceHilbert {M N : PM n k} (hM : FinitelyPresented M) (hN : FinitelyPresented N)
    {B C : SignedBarcode n} (hB : signedHilbert B = hilbert M) (hC : signedHilbert C = hilbert N) :
    signedWasserstein (hilbertBarcode M) (hilbertBarcode N) = signedWasserstein B C := by
  have hb := (reduced_eq_iff_signedHilbert_eq (hilbertBarcode M) B).mpr
    ((proposition5_2 hM).1.trans hB.symm)
  have hc := (reduced_eq_iff_signedHilbert_eq (hilbertBarcode N) C).mpr
    ((proposition5_2 hN).1.trans hC.symm)
  rw [proposition6_2_reduce (hilbertBarcode M) (hilbertBarcode N), hb, hc, ← proposition6_2_reduce]

private theorem wsAssignment {A B : Barcode n} (e : A.ToType ≃ B.ToType) :
    wasserstein A B ≤ ↑((∑ i, l1 (barcodeGrade i) (barcodeGrade (e i))) : ℝ≥0) := by
  rw [wasserstein, ENNReal.ofNNReal_finsetSum]
  exact iInf_le _ e

private theorem wsMap {T : Type} (S : Multiset T) (u v : T → Grade n) :
    wasserstein (S.map u) (S.map v) ≤ ↑((S.map fun t => l1 (u t) (v t)).sum) := by
  classical
  let e := (S.mapEquiv u).symm.trans (S.mapEquiv v)
  have he := Fintype.sum_equiv (S.mapEquiv u) (fun i : S.ToType => l1 (u i) (v i))
    (fun i => l1 (barcodeGrade i) (barcodeGrade (e i))) (fun i => by
      simp [e, barcodeGrade, Multiset.mapEquiv_apply])
  have hsum : (∑ i : S.ToType, l1 (u i) (v i)) = (S.map fun t => l1 (u t) (v t)).sum :=
    congrArg Multiset.sum (Multiset.map_univ S (fun t => l1 (u t) (v t)))
  exact (wsAssignment e).trans_eq (congrArg (fun a : ℝ≥0 => (a : ℝ≥0∞)) (he.symm.trans hsum))

private theorem wsSumEquiv (A B : Barcode n) :
    ∃ e : A.ToType ⊕ B.ToType ≃ (A + B).ToType,
      ∀ i, barcodeGrade (e i) = Sum.elim barcodeGrade barcodeGrade i := by
  let e : A.ToType ⊕ B.ToType ≃ (A + B).ToType :=
    (Equiv.sigmaSumDistrib (fun x => Fin (A.count x)) (fun x => Fin (B.count x))).symm.trans
      (Equiv.sigmaCongrRight fun x => finSumFinEquiv.trans (finCongr (Multiset.count_add x A B).symm))
  refine ⟨e, ?_⟩
  rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl

private theorem wsAdd (A B C D : Barcode n) (hAB : A.card = B.card) (hCD : C.card = D.card) :
    wasserstein (A + C) (B + D) ≤ wasserstein A B + wasserstein C D := by
  obtain ⟨e, he⟩ := wasserstein_eq_assignment A B hAB
  obtain ⟨f, hf⟩ := wasserstein_eq_assignment C D hCD
  obtain ⟨u, hu⟩ := wsSumEquiv A C
  obtain ⟨v, hv⟩ := wsSumEquiv B D
  let p := (u.symm.trans (Equiv.sumCongr e f)).trans v
  let cost : A.ToType ⊕ C.ToType → ℝ≥0 := Sum.elim
    (fun i => l1 (barcodeGrade i) (barcodeGrade (e i)))
    (fun i => l1 (barcodeGrade i) (barcodeGrade (f i)))
  have hsum := Fintype.sum_equiv u cost (fun i => l1 (barcodeGrade i) (barcodeGrade (p i)))
    (by rintro (i | i) <;> simp [cost, p, hu, hv])
  simp only [he, hf, ← ENNReal.ofNNReal_finsetSum, ← ENNReal.coe_add]
  refine (wsAssignment p).trans_eq (congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) ?_)
  exact hsum.symm.trans (Fintype.sum_sum_type cost)

private theorem wsRegrade (S : Barcode n) (X : GridFunction n) :
    wasserstein S (S.map X.apply) ≤ ↑((S.map fun t => l1 t (X.apply t)).sum) := by
  simpa using wsMap S id X.apply

private theorem wsRegradeReverse (S : Barcode n) (X : GridFunction n) :
    wasserstein (S.map X.apply) S ≤ ↑((S.map fun t => l1 t (X.apply t)).sum) := by
  simpa [l1, nndist_comm] using wsMap S X.apply id

private theorem barcodeDisplacement {I : Type} [Fintype I] (a : I → Grade n) (X : GridFunction n) :
    ((barcode a).map fun t => l1 t (X.apply t)).sum = X.displacement a := by
  simp only [barcode, Multiset.map_map, GridFunction.displacement]
  rfl

set_option maxHeartbeats 1000000 in
private theorem imageFreeOne {I J : Type} [Finite I] [Finite J]
    {a : I → Grade 1} {b : J → Grade 1} (f : free k I a ⟶ free k J b) :
    IsProjFin (kernel (cokernel.π f)) := by
  let q := cokernel.π f
  obtain ⟨C, _, hC⟩ := minimalResolution_exists (cokernelPresented f)
  have hs : IsSurj C.ε := (hC.1 0).2.1
  have he₀ := finiteResolution_exactAugmentation C hC
  have he₁ := finiteResolution_exactDifferential C hC 0
  have := (hC.1 1).1 1 le_rfl
  obtain ⟨a₀, ha₀⟩ := lemma2_4 C.ε hs b q
  obtain ⟨b₀, hb₀⟩ := lemma2_4 q (cokernelExact f).1 (C.g 0) C.ε
  obtain ⟨s, hs'⟩ := liftExactFree (cokernelExact f).2 (𝟙 _ - a₀ ≫ b₀) (by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hb₀, ha₀, sub_self])
  have hvanish : C.d 1 = 0 := (finiteResolution_terminal C hC 2 (by omega)).eq_of_src _ _
  have hinj : IsInj (C.d 0) := by
    intro r
    apply LinearMap.ker_eq_bot.mp
    rw [← he₁ r, hvanish]
    exact LinearMap.range_zero
  let j := kernel.lift C.ε (C.d 0) (exactCompZero he₀)
  have hj : j ≫ kernel.ι C.ε = C.d 0 := kernel.lift_ι _ _ _
  have : IsIso j := by
    apply (NatTrans.isIso_iff_isIso_app j).mpr
    intro r
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    constructor
    · intro x y hxy
      apply hinj r
      rw [← comp_eq_apply hj r x, ← comp_eq_apply hj r y, hxy]
    · intro x
      have hx : ((kernel.ι C.ε).app r).hom x ∈ LinearMap.ker (C.ε.app r).hom :=
        LinearMap.mem_ker.mpr (comp_eq_apply (kernel.condition C.ε) r x)
      rw [← he₀ r] at hx
      obtain ⟨y, hy⟩ := hx
      exact ⟨y, (kernelExact C.ε).1 r ((comp_eq_apply hj r y).trans hy)⟩
  let i := kernel.ι q
  let r := kernel.lift C.ε (i ≫ a₀) (by
    rw [Category.assoc, ha₀, kernel.condition]) ≫ inv j
  have hr : r ≫ C.d 0 = i ≫ a₀ := by
    rw [← hj, Category.assoc, ← Category.assoc (inv j), IsIso.inv_hom_id, Category.id_comp,
      kernel.lift_ι]
  let u := kernel.lift q (C.d 0 ≫ b₀) (by
    rw [Category.assoc, hb₀, exactCompZero he₀])
  let v := kernel.lift q f (cokernel.condition f)
  have hu : u ≫ i = C.d 0 ≫ b₀ := kernel.lift_ι _ _ _
  have hv : v ≫ i = f := kernel.lift_ι _ _ _
  apply freePairRetract r (i ≫ s) u v
  apply (cancel_mono i).mp
  simp only [Preadditive.add_comp, Category.assoc, hu, hv, Category.id_comp]
  rw [← Category.assoc r, hr, Category.assoc, ← Preadditive.comp_add, hs']
  simp

private theorem labelsPresentOfExact {r c : ℕ} {M : PM n k} (p : Labels n r c)
    (f : free k (Fin c) p.col ⟶ free k (Fin r) p.row)
    (q : free k (Fin r) p.row ⟶ M) (w : f ≫ q = 0)
    (he : (ShortComplex.mk f q w).Exact) [Epi q] :
    ∃ A : Matrix (Fin r) (Fin c) k, p.Presents A M := by
  let A : Matrix (Fin r) (Fin c) k := fun i j =>
    (((f.app (p.col j)).hom (gen _ p.col j)).val i)
  have hA : p.Homogeneous A := by
    intro i j h
    exact ((f.app (p.col j)).hom (gen _ p.col j)).property (Finsupp.mem_support_iff.mpr h)
  have hf : p.relation A hA = f := by
    apply free_hom_ext
    intro j
    apply Subtype.ext
    ext i
    have h := freeDesc_gen (free k (Fin r) p.row) p.col
      (fun j => ⟨Finsupp.equivFunOnFinite.symm (fun i => A i j),
        freeMap_mem p.row p.col _ (p.column_supported A hA) j⟩) j
    change (((freeDesc (free k (Fin r) p.row) p.col (fun j =>
      ⟨Finsupp.equivFunOnFinite.symm (fun i => A i j),
        freeMap_mem p.row p.col _ (p.column_supported A hA) j⟩)).app
          (p.col j)).hom (gen _ p.col j)).val i = _
    rw [h]
    exact Finsupp.equivFunOnFinite_symm_apply_apply _ _
  refine ⟨A, hA, q, ?_, ?_⟩
  · intro s
    exact (ModuleCat.epi_iff_surjective _).mp ((NatTrans.epi_iff_epi_app _).mp inferInstance s)
  · rw [hf]
    intro s
    exact (he.map ((evaluation (Grade n) (ModuleCat k)).obj s)).moduleCat_range_eq_ker

private theorem labelsPresentHomology (D : ChainComplex (PM n k) ℕ) (i : ℕ) {r c : ℕ}
    (p : Labels n r c) (a : free k (Fin r) p.row ≅ D.cycles i)
    (b : free k (Fin c) p.col ⟶ D.cycles i)
    (u : D.X (i + 1) ⟶ free k (Fin c) p.col) [Epi u]
    (w : u ≫ b = D.toCycles (i + 1) i) :
    ∃ A : Matrix (Fin r) (Fin c) k, p.Presents A (D.homology i) := by
  let q := D.homologyπ i
  have hb : b ≫ q = 0 := by
    apply (cancel_epi u).mp
    rw [← Category.assoc, w, D.toCycles_comp_homologyπ, comp_zero]
  have hw : (b ≫ a.inv) ≫ (a.hom ≫ q) = 0 := by simp [hb]
  let S := ShortComplex.mk (b ≫ a.inv) (a.hom ≫ q) hw
  let T := ShortComplex.mk (D.toCycles (i + 1) i) q (D.toCycles_comp_homologyπ (i + 1) i)
  have hT : T.Exact := by
    apply T.exact_of_g_is_cokernel
    exact D.homologyIsCokernel (i := i + 1) (j := i) (ChainComplex.prev ℕ i)
  let z : T ⟶ S :=
    { τ₁ := u, τ₂ := a.inv, τ₃ := 𝟙 _, comm₁₂ := by simp [S, T, ← w],
      comm₂₃ := by simp [S, T] }
  have : Epi z.τ₁ := ‹Epi u›
  have : IsIso z.τ₂ := inferInstanceAs (IsIso a.inv)
  have : Mono z.τ₃ := inferInstanceAs (Mono (𝟙 (D.homology i)))
  have hS := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono z).mp hT
  exact labelsPresentOfExact p _ _ hw hS

private def cyclesIsoFreeKernel (D : ChainComplex (PM n k) ℕ) (i : ℕ) {r c : ℕ}
    {a : Fin r → Grade n} {b : Fin c → Grade n}
    (e : free k (Fin r) a ≅ D.X i)
    (f : free k (Fin c) b ≅ D.X ((ComplexShape.down ℕ).next i)) :
    D.cycles i ≅ kernel (e.hom ≫ D.d i ((ComplexShape.down ℕ).next i) ≫ f.inv) :=
  (IsLimit.conePointUniqueUpToIso (D.cyclesIsKernel i _ rfl) (limit.isLimit _)) ≪≫
    kernel.mapIso _ _ e.symm f.symm (by simp)

private theorem chainPresentationTwo (D : ChainComplex (PM 2 k) ℕ) (N : ℕ → ℕ)
    (g : ∀ i, Fin (N i) → Grade 2) (e : ∀ i, free k (Fin (N i)) (g i) ≅ D.X i)
    (G : GridFunction 2) (i : ℕ) :
    ∃ (r c : ℕ) (A : Matrix (Fin r) (Fin c) k) (p : Labels 2 r c),
      p.Presents A (D.homology i) ∧ p.cost (G.mapLabels p) ≤
        G.displacement (g i) + G.displacement (g (i + 1)) := by
  let j := (ComplexShape.down ℕ).next i
  let f := (e i).hom ≫ D.d i j ≫ (e j).inv
  obtain ⟨m, a, ⟨d⟩⟩ := kernel_free_two f
  let Z := cyclesIsoFreeKernel D i (e i) (e j) ≪≫ d
  let p : Labels 2 m (N (i + 1)) := ⟨a, g (i + 1)⟩
  obtain ⟨A, hA⟩ := labelsPresentHomology D i p Z.symm
    ((e (i + 1)).hom ≫ D.toCycles (i + 1) i) (e (i + 1)).inv (by simp)
  exact ⟨_, _, A, p, hA, add_le_add_left (lemma6_10 f d G) _⟩

private def toCokernelKernel {U V : PM n k} (f : U ⟶ V) : U ⟶ kernel (cokernel.π f) :=
  kernel.lift (cokernel.π f) f (cokernel.condition f)

private theorem toCokernelKernel_epi {U V : PM n k} (f : U ⟶ V) : Epi (toCokernelKernel f) := by
  apply (NatTrans.epi_iff_epi_app _).mpr
  intro s
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro y
  let j := kernel.ι (cokernel.π f)
  have hy : (j.app s).hom y ∈ LinearMap.ker ((cokernel.π f).app s).hom :=
    comp_eq_apply (kernel.condition (cokernel.π f)) s y
  rw [← (cokernelExact f).2 s] at hy
  obtain ⟨x, hx⟩ := hy
  exact ⟨x, (kernelExact (cokernel.π f)).1 s
    ((comp_eq_apply (kernel.lift_ι _ _ _) s x).trans hx)⟩

private theorem displacementKernelPlusImage {r c m l : ℕ}
    {g : Fin r → Grade 1} {h : Fin c → Grade 1}
    {a : Fin m → Grade 1} {b : Fin l → Grade 1}
    (f : free k (Fin r) g ⟶ free k (Fin c) h)
    (e : kernel f ≅ free k (Fin m) a)
    (d : kernel (cokernel.π f) ≅ free k (Fin l) b) (G : GridFunction 1) :
    G.displacement a + G.displacement b = G.displacement g := by
  have he : barcode a + barcode b = barcode g := by
    apply lemma5_1
    funext s
    rw [barcodeHilbertAdd, barcodeHilbertFree (k := k), barcodeHilbertFree (k := k),
      barcodeHilbertFree (k := k)]
    have hF : Module.Finite k ((free k (Fin r) g).obj s) := by
      change Module.Finite k (Finsupp.supported k k {i | g i ≤ s})
      infer_instance
    have hker : Module.finrank k (LinearMap.ker (f.app s).hom) =
        Module.finrank k ((free k (Fin m) a).obj s) := by
      rw [← (kernelExact f).2 s, LinearMap.finrank_range_of_inj ((kernelExact f).1 s)]
      exact (e.app s).toLinearEquiv.finrank_eq
    have him : Module.finrank k (LinearMap.range (f.app s).hom) =
        Module.finrank k ((free k (Fin l) b).obj s) := by
      rw [(cokernelExact f).2 s, ← (kernelExact (cokernel.π f)).2 s,
        LinearMap.finrank_range_of_inj ((kernelExact (cokernel.π f)).1 s)]
      exact (d.app s).toLinearEquiv.finrank_eq
    have hr := (f.app s).hom.finrank_range_add_finrank_ker
    rw [hker, him] at hr
    unfold hilbert
    omega
  have hw := congrArg (fun S : Barcode 1 => (S.map fun t => l1 t (G.apply t)).sum) he
  simpa only [Multiset.map_add, Multiset.sum_add, barcodeDisplacement] using hw

private theorem chainPresentCostOne (D : ChainComplex (PM 1 k) ℕ) (N : ℕ → ℕ)
    (g : ∀ i, Fin (N i) → Grade 1) (e : ∀ i, free k (Fin (N i)) (g i) ≅ D.X i)
    (G : GridFunction 1) :
    ∃ a b : ℕ → ℝ≥0∞,
      (∀ i, a i + b i = G.displacement (g i)) ∧
      (∀ i, ∃ (r c : ℕ) (A : Matrix (Fin r) (Fin c) k) (p : Labels 1 r c),
        p.Presents A (D.homology i) ∧ (p.cost (G.mapLabels p) : ℝ≥0∞) ≤ a i + b (i + 1)) := by
  let j (i : ℕ) := (ComplexShape.down ℕ).next i
  let f (i : ℕ) := (e i).hom ≫ D.d i (j i) ≫ (e (j i)).inv
  have hZ (i : ℕ) : IsProjFin (kernel (f i)) := kernelFreeSmall (by decide) (f i)
  have hB (i : ℕ) : IsProjFin (kernel (cokernel.π (f i))) := imageFreeOne (f i)
  choose zr za ze using hZ
  choose br ba be using hB
  let Z (i : ℕ) := Classical.choice (ze i)
  let B (i : ℕ) := Classical.choice (be i)
  refine ⟨fun i => G.displacement (za i), fun i => G.displacement (ba i), ?_, ?_⟩
  · intro i
    rw [← ENNReal.coe_add, displacementKernelPlusImage (f i) (Z i) (B i) G]
  intro i
  have hji : j (i + 1) = i := ChainComplex.next_nat_succ i
  let v := (e (i + 1)).inv ≫ toCokernelKernel (f (i + 1)) ≫ (B (i + 1)).hom
  have : Epi (toCokernelKernel (f (i + 1))) := toCokernelKernel_epi _
  have : Epi v := by dsimp only [v]; infer_instance
  let t := (B (i + 1)).inv ≫ kernel.ι (cokernel.π (f (i + 1))) ≫ (e (j (i + 1))).hom ≫
    eqToHom (congrArg D.X hji)
  have hv : v ≫ t = D.d (i + 1) i := by
    dsimp only [v, t]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, toCokernelKernel, kernel.lift_ι_assoc]
    dsimp only [f]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have hrel : (ComplexShape.down ℕ).Rel (i + 1) (j (i + 1)) := hji.symm ▸
      (show (ComplexShape.down ℕ).Rel (i + 1) i from rfl)
    exact D.d_comp_eqToHom rfl hrel
  have ht : t ≫ D.d i (j i) = 0 := by
    apply (cancel_epi v).mp
    rw [← Category.assoc, hv, D.d_comp_d, comp_zero]
  let u := D.liftCycles t (j i) rfl ht
  have hu : v ≫ u = D.toCycles (i + 1) i := by
    apply (cancel_mono (D.iCycles i)).mp
    simp [u, hv]
  let p : Labels 1 (zr i) (br (i + 1)) := ⟨za i, ba (i + 1)⟩
  obtain ⟨A, hA⟩ := labelsPresentHomology D i p
    (cyclesIsoFreeKernel D i (e i) (e (j i)) ≪≫ Z i).symm u v hu
  refine ⟨_, _, A, p, hA, ?_⟩
  change ((G.displacement (za i) + G.displacement (ba (i + 1)) : ℝ≥0) : ℝ≥0∞) ≤ _
  rw [ENNReal.coe_add]

private theorem sumDegreeShift (a b : ℕ → ℝ≥0∞) :
    (∑' i, (a i + b (i + 1))) ≤ ∑' i, (a i + b i) := by
  rw [tsum_add, tsum_add]
  exact add_le_add_right (tsum_comp_le_tsum_of_injective Nat.succ_injective b) _

private theorem sumDegreeTwice (a : ℕ → ℝ≥0∞) :
    (∑' i, (a i + a (i + 1))) ≤ 2 * ∑' i, a i := by
  rw [two_mul, ← tsum_add]
  exact sumDegreeShift a a

theorem filtered_chain_presentation_cost (D : ChainComplex (PM n k) ℕ) (hn : n = 1 ∨ n = 2)
    (N : ℕ → ℕ) (g : ∀ i, Fin (N i) → Grade n)
    (e : ∀ i, free k (Fin (N i)) (g i) ≅ D.X i) (G : GridFunction n) :
    ∃ w : ℕ → ℝ≥0∞,
      (∀ i, ∃ (r c : ℕ) (A : Matrix (Fin r) (Fin c) k) (p : Labels n r c),
        p.Presents A (D.homology i) ∧ (p.cost (G.mapLabels p) : ℝ≥0∞) ≤ w i) ∧
      (∑' i, w i) ≤ (n : ℝ≥0∞) * ∑' i, (G.displacement (g i) : ℝ≥0∞) := by
  rcases hn with hn | hn
  · subst n
    obtain ⟨a, b, hab, hpres⟩ := chainPresentCostOne D N g e G
    refine ⟨fun i => a i + b (i + 1), hpres, ?_⟩
    simpa only [hab, Nat.cast_one, one_mul] using sumDegreeShift a b
  · subst n
    let a (i : ℕ) : ℝ≥0∞ := G.displacement (g i)
    refine ⟨fun i => a i + a (i + 1), ?_, ?_⟩
    · intro i
      obtain ⟨r, c, A, p, hp, hw⟩ := chainPresentationTwo D N g e G i
      exact ⟨r, c, A, p, hp, by simpa only [a, ← ENNReal.coe_add, ENNReal.coe_le_coe] using hw⟩
    · simpa only [Nat.cast_ofNat] using sumDegreeTwice a

private theorem barcodeCount {I : Type} [Fintype I] (a : I → Grade n) (r : Grade n) :
    (barcode a).count r = Fintype.card {i // a i = r} := by
  rw [barcode, Multiset.count_map, Fintype.card_subtype]
  simp only [Finset.card, Finset.filter_val, eq_comm]

private theorem signedCancel (A B C : Barcode n) :
    signedHilbert ⟨A + C, B + C⟩ = signedHilbert ⟨A, B⟩ := by
  funext r
  change barcodeHilbert (A + C) r - barcodeHilbert (B + C) r =
    barcodeHilbert A r - barcodeHilbert B r
  simp only [barcodeHilbertAdd]
  omega

/-- Section 6.3, p. 16, one-parameter bound for compatible presentations.
Results used: a kernel-adapted basis of the filtration on the relation space and regrading. -/
theorem wasserstein_one_compatible {rows cols : ℕ} (f g : Labels 1 rows cols)
    (A : Matrix (Fin rows) (Fin cols) k) {M N : PM 1 k}
    (hM : f.Presents A M) (hN : g.Presents A N) (hfg : Compatible f.all g.all) :
    signedWasserstein (hilbertBarcode M) (hilbertBarcode N) ≤ (f.cost g : ℝ≥0∞) := by
  obtain ⟨X, rfl⟩ := compatibleMap hfg
  obtain ⟨m, b, hb, h₁, h₂⟩ := regradedHilbertData (by decide) f A X hM hN
  have hle : barcode b ≤ barcode f.col := by
    apply Multiset.le_iff_count.mpr
    intro r
    rw [barcodeCount, barcodeCount]
    have hc (a : Grade 1) : a = r ↔ a 0 = r 0 := by
      refine ⟨fun h => congrFun h 0, fun h => ?_⟩
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      simpa only [hi] using h
    rw [Fintype.card_congr (Equiv.subtypeEquivRight (fun j => hc (b j))),
      Fintype.card_congr (Equiv.subtypeEquivRight (fun j => hc (f.col j)))]
    exact hb 0 (r 0)
  let L := barcode f.col - barcode b
  have hL : L + barcode b = barcode f.col := Multiset.sub_add_cancel hle
  have hL' : L.map X.apply + (barcode b).map X.apply = (barcode f.col).map X.apply := by
    rw [← Multiset.map_add, hL]
  have hm : signedHilbert ⟨barcode f.row, L⟩ = hilbert M := by
    rw [← signedCancel _ _ (barcode b), hL]
    exact h₁
  have hn : signedHilbert ⟨(barcode f.row).map X.apply, L.map X.apply⟩ = hilbert N := by
    rw [← signedCancel _ _ ((barcode b).map X.apply), hL']
    exact h₂
  rw [replaceHilbert (presentationFinitelyPresented hM) (presentationFinitelyPresented hN) hm hn]
  change wasserstein (barcode f.row + L.map X.apply) ((barcode f.row).map X.apply + L) ≤ _
  have hcost : ((L.map fun t => l1 t (X.apply t)).sum : ℝ≥0) ≤ X.displacement f.col := by
    rw [← barcodeDisplacement]
    let w := fun t => l1 t (X.apply t)
    calc
      (L.map w).sum ≤ (L.map w).sum + ((barcode b).map w).sum := le_self_add
      _ = _ := by rw [← Multiset.sum_add, ← Multiset.map_add, hL]
  have hr := (wsRegrade (barcode f.row) X).trans_eq (by rw [barcodeDisplacement])
  have hc := (wsRegradeReverse L X).trans (ENNReal.coe_le_coe.mpr hcost)
  exact (wsAdd _ _ _ _ (by simp) (by simp)).trans (by
    rw [show (f.cost (X.mapLabels f) : ℝ≥0∞) =
      ↑(X.displacement f.row + X.displacement f.col) from rfl, ENNReal.coe_add]
    exact add_le_add hr hc)

/-- Section 6.3, p. 16, two-parameter bound for compatible presentations.
Results used: Lemmas 6.9 and 6.10, and the Hilbert decomposition of the cokernel by its
free row space, column space, and kernel. -/
theorem wasserstein_two_compatible {rows cols : ℕ} (f g : Labels 2 rows cols)
    (A : Matrix (Fin rows) (Fin cols) k) {M N : PM 2 k}
    (hM : f.Presents A M) (hN : g.Presents A N) (hfg : Compatible f.all g.all) :
    signedWasserstein (hilbertBarcode M) (hilbertBarcode N) ≤ 2 * (f.cost g : ℝ≥0∞) := by
  obtain ⟨X, rfl⟩ := compatibleMap hfg
  obtain ⟨m, b, hb, h₁, h₂⟩ := regradedHilbertData le_rfl f A X hM hN
  rw [replaceHilbert (presentationFinitelyPresented hM) (presentationFinitelyPresented hN) h₁ h₂]
  let R := barcode f.row
  let K := barcode b
  let C := barcode f.col
  let y := X.apply
  change wasserstein ((R + K) + C.map y) ((R.map y + K.map y) + C) ≤ _
  have hr : wasserstein R (R.map y) ≤ ↑(X.displacement f.row) := by
    simpa only [barcodeDisplacement] using wsRegrade (barcode f.row) X
  have hk : wasserstein K (K.map y) ≤ ↑(X.displacement b) := by
    simpa only [barcodeDisplacement] using wsRegrade (barcode b) X
  have hc : wasserstein (C.map y) C ≤ ↑(X.displacement f.col) := by
    simpa only [barcodeDisplacement] using wsRegradeReverse (barcode f.col) X
  have hbound : X.displacement b ≤ X.displacement f.col := coordinateDisplacement X hb
  have hadd := wsAdd (R + K) (R.map y + K.map y) (C.map y) C (by simp) (by simp)
  have hpos := wsAdd R (R.map y) K (K.map y) (by simp) (by simp)
  have htotal := hadd.trans (add_le_add (hpos.trans (add_le_add hr hk)) hc)
  apply htotal.trans
  rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_ofNat, ← ENNReal.coe_mul]
  apply ENNReal.coe_le_coe.mpr
  change X.displacement f.row + X.displacement b + X.displacement f.col ≤
    2 * (X.displacement f.row + X.displacement f.col)
  rw [two_mul]
  calc
    _ ≤ (X.displacement f.row + X.displacement f.col) + X.displacement f.col := by gcongr
    _ ≤ _ := by gcongr; exact le_add_self

/-- Theorem 1.5, pp. 5 and 16. In one and two parameters, the signed 1-Wasserstein
stability bound is `n` times the presentation distance. Results used: Proposition 6.2,
Lemma 6.7, and the one- and two-parameter compatible presentation bounds. -/
theorem theorem1_5 (hn : n = 1 ∨ n = 2) {M N : PM n k}
    (hM : FinitelyPresented M) (hN : FinitelyPresented N) :
    signedWasserstein (hilbertBarcode M) (hilbertBarcode N) =
      signedWasserstein (bettiBarcode M) (bettiBarcode N) ∧
    signedWasserstein (hilbertBarcode M) (hilbertBarcode N) ≤ n * presentationDist M N := by
  refine ⟨(proposition6_2_reduce (bettiBarcode M) (bettiBarcode N)).symm, ?_⟩
  rcases hn with rfl | rfl
  · let d (U V : PM 1 k) := signedWasserstein (hilbertBarcode U) (hilbertBarcode V)
    obtain ⟨⟨hr, hs⟩, ht⟩ := proposition6_2_pseudodistance (n := 1)
    have hd : IsExtendedPseudodistance d :=
      ⟨⟨fun U => hr _, fun U V => hs _ _⟩, fun U V W => ht _ _ _⟩
    simpa only [Nat.cast_one, one_mul] using
      lemma6_7 d hd (fun A f g _ _ hf hg hfg => wasserstein_one_compatible f g A hf hg hfg) M N
  · let d (U V : PM 2 k) := signedWasserstein (hilbertBarcode U) (hilbertBarcode V) / 2
    have ht0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have htT : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
    obtain ⟨⟨hr, hs⟩, ht⟩ := proposition6_2_pseudodistance (n := 2)
    have hd : IsExtendedPseudodistance d := by
      refine ⟨⟨fun U => ?_, fun U V => ?_⟩, fun U V W => ?_⟩
      · simp [d, hr]
      · simp only [d, hs (hilbertBarcode U) (hilbertBarcode V)]
      · simp only [d, div_eq_mul_inv, ← add_mul]
        gcongr
        exact ht _ _ _
    have hb : d M N ≤ presentationDist M N := lemma6_7 d hd (by
      intro rows cols A f g U V hf hg hfg
      exact (ENNReal.div_le_iff' ht0 htT).mpr (wasserstein_two_compatible f g A hf hg hfg)) M N
    exact (ENNReal.div_le_iff' ht0 htT).mp hb

end P2112_11901

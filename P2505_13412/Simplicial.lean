import P2505_13412.Betti
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

open CategoryTheory CategoryTheory.Limits P2410_22242 P2208_00300
open scoped Classical BigOperators

noncomputable section

namespace P2505_13412

variable {k : Type} [Field k]

structure FiniteBifiltration where
  vertices : ℕ
  simplices : Finset (Finset (Fin vertices))
  nonempty : ∀ σ ∈ simplices, σ.Nonempty
  face : ∀ {σ τ}, σ ∈ simplices → τ ⊆ σ → τ.Nonempty → τ ∈ simplices
  grade : {σ // σ ∈ simplices} → Grade2
  mono : ∀ {σ τ : {σ // σ ∈ simplices}}, σ.val ⊆ τ.val → grade σ ≤ grade τ

abbrev FiniteBifiltration.Simp (K : FiniteBifiltration) (n : ℕ) :=
  {σ : {σ // σ ∈ K.simplices} // σ.val.card = n + 1}

abbrev FiniteBifiltration.simpGrade (K : FiniteBifiltration) (n : ℕ) (σ : K.Simp n) : Grade2 :=
  K.grade σ.val

def FiniteBifiltration.erase (K : FiniteBifiltration) (n : ℕ) (σ : K.Simp (n + 1))
    (v : {v // v ∈ σ.val.val}) : K.Simp n := by
  have h := Finset.card_erase_of_mem v.property
  rw [σ.property] at h
  have hc : (σ.val.val.erase v.val).card = n + 1 := by omega
  exact ⟨⟨σ.val.val.erase v.val, K.face σ.val.property (Finset.erase_subset _ _) (Finset.card_pos.mp (by omega))⟩, hc⟩

def FiniteBifiltration.chain (K : FiniteBifiltration) (k : Type) [Field k] (n : ℕ) : Rep2 k :=
  free k (K.Simp n) (K.simpGrade n)

def FiniteBifiltration.diff (K : FiniteBifiltration) (k : Type) [Field k] (n : ℕ) :
    K.chain k (n + 1) ⟶ K.chain k n :=
  freeDesc (K.chain k n) (K.simpGrade (n + 1)) fun σ =>
    ∑ v ∈ σ.val.val.attach,
      (-1 : k) ^ (σ.val.val.filter (· < v.val)).card •
        ((K.chain k n).map (homOfLE (K.mono (Finset.erase_subset _ _)))).hom
          (gen (K.Simp n) (K.simpGrade n) (K.erase n σ v))

private theorem erase_sign_swap {m : ℕ} (σ : Finset (Fin m)) {v w : Fin m}
    (hv : v ∈ σ) (hw : w ∈ σ) (hne : v ≠ w) :
    (-1 : k) ^ (σ.filter (· < v)).card * (-1 : k) ^ ((σ.erase v).filter (· < w)).card =
      -((-1 : k) ^ (σ.filter (· < w)).card * (-1 : k) ^ ((σ.erase w).filter (· < v)).card) := by
  have case_lt {x y : Fin m} (hx : x ∈ σ) (h : x < y) :
      (-1 : k) ^ (σ.filter (· < x)).card * (-1 : k) ^ ((σ.erase x).filter (· < y)).card =
        -((-1 : k) ^ (σ.filter (· < y)).card * (-1 : k) ^ ((σ.erase y).filter (· < x)).card) := by
    have hx' : x ∈ σ.filter (· < y) := Finset.mem_filter.mpr ⟨hx, h⟩
    have hy' : y ∉ σ.filter (· < x) := fun hn => (not_lt_of_ge h.le) (Finset.mem_filter.mp hn).2
    rw [Finset.filter_erase, Finset.filter_erase, Finset.erase_eq_of_notMem hy', ← pow_add, ← pow_add]
    have hc := Finset.card_erase_of_mem hx'
    have hp := Finset.card_pos.mpr ⟨x, hx'⟩
    rw [show (σ.filter (· < y)).card + (σ.filter (· < x)).card =
        ((σ.filter (· < x)).card + ((σ.filter (· < y)).erase x).card) + 1 by omega,
      pow_succ, mul_neg_one, neg_neg]
  rcases lt_or_gt_of_ne hne with h | h
  · exact case_lt hv h
  · rw [case_lt hw h, neg_neg]

/-- Corollary E, pp. 25–26. Removing two vertices in opposite orders cancels their signs. -/
theorem FiniteBifiltration.diff_squared (K : FiniteBifiltration) (n : ℕ) :
    K.diff k (n + 1) ≫ K.diff k n = 0 := by
  classical
  apply free_hom_ext
  intro σ
  let V := {v // v ∈ σ.val.val}
  let W (v : V) := {w // w ∈ (K.erase (n + 1) σ v).val.val}
  let F (v : V) (w : W v) := K.erase n (K.erase (n + 1) σ v) w
  let G (v : V) (w : W v) : K.simpGrade n (F v w) ≤ K.simpGrade (n + 2) σ :=
    K.mono ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  let c (v : V) (w : W v) : k := (-1 : k) ^ (σ.val.val.filter (· < v.val)).card *
    (-1 : k) ^ ((K.erase (n + 1) σ v).val.val.filter (· < w.val)).card
  let term (v : V) (w : W v) := c v w • ((K.chain k n).map (homOfLE (G v w))).hom
    (gen (K.Simp n) (K.simpGrade n) (F v w))
  change ((K.diff k n).app (K.simpGrade (n + 2) σ)).hom
    (((K.diff k (n + 1)).app (K.simpGrade (n + 2) σ)).hom
      (gen (K.Simp (n + 2)) (K.simpGrade (n + 2)) σ)) = 0
  have diff_gen (j : ℕ) (τ : K.Simp (j + 1)) :
      ((K.diff k j).app (K.simpGrade (j + 1) τ)).hom
        (gen (K.Simp (j + 1)) (K.simpGrade (j + 1)) τ) =
      ∑ v ∈ τ.val.val.attach, (-1 : k) ^ (τ.val.val.filter (· < v.val)).card •
        ((K.chain k j).map (homOfLE (K.mono (Finset.erase_subset _ _)))).hom
          (gen (K.Simp j) (K.simpGrade j) (K.erase j τ v)) :=
    freeDesc_gen (K.chain k j) (K.simpGrade (j + 1)) _ τ
  have expand : ((K.diff k n).app (K.simpGrade (n + 2) σ)).hom
      (((K.diff k (n + 1)).app (K.simpGrade (n + 2) σ)).hom
        (gen (K.Simp (n + 2)) (K.simpGrade (n + 2)) σ)) =
      ∑ v ∈ σ.val.val.attach, ∑ w ∈ (K.erase (n + 1) σ v).val.val.attach, term v w := by
    rw [diff_gen (n + 1) σ, map_sum]
    apply Finset.sum_congr rfl
    intro v _
    let hv : K.simpGrade (n + 1) (K.erase (n + 1) σ v) ≤ K.simpGrade (n + 2) σ :=
      K.mono (Finset.erase_subset _ _)
    rw [map_smul]
    erw [app_map_gen (K.diff k n) (K.erase (n + 1) σ v) hv]
    erw [diff_gen n (K.erase (n + 1) σ v)]
    rw [map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro w _
    erw [map_smul, smul_smul]
    unfold term c
    congr 1
  rw [expand, Finset.sum_sigma']
  let swap (q : Σ v : V, W v) : Σ v : V, W v :=
    let h := Finset.mem_erase.mp q.2.property
    ⟨⟨q.2.val, h.2⟩, ⟨q.1.val, Finset.mem_erase.mpr ⟨h.1.symm, q.1.property⟩⟩⟩
  apply Finset.sum_ninvolution swap
  · intro q
    have h := Finset.mem_erase.mp q.2.property
    have hc : c q.1 q.2 = -c (swap q).1 (swap q).2 :=
      erase_sign_swap σ.val.val q.1.property h.2 h.1.symm
    have hf : F q.1 q.2 = F (swap q).1 (swap q).2 := by
      apply Subtype.ext
      apply Subtype.ext
      change (σ.val.val.erase q.1.val).erase q.2.val = (σ.val.val.erase q.2.val).erase q.1.val
      ext x
      simp only [Finset.mem_erase]
      tauto
    have he (x y : K.Simp n) (hx : K.simpGrade n x ≤ K.simpGrade (n + 2) σ)
        (hy : K.simpGrade n y ≤ K.simpGrade (n + 2) σ) (hxy : x = y) :
        ((K.chain k n).map (homOfLE hx)).hom (gen (K.Simp n) (K.simpGrade n) x) =
          ((K.chain k n).map (homOfLE hy)).hom (gen (K.Simp n) (K.simpGrade n) y) := by
      subst y
      rfl
    change term q.1 q.2 + term (swap q).1 (swap q).2 = 0
    unfold term
    rw [hc, he (F q.1 q.2) (F (swap q).1 (swap q).2) (G q.1 q.2) (G (swap q).1 (swap q).2) hf,
      neg_smul, neg_add_cancel]
  · intro q _ he
    exact (Finset.mem_erase.mp q.2.property).1 (congrArg (fun q : Σ v : V, W v => q.1.val) he)
  · intro q
    exact Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩
  · intro q
    rcases q with ⟨⟨v, hv⟩, ⟨w, hw⟩⟩
    rfl

def FiniteBifiltration.complex (K : FiniteBifiltration) (k : Type) [Field k] : ChainComplex (Rep2 k) ℕ :=
  ChainComplex.of (K.chain k) (K.diff k) (K.diff_squared (k := k))

def FiniteBifiltration.homology (K : FiniteBifiltration) (k : Type) [Field k] (i : ℕ) : Rep2 k :=
  (HomologicalComplex.homologyFunctor (Rep2 k) (ComplexShape.down ℕ) i).obj (K.complex k)

/-- Corollary E, pp. 25–26. Persistent simplicial homology has finite-dimensional fibers. -/
theorem FiniteBifiltration.homology_pfd (K : FiniteBifiltration) (i : ℕ) : PFD (K.homology k i) := by
  intro r
  let C := K.complex k
  let F := (CategoryTheory.evaluation Grade2 (ModuleCat k)).obj r
  letI : Finite (K.Simp i) := Finite.of_injective (fun σ : K.Simp i => σ.val.val)
    (fun _ _ h => Subtype.ext (Subtype.ext h))
  letI := Fintype.ofFinite (K.Simp i)
  letI : Module.Finite k ((C.X i).obj r) := by
    change Module.Finite k ((free k (K.Simp i) (K.simpGrade i)).obj r)
    exact Module.Finite.of_injective (Finsupp.supported k k {j | K.simpGrade i j ≤ r}).subtype
      Subtype.val_injective
  have hmono : Mono ((C.iCycles i).app r) := by
    change Mono (F.map (C.iCycles i))
    infer_instance
  have hepi : Epi ((C.homologyπ i).app r) := by
    change Epi (F.map (C.homologyπ i))
    infer_instance
  letI : Module.Finite k ((C.cycles i).obj r) := Module.Finite.of_injective _
    ((ModuleCat.mono_iff_injective ((C.iCycles i).app r)).mp hmono)
  exact Module.Finite.of_surjective _ ((ModuleCat.epi_iff_surjective ((C.homologyπ i).app r)).mp hepi)

private theorem chain_reindex (K : FiniteBifiltration) (k : Type) [Field k] (i : ℕ) :
    ∃ a : Fin (Nat.card (K.Simp i)) → Grade2, Nonempty (free k _ a ≅ K.chain k i) := by
  let : Finite (K.Simp i) := Finite.of_injective (fun σ : K.Simp i => σ.val.val)
    (fun _ _ h => Subtype.ext (Subtype.ext h))
  let e := (Finite.equivFin (K.Simp i)).symm
  let a := K.simpGrade i ∘ e
  let v (r : Grade2) : (free k _ a).obj r ⟶ (K.chain k i).obj r :=
    ModuleCat.ofHom
      { toFun := fun x => ⟨Finsupp.equivMapDomain e x.1, by
          intro j hj
          have h := Finsupp.mem_support_iff.mp hj
          rw [Finsupp.equivMapDomain_apply] at h
          simpa [a] using x.2 (Finsupp.mem_support_iff.mpr h)⟩
        map_add' := by intro x y; apply Subtype.ext; ext j; simp [Finsupp.equivMapDomain_apply]
        map_smul' := by intro c x; apply Subtype.ext; ext j; simp [Finsupp.equivMapDomain_apply] }
  let f : free k _ a ⟶ K.chain k i := ⟨v, fun _ _ _ => by ext x; rfl⟩
  have (r : Grade2) : IsIso (f.app r) := by
    apply (ConcreteCategory.isIso_iff_bijective _).2
    constructor
    · intro x y hxy
      apply Subtype.ext
      ext j
      have hh := congrArg (fun z => z.1 (e j)) hxy
      change Finsupp.equivMapDomain e x.1 (e j) = Finsupp.equivMapDomain e y.1 (e j) at hh
      simpa only [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply] using hh
    · intro y
      refine ⟨⟨Finsupp.equivMapDomain e.symm y.1, ?_⟩, ?_⟩
      · intro j hj
        have h := Finsupp.mem_support_iff.mp hj
        rw [Finsupp.equivMapDomain_apply] at h
        exact y.2 (Finsupp.mem_support_iff.mpr h)
      · apply Subtype.ext
        ext j
        change Finsupp.equivMapDomain e (Finsupp.equivMapDomain e.symm y.1) j = y.1 j
        simp only [Finsupp.equivMapDomain_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  let _ := NatIso.isIso_of_isIso_app f
  exact ⟨a, ⟨asIso f⟩⟩

/-- Corollary E, pp. 25–26, using Lemmas B.7 and B.8. Its curve count is bounded by the number of simplices. -/
theorem corollaryE_simplicial (K : FiniteBifiltration) (i : ℕ) :
    extendedCount (K.homology k i) (K.homology_pfd i) ≤ Nat.card (K.Simp i) := by
  let C := K.complex k
  let j := (ComplexShape.down ℕ).next i
  obtain ⟨a, ⟨e⟩⟩ := chain_reindex K k i
  obtain ⟨b, ⟨e'⟩⟩ := chain_reindex K k j
  let d : K.chain k i ⟶ K.chain k j := C.d i j
  let f := e.hom ≫ d ≫ e'.inv
  let hk : kernel f ≅ kernel d := kernel.mapIso f d e e' (by
    change (e.hom ≫ d ≫ e'.inv) ≫ e'.hom = e.hom ≫ d
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])
  let I := (C.cyclesIsKernel i j rfl).conePointUniqueUpToIso (limit.isLimit _)
  let eK : kernel f ≅ C.cycles i := hk ≪≫ I.symm
  let π : kernel f ⟶ K.homology k i := eK.hom ≫ C.homologyπ i
  have hπ : Epi π := inferInstanceAs (Epi (eK.hom ≫ C.homologyπ i))
  obtain ⟨hF, hB⟩ := lemmaB_8 a b f
  have hH : FinitelyGenerated (K.homology k i) := by
    obtain ⟨g, c, q, hq⟩ := hF
    let : Epi q := hq
    exact ⟨g, c, q ≫ π, inferInstance⟩
  exact (corollaryE _ (K.homology_pfd i) hH).trans ((lemmaB_7 hF π).trans hB)

end P2505_13412

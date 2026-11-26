import P2406_07224.Cells

/-!
# 2406.07224, Section 3.2, Theorem 1.1 and Appendix C.2: descriptors semilinearly determined on
grids

Proposition B.2 and the convergence part of Theorem 1.1 are not stated: they need o-minimal
structures and the stochastic subgradient theory of Davis et al. (2020), which Mathlib lacks.
-/

open scoped Classical

noncomputable section

namespace P2406_07224

open P2505_13412

variable {n : ℕ} {S : FiniteSimplicialComplex}

private theorem descriptor_iota_ord (f : Filt n S) (σ : S.Simplex) (i : Fin n) :
    iota f i (ord f σ i) = f σ i := by
  let E := (coordImage f i).orderIsoOfFin (k := (coordImage f i).card) rfl
  let x : {x // x ∈ coordImage f i} := ⟨f σ i, Finset.mem_image_of_mem _ (Finset.mem_univ σ)⟩
  exact congrArg Subtype.val (E.apply_symm_apply x)

private theorem descriptor_ord_surj (f : Filt n S) : CompSurj (ord f) := by
  intro i j
  have hj : iota f i j ∈ coordImage f i := Finset.orderEmbOfFin_mem _ _ _
  obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hj
  exact ⟨σ, (iota f i).injective ((descriptor_iota_ord f σ i).trans hσ)⟩

private theorem descriptor_ord_mono {f : Filt n S} (hf : f ∈ Fil n S) :
    IsGridFiltration (ord f) := by
  intro σ τ hστ i
  apply (iota f i).le_iff_le.mp
  simpa only [descriptor_iota_ord] using hf σ τ hστ i

private theorem compose_itsInclTo_eq (m : Fin n → ℕ) (h : S.Simplex → GridPt m)
    {f g : Filt n S} (hf : gridSize f = m) (hh : ∀ σ i, (ord f σ i : ℕ) = h σ i)
    (hg : g ∈ cell f) : compose m h (itsInclTo m g) = g := by
  obtain ⟨e, he⟩ := hg
  funext σ i
  have ei := congrFun (e.trans hf) i
  have hk : Fin.cast ei.symm (h σ i) = ord g σ i := by
    apply Fin.ext
    exact (hh σ i).symm.trans (congrArg Fin.val (he σ i)).symm
  change (if hgi : gridSize g i = m i then iota g i (Fin.cast hgi.symm (h σ i)) else 0) = g σ i
  rw [dite_eq_left ei, hk, descriptor_iota_ord]

private theorem compose_grid_data (m : Fin n → ℕ) (h : S.Simplex → GridPt m)
    (hs : CompSurj h) {κ : GridSpace m} (hκ : κ ∈ incl m) :
    let f := compose m h κ
    gridSize f = m ∧ (∀ σ i, (ord f σ i : ℕ) = h σ i) ∧ itsInclTo m f = κ := by
  dsimp only
  let f := compose m h κ
  have himage (i : Fin n) : coordImage f i = Finset.univ.image (κ i) := by
    ext x
    simp only [coordImage, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨h σ i, rfl⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨σ, hσ⟩ := hs i j
      exact ⟨σ, congrArg (κ i) hσ⟩
  have hsize (i : Fin n) : gridSize f i = m i := by
    change (coordImage f i).card = m i
    rw [himage i, Finset.card_image_of_injective _ (hκ i).injective,
      Finset.card_univ, Fintype.card_fin]
  have hemb (i : Fin n) : κ i = (coordImage f i).orderEmbOfFin (hsize i) :=
    Finset.orderEmbOfFin_unique (hsize i)
      (fun j => by rw [himage i]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)) (hκ i)
  have hincl : itsInclTo m f = κ := by
    funext i j
    change (if hg : gridSize f i = m i then iota f i (Fin.cast hg.symm j) else 0) = κ i j
    rw [dite_eq_left (hsize i), congrFun (hemb i) j]
    exact (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := coordImage f i)).2 rfl
  refine ⟨funext hsize, ?_, hincl⟩
  intro σ i
  have hι : iota f i (Fin.cast (hsize i).symm (h σ i)) = f σ i := by
    have hx := congrFun (congrFun hincl i) (h σ i)
    change (if hg : gridSize f i = m i then iota f i (Fin.cast hg.symm (h σ i)) else 0) = f σ i at hx
    rwa [dite_eq_left (hsize i)] at hx
  exact congrArg Fin.val ((iota f i).injective ((descriptor_iota_ord f σ i).trans hι.symm))

/-- Proposition 3.15. For a grid `G` and a componentwise surjective `G`-filtration `h`, there is a
unique `push^α_h : incl(G) → A` with `α|cell(f) = push^α_h ∘ itsIncl` whenever `grid_f = G` and
`ord_f = h`. Uniqueness holds on `incl(G)`.

**Gap (typo).** The proof writes `ord_h = h` where `ord_f = h` is meant. -/
theorem proposition3_15 {A : Type*} (α : Filt n S → A) (m : Fin n → ℕ)
    (h : S.Simplex → GridPt m) (hm : ∀ i, 1 ≤ m i) (hh : IsGridFiltration h) (hs : CompSurj h) :
    Factors α m h (push α h) ∧
      ∀ p, Factors α m h p → Set.EqOn p (push α h) (incl m) := by
  constructor
  · intro f _ hsize hord g hg
    exact (congrArg α (compose_itsInclTo_eq m h hsize hord hg)).symm
  · intro p hp κ hκ
    let f := compose m h κ
    have hf : f ∈ Fil n S := fun σ τ hστ i => (hκ i).monotone (hh σ τ hστ i)
    obtain ⟨hsize, hord, hincl⟩ := compose_grid_data m h hs hκ
    have h := hp f hf hsize hord f (cell_subset_fil hf).1
    rw [hincl] at h
    exact h.symm

private theorem descriptor_semilinear_preimage {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (L : V →ₗ[ℝ] W) {s : Set W} (hs : IsSemilinearSet s) :
    IsSemilinearSet (L ⁻¹' s) := by
  induction hs with
  | eq ℓ c => exact IsSemilinearSet.eq (ℓ.comp L) c
  | pos ℓ c => exact IsSemilinearSet.pos (ℓ.comp L) c
  | union _ _ hs ht => exact hs.union ht
  | inter _ _ hs ht => exact hs.inter ht

private theorem descriptor_semilinear_const {V : Type*} [AddCommGroup V] [Module ℝ V]
    {D : ℕ} (v : Fin D → ℝ) (t : Finset (Fin D)) :
    IsSemilinearSet {p : V × (Fin D → ℝ) | ∀ i ∈ t, p.2 i = v i} := by
  induction t using Finset.induction_on with
  | empty =>
    convert IsSemilinearSet.eq (0 : V × (Fin D → ℝ) →ₗ[ℝ] ℝ) 0 using 1
    ext p
    simp
  | @insert i t _ ht =>
    let ℓ : V × (Fin D → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj i).comp (LinearMap.snd ℝ V _)
    convert (IsSemilinearSet.eq ℓ (v i)).inter ht using 1
    ext p
    simp [ℓ]

/-- Theorem 3.19. A descriptor semilinearly determined on grids is semilinear on `Filₙ(K)`.
Results used: Corollaries 3.6 and 3.13, Lemmas 3.4 and 3.9, Proposition 3.15. -/
theorem theorem3_19 {D : ℕ} (α : Filt n S → Fin D → ℝ) (hα : SemilinearlyDeterminedOnGrids α) :
    IsSemilinearOn (Fil n S) α := by
  apply corollary3_6 α
  intro f hf
  have hc := lemma3_5.2 f
  refine ⟨hc, ?_⟩
  have hs := descriptor_semilinear_preimage (LinearMap.fst ℝ (Filt n S) (Fin D → ℝ)) hc
  rcases isEmpty_or_nonempty S.Simplex with hS | hS
  · convert hs.inter (descriptor_semilinear_const (V := Filt n S) (α f) Finset.univ) using 1
    ext p
    have he : p.1 = f := funext fun σ => (hS.false σ).elim
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, LinearMap.fst_apply,
      Finset.mem_univ, true_implies, he]
    exact and_congr_right fun _ => funext_iff
  · let σ := Classical.choice hS
    have hm (i : Fin n) : 1 ≤ gridSize f i :=
      Finset.card_pos.mpr ⟨f σ i, Finset.mem_image_of_mem _ (Finset.mem_univ σ)⟩
    have hgs := hα (gridSize f) (ord f) hm (descriptor_ord_mono hf) (descriptor_ord_surj f)
    obtain ⟨C, hC⟩ := exists_carrier f
    obtain ⟨e, he⟩ := lemma3_4_equiv (n := n) (S := S)
    obtain ⟨hι, hb⟩ := corollary3_13 hf hC
    let L := (cstar C).comp e.toLinearMap
    let M := L.prodMap (LinearMap.id : (Fin D → ℝ) →ₗ[ℝ] (Fin D → ℝ))
    convert hs.inter (descriptor_semilinear_preimage M hgs.2) using 1
    ext p
    change p.1 ∈ cell f ∧ p.2 = α p.1 ↔
      p.1 ∈ cell f ∧ (L p.1 ∈ incl (gridSize f) ∧ p.2 = push α (ord f) (L p.1))
    refine and_congr_right fun hg => ?_
    have hL : L p.1 = itsIncl f p.1 := by
      change cstar C (e p.1) = itsIncl f p.1
      rw [he, hι _ hg]
    have hαg := (proposition3_15 α _ _ hm (descriptor_ord_mono hf) (descriptor_ord_surj f)).1
      f hf rfl (fun _ _ => rfl) p.1 hg
    rw [hL]
    change p.2 = α p.1 ↔ itsIncl f p.1 ∈ incl (gridSize f) ∧
      p.2 = push α (ord f) (itsInclTo (gridSize f) p.1)
    rw [← hαg]
    simp only [hb.mapsTo hg, true_and]

/-- Proposition 3.20. On the cell of `f`, `α = push^α_{ord_f} ∘ (C* ∘ I_f)` for every carrier `C`
of `f`; the map `C* ∘ I_f` is linear and bijective onto the open set `incl(grid_f)`.

**Gap (imprecise).** The paper speaks of the Clarke differential of `α|cell(f)`, but `cell(f)` is
not open in `(ℝⁿ)^K` in general, and the paper does not define the Clarke differential of a
function on a non-open set. This outline states the factorization through the linear bijection,
from which the pullback of Clarke differentials follows. Results used: Corollary 3.13,
Proposition 3.15. -/
theorem proposition3_20 {D : ℕ} (α : Filt n S → Fin D → ℝ) {f : Filt n S} (hf : f ∈ Fil n S)
    {C : (i : Fin n) → Fin (gridSize f i) → S.Simplex} (hC : IsCarrier f C) :
    (∀ g ∈ cell f, α g = push α (ord f) (cstar C (coords g))) ∧
      IsOpen (incl (gridSize f)) ∧ Set.BijOn (fun g => cstar C (coords g)) (cell f)
        (incl (gridSize f)) := by
  obtain ⟨he, hb⟩ := corollary3_13 hf hC
  refine ⟨?_, (lemma3_9 (gridSize f)).1, hb.congr he⟩
  intro g hg
  rw [← he g hg]
  exact (congrArg α (compose_itsInclTo_eq (gridSize f) (ord f) rfl (fun _ _ => rfl) hg)).symm

/-- Theorem 1.1, first part. A descriptor semilinearly determined on grids is semilinear, and on
each cell it factors through a linear bijection onto an open set (the explicit Clarke
subdifferential). Results used: Theorem 3.19, Proposition 3.20.

The convergence part (Proposition B.2) is not stated.
**Gap (typo).** Proposition B.2 writes the loss as `L := Φ ∘ E ∘ α`, where `E ∘ α ∘ Φ` is meant. -/
theorem theorem1_1 {D : ℕ} (α : Filt n S → Fin D → ℝ) (hα : SemilinearlyDeterminedOnGrids α) :
    IsSemilinearOn (Fil n S) α ∧
      ∀ f ∈ Fil n S, ∀ C, IsCarrier f C →
        ∀ g ∈ cell f, α g = push α (ord f) (cstar C (coords g)) := by
  exact ⟨theorem3_19 α hα, fun _ hf _ hC => (proposition3_20 α hf hC).1⟩

end P2406_07224

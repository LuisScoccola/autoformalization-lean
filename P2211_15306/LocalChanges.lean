import P2211_15306.Gluing
import P2211_15306.Interleavings

open CategoryTheory CategoryTheory.Limits P2112_11901 P2410_22242
open scoped Classical NNReal ENNReal ZeroObject

noncomputable section

namespace P2211_15306

variable {n : ℕ} {k : Type} [Field k]

/-- Definition 3.8, p. 12. The exceptional set contains no pair separated by the diagonal shift. -/
def ThinSet (ε : ℝ≥0) (U : Set (Grade n)) : Prop :=
  ∀ x ∈ U, x + diagonal n ε ∉ U

/-- Definition 3.10, p. 13. Agreement is a natural isomorphism over the full exterior. -/
def AgreeOutside (A B : PM n k) (U : Set (Grade n)) : Prop :=
  Nonempty (onSet A Uᶜ ≅ onSet B Uᶜ)

def gridCellUnion (s : ℝ≥0) (hs : 0 < s) (U : Set (GridLattice n)) : Set (Grade n) :=
  {r | ∃ z ∈ U, ∀ i, regularGrid n s hs z i ≤ r i ∧ r i < regularGrid n s hs z i + (s : ℝ)}

/-- Lemma 3.9, p. 13. Extension by cells preserves thinness at integer multiples of the mesh. -/
theorem lemma3_9 (s : ℝ≥0) (hs : 0 < s) (U : Set (GridLattice n)) (j : ℕ)
    (h : ∀ z ∈ U, z + (fun _ => (j : ℤ)) ∉ U) : ThinSet (j * s) (gridCellUnion s hs U) := by
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have floorCell (r : Grade n) (z : GridLattice n)
      (hz : ∀ i, regularGrid n s hs z i ≤ r i ∧ r i < regularGrid n s hs z i + (s : ℝ))
      (i : Fin n) : ⌊r i / (s : ℝ)⌋ = z i := by
    obtain ⟨hl, hu⟩ := hz i
    change (s : ℝ) * (z i : ℝ) ≤ r i at hl
    change r i < (s : ℝ) * (z i : ℝ) + s at hu
    rw [Int.floor_eq_iff, le_div_iff₀ hs', div_lt_iff₀ hs']
    constructor <;> linarith
  rintro r ⟨z, hz, hzr⟩ ⟨w, hw, hwr⟩
  apply h z hz
  convert hw using 1
  funext i
  have hdi : ((r + diagonal n (j * s)) i) / (s : ℝ) = r i / (s : ℝ) + (j : ℝ) := by
    change (r i + ((j * s : ℝ≥0) : ℝ)) / (s : ℝ) = _
    push_cast
    rw [add_div, mul_div_cancel_right₀ _ hs'.ne']
  change z i + (j : ℤ) = w i
  rw [← floorCell _ w hwr i, hdi, Int.floor_add_natCast, floorCell _ z hzr i]

private theorem le_diagonal_add (ε : ℝ≥0) (x : Grade n) : x ≤ x + diagonal n ε :=
  fun _ => le_add_of_nonneg_right ε.property

@[reassoc]
private theorem local_step_comp (M : PM n k) {x y z : Grade n} (hxy : x ≤ y) (hyz : y ≤ z) :
    step M hxy ≫ step M hyz = step M (hxy.trans hyz) := by
  simp only [step, ← Functor.map_comp, homOfLE_comp]

private theorem exterior_components (U : Set (Grade n)) :
    ∃ F : ∀ {A B : PM n k}, (onSet A Uᶜ ≅ onSet B Uᶜ) →
        ∀ (x : Grade n) (_ : x ∉ U), A.obj x ⟶ B.obj x,
      (∀ {A B : PM n k} (e : onSet A Uᶜ ≅ onSet B Uᶜ) {x y : Grade n}
        (hx : x ∉ U) (hy : y ∉ U) (hxy : x ≤ y), step A hxy ≫ F e y hy = F e x hx ≫ step B hxy) ∧
      (∀ {A B : PM n k} (e : onSet A Uᶜ ≅ onSet B Uᶜ) (x : Grade n) (hx : x ∉ U),
        F e x hx ≫ F e.symm x hx = 𝟙 (A.obj x)) := by
  refine ⟨(fun e x hx => e.hom.app ⟨x, hx⟩), ?_, ?_⟩
  · intro A B e x y hx hy hxy
    exact e.hom.naturality (homOfLE (show (⟨x, hx⟩ : ↥(Uᶜ : Set (Grade n))) ≤ ⟨y, hy⟩ from hxy))
  · intro A B e x hx
    exact Iso.hom_inv_id_app e ⟨x, hx⟩

private theorem diagonal_induction {ε : ℝ≥0} (hε : 0 < ε) (R : Grade n → Grade n → Prop)
    (short : ∀ {x y}, x ≤ y → y ≤ x + diagonal n ε → R x y)
    (combine : ∀ {x y z}, x ≤ y → y ≤ z → R x y → R y z → R x z)
    {x y : Grade n} (hxy : x ≤ y) : R x y := by
  have he : 0 < (ε : ℝ) := by exact_mod_cast hε
  obtain ⟨b, hb⟩ := Finite.bddAbove_range (fun i : Fin n => (y i - x i) / (ε : ℝ))
  obtain ⟨m, hm⟩ := exists_nat_gt b
  have bounded (m : ℕ) {y : Grade n} (hxy : x ≤ y)
      (hy : ∀ i, y i ≤ x i + (m : ℝ) * (ε : ℝ)) : R x y := by
    induction m generalizing y with
    | zero =>
      apply short hxy
      intro i
      have hi : y i ≤ x i := by simpa using hy i
      exact hi.trans (le_diagonal_add ε x i)
    | succ m ih =>
      let z : Grade n := fun i => min (y i) (x i + (m : ℝ) * (ε : ℝ))
      have hxz : x ≤ z := fun i => le_min (hxy i) (le_add_of_nonneg_right (by positivity))
      have hzy : z ≤ y := fun i => min_le_left _ _
      apply combine hxz hzy (ih hxz (fun i => min_le_right _ _))
      apply short hzy
      intro i
      change y i ≤ min (y i) (x i + (m : ℝ) * (ε : ℝ)) + (ε : ℝ)
      rcases le_total (y i) (x i + (m : ℝ) * (ε : ℝ)) with hi | hi
      · rw [min_eq_left hi]
        exact le_add_of_nonneg_right ε.property
      · rw [min_eq_right hi]
        simpa only [Nat.cast_succ, add_mul, one_mul, add_assoc] using hy i
  apply bounded m hxy
  intro i
  have hi := hb (Set.mem_range_self i)
  exact sub_le_iff_le_add'.mp ((div_le_iff₀ he).mp (hi.trans hm.le))

/-- Lemma 3.11, p. 13. Agreement outside a thin set gives an interleaving at its thinness scale. -/
theorem lemma3_11 {ε : ℝ≥0} (hε : 0 < ε) {U : Set (Grade n)} {A B : PM n k}
    (hU : ThinSet ε U) (h : AgreeOutside A B U) : Interleaved A B ε := by
  obtain ⟨e⟩ := h
  obtain ⟨G, exteriorNat, cancel⟩ := exterior_components (k := k) U
  let a := diagonal n ε
  have ha : 0 ≤ a := fun _ => ε.property
  let d (x : Grade n) : x ≤ x + a := le_diagonal_add ε x
  let t {x y : Grade n} (hxy : x ≤ y) : x + a ≤ y + a := add_le_add_left hxy a
  let F {M N : PM n k} (i : onSet M Uᶜ ≅ onSet N Uᶜ) (x : Grade n) :
      M.obj x ⟶ N.obj (x + a) :=
    if hx : x ∈ U then step M (d x) ≫ G i (x + a) (hU x hx)
    else G i x hx ≫ step N (d x)
  have leftApp {M N : PM n k} (i : onSet M Uᶜ ≅ onSet N Uᶜ) {x : Grade n} (hx : x ∉ U) :
      F i x = G i x hx ≫ step N (d x) := by
    simp only [F, dite_eq_right hx]
  have rightApp {M N : PM n k} (i : onSet M Uᶜ ≅ onSet N Uᶜ) {x : Grade n}
      (hx : x + a ∉ U) : F i x = step M (d x) ≫ G i (x + a) hx := by
    by_cases hin : x ∈ U
    · simp only [F, dite_eq_left hin]
    · rw [leftApp i hin, exteriorNat i hin hx (d x)]
  have outside (x : Grade n) : x ∉ U ∨ x + a ∉ U :=
    if hx : x ∈ U then Or.inr (hU x hx) else Or.inl hx
  have short {M N : PM n k} (i : onSet M Uᶜ ≅ onSet N Uᶜ) {x y : Grade n}
      (hxy : x ≤ y) (hyx : y ≤ x + a) :
      step M hxy ≫ F i y = F i x ≫ step N (t hxy) := by
    have hs := t hxy
    rcases outside x with hx | hx <;> rcases outside y with hy | hy
    · rw [leftApp i hx, leftApp i hy, ← Category.assoc (step M hxy),
        exteriorNat i hx hy hxy]
      simp only [Category.assoc, local_step_comp]
    · rw [leftApp i hx, rightApp i hy, local_step_comp_assoc,
        exteriorNat i hx hy (hxy.trans (d y))]
      simp only [Category.assoc, local_step_comp]
    · rw [rightApp i hx, leftApp i hy]
      calc
        _ = step M hxy ≫ (G i y hy ≫ step N hyx) ≫ step N hs := by
          simp only [Category.assoc, local_step_comp]
        _ = _ := by
          rw [← exteriorNat i hy hx hyx]
          simp only [Category.assoc, local_step_comp_assoc]
    · rw [rightApp i hx, rightApp i hy, Category.assoc (step M (d x)),
        ← exteriorNat i hx hy hs]
      simp only [local_step_comp_assoc]
  let make {M N : PM n k} (i : onSet M Uᶜ ≅ onSet N Uᶜ) : M ⟶ shift a N := {
    app := F i
    naturality x y f := by
      let R (x y : Grade n) := ∀ hxy : x ≤ y,
        step M hxy ≫ F i y = F i x ≫ step N (t hxy)
      have hxy := leOfHom f
      have H : R x y := by
        apply diagonal_induction hε R (fun _ hsmall h => short i h hsmall) _ hxy
        intro u v w huv hvw Huv Hvw huw
        calc
          _ = step M huv ≫ (step M hvw ≫ F i w) := by
            simp only [local_step_comp_assoc]
          _ = _ := by
            rw [Hvw hvw, ← Category.assoc (step M huv), Huv huv]
            simp only [Category.assoc, local_step_comp]
      exact H hxy }
  have roundTrip {M N : PM n k} (i : onSet M Uᶜ ≅ onSet N Uᶜ) (x : Grade n) :
      F i x ≫ F i.symm (x + a) = step M ((d x).trans (d (x + a))) := by
    by_cases hx : x + a ∈ U
    · have hleft : x ∉ U := fun h => hU x h hx
      have hright : x + a + a ∉ U := hU _ hx
      rw [leftApp i hleft, rightApp i.symm hright]
      simp only [Category.assoc, local_step_comp_assoc]
      rw [exteriorNat i.symm hleft hright ((d x).trans (d (x + a))),
        ← Category.assoc (G i x hleft), cancel, Category.id_comp]
    · rw [rightApp i hx, leftApp i.symm hx, Category.assoc (step M (d x)),
        ← Category.assoc (G i (x + a) hx), cancel, Category.id_comp, local_step_comp]
  exact ⟨⟨ha, ha, make e, make e.symm, roundTrip e, roundTrip e.symm⟩⟩

end P2211_15306

import P2112_11901.Intervals
import P2112_11901.PresentationDistance

open CategoryTheory CategoryTheory.Limits
open scoped Classical BigOperators NNReal ENNReal

noncomputable section

namespace P2112_11901

structure HalfOpenBar where
  birth : ℝ
  death : WithTop ℝ
  nonempty : (birth : WithTop ℝ) < death

def HalfOpenBar.support (B : HalfOpenBar) : Set (Grade 1) :=
  {x | B.birth ≤ x 0 ∧ (x 0 : WithTop ℝ) < B.death}

private theorem oneGrade_le {x y : Grade 1} (h : x 0 ≤ y 0) : x ≤ y := by
  intro i
  have : i = 0 := Subsingleton.elim _ _
  subst i
  exact h

theorem HalfOpenBar.exists_interval (B : HalfOpenBar) :
    ∃ I : GradeInterval 1, I.support = B.support := by
  refine ⟨⟨B.support, ⟨fun _ => B.birth, le_rfl, B.nonempty⟩, ?_, ?_⟩, rfl⟩
  · intro r s t hr ht hrs hst
    exact ⟨hr.1.trans (hrs 0), (WithTop.coe_le_coe.mpr (hst 0)).trans_lt ht.2⟩
  · intro r t
    exact Relation.ReflTransGen.single ((le_total (r.val 0) (t.val 0)).imp oneGrade_le oneGrade_le)

def HalfOpenBar.module (B : HalfOpenBar) (k : Type) [Field k] : PM 1 k :=
  intervalModule k B.exists_interval.choose

def oneParameterSum (k : Type) [Field k] {I : Type} [Fintype I] (B : I → HalfOpenBar) : PM 1 k :=
  ⨁ fun i => (B i).module k

private theorem relation_coeff {k : Type} [Field k] {r c : ℕ} (f : Labels 1 r c)
    (A : Matrix (Fin r) (Fin c) k) (hA : f.Homogeneous A) (x : Grade 1)
    (v : (P2410_22242.free k (Fin c) f.col).obj x) (i : Fin r) :
    (((f.relation A hA).app x).hom v).val i = ∑ j, v.val j * A i j := by
  classical
  obtain ⟨w, hw⟩ := v
  have hw' : ∀ j, w j ≠ 0 → f.col j ≤ x := fun j hj => hw (Finsupp.mem_support_iff.mpr hj)
  let coord : (P2410_22242.free k (Fin r) f.row).obj x →ₗ[k] k :=
    (Finsupp.lapply i).comp (Finsupp.supported k k {a | f.row a ≤ x}).subtype
  change coord (((f.relation A hA).app x).hom ⟨w, hw⟩) = ∑ j, w j * A i j
  conv_lhs => rw [P2410_22242.free_elt_eq_sum f.col x w hw' hw]
  simp only [map_sum, map_smul, P2410_22242.app_map_gen, smul_eq_mul]
  have hcol (j : w.support) : coord (((P2410_22242.free k (Fin r) f.row).map
      (homOfLE (hw' j (Finsupp.mem_support_iff.mp j.property)))).hom
      (((f.relation A hA).app (f.col j)).hom (P2410_22242.gen _ f.col j))) = A i j := by
    change (((f.relation A hA).app (f.col j)).hom (P2410_22242.gen _ f.col j)).val i = _
    have e (a : Fin c) : ((f.relation A hA).app (f.col a)).hom (P2410_22242.gen _ f.col a) =
        ⟨Finsupp.equivFunOnFinite.symm (fun b => A b a),
          P2410_22242.freeMap_mem f.row f.col _ (f.column_supported A hA) a⟩ :=
      P2410_22242.freeDesc_gen _ _ _ a
    rw [e]
    exact Finsupp.equivFunOnFinite_symm_apply_apply _ _
  simp only [hcol]
  exact (Finset.sum_coe_sort w.support (fun j : Fin c => w j * A i j)).trans
    (Finsupp.sum_fintype w (fun j a => a * A i j) (fun _ => zero_mul _))

private theorem relation_gen_coeff {k : Type} [Field k] {r c : ℕ} (f : Labels 1 r c)
    (A : Matrix (Fin r) (Fin c) k) (hA : f.Homogeneous A) (i : Fin r) (j : Fin c) :
    (((f.relation A hA).app (f.col j)).hom (P2410_22242.gen _ f.col j)).val i = A i j := by
  have e : ((f.relation A hA).app (f.col j)).hom (P2410_22242.gen _ f.col j) =
      ⟨Finsupp.equivFunOnFinite.symm (fun b => A b j),
        P2410_22242.freeMap_mem f.row f.col _ (f.column_supported A hA) j⟩ :=
    P2410_22242.freeDesc_gen _ _ _ j
  rw [e]
  exact Finsupp.equivFunOnFinite_symm_apply_apply _ _

private theorem homogeneous_mul {k : Type} [Field k] {r m c : ℕ}
    {a : Fin r → Grade 1} {b : Fin m → Grade 1} {d : Fin c → Grade 1}
    {A : Matrix (Fin r) (Fin m) k} {B : Matrix (Fin m) (Fin c) k}
    (hA : (⟨a, b⟩ : Labels 1 r m).Homogeneous A) (hB : (⟨b, d⟩ : Labels 1 m c).Homogeneous B) :
    (⟨a, d⟩ : Labels 1 r c).Homogeneous (A * B) := by
  intro i j hij
  by_contra h
  apply hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_contra hne
  exact h ((hA i l fun hz => hne (by rw [hz, zero_mul])).trans
    (hB l j fun hz => hne (by rw [hz, mul_zero])))

private theorem relation_mul {k : Type} [Field k] {r m c : ℕ}
    {a : Fin r → Grade 1} {b : Fin m → Grade 1} {d : Fin c → Grade 1}
    {A : Matrix (Fin r) (Fin m) k} {B : Matrix (Fin m) (Fin c) k}
    (hA : (⟨a, b⟩ : Labels 1 r m).Homogeneous A) (hB : (⟨b, d⟩ : Labels 1 m c).Homogeneous B) :
    (⟨a, d⟩ : Labels 1 r c).relation (A * B) (homogeneous_mul hA hB) =
      (⟨b, d⟩ : Labels 1 m c).relation B hB ≫ (⟨a, b⟩ : Labels 1 r m).relation A hA := by
  apply P2410_22242.free_hom_ext
  intro j
  apply Subtype.ext
  ext i
  rw [relation_gen_coeff]
  change (A * B) i j = (((((⟨a, b⟩ : Labels 1 r m).relation A hA).app (d j)).hom
    ((((⟨b, d⟩ : Labels 1 m c).relation B hB).app (d j)).hom (P2410_22242.gen _ d j))).val i)
  rw [relation_coeff, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_comm (A i l)]
  exact congrArg (fun z => z * A i l) (relation_gen_coeff ⟨b, d⟩ B hB l j).symm

private theorem relation_id {k : Type} [Field k] {r : ℕ} (a : Fin r → Grade 1)
    (h : (⟨a, a⟩ : Labels 1 r r).Homogeneous (1 : Matrix (Fin r) (Fin r) k)) :
    (⟨a, a⟩ : Labels 1 r r).relation 1 h = 𝟙 (P2410_22242.free k (Fin r) a) := by
  apply P2410_22242.free_hom_ext
  intro i
  apply Subtype.ext
  ext j
  rw [relation_gen_coeff]
  change (1 : Matrix (Fin r) (Fin r) k) j i = Finsupp.single i (1 : k) j
  simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]

private theorem homogeneous_id {k : Type} [Field k] {r : ℕ} (a : Fin r → Grade 1) :
    (⟨a, a⟩ : Labels 1 r r).Homogeneous (1 : Matrix (Fin r) (Fin r) k) := by
  intro i j h
  have e : i = j := by
    by_contra hne
    exact h (by simp [hne])
  subst j
  exact le_rfl

private theorem relation_iso {k : Type} [Field k] {r : ℕ} (a : Fin r → Grade 1)
    {R S : Matrix (Fin r) (Fin r) k} (hR : (⟨a, a⟩ : Labels 1 r r).Homogeneous R)
    (hS : (⟨a, a⟩ : Labels 1 r r).Homogeneous S) (hRS : R * S = 1) (hSR : S * R = 1) :
    ∃ e : P2410_22242.free k (Fin r) a ≅ P2410_22242.free k (Fin r) a,
      e.hom = (⟨a, a⟩ : Labels 1 r r).relation R hR := by
  have hu (T : Matrix (Fin r) (Fin r) k) (hT : (⟨a, a⟩ : Labels 1 r r).Homogeneous T)
      (et : T = 1) : (⟨a, a⟩ : Labels 1 r r).relation T hT = 𝟙 (P2410_22242.free k (Fin r) a) := by
    subst T
    exact relation_id a hT
  exact ⟨⟨_, _, (relation_mul hS hR).symm.trans (hu _ _ hSR),
    (relation_mul hR hS).symm.trans (hu _ _ hRS)⟩, rfl⟩

private theorem exact_equiv {k : Type} [Field k] {S T M : PM 1 k} {u : S ⟶ T} {v : T ⟶ M}
    (eS : S ≅ S) (eT : T ≅ T) (hv : P2410_22242.IsSurj v) (hex : ExactAt u v) :
    P2410_22242.IsSurj (eT.inv ≫ v) ∧ ExactAt (eS.hom ≫ u ≫ eT.hom) (eT.inv ≫ v) := by
  have emb (e : T ≅ T) (x : Grade 1) (z : T.obj x) :
      (e.inv.app x).hom ((e.hom.app x).hom z) = z :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (NatTrans.congr_app e.hom_inv_id x)) z
  constructor
  · intro x z
    obtain ⟨w, hw⟩ := hv x z
    refine ⟨(eT.hom.app x).hom w, ?_⟩
    change (v.app x).hom ((eT.inv.app x).hom ((eT.hom.app x).hom w)) = z
    rw [emb, hw]
  · intro x
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      apply LinearMap.mem_ker.mpr
      change (v.app x).hom ((eT.inv.app x).hom
        ((eT.hom.app x).hom ((u.app x).hom ((eS.hom.app x).hom w)))) = 0
      rw [emb]
      apply LinearMap.mem_ker.mp
      rw [← hex]
      exact ⟨_, rfl⟩
    · intro hz
      have hz' : (eT.inv.app x).hom z ∈ LinearMap.ker (v.app x).hom := hz
      rw [← hex] at hz'
      obtain ⟨w, hw⟩ := hz'
      have hs : (eS.hom.app x).hom ((eS.inv.app x).hom w) = w :=
        LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (NatTrans.congr_app eS.inv_hom_id x)) w
      refine ⟨(eS.inv.app x).hom w, ?_⟩
      change (eT.hom.app x).hom ((u.app x).hom ((eS.hom.app x).hom ((eS.inv.app x).hom w))) = z
      rw [hs, hw]
      exact emb eT.symm x z

private theorem presents_mul {k : Type} [Field k] {r c : ℕ} {a : Fin r → Grade 1}
    {d : Fin c → Grade 1} {M : PM 1 k} {A : Matrix (Fin r) (Fin c) k}
    (hA : (⟨a, d⟩ : Labels 1 r c).Presents A M)
    {R R' : Matrix (Fin r) (Fin r) k} {S S' : Matrix (Fin c) (Fin c) k}
    (hR : (⟨a, a⟩ : Labels 1 r r).Homogeneous R) (hR' : (⟨a, a⟩ : Labels 1 r r).Homogeneous R')
    (hS : (⟨d, d⟩ : Labels 1 c c).Homogeneous S) (hS' : (⟨d, d⟩ : Labels 1 c c).Homogeneous S')
    (hRR' : R * R' = 1) (hR'R : R' * R = 1) (hSS' : S * S' = 1) (hS'S : S' * S = 1) :
    (⟨a, d⟩ : Labels 1 r c).Presents ((R * A) * S) M := by
  obtain ⟨hA, p, hp, he⟩ := hA
  obtain ⟨eR, heR⟩ := relation_iso a hR hR' hRR' hR'R
  obtain ⟨eS, heS⟩ := relation_iso d hS hS' hSS' hS'S
  have hRA := homogeneous_mul hR hA
  have hRAS := homogeneous_mul hRA hS
  have h := exact_equiv eS eR hp he
  exact ⟨hRAS, eR.inv ≫ p, h.1, by
    rw [relation_mul hRA hS, relation_mul hR hA, ← heS, ← heR]
    exact h.2⟩

private theorem homogeneous_shear {k : Type} [Field k] {r : ℕ} {a : Fin r → Grade 1}
    {X : Matrix (Fin r) (Fin r) k} (hX : (⟨a, a⟩ : Labels 1 r r).Homogeneous X) :
    (⟨a, a⟩ : Labels 1 r r).Homogeneous (1 - X) ∧ (⟨a, a⟩ : Labels 1 r r).Homogeneous (1 + X) := by
  constructor <;> intro i j h <;> by_contra hle <;> apply h
  · rw [Matrix.sub_apply, not_ne_iff.mp (mt (homogeneous_id a i j) hle),
      not_ne_iff.mp (mt (hX i j) hle), sub_zero]
  · rw [Matrix.add_apply, not_ne_iff.mp (mt (homogeneous_id a i j) hle),
      not_ne_iff.mp (mt (hX i j) hle), add_zero]

private theorem shear_inverse {k : Type} [Field k] {r : ℕ} {X : Matrix (Fin r) (Fin r) k}
    (hX : X * X = 0) : (1 - X) * (1 + X) = 1 ∧ (1 + X) * (1 - X) = 1 := by
  constructor
  · rw [sub_mul, one_mul, mul_add, mul_one, hX, add_zero]
    abel
  · rw [add_mul, one_mul, mul_sub, mul_one, hX, sub_zero]
    abel

private theorem pivot_presents {k : Type} [Field k] {r c : ℕ} {a : Fin r → Grade 1}
    {b : Fin c → Grade 1} {M : PM 1 k} {A : Matrix (Fin r) (Fin c) k}
    (hp : (⟨a, b⟩ : Labels 1 r c).Presents A M) (i₀ : Fin r) (j₀ : Fin c)
    (h₀ : A i₀ j₀ ≠ 0) (hr : ∀ i, A i j₀ ≠ 0 → a i ≤ a i₀)
    (hc : ∀ j, A i₀ j ≠ 0 → b j₀ ≤ b j) :
    (⟨a, b⟩ : Labels 1 r c).Presents (fun i j =>
      if i = i₀ then (if j = j₀ then 1 else 0) else
      if j = j₀ then 0 else A i j - (A i j₀ / A i₀ j₀) * A i₀ j) M := by
  classical
  let w := A i₀ j₀
  let u (i : Fin r) := if i = i₀ then 0 else A i j₀ / w
  let v (j : Fin c) := if j = j₀ then 0 else A i₀ j / w
  let X := Matrix.vecMulVec u (Pi.single i₀ (1 : k))
  let Y := Matrix.vecMulVec (Pi.single j₀ (1 : k)) v
  have hX : (⟨a, a⟩ : Labels 1 r r).Homogeneous X := by
    intro i j h
    change u i * (Pi.single i₀ (1 : k) : Fin r → k) j ≠ 0 at h
    have hj : j = i₀ := by
      by_contra hne
      exact h (by rw [Pi.single_eq_of_ne hne, mul_zero])
    subst j
    exact hr i (fun hz => h (by simp [u, hz]))
  have hY : (⟨b, b⟩ : Labels 1 c c).Homogeneous Y := by
    intro i j h
    change (Pi.single j₀ (1 : k) : Fin c → k) i * v j ≠ 0 at h
    have hi : i = j₀ := by
      by_contra hne
      exact h (by rw [Pi.single_eq_of_ne hne, zero_mul])
    subst i
    exact hc j (fun hz => h (by simp [v, hz]))
  have hXX : X * X = 0 := by
    change Matrix.vecMulVec u (Pi.single i₀ (1 : k)) *
      Matrix.vecMulVec u (Pi.single i₀ (1 : k)) = 0
    rw [Matrix.vecMulVec_mul_vecMulVec, single_dotProduct]
    ext i j
    simp [Matrix.vecMulVec_apply, u]
  have hYY : Y * Y = 0 := by
    change Matrix.vecMulVec (Pi.single j₀ (1 : k)) v *
      Matrix.vecMulVec (Pi.single j₀ (1 : k)) v = 0
    rw [Matrix.vecMulVec_mul_vecMulVec, dotProduct_single]
    ext i j
    simp [Matrix.vecMulVec_apply, v]
  let T := (1 - X) * A
  let V := T * (1 - Y)
  have hT (i : Fin r) (j : Fin c) : T i j = A i j - u i * A i₀ j := by
    change (((1 - X) * A : Matrix (Fin r) (Fin c) k) i j) = _
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply]
    change A i j - ((Matrix.vecMulVec u (Pi.single i₀ (1 : k)) * A : Matrix (Fin r) (Fin c) k) i j) = _
    rw [Matrix.vecMulVec_mul, Matrix.single_vecMul, Matrix.vecMulVec_apply]
    simp
  have hV (i : Fin r) (j : Fin c) : V i j = T i j - T i j₀ * v j := by
    change ((T * (1 - Y) : Matrix (Fin r) (Fin c) k) i j) = _
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply]
    change T i j - ((T * Matrix.vecMulVec (Pi.single j₀ (1 : k)) v : Matrix (Fin r) (Fin c) k) i j) = _
    rw [Matrix.mul_vecMulVec, Matrix.mulVec_single_one, Matrix.vecMulVec_apply]
    rfl
  have hTrow (j : Fin c) : T i₀ j = A i₀ j := by rw [hT]; simp [u]
  have hTcol (i : Fin r) (hi : i ≠ i₀) : T i j₀ = 0 := by
    rw [hT, show u i = A i j₀ / w from ite_eq_right hi, div_mul_cancel₀ _ h₀, sub_self]
  let δ (j : Fin c) := if j = j₀ then w⁻¹ else 1
  let δ' (j : Fin c) := if j = j₀ then w else 1
  have hδ (d : Fin c → k) : (⟨b, b⟩ : Labels 1 c c).Homogeneous (Matrix.diagonal d) := by
    intro i j h
    have e : i = j := by
      by_contra hne
      exact h (Matrix.diagonal_apply_ne _ hne)
    subst j
    exact le_rfl
  have hδmul : Matrix.diagonal δ * Matrix.diagonal δ' = 1 := by
    rw [Matrix.diagonal_mul_diagonal']
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : i = j₀ <;> simp [δ, δ', hi, w, h₀]
    · simp [Matrix.diagonal_apply_ne, hij]
  have hδ'mul : Matrix.diagonal δ' * Matrix.diagonal δ = 1 := by
    rw [Matrix.diagonal_mul_diagonal', show (fun i => δ' i * δ i) = (fun i => δ i * δ' i) from
      funext (fun i => mul_comm _ _), ← Matrix.diagonal_mul_diagonal']
    exact hδmul
  have pV : (⟨a, b⟩ : Labels 1 r c).Presents V M :=
    presents_mul hp (homogeneous_shear hX).1 (homogeneous_shear hX).2
      (homogeneous_shear hY).1 (homogeneous_shear hY).2
      (shear_inverse hXX).1 (shear_inverse hXX).2 (shear_inverse hYY).1 (shear_inverse hYY).2
  have pD : (⟨a, b⟩ : Labels 1 r c).Presents (V * Matrix.diagonal δ) M := by
    simpa only [Matrix.one_mul] using presents_mul pV (homogeneous_id a) (homogeneous_id a)
      (hδ δ) (hδ δ') (one_mul 1) (one_mul 1) hδmul hδ'mul
  have heq : V * Matrix.diagonal δ = Matrix.of (fun i j =>
      if i = i₀ then (if j = j₀ then 1 else 0) else
      if j = j₀ then 0 else A i j - (A i j₀ / A i₀ j₀) * A i₀ j) := by
    ext i j
    rw [Matrix.mul_diagonal, hV]
    change (T i j - T i j₀ * v j) * δ j = _
    by_cases hi : i = i₀ <;> by_cases hj : j = j₀
    · subst i j
      simp [hTrow, v, δ, w, h₀]
    · subst i
      rw [hTrow, hTrow, show v j = A i₀ j / w from ite_eq_right hj, ← mul_div_assoc]
      simp [δ, hj, w, h₀]
    · subst j
      rw [hTcol i hi]
      simp [hi]
    · rw [hTcol i hi, zero_mul, sub_zero, hT]
      simp [u, δ, hi, hj, w]
  change (⟨a, b⟩ : Labels 1 r c).Presents (Matrix.of (fun i j =>
    if i = i₀ then (if j = j₀ then 1 else 0) else
    if j = j₀ then 0 else A i j - (A i j₀ / A i₀ j₀) * A i₀ j)) M
  rw [← heq]
  exact pD

private theorem compatible_diagonal {k : Type} [Field k] {r c : ℕ} {f g : Labels 1 r c}
    {A : Matrix (Fin r) (Fin c) k} {M N : PM 1 k} (hM : f.Presents A M) (hN : g.Presents A N)
    (hfg : Compatible f.all g.all) :
    ∃ d : Fin c → Option (Fin r),
      (∀ j l i, d j = some i → d l = some i → j = l) ∧
      f.Presents (fun i j => if d j = some i then 1 else 0) M ∧
      g.Presents (fun i j => if d j = some i then 1 else 0) N := by
  classical
  let result : Prop := ∃ d : Fin c → Option (Fin r),
    (∀ j l i, d j = some i → d l = some i → j = l) ∧
    f.Presents (fun i j => if d j = some i then 1 else 0) M ∧
    g.Presents (fun i j => if d j = some i then 1 else 0) N
  let isolated (Q : Matrix (Fin r) (Fin c) k) (i : Fin r) (j : Fin c) : Prop :=
    Q i j = 1 ∧ (∀ l, l ≠ j → Q i l = 0) ∧ (∀ l, l ≠ i → Q l j = 0)
  change result
  suffices go : ∀ (s : Finset (Fin r)) (Q : Matrix (Fin r) (Fin c) k), f.Presents Q M → g.Presents Q N →
      (∀ i j, i ∉ s → Q i j ≠ 0 → isolated Q i j) → result by
    exact go Finset.univ A hM hN (by simp)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro Q hQf hQg hs
    by_cases hbad : ∃ i ∈ s, ∃ j, Q i j ≠ 0
    · let t := Finset.univ.filter (fun j => ∃ i ∈ s, Q i j ≠ 0)
      have ht : t.Nonempty := by
        obtain ⟨i, hi, j, hj⟩ := hbad
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, hj⟩⟩
      obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image t (fun l => f.col l 0) ht
      obtain ⟨i', hi', hQ'⟩ := (Finset.mem_filter.mp hj).2
      let u := s.filter (fun i => Q i j ≠ 0)
      have hu : u.Nonempty := ⟨i', Finset.mem_filter.mpr ⟨hi', hQ'⟩⟩
      obtain ⟨i, hi, himax⟩ := Finset.exists_max_image u (fun l => f.row l 0) hu
      have hiS : i ∈ s := (Finset.mem_filter.mp hi).1
      have h₀ : Q i j ≠ 0 := (Finset.mem_filter.mp hi).2
      have hz (l : Fin r) (hl : l ∉ s) : Q l j = 0 := by
        by_contra hne
        exact h₀ ((hs l j hl hne).2.2 i (fun e => hl (e ▸ hiS)))
      have hr (l : Fin r) (h : Q l j ≠ 0) : f.row l 0 ≤ f.row i 0 :=
        himax l (Finset.mem_filter.mpr ⟨not_not.mp (fun hn => h (hz l hn)), h⟩)
      have hc (l : Fin c) (h : Q i l ≠ 0) : f.col j 0 ≤ f.col l 0 :=
        hjmin l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hiS, h⟩)
      let B := Matrix.of (fun l m => if l = i then (if m = j then (1 : k) else 0) else
        if m = j then 0 else Q l m - (Q l j / Q i j) * Q i m)
      have hfB : f.Presents B M :=
        pivot_presents hQf i j h₀ (fun l h => oneGrade_le (hr l h)) (fun l h => oneGrade_le (hc l h))
      have hgB : g.Presents B N := pivot_presents hQg i j h₀
        (fun l h => oneGrade_le (hfg (.inl l) (.inl i) 0 (hr l h)))
        (fun l h => oneGrade_le (hfg (.inr j) (.inr l) 0 (hc l h)))
      have hkeep (l : Fin r) (m : Fin c) (hl : l ∉ s) : B l m = Q l m := by
        have hne : l ≠ i := fun e => hl (e ▸ hiS)
        by_cases hm : m = j
        · subst m
          simp [B, hne, hz l hl]
        · simp [B, hne, hm, hz l hl]
      apply ih (s.erase i) (Finset.erase_ssubset hiS) B hfB hgB
      intro l m hl hne
      by_cases he : l = i
      · subst l
        have e : m = j := by by_contra en; exact hne (by simp [B, en])
        subst m
        exact ⟨by simp [B], fun l hl => by simp [B, hl], fun l hl => by simp [B, hl]⟩
      · have hl' : l ∉ s := fun hs' => hl (Finset.mem_erase.mpr ⟨he, hs'⟩)
        rw [hkeep l m hl'] at hne
        obtain ⟨h1, hrow, hcol⟩ := hs l m hl' hne
        refine ⟨(hkeep l m hl').trans h1, fun b hb => (hkeep l b hl').trans (hrow b hb), ?_⟩
        intro b hb
        have hm : m ≠ j := by rintro rfl; exact hne (hz l hl')
        by_cases hb' : b = i
        · subst b
          simp [B, hm]
        · simp [B, hb', hm, hcol b hb, hcol i (Ne.symm he)]
    · have hQ (i : Fin r) (j : Fin c) (h : Q i j ≠ 0) : isolated Q i j :=
        hs i j (fun hi => hbad ⟨i, hi, j, h⟩) h
      let d (j : Fin c) : Option (Fin r) := if hj : ∃ i, Q i j ≠ 0 then some hj.choose else none
      have imply (j : Fin c) (i : Fin r) (h : d j = some i) : Q i j ≠ 0 := by
        by_cases hj : ∃ l, Q l j ≠ 0
        · have e : hj.choose = i := by simpa [d, hj] using h
          exact e ▸ hj.choose_spec
        · simp [d, hj] at h
      have e : Q = Matrix.of (fun i j => if d j = some i then (1 : k) else 0) := by
        ext i j
        change Q i j = if d j = some i then 1 else 0
        by_cases h : d j = some i
        · rw [ite_eq_left h]
          exact (hQ i j (imply j i h)).1
        · rw [ite_eq_right h]
          by_contra hn
          have hj : ∃ l, Q l j ≠ 0 := ⟨i, hn⟩
          have he : hj.choose = i := by
            by_contra hne
            exact hj.choose_spec ((hQ i j hn).2.2 _ hne)
          exact h (by simp [d, hj, he])
      change ∃ d : Fin c → Option (Fin r), (∀ j l i, d j = some i → d l = some i → j = l) ∧
        f.Presents (Matrix.of fun i j => if d j = some i then 1 else 0) M ∧
        g.Presents (Matrix.of fun i j => if d j = some i then 1 else 0) N
      refine ⟨d, ?_, e ▸ hQf, e ▸ hQg⟩
      intro j l i hj hl
      by_contra hne
      exact imply l i hl ((hQ i j (imply j i hj)).2.1 l (Ne.symm hne))

private theorem presentation_matrix {k : Type} [Field k] {M : PM 1 k} (hM : FinitelyPresented M) :
    ∃ (r c : ℕ) (f : Labels 1 r c) (A : Matrix (Fin r) (Fin c) k), f.Presents A M := by
  obtain ⟨P⟩ := hM
  let f : Labels 1 P.generators P.relations := ⟨P.genGrade, P.relGrade⟩
  let A : Matrix (Fin P.generators) (Fin P.relations) k := fun i j =>
    (((P.relation.app (P.relGrade j)).hom (P2410_22242.gen _ P.relGrade j)).val i)
  have hA : f.Homogeneous A := by
    intro i j h
    exact ((P.relation.app (P.relGrade j)).hom (P2410_22242.gen _ P.relGrade j)).property
      (Finsupp.mem_support_iff.mpr h)
  have he : f.relation A hA = P.relation := by
    apply P2410_22242.free_hom_ext
    intro j
    apply Subtype.ext
    ext i
    exact relation_gen_coeff f A hA i j
  exact ⟨_, _, f, A, hA, P.quotient, P.surjective, he.symm ▸ P.exact⟩

private theorem same_presentation_iso {k : Type} [Field k] {r c : ℕ} {f : Labels 1 r c}
    {A : Matrix (Fin r) (Fin c) k} {M N : PM 1 k} (hM : f.Presents A M) (hN : f.Presents A N) :
    Nonempty (M ≅ N) := by
  obtain ⟨hA, p, hp, ep⟩ := hM
  obtain ⟨_, q, hq, eq⟩ := hN
  have hk (x : Grade 1) : LinearMap.ker (p.app x).hom = LinearMap.ker (q.app x).hom :=
    (ep x).symm.trans (eq x)
  let L (x : Grade 1) : M.obj x →ₗ[k] N.obj x :=
    ((p.app x).hom.liftOfSurjective (hp x)) ⟨(q.app x).hom, (hk x).le⟩
  have hL (x : Grade 1) (v : (P2410_22242.free k (Fin r) f.row).obj x) :
      L x ((p.app x).hom v) = (q.app x).hom v :=
    LinearMap.equivOfSurjective_apply _ _
  have hbij (x : Grade 1) : Function.Bijective (L x) := by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply le_antisymm _ bot_le
      intro y hy
      obtain ⟨v, rfl⟩ := hp x y
      have hz := LinearMap.mem_ker.mp hy
      rw [hL] at hz
      apply (Submodule.mem_bot k).mpr
      exact LinearMap.mem_ker.mp ((hk x).ge (LinearMap.mem_ker.mpr hz))
    · intro y
      obtain ⟨v, rfl⟩ := hq x y
      exact ⟨(p.app x).hom v, hL x v⟩
  refine ⟨NatIso.ofComponents (fun x => (LinearEquiv.ofBijective (L x) (hbij x)).toModuleIso) ?_⟩
  intro x y u
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  obtain ⟨w, rfl⟩ := hp x v
  have ep' := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (p.naturality u)) w
  have eq' := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (q.naturality u)) w
  change (p.app y).hom _ = (M.map u).hom ((p.app x).hom w) at ep'
  change (q.app y).hom _ = (N.map u).hom ((q.app x).hom w) at eq'
  change L y ((M.map u).hom ((p.app x).hom w)) = (N.map u).hom (L x ((p.app x).hom w))
  rw [← ep', hL, hL, eq']

private theorem oneParameterSum_point_ext {k : Type} [Field k] {I : Type} [Fintype I]
    (B : I → HalfOpenBar) (x : Grade 1) {v w : (oneParameterSum k B).obj x}
    (h : ∀ i, ((biproduct.π (fun a => (B a).module k) i).app x).hom v =
      ((biproduct.π (fun a => (B a).module k) i).app x).hom w) : v = w := by
  let F : I → PM 1 k := fun a => (B a).module k
  change ∀ i, ((biproduct.π F i).app x).hom v = ((biproduct.π F i).app x).hom w at h
  have hreconstruct (z : (⨁ F).obj x) :
      (∑ i, ((biproduct.ι F i).app x).hom (((biproduct.π F i).app x).hom z)) = z := by
    have e := congrArg (fun f : (⨁ F) ⟶ (⨁ F) => (f.app x).hom z) (biproduct.total (f := F))
    change ((∑ i, biproduct.π F i ≫ biproduct.ι F i).app x).hom z = z at e
    rw [NatTrans.app_sum, ModuleCat.hom_sum] at e
    rw [LinearMap.sum_apply] at e
    exact e
  rw [← hreconstruct v, ← hreconstruct w]
  exact Finset.sum_congr rfl fun i _ => congrArg ((biproduct.ι F i).app x).hom (h i)

private theorem bar_map_coeff {k : Type} [Field k] (B : HalfOpenBar) {x y : Grade 1}
    (u : x ⟶ y) (v : (B.module k).obj x) :
    (((B.module k).map u).hom v).val = if y ∈ B.support then v.val else 0 := by
  have e := B.exists_interval.choose_spec
  change ((intervalMap B.exists_interval.choose u).hom v).val = _
  by_cases hy : y ∈ B.support
  · have h : y ∈ B.exists_interval.choose.support := by rwa [e]
    rw [ite_eq_left hy]
    simp only [intervalMap, dite_eq_left h]
    rfl
  · have h : y ∉ B.exists_interval.choose.support := by rwa [e]
    rw [ite_eq_right hy]
    simp only [intervalMap, dite_eq_right h]
    rfl

private theorem bar_coeff_zero {k : Type} [Field k] (B : HalfOpenBar) {x : Grade 1}
    (hx : x ∉ B.support) (v : (B.module k).obj x) : v.val = 0 := by
  have e := B.exists_interval.choose_spec
  have h : x ∉ B.exists_interval.choose.support := by rwa [e]
  have hbot : intervalValue k B.exists_interval.choose x ≤ (⊥ : Submodule k k) := by
    unfold intervalValue
    rw [ite_eq_right h]
  exact (Submodule.mem_bot k).mp (hbot v.property)

private theorem diagonal_presents {k : Type} [Field k] {r c : ℕ} (f : Labels 1 r c)
    (d : Fin c → Option (Fin r))
    (hd : ∀ j l i, d j = some i → d l = some i → j = l)
    (hA : f.Homogeneous (fun i j => if d j = some i then (1 : k) else 0))
    {I : Type} [Fintype I] (B : I → HalfOpenBar) (row : I ↪ Fin r)
    (hB : ∀ x i, (f.row i ≤ x ∧ ¬∃ j, d j = some i ∧ f.col j ≤ x) ↔
      ∃ a : I, row a = i ∧ x ∈ (B a).support) :
    f.Presents (fun i j => if d j = some i then (1 : k) else 0) (oneParameterSum k B) := by
  classical
  let G := P2410_22242.free k (Fin r) f.row
  let H := P2410_22242.free k (Fin c) f.col
  let F : I → PM 1 k := fun a => (B a).module k
  let A : Matrix (Fin r) (Fin c) k := fun i j => if d j = some i then 1 else 0
  let D : H ⟶ G := f.relation A hA
  have hD (x : Grade 1) (v : H.obj x) (i : Fin r) :
      (((D.app x).hom v).val i) = ∑ j, if d j = some i then v.val j else 0 := by
    rw [relation_coeff f A hA x v i]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : d j = some i <;> simp [A, h]
  have hhit (x : Grade 1) (v : H.obj x) {i : Fin r} {j : Fin c} (h : d j = some i) :
      ((D.app x).hom v).val i = v.val j := by
    rw [hD, Finset.sum_eq_single j]
    · rw [ite_eq_left h]
    · intro l _ hl
      rw [ite_eq_right (fun h' => hl (hd l j i h' h))]
    · simp
  have hmiss (x : Grade 1) (v : H.obj x) {i : Fin r}
      (h : ¬∃ j, d j = some i ∧ f.col j ≤ x) : ((D.app x).hom v).val i = 0 := by
    rw [hD]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : d j = some i
    · rw [ite_eq_left hj]
      exact (Finsupp.mem_supported' k v.val).mp v.property j (fun h' => h ⟨j, hj, h'⟩)
    · rw [ite_eq_right hj]
  let q (a : I) : G ⟶ F a := {
    app := fun x => ModuleCat.ofHom <|
      LinearMap.codRestrict (intervalValue k (B a).exists_interval.choose x)
        ((if x ∈ (B a).support then Finsupp.lapply (row a) else 0).comp
          (Finsupp.supported k k {i | f.row i ≤ x}).subtype) (fun v => by
          unfold intervalValue
          rw [(B a).exists_interval.choose_spec]
          by_cases hx : x ∈ (B a).support
          · rw [ite_eq_left hx]
            exact Submodule.mem_top
          · rw [ite_eq_right hx, ite_eq_right hx]
            exact (Submodule.mem_bot k).mpr (LinearMap.zero_apply _))
    naturality := by
      intro x y u
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      change (if y ∈ (B a).support then Finsupp.lapply (row a) else 0) v.val =
        (((B a).module k).map u |>.hom _).val
      rw [bar_map_coeff (B a) u]
      change (if y ∈ (B a).support then Finsupp.lapply (row a) else 0) v.val =
        if y ∈ (B a).support then
          (if x ∈ (B a).support then Finsupp.lapply (row a) else 0) v.val else 0
      by_cases hy : y ∈ (B a).support
      · rw [ite_eq_left hy, ite_eq_left hy]
        by_cases hx : x ∈ (B a).support
        · rw [ite_eq_left hx]
        · rw [ite_eq_right hx, LinearMap.zero_apply]
          apply (Finsupp.mem_supported' k v.val).mp v.property
          intro hrow
          obtain ⟨_, hdeath⟩ := (hB y (row a)).mpr ⟨a, rfl, hy⟩
          exact hx (by
            obtain ⟨b, hb, hxb⟩ := (hB x (row a)).mp
              ⟨hrow, fun ⟨j, hj, h⟩ => hdeath ⟨j, hj, h.trans (leOfHom u)⟩⟩
            rwa [row.injective hb] at hxb)
      · rw [ite_eq_right hy, ite_eq_right hy, LinearMap.zero_apply] }
  let π : G ⟶ oneParameterSum k B := biproduct.lift q
  have hπ (x : Grade 1) (v : G.obj x) (a : I) :
      (((biproduct.π F a).app x).hom ((π.app x).hom v)).val =
        if x ∈ (B a).support then v.val (row a) else 0 := by
    have h := congrArg (fun u : G ⟶ F a => ((u.app x).hom v).val) (biproduct.lift_π q a)
    change (((biproduct.π F a).app x).hom ((π.app x).hom v)).val = _ at h
    rw [h]
    change (if x ∈ (B a).support then Finsupp.lapply (row a) else 0) v.val = _
    split <;> rfl
  refine ⟨hA, π, ?_, ?_⟩
  · intro x y
    let w : Fin r →₀ k := Finsupp.equivFunOnFinite.symm
      (fun i => if hi : ∃ a : I, row a = i then (((biproduct.π F hi.choose).app x).hom y).val else 0)
    have hw (i : Fin r) : w i = if hi : ∃ a : I, row a = i then
        (((biproduct.π F hi.choose).app x).hom y).val else 0 :=
      Finsupp.equivFunOnFinite_symm_apply_apply _ _
    have hp : w ∈ Finsupp.supported k k {i | f.row i ≤ x} := by
      apply (Finsupp.mem_supported' k w).mpr
      intro i hi
      rw [hw]
      split
      · rename_i h
        exact bar_coeff_zero (B h.choose) (fun hx => hi ((hB x i).mpr ⟨h.choose, h.choose_spec, hx⟩).1) _
      · rfl
    refine ⟨⟨w, hp⟩, oneParameterSum_point_ext B x fun a => ?_⟩
    apply Subtype.ext
    rw [hπ x ⟨w, hp⟩ a]
    split
    · change w (row a) = _
      rw [hw]
      split
      · rename_i h
        rw [row.injective h.choose_spec]
      · rename_i h
        exact (h ⟨a, rfl⟩).elim
    · rename_i hx
      exact (bar_coeff_zero (B a) hx _).symm
  · intro x
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      apply LinearMap.mem_ker.mpr
      apply oneParameterSum_point_ext B x
      intro a
      apply Subtype.ext
      change (((biproduct.π F a).app x).hom ((π.app x).hom ((D.app x).hom w))).val =
        (((biproduct.π F a).app x).hom (0 : (⨁ F).obj x)).val
      rw [hπ x _ a, map_zero]
      split
      · rename_i hx
        exact hmiss x w ((hB x (row a)).mpr ⟨a, rfl, hx⟩).2
      · rfl
    · intro hv
      have hv' := LinearMap.mem_ker.mp hv
      let w : Fin c →₀ k := Finsupp.equivFunOnFinite.symm (fun j =>
        if f.col j ≤ x then (d j).elim 0 v.val else 0)
      have hw (j : Fin c) : w j = if f.col j ≤ x then (d j).elim 0 v.val else 0 :=
        Finsupp.equivFunOnFinite_symm_apply_apply _ _
      have hp : w ∈ Finsupp.supported k k {j | f.col j ≤ x} :=
        (Finsupp.mem_supported' k w).mpr (fun j hj => (hw j).trans (ite_eq_right hj))
      refine ⟨⟨w, hp⟩, ?_⟩
      apply Subtype.ext
      ext i
      by_cases hi : ∃ j, d j = some i ∧ f.col j ≤ x
      · obtain ⟨j, hj, hx⟩ := hi
        rw [hhit x ⟨w, hp⟩ hj]
        change w j = v.val i
        rw [hw, ite_eq_left hx, hj]
        rfl
      · rw [hmiss x ⟨w, hp⟩ hi]
        by_cases hx : f.row i ≤ x
        · obtain ⟨a, ha, has⟩ := (hB x i).mp ⟨hx, hi⟩
          have h := hπ x v a
          have hzero : (((biproduct.π F a).app x).hom ((π.app x).hom v)).val = 0 := by
            let p : (oneParameterSum k B).obj x →ₗ[k] (F a).obj x := ((biproduct.π F a).app x).hom
            have e : p ((π.app x).hom v) = 0 := (congrArg p hv').trans p.map_zero
            exact congrArg Subtype.val e
          rw [hzero, ite_eq_left has, ha] at h
          exact h
        · exact ((Finsupp.mem_supported' k v.val).mp v.property i hx).symm

private theorem diagonal_bar_labels {k : Type} [Field k] {r c : ℕ} {f : Labels 1 r c}
    {d : Fin c → Option (Fin r)} (hd : ∀ j l i, d j = some i → d l = some i → j = l)
    {M : PM 1 k} (hM : f.Presents (fun i j => if d j = some i then 1 else 0) M) :
    ∃ (s : Finset (Fin r)) (B : ↥s → HalfOpenBar),
      (∀ i : ↥s, (B i).birth = f.row i 0) ∧
      (∀ (i : ↥s) j, d j = some i.val → (B i).death = f.col j 0) ∧
      (∀ i : ↥s, (∀ j, d j ≠ some i.val) → (B i).death = ⊤) ∧
      (∀ i ∉ s, ∃ j, d j = some i ∧ f.row i 0 = f.col j 0) ∧
      Nonempty (M ≅ oneParameterSum k B) := by
  classical
  let death (i : Fin r) : WithTop ℝ := if h : ∃ j, d j = some i then (f.col h.choose 0 : ℝ) else ⊤
  have at_col (i : Fin r) (j : Fin c) (h : d j = some i) : death i = f.col j 0 := by
    have hn : ∃ l, d l = some i := ⟨j, h⟩
    dsimp only [death]
    rw [dite_eq_left hn, hd hn.choose j i hn.choose_spec h]
  have death_bound (x : Grade 1) (i : Fin r) :
      (x 0 : WithTop ℝ) < death i ↔ ¬∃ j, d j = some i ∧ f.col j ≤ x := by
    constructor
    · intro h ⟨j, hj, hx⟩
      rw [at_col i j hj, WithTop.coe_lt_coe] at h
      exact h.not_ge (hx 0)
    · intro h
      by_cases hi : ∃ j, d j = some i
      · rw [at_col i hi.choose hi.choose_spec, WithTop.coe_lt_coe, lt_iff_not_ge]
        exact fun hn => h ⟨hi.choose, hi.choose_spec, oneGrade_le hn⟩
      · dsimp only [death]
        rw [dite_eq_right hi]
        exact WithTop.coe_lt_top _
  let s := Finset.univ.filter (fun i => (f.row i 0 : WithTop ℝ) < death i)
  let B (i : ↥s) : HalfOpenBar := ⟨f.row i 0, death i, (Finset.mem_filter.mp i.property).2⟩
  let row : ↥s ↪ Fin r := ⟨Subtype.val, Subtype.val_injective⟩
  have hsupp (x : Grade 1) (i : Fin r) : (f.row i ≤ x ∧ ¬∃ j, d j = some i ∧ f.col j ≤ x) ↔
      ∃ a : ↥s, row a = i ∧ x ∈ (B a).support := by
    constructor
    · intro ⟨hrow, hcol⟩
      have hlt := (death_bound x i).mpr hcol
      have hi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (WithTop.coe_le_coe.mpr (hrow 0)).trans_lt hlt⟩
      exact ⟨⟨i, hi⟩, rfl, hrow 0, hlt⟩
    · rintro ⟨⟨a, ha⟩, h, hx⟩
      change a = i at h
      subst a
      exact ⟨oneGrade_le hx.1, (death_bound x i).mp hx.2⟩
  refine ⟨s, B, fun _ => rfl, fun i j h => at_col i j h, ?_, ?_, ?_⟩
  · intro i h
    change death i = ⊤
    dsimp only [death]
    rw [dite_eq_right (fun ⟨j, hj⟩ => h j hj)]
  · intro i hi
    have hle : death i ≤ (f.row i 0 : WithTop ℝ) := le_of_not_gt
      (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have e : ∃ j, d j = some i := by
      by_contra hn
      dsimp only [death] at hle
      rw [dite_eq_right hn] at hle
      exact (WithTop.coe_lt_top _).not_ge hle
    refine ⟨e.choose, e.choose_spec, le_antisymm ?_ ?_⟩
    · exact hM.choose i e.choose (by simp [e.choose_spec]) 0
    · rwa [at_col i e.choose e.choose_spec, WithTop.coe_le_coe] at hle
  · exact same_presentation_iso hM (diagonal_presents f d hd hM.choose B row hsupp)

/-- Section 6.3, p. 15. Finite presentations in one parameter give finite decompositions
into half-open bars. Results used: finite-chain interval decomposition. -/
theorem oneParameter_interval_decomposition {k : Type} [Field k] {M : PM 1 k}
    (hM : FinitelyPresented M) :
    ∃ (I : Type) (_ : Fintype I) (B : I → HalfOpenBar), Nonempty (M ≅ oneParameterSum k B) := by
  obtain ⟨_, _, f, _, hf⟩ := presentation_matrix hM
  obtain ⟨_, hd, hQ, _⟩ := compatible_diagonal hf hf (fun _ _ _ h => h)
  obtain ⟨s, B, _, _, _, _, e⟩ := diagonal_bar_labels hd hQ
  exact ⟨↥s, inferInstance, B, e⟩

def endpointDist : WithTop ℝ → WithTop ℝ → ℝ≥0∞
  | none, none => 0
  | none, some _ => ⊤
  | some _, none => ⊤
  | some a, some b => edist a b

def barWasserstein {I J : Type} [Fintype I] [Fintype J] (B : I → HalfOpenBar)
    (C : J → HalfOpenBar) : ℝ≥0∞ :=
  ⨅ (s : Finset I) (t : Finset J) (e : ↥s ≃ ↥t),
    (∑ i : ↥s, (edist (B i).birth (C (e i)).birth + endpointDist (B i).death (C (e i)).death)) +
    (∑ i ∈ Finset.univ \ s, endpointDist (B i).birth (B i).death) +
    (∑ j ∈ Finset.univ \ t, endpointDist (C j).birth (C j).death)

private theorem padded_presents {k : Type} [Field k] {I L H : Type} [Fintype I]
    {r c : ℕ} (e : L ≃ Fin r) (q : H ≃ Fin c) (ρ : I ↪ L) (δ : H ↪ L)
    (B : I → HalfOpenBar) (b : L → ℝ) (d : H → ℝ) (hbd : ∀ j, b (δ j) ≤ d j)
    (hB : ∀ x l, (b l ≤ x 0 ∧ ¬∃ j, δ j = l ∧ d j ≤ x 0) ↔
      ∃ i, ρ i = l ∧ x ∈ (B i).support) :
    (⟨fun i _ => b (e.symm i), fun j _ => d (q.symm j)⟩ : Labels 1 r c).Presents
      (Matrix.of (fun i j => if e (δ (q.symm j)) = i then (1 : k) else 0)) (oneParameterSum k B) := by
  classical
  let f : Labels 1 r c := ⟨fun i _ => b (e.symm i), fun j _ => d (q.symm j)⟩
  let kill (j : Fin c) : Option (Fin r) := some (e (δ (q.symm j)))
  let live := ρ.trans e.toEmbedding
  have hkill (j l : Fin c) (i : Fin r) (h : kill j = some i) (h' : kill l = some i) : j = l :=
    q.symm.injective (δ.injective (e.injective (Option.some.inj (h.trans h'.symm))))
  have hA : f.Homogeneous (fun i j => if kill j = some i then (1 : k) else 0) := by
    intro i j h
    have eq : e (δ (q.symm j)) = i := by
      by_contra hn
      exact h (ite_eq_right (fun he => hn (Option.some.inj he)))
    subst i
    apply oneGrade_le
    change b (e.symm (e (δ (q.symm j)))) ≤ d (q.symm j)
    rw [e.symm_apply_apply]
    exact hbd (q.symm j)
  have hs (x : Grade 1) (i : Fin r) :
      (f.row i ≤ x ∧ ¬∃ j, kill j = some i ∧ f.col j ≤ x) ↔
      ∃ a : I, live a = i ∧ x ∈ (B a).support := by
    have h₁ : f.row i ≤ x ↔ b (e.symm i) ≤ x 0 :=
      ⟨fun h => h 0, fun h => oneGrade_le (x := f.row i) (y := x) h⟩
    have h₂ : (∃ j, kill j = some i ∧ f.col j ≤ x) ↔ ∃ j, δ j = e.symm i ∧ d j ≤ x 0 := by
      constructor
      · rintro ⟨j, hj, hx⟩
        refine ⟨q.symm j, e.injective ((Option.some.inj hj).trans (e.apply_symm_apply _).symm), hx 0⟩
      · rintro ⟨j, hj, hx⟩
        refine ⟨q j, ?_, ?_⟩
        · change some (e (δ (q.symm (q j)))) = some i
          rw [q.symm_apply_apply, hj, e.apply_symm_apply]
        · apply oneGrade_le
          change d (q.symm (q j)) ≤ x 0
          rwa [q.symm_apply_apply]
    rw [h₁, h₂, hB]
    constructor
    · rintro ⟨a, ha, hx⟩
      exact ⟨a, (congrArg e ha).trans (e.apply_symm_apply _), hx⟩
    · rintro ⟨a, ha, hx⟩
      exact ⟨a, e.injective (ha.trans (e.apply_symm_apply _).symm), hx⟩
  have he : Matrix.of (fun i j => if e (δ (q.symm j)) = i then (1 : k) else 0) =
      Matrix.of (fun i j => if kill j = some i then (1 : k) else 0) := by
    ext i j
    change (if e (δ (q.symm j)) = i then (1 : k) else 0) = if some (e (δ (q.symm j))) = some i then 1 else 0
    simp only [Option.some.injEq]
  change f.Presents _ _
  rw [he]
  exact diagonal_presents f kill hkill hA B live hs

private theorem padded_distance {k : Type} [Field k] {I J L H : Type}
    [Fintype I] [Fintype J] [Fintype L] [Fintype H] (ρ : I ↪ L) (σ : J ↪ L) (δ : H ↪ L)
    (B : I → HalfOpenBar) (C : J → HalfOpenBar) (b b' : L → ℝ) (d d' : H → ℝ)
    (hbd : ∀ j, b (δ j) ≤ d j) (hbd' : ∀ j, b' (δ j) ≤ d' j)
    (hB : ∀ x l, (b l ≤ x 0 ∧ ¬∃ j, δ j = l ∧ d j ≤ x 0) ↔
      ∃ i, ρ i = l ∧ x ∈ (B i).support)
    (hC : ∀ x l, (b' l ≤ x 0 ∧ ¬∃ j, δ j = l ∧ d' j ≤ x 0) ↔
      ∃ i, σ i = l ∧ x ∈ (C i).support) :
    presentationDist (oneParameterSum k B) (oneParameterSum k C) ≤
      (∑ l, edist (b l) (b' l)) + ∑ j, edist (d j) (d' j) := by
  classical
  let e := Fintype.equivFin L
  let q := Fintype.equivFin H
  let A := Matrix.of (fun i j => if e (δ (q.symm j)) = i then (1 : k) else 0)
  let f : Labels 1 (Fintype.card L) (Fintype.card H) := ⟨fun i _ => b (e.symm i), fun j _ => d (q.symm j)⟩
  let g : Labels 1 (Fintype.card L) (Fintype.card H) := ⟨fun i _ => b' (e.symm i), fun j _ => d' (q.symm j)⟩
  have hMf : f.Presents A (oneParameterSum k B) := padded_presents e q ρ δ B b d hbd hB
  have hNg : g.Presents A (oneParameterSum k C) := padded_presents e q σ δ C b' d' hbd' hC
  calc
    _ ≤ rawPresentationDist (oneParameterSum k B) (oneParameterSum k C) :=
      (presentationDist_isExtendedPseudodistance 1 k).2 _ _
    _ ≤ (f.cost g : ℝ≥0∞) :=
      iInf_le_of_le _ (iInf_le_of_le _ (iInf_le_of_le A (iInf_le_of_le f (iInf_le_of_le g
        (iInf_le_of_le hMf (iInf_le_of_le hNg le_rfl))))))
    _ = _ := by
      simp only [Labels.cost, ENNReal.coe_add, ENNReal.ofNNReal_finsetSum, l1, Fin.sum_univ_one]
      change (∑ i, (nndist (b (e.symm i)) (b' (e.symm i)) : ℝ≥0∞)) +
        (∑ j, (nndist (d (q.symm j)) (d' (q.symm j)) : ℝ≥0∞)) = _
      simp only [← edist_nndist]
      exact congrArg₂ (· + ·) (Equiv.sum_comp e.symm (fun l => edist (b l) (b' l)))
        (Equiv.sum_comp q.symm (fun j => edist (d j) (d' j)))

private theorem endpointDist_coe_coe (x y : ℝ) : endpointDist x y = edist x y := rfl

private theorem endpointDist_symm (x y : WithTop ℝ) : endpointDist x y = endpointDist y x := by
  cases x <;> cases y <;> simp [endpointDist, edist_comm]

private theorem endpointDist_top_right {x : WithTop ℝ} (h : x ≠ ⊤) : endpointDist x ⊤ = ⊤ := by
  obtain ⟨a, rfl⟩ := WithTop.ne_top_iff_exists.mp h
  rfl

private theorem endpointDist_eq_zero_of_top (x : WithTop ℝ) (h : x = ⊤) : endpointDist x x = 0 := by
  subst x
  rfl

private theorem padded_support {I L : Type} (ρ : I ↪ L) (B : I → HalfOpenBar)
    (b : L → ℝ) (D : L → WithTop ℝ) (hB : ∀ i, b (ρ i) = (B i).birth ∧ D (ρ i) = (B i).death)
    (h0 : ∀ l, (¬∃ i, ρ i = l) → D l = b l) (x : Grade 1) (l : L) :
    (b l ≤ x 0 ∧ (x 0 : WithTop ℝ) < D l) ↔ ∃ i, ρ i = l ∧ x ∈ (B i).support := by
  constructor
  · intro h
    by_cases he : ∃ i, ρ i = l
    · obtain ⟨i, rfl⟩ := he
      exact ⟨i, rfl, (hB i).1 ▸ h.1, (hB i).2 ▸ h.2⟩
    · rw [h0 l he, WithTop.coe_lt_coe] at h
      exact (h.2.not_ge h.1).elim
  · rintro ⟨i, rfl, hi⟩
    rw [(hB i).1, (hB i).2]
    exact hi

private theorem padded_endpoint_distance {k : Type} [Field k] {I J L : Type}
    [Fintype I] [Fintype J] [Fintype L] (ρ : I ↪ L) (σ : J ↪ L)
    (B : I → HalfOpenBar) (C : J → HalfOpenBar) (b b' : L → ℝ) (D D' : L → WithTop ℝ)
    (hTop : ∀ l, D l = ⊤ ↔ D' l = ⊤)
    (hbd : ∀ l, (b l : WithTop ℝ) ≤ D l) (hbd' : ∀ l, (b' l : WithTop ℝ) ≤ D' l)
    (hB : ∀ x l, (b l ≤ x 0 ∧ (x 0 : WithTop ℝ) < D l) ↔ ∃ i, ρ i = l ∧ x ∈ (B i).support)
    (hC : ∀ x l, (b' l ≤ x 0 ∧ (x 0 : WithTop ℝ) < D' l) ↔ ∃ i, σ i = l ∧ x ∈ (C i).support) :
    presentationDist (oneParameterSum k B) (oneParameterSum k C) ≤
      ∑ l, (edist (b l) (b' l) + endpointDist (D l) (D' l)) := by
  classical
  let H := {l : L // D l ≠ ⊤}
  let δ : H ↪ L := ⟨Subtype.val, Subtype.val_injective⟩
  let d (j : H) := (WithTop.ne_top_iff_exists.mp j.property).choose
  let d' (j : H) := (WithTop.ne_top_iff_exists.mp (fun h => j.property ((hTop j).mpr h))).choose
  have hd (j : H) : (d j : WithTop ℝ) = D j := (WithTop.ne_top_iff_exists.mp j.property).choose_spec
  have hd' (j : H) : (d' j : WithTop ℝ) = D' j :=
    (WithTop.ne_top_iff_exists.mp (fun h => j.property ((hTop j).mpr h))).choose_spec
  have re (E : L → WithTop ℝ) (a : H → ℝ) (hp : ∀ j : H, (a j : WithTop ℝ) = E j)
      (hq : ∀ l, D l = ⊤ → E l = ⊤) (x : ℝ) (l : L) :
      (x : WithTop ℝ) < E l ↔ ¬ ∃ j, δ j = l ∧ a j ≤ x := by
    constructor
    · rintro ht ⟨j, hj, hx⟩
      change j.val = l at hj
      rw [← hj, ← hp j, WithTop.coe_lt_coe] at ht
      exact ht.not_ge hx
    · intro ht
      by_cases hl : D l = ⊤
      · rw [hq l hl]
        exact WithTop.coe_lt_top _
      · let j : H := ⟨l, hl⟩
        change (x : WithTop ℝ) < E j
        rw [← hp j, WithTop.coe_lt_coe, lt_iff_not_ge]
        exact fun hx => ht ⟨j, rfl, hx⟩
  refine (padded_distance ρ σ δ B C b b' d d' (fun j => ?_) (fun j => ?_)
    (fun x l => ?_) (fun x l => ?_)).trans_eq ?_
  · exact WithTop.coe_le_coe.mp ((hd j).symm ▸ hbd j)
  · exact WithTop.coe_le_coe.mp ((hd' j).symm ▸ hbd' j)
  · rw [← re D d hd (fun _ h => h)]
    exact hB x l
  · rw [← re D' d' hd' (fun l => (hTop l).mp)]
    exact hC x l
  · rw [Finset.sum_add_distrib]
    congr 1
    calc
      (∑ j : H, edist (d j) (d' j)) = ∑ j : H, endpointDist (D j) (D' j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← hd j, ← hd' j, endpointDist_coe_coe]
      _ = _ := by
        calc
          _ = ∑ l ∈ Finset.univ.filter (fun l => D l ≠ ⊤), endpointDist (D l) (D' l) :=
            (Finset.sum_subtype _ (fun l => by simp) (fun l => endpointDist (D l) (D' l))).symm
          _ = _ := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro l _
            split_ifs with h
            · rfl
            · simp only [not_not] at h
              rw [h, (hTop l).mp h, endpointDist_eq_zero_of_top _ rfl]

private theorem presentationDist_le_barWasserstein {k : Type} [Field k] {I J : Type}
    [Fintype I] [Fintype J] (B : I → HalfOpenBar) (C : J → HalfOpenBar) :
    presentationDist (oneParameterSum k B) (oneParameterSum k C) ≤ barWasserstein B C := by
  classical
  refine le_iInf fun s => le_iInf fun t => le_iInf fun e => ?_
  let s' := Finset.univ \ s
  let t' := Finset.univ \ t
  let L := ↥s ⊕ (↥s' ⊕ ↥t')
  let W := (∑ i : ↥s, (edist (B i).birth (C (e i)).birth + endpointDist (B i).death (C (e i)).death)) +
    (∑ i ∈ s', endpointDist (B i).birth (B i).death) +
    (∑ j ∈ t', endpointDist (C j).birth (C j).death)
  change _ ≤ W
  by_cases hW : W = ⊤
  · rw [hW]
    exact le_top
  have s_mem (i : I) (h : i ∉ s) : i ∈ s' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩
  have t_mem (j : J) (h : j ∉ t) : j ∈ t' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩
  have s_not (i : ↥s') : i.val ∉ s := (Finset.mem_sdiff.mp i.property).2
  have t_not (j : ↥t') : j.val ∉ t := (Finset.mem_sdiff.mp j.property).2
  let p (i : I) : L := if h : i ∈ s then Sum.inl ⟨i, h⟩ else Sum.inr (Sum.inl ⟨i, s_mem i h⟩)
  let q (j : J) : L := if h : j ∈ t then Sum.inl (e.symm ⟨j, h⟩) else Sum.inr (Sum.inr ⟨j, t_mem j h⟩)
  have p_matched (i : ↥s) : p i = Sum.inl i := dite_eq_left i.property
  have p_unmatched (i : ↥s') : p i = Sum.inr (Sum.inl i) := dite_eq_right (s_not i)
  have q_matched (i : ↥s) : q (e i) = Sum.inl i := by
    dsimp only [q]
    rw [dite_eq_left (e i).property, e.symm_apply_apply]
  have q_unmatched (j : ↥t') : q j = Sum.inr (Sum.inr j) := dite_eq_right (t_not j)
  let P : L → Option I := Sum.elim (fun i : ↥s => some i.val)
    (Sum.elim (fun i : ↥s' => some i.val) (fun _ => none))
  let Q : L → Option J := Sum.elim (fun i : ↥s => some (e i).val)
    (Sum.elim (fun _ => none) (fun j : ↥t' => some j.val))
  have hp (i : I) : P (p i) = some i := by
    by_cases h : i ∈ s
    · rw [p_matched ⟨i, h⟩]; rfl
    · rw [p_unmatched ⟨i, s_mem i h⟩]; rfl
  have hq (j : J) : Q (q j) = some j := by
    by_cases h : j ∈ t
    · let i := e.symm ⟨j, h⟩
      have he : (e i).val = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, h⟩)
      rw [← he, q_matched i]; rfl
    · rw [q_unmatched ⟨j, t_mem j h⟩]; rfl
  let ρ : I ↪ L := ⟨p, fun i i' h => Option.some.inj ((hp i).symm.trans ((congrArg P h).trans (hp i')))⟩
  let σ : J ↪ L := ⟨q, fun j j' h => Option.some.inj ((hq j).symm.trans ((congrArg Q h).trans (hq j')))⟩
  let b : L → ℝ := Sum.elim (fun i => (B i).birth)
    (Sum.elim (fun i => (B i).birth) (fun j => (C j).birth))
  let b' : L → ℝ := Sum.elim (fun i => (C (e i)).birth)
    (Sum.elim (fun i => (B i).birth) (fun j => (C j).birth))
  let D : L → WithTop ℝ := Sum.elim (fun i => (B i).death)
    (Sum.elim (fun i => (B i).death) (fun j => (C j).birth))
  let D' : L → WithTop ℝ := Sum.elim (fun i => (C (e i)).death)
    (Sum.elim (fun i => (B i).birth) (fun j => (C j).death))
  have hB (i : I) : b (ρ i) = (B i).birth ∧ D (ρ i) = (B i).death := by
    change b (p i) = _ ∧ D (p i) = _
    by_cases h : i ∈ s
    · rw [p_matched ⟨i, h⟩]; exact ⟨rfl, rfl⟩
    · rw [p_unmatched ⟨i, s_mem i h⟩]; exact ⟨rfl, rfl⟩
  have hC (j : J) : b' (σ j) = (C j).birth ∧ D' (σ j) = (C j).death := by
    change b' (q j) = _ ∧ D' (q j) = _
    by_cases h : j ∈ t
    · let i := e.symm ⟨j, h⟩
      have he : (e i).val = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, h⟩)
      rw [← he, q_matched i]; exact ⟨rfl, rfl⟩
    · rw [q_unmatched ⟨j, t_mem j h⟩]; exact ⟨rfl, rfl⟩
  have hB0 (l : L) (h : ¬∃ i, ρ i = l) : D l = b l := by
    rcases l with i | i | j
    · exact (h ⟨i, p_matched i⟩).elim
    · exact (h ⟨i, p_unmatched i⟩).elim
    · rfl
  have hC0 (l : L) (h : ¬∃ j, σ j = l) : D' l = b' l := by
    rcases l with i | i | j
    · exact (h ⟨e i, q_matched i⟩).elim
    · rfl
    · exact (h ⟨j, q_unmatched j⟩).elim
  have hbd (l : L) : (b l : WithTop ℝ) ≤ D l := by
    rcases l with i | i | j
    · exact (B i).nonempty.le
    · exact (B i).nonempty.le
    · exact le_rfl
  have hbd' (l : L) : (b' l : WithTop ℝ) ≤ D' l := by
    rcases l with i | i | j
    · exact (C (e i)).nonempty.le
    · exact le_rfl
    · exact (C j).nonempty.le
  have hcost : (∑ l, (edist (b l) (b' l) + endpointDist (D l) (D' l))) = W := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    change (∑ i : ↥s, (edist (B i).birth (C (e i)).birth + endpointDist (B i).death (C (e i)).death)) +
      ((∑ i : ↥s', (edist (B i).birth (B i).birth + endpointDist (B i).death (B i).birth)) +
       ∑ j : ↥t', (edist (C j).birth (C j).birth + endpointDist (C j).birth (C j).death)) = W
    simp only [edist_self, zero_add, add_assoc, W]
    rw [Finset.sum_coe_sort s' (fun i => endpointDist (B i).death (B i).birth),
      Finset.sum_coe_sort t' (fun j => endpointDist (C j).birth (C j).death)]
    congr 2
    exact Finset.sum_congr rfl (fun i _ => endpointDist_symm _ _)
  have hn (l : L) : endpointDist (D l) (D' l) ≠ ⊤ := by
    intro he
    apply hW
    rw [← hcost, eq_top_iff]
    exact le_trans (by rw [he, add_top]) (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ l))
  have hTop (l : L) : D l = ⊤ ↔ D' l = ⊤ := by
    constructor
    · intro h
      by_contra hh
      apply hn l
      rw [h, endpointDist_symm, endpointDist_top_right hh]
    · intro h
      by_contra hh
      apply hn l
      rw [h, endpointDist_top_right hh]
  exact (padded_endpoint_distance ρ σ B C b b' D D' hTop hbd hbd'
    (padded_support ρ B b D hB hB0) (padded_support σ C b' D' hC hC0)).trans_eq hcost

private theorem barWasserstein_le_slots {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    (B : I → HalfOpenBar) (C : J → HalfOpenBar) (ρ : I ↪ L) (σ : J ↪ L) (w : L → ℝ≥0∞)
    (hBC : ∀ i j, ρ i = σ j →
      edist (B i).birth (C j).birth + endpointDist (B i).death (C j).death ≤ w (ρ i))
    (hB : ∀ i, (¬∃ j, ρ i = σ j) → endpointDist (B i).birth (B i).death ≤ w (ρ i))
    (hC : ∀ j, (¬∃ i, ρ i = σ j) → endpointDist (C j).birth (C j).death ≤ w (σ j)) :
    barWasserstein B C ≤ ∑ l, w l := by
  classical
  let s := Finset.univ.filter (fun i => ∃ j, ρ i = σ j)
  let t := Finset.univ.filter (fun j => ∃ i, ρ i = σ j)
  have si (i : ↥s) : ∃ j, ρ i = σ j := (Finset.mem_filter.mp i.property).2
  have tj (j : ↥t) : ∃ i, ρ i = σ j := (Finset.mem_filter.mp j.property).2
  let e₀ (i : ↥s) : ↥t := ⟨(si i).choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, (si i).choose_spec⟩⟩
  have he (i : ↥s) : ρ i = σ (e₀ i) := (si i).choose_spec
  let e : ↥s ≃ ↥t := Equiv.ofBijective e₀ ⟨fun i i' h => Subtype.ext (ρ.injective
    ((he i).trans ((congrArg (fun j : ↥t => σ j) h).trans (he i').symm))), fun j => by
      obtain ⟨i, hi⟩ := tj j
      let a : ↥s := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hi⟩⟩
      exact ⟨a, Subtype.ext (σ.injective ((he a).symm.trans hi))⟩⟩
  have hs (i : I) (hi : i ∈ Finset.univ \ s) : ¬∃ j, ρ i = σ j :=
    fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have ht (j : J) (hj : j ∈ Finset.univ \ t) : ¬∃ i, ρ i = σ j :=
    fun h => (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hall : Disjoint (Finset.univ.map ρ) ((Finset.univ \ t).map σ) := by
    rw [Finset.disjoint_left]
    intro l hl hl'
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hl
    obtain ⟨j, hj, hj'⟩ := Finset.mem_map.mp hl'
    exact ht j hj ⟨i, hi.trans hj'.symm⟩
  calc
    _ ≤ (∑ i : ↥s, (edist (B i).birth (C (e i)).birth + endpointDist (B i).death (C (e i)).death)) +
        (∑ i ∈ Finset.univ \ s, endpointDist (B i).birth (B i).death) +
        (∑ j ∈ Finset.univ \ t, endpointDist (C j).birth (C j).death) :=
      iInf_le_of_le s (iInf_le_of_le t (iInf_le _ e))
    _ ≤ (∑ i : ↥s, w (ρ i)) + (∑ i ∈ Finset.univ \ s, w (ρ i)) +
        ∑ j ∈ Finset.univ \ t, w (σ j) := by
      exact add_le_add (add_le_add (Finset.sum_le_sum fun i _ => hBC i (e i) (he i))
        (Finset.sum_le_sum fun i hi => hB i (hs i hi))) (Finset.sum_le_sum fun j hj => hC j (ht j hj))
    _ = ∑ l ∈ (Finset.univ.map ρ) ∪ (Finset.univ \ t).map σ, w l := by
      rw [Finset.sum_union hall, Finset.sum_map, Finset.sum_map, Finset.sum_coe_sort s (fun i => w (ρ i)),
        add_comm (∑ i ∈ s, w (ρ i)), Finset.sum_sdiff (Finset.subset_univ s)]
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem barWasserstein_le_padded {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    (B : I → HalfOpenBar) (C : J → HalfOpenBar) (ρ : I ↪ L) (σ : J ↪ L)
    (b b' : L → ℝ) (D D' : L → WithTop ℝ)
    (hB : ∀ i, b (ρ i) = (B i).birth ∧ D (ρ i) = (B i).death)
    (hC : ∀ j, b' (σ j) = (C j).birth ∧ D' (σ j) = (C j).death)
    (hB0 : ∀ l, (¬∃ i, ρ i = l) → D l = b l)
    (hC0 : ∀ l, (¬∃ j, σ j = l) → D' l = b' l) :
    barWasserstein B C ≤ ∑ l, (edist (b l) (b' l) + endpointDist (D l) (D' l)) := by
  refine barWasserstein_le_slots B C ρ σ _ ?_ ?_ ?_
  · intro i j h
    rw [(hB i).1, (hB i).2, h, (hC j).1, (hC j).2]
  · intro i h
    rw [(hB i).1, (hB i).2, hC0 _ (fun ⟨j, hj⟩ => h ⟨j, hj.symm⟩)]
    by_cases ht : (B i).death = ⊤
    · rw [ht]
      change (⊤ : ℝ≥0∞) ≤ edist (B i).birth (b' (ρ i)) + ⊤
      rw [add_top]
    · obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp ht
      rw [← hd, endpointDist_coe_coe, endpointDist_coe_coe, edist_comm d]
      exact edist_triangle _ _ _
  · intro j h
    rw [(hC j).1, (hC j).2, hB0 _ h]
    by_cases ht : (C j).death = ⊤
    · rw [ht, endpointDist_top_right WithTop.coe_ne_top, endpointDist_top_right WithTop.coe_ne_top, add_top]
    · obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp ht
      rw [← hd, endpointDist_coe_coe, endpointDist_coe_coe, edist_comm (b (σ j))]
      exact edist_triangle _ _ _

private theorem bar_support_injective : Function.Injective HalfOpenBar.support := by
  intro B C h
  have hb (X : HalfOpenBar) : (fun _ => X.birth : Grade 1) ∈ X.support := ⟨le_rfl, X.nonempty⟩
  have hc := hb B
  rw [h] at hc
  have hd := hb C
  rw [← h] at hd
  have hab : B.birth = C.birth := le_antisymm hd.1 hc.1
  have order (X Y : HalfOpenBar) (hb' : X.birth = Y.birth) (hs : X.support = Y.support) : X.death ≤ Y.death := by
    by_contra! ht
    obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt ht)
    have hmem : (fun _ => d : Grade 1) ∈ X.support := ⟨WithTop.coe_le_coe.mp
      (by rw [hd, hb']; exact Y.nonempty.le), hd.symm ▸ ht⟩
    rw [hs] at hmem
    exact hmem.2.ne hd
  have had := le_antisymm (order B C hab h) (order C B hab.symm h.symm)
  cases B
  cases C
  congr

private theorem bar_occurrences {k : Type} [Field k] {I : Type} [Fintype I] (B : I → HalfOpenBar) :
    ∃ (S : IntervalBarcode 1) (e : I ≃ S),
      (∀ i, (intervalGrade (e i)).support = (B i).support) ∧ IsIntervalBarcode (oneParameterSum k B) S := by
  classical
  let m : Multiset I := (Finset.univ : Finset I).val
  let F (i : I) : GradeInterval 1 := (B i).exists_interval.choose
  have mcount (i : I) : m.count i = 1 := Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ i)
  let e₀ : I ≃ m := {
    toFun := fun i => Multiset.mkToType m i ⟨0, by rw [mcount]; decide⟩
    invFun := fun i => i.1
    left_inv := fun _ => rfl
    right_inv := fun ⟨i, j⟩ => by
      have h : j.val = 0 := Nat.lt_one_iff.mp (j.isLt.trans_le (mcount i).le)
      change (⟨i, ⟨0, _⟩⟩ : m.ToType) = ⟨i, j⟩
      exact congrArg (Sigma.mk i) (Fin.ext h.symm) }
  let S : IntervalBarcode 1 := m.map F
  let e : I ≃ S := e₀.trans (m.mapEquiv F)
  have he (i : I) : intervalGrade (e i) = F i := by
    change ((m.mapEquiv F (e₀ i) : S) : GradeInterval 1) = F i
    rw [Multiset.mapEquiv_apply]
  refine ⟨S, e, fun i => (congrArg GradeInterval.support (he i)).trans (B i).exists_interval.choose_spec, ?_⟩
  exact ⟨biproduct.whiskerEquiv e (fun i => eqToIso (congrArg (intervalModule k) (he i)))⟩

private theorem bar_sums_iso_reindex {k : Type} [Field k] {I J : Type} [Fintype I] [Fintype J]
    (B : I → HalfOpenBar) (C : J → HalfOpenBar) (h : Nonempty (oneParameterSum k B ≅ oneParameterSum k C)) :
    ∃ e : I ≃ J, ∀ i, B i = C (e i) := by
  obtain ⟨S, e, hs, hS⟩ := bar_occurrences (k := k) B
  obtain ⟨T, f, ht, hT⟩ := bar_occurrences (k := k) C
  obtain ⟨g⟩ := h
  have eq : S = T := intervalBarcode_unique hS ⟨g.trans hT.some⟩
  subst T
  refine ⟨e.trans f.symm, fun i => bar_support_injective ?_⟩
  change (B i).support = (C (f.symm (e i))).support
  rw [← hs i, ← ht (f.symm (e i)), f.apply_symm_apply]

private theorem barWasserstein_le_compatible_cost {k : Type} [Field k] {I J : Type}
    [Fintype I] [Fintype J] {r c : ℕ} {A : Matrix (Fin r) (Fin c) k} {f g : Labels 1 r c}
    {M N : PM 1 k} (B : I → HalfOpenBar) (C : J → HalfOpenBar)
    (hMB : Nonempty (M ≅ oneParameterSum k B)) (hNC : Nonempty (N ≅ oneParameterSum k C))
    (hM : f.Presents A M) (hN : g.Presents A N) (hfg : Compatible f.all g.all) :
    barWasserstein B C ≤ (f.cost g : ℝ≥0∞) := by
  classical
  obtain ⟨d, hd, hf, hg⟩ := compatible_diagonal hM hN hfg
  obtain ⟨s, E, hEb, hEd, hEt, hE0, hME⟩ := diagonal_bar_labels hd hf
  obtain ⟨t, F, hFb, hFd, hFt, hF0, hNF⟩ := diagonal_bar_labels hd hg
  obtain ⟨e, he⟩ := bar_sums_iso_reindex B E ⟨hMB.some.symm.trans hME.some⟩
  obtain ⟨q, hq⟩ := bar_sums_iso_reindex C F ⟨hNC.some.symm.trans hNF.some⟩
  let ρ : I ↪ Fin r := e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  let σ : J ↪ Fin r := q.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  let s₀ := Finset.univ.filter (fun i : Fin r => ∃ j, d j = some i)
  have hm (i : Fin r) : i ∈ s₀ ↔ ∃ j, d j = some i := by simp [s₀]
  let p (i : ↥s₀) : Fin c := ((hm i).mp i.property).choose
  have hp (i : ↥s₀) : d (p i) = some i.val := ((hm i).mp i.property).choose_spec
  let D (L : Labels 1 r c) (i : Fin r) : WithTop ℝ :=
    if h : i ∈ s₀ then (L.col (p ⟨i, h⟩) 0 : WithTop ℝ) else ⊤
  have Dc (L : Labels 1 r c) (i : Fin r) (j : Fin c) (h : d j = some i) : D L i = L.col j 0 := by
    have hi := (hm i).mpr ⟨j, h⟩
    dsimp only [D]
    rw [dite_eq_left hi, hd _ _ _ (hp ⟨i, hi⟩) h]
  have Dtop (L : Labels 1 r c) (i : Fin r) (h : ∀ j, d j ≠ some i) : D L i = ⊤ := by
    dsimp only [D]
    rw [dite_eq_right (fun hi => let ⟨j, hj⟩ := (hm i).mp hi; h j hj)]
  have bundle {U : Type} (L : Labels 1 r c) (P : U → HalfOpenBar) (u : Finset (Fin r))
      (V : ↥u → HalfOpenBar) (v : U ≃ ↥u) (hv : ∀ i, P i = V (v i))
      (hvb : ∀ i : ↥u, (V i).birth = L.row i 0)
      (hvd : ∀ (i : ↥u) j, d j = some i.val → (V i).death = L.col j 0)
      (hvt : ∀ i : ↥u, (∀ j, d j ≠ some i.val) → (V i).death = ⊤)
      (hv0 : ∀ i ∉ u, ∃ j, d j = some i ∧ L.row i 0 = L.col j 0) :
      (∀ i, L.row (v i).val 0 = (P i).birth ∧ D L (v i).val = (P i).death) ∧
      (∀ l, (¬∃ i, (v i).val = l) → D L l = L.row l 0) := by
    constructor
    · intro i
      rw [hv i, hvb]
      refine ⟨rfl, ?_⟩
      by_cases h : ∃ j, d j = some (v i).val
      · obtain ⟨j, hj⟩ := h
        exact (Dc L _ _ hj).trans (hvd (v i) j hj).symm
      · have ht : ∀ j, d j ≠ some (v i).val := fun j hj => h ⟨j, hj⟩
        rw [Dtop L _ ht, hvt (v i) ht]
    · intro l h
      have hl : l ∉ u := by
        intro hl
        exact h ⟨v.symm ⟨l, hl⟩, congrArg Subtype.val (v.apply_symm_apply ⟨l, hl⟩)⟩
      obtain ⟨j, hj, he⟩ := hv0 l hl
      exact (Dc L _ _ hj).trans (congrArg (fun x : ℝ => (x : WithTop ℝ)) he.symm)
  have hρ := bundle f B s E e he hEb hEd hEt hE0
  have hσ := bundle g C t F q hq hFb hFd hFt hF0
  have hmatch := barWasserstein_le_padded B C ρ σ (fun i => f.row i 0) (fun i => g.row i 0)
    (D f) (D g) hρ.1 hσ.1 hρ.2 hσ.2
  refine hmatch.trans ?_
  simp only [Finset.sum_add_distrib, Labels.cost, ENNReal.coe_add, ENNReal.ofNNReal_finsetSum, l1,
    Fin.sum_univ_one, ← edist_nndist]
  apply add_le_add_right
  calc
    _ = ∑ i ∈ s₀, endpointDist (D f i) (D g i) := by
      dsimp only [s₀] at *
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs with h
      · rfl
      · rw [Dtop f i (fun j hj => h ⟨j, hj⟩), Dtop g i (fun j hj => h ⟨j, hj⟩)]
        rfl
    _ = ∑ i : ↥s₀, endpointDist (D f i) (D g i) :=
      (Finset.sum_coe_sort s₀ (fun i => endpointDist (D f i) (D g i))).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_injOn p
      · exact fun i _ i' _ h => Subtype.ext (Option.some.inj ((hp i).symm.trans ((congrArg d h).trans (hp i'))))
      · exact Finset.subset_univ _
      · intro i _
        rw [Dc f i (p i) (hp i), Dc g i (p i) (hp i), endpointDist_coe_coe]
      · exact fun _ _ _ => zero_le

private theorem endpointDist_self (x : WithTop ℝ) : endpointDist x x = 0 := by
  cases x <;> simp [endpointDist]

private theorem endpointDist_triangle (x y z : WithTop ℝ) :
    endpointDist x z ≤ endpointDist x y + endpointDist y z := by
  cases x <;> cases y <;> cases z <;> simp [endpointDist, edist_triangle]

private theorem anchored_padding {I J : Type} [Fintype I] [Fintype J]
    (B : I → HalfOpenBar) (C : J → HalfOpenBar) (s : Finset I) (t : Finset J) (e : ↥s ≃ ↥t) :
    let U := ↥(Finset.univ \ s)
    ∃ (ρ : I ↪ J ⊕ U) (b : J → ℝ) (D : J → WithTop ℝ),
      (∀ i, (Sum.elim b (fun a : U => (B a).birth)) (ρ i) = (B i).birth ∧
        (Sum.elim D (fun a : U => (B a).death)) (ρ i) = (B i).death) ∧
      (∀ i : U, ρ i = Sum.inr i) ∧
      (∀ j, (¬∃ i, ρ i = Sum.inl j) → D j = b j) ∧
      ((∑ j, (edist (b j) (C j).birth + endpointDist (D j) (C j).death)) +
        ∑ i : U, endpointDist (B i).birth (B i).death) =
      (∑ i : ↥s, (edist (B i).birth (C (e i)).birth + endpointDist (B i).death (C (e i)).death)) +
        (∑ i ∈ Finset.univ \ s, endpointDist (B i).birth (B i).death) +
        (∑ j ∈ Finset.univ \ t, endpointDist (C j).birth (C j).death) := by
  classical
  let U := ↥(Finset.univ \ s)
  have hu (i : I) (h : i ∉ s) : i ∈ Finset.univ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩
  let p (i : I) : J ⊕ U := if h : i ∈ s then Sum.inl (e ⟨i, h⟩).val else Sum.inr ⟨i, hu i h⟩
  let b (j : J) := if h : j ∈ t then (B (e.symm ⟨j, h⟩)).birth else (C j).birth
  let D (j : J) : WithTop ℝ := if h : j ∈ t then (B (e.symm ⟨j, h⟩)).death else (C j).birth
  let inv (l : J ⊕ U) : Option I := Sum.elim
    (fun j => if h : j ∈ t then some (e.symm ⟨j, h⟩).val else none) (fun i => some i.val) l
  have ip (i : I) : inv (p i) = some i := by
    by_cases h : i ∈ s
    · change inv (if h : i ∈ s then Sum.inl (e ⟨i, h⟩).val else Sum.inr ⟨i, hu i h⟩) = _
      rw [dite_eq_left h]
      change (if h' : (e ⟨i, h⟩).val ∈ t then some (e.symm ⟨(e ⟨i, h⟩).val, h'⟩).val else none) = _
      rw [dite_eq_left (e ⟨i, h⟩).property, e.symm_apply_apply]
    · change inv (if h : i ∈ s then Sum.inl (e ⟨i, h⟩).val else Sum.inr ⟨i, hu i h⟩) = _
      rw [dite_eq_right h]
      rfl
  let ρ : I ↪ J ⊕ U := ⟨p, fun i i' h => Option.some.inj ((ip i).symm.trans ((congrArg inv h).trans (ip i')))⟩
  have pm (i : ↥s) : ρ i = Sum.inl (e i).val := dite_eq_left i.property
  have pu (i : U) : ρ i = Sum.inr i := dite_eq_right (Finset.mem_sdiff.mp i.property).2
  have bD (j : ↥t) : b j = (B (e.symm j)).birth ∧ D j = (B (e.symm j)).death :=
    ⟨dite_eq_left j.property, dite_eq_left j.property⟩
  have bD0 (j : J) (h : j ∉ t) : b j = (C j).birth ∧ D j = (C j).birth :=
    ⟨dite_eq_right h, dite_eq_right h⟩
  refine ⟨ρ, b, D, ?_, pu, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ s
    · let a : ↥s := ⟨i, hi⟩
      rw [pm a]
      change b (e a) = _ ∧ D (e a) = _
      rw [(bD (e a)).1, (bD (e a)).2, e.symm_apply_apply]
      exact ⟨rfl, rfl⟩
    · rw [pu ⟨i, hu i hi⟩]
      exact ⟨rfl, rfl⟩
  · intro j hj
    by_cases h : j ∈ t
    · exact (hj ⟨e.symm ⟨j, h⟩, (pm _).trans (congrArg (fun j : ↥t => Sum.inl j.val)
        (e.apply_symm_apply ⟨j, h⟩))⟩).elim
    · exact (bD0 j h).2.trans (congrArg (fun x : ℝ => (x : WithTop ℝ)) (bD0 j h).1.symm)
  · let w (j : J) := edist (b j) (C j).birth + endpointDist (D j) (C j).death
    have split : (∑ j, w j) = (∑ j ∈ t, w j) + ∑ j ∈ Finset.univ \ t, w j := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ t)]
    change (∑ j, w j) + (∑ i : U, endpointDist (B i).birth (B i).death) = _
    have h1 : (∑ j ∈ t, w j) =
        ∑ i : ↥s, (edist (B i).birth (C (e i)).birth + endpointDist (B i).death (C (e i)).death) := by
      rw [← Finset.sum_coe_sort t w, ← Equiv.sum_comp e (fun j : ↥t => w j)]
      apply Finset.sum_congr rfl
      intro i _
      change edist (b (e i)) (C (e i)).birth + endpointDist (D (e i)) (C (e i)).death = _
      rw [(bD (e i)).1, (bD (e i)).2, e.symm_apply_apply]
    have h2 : (∑ j ∈ Finset.univ \ t, w j) = ∑ j ∈ Finset.univ \ t, endpointDist (C j).birth (C j).death := by
      apply Finset.sum_congr rfl
      intro j hj
      have h := bD0 j (Finset.mem_sdiff.mp hj).2
      change edist (b j) (C j).birth + endpointDist (D j) (C j).death = _
      rw [h.1, h.2, edist_self, zero_add]
    rw [split, h1, h2, Finset.sum_coe_sort (Finset.univ \ s) (fun i => endpointDist (B i).birth (B i).death)]
    ac_rfl

private theorem matching_cost_symm {I J : Type} [Fintype I] [Fintype J]
    (B : I → HalfOpenBar) (C : J → HalfOpenBar) (s : Finset I) (t : Finset J) (e : ↥s ≃ ↥t) :
    (∑ j : ↥t, (edist (C j).birth (B (e.symm j)).birth + endpointDist (C j).death (B (e.symm j)).death)) +
      (∑ j ∈ Finset.univ \ t, endpointDist (C j).birth (C j).death) +
      (∑ i ∈ Finset.univ \ s, endpointDist (B i).birth (B i).death) =
    (∑ i : ↥s, (edist (B i).birth (C (e i)).birth + endpointDist (B i).death (C (e i)).death)) +
      (∑ i ∈ Finset.univ \ s, endpointDist (B i).birth (B i).death) +
      (∑ j ∈ Finset.univ \ t, endpointDist (C j).birth (C j).death) := by
  have h := Equiv.sum_comp e (fun j : ↥t =>
    edist (C j).birth (B (e.symm j)).birth + endpointDist (C j).death (B (e.symm j)).death)
  rw [← h]
  simp only [e.symm_apply_apply]
  have hc : (∑ i : ↥s, (edist (C (e i)).birth (B i).birth + endpointDist (C (e i)).death (B i).death)) =
      ∑ i : ↥s, (edist (B i).birth (C (e i)).birth + endpointDist (B i).death (C (e i)).death) := by
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg₂ (· + ·) (edist_comm _ _) (endpointDist_symm _ _)
  rw [hc]
  ac_rfl

private theorem barWasserstein_triangle {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (B : I → HalfOpenBar) (C : J → HalfOpenBar) (E : K → HalfOpenBar) :
    barWasserstein B E ≤ barWasserstein B C + barWasserstein C E := by
  classical
  unfold barWasserstein at *
  simp_rw [ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf fun s => le_iInf fun t => le_iInf fun e =>
    le_iInf fun t' => le_iInf fun u => le_iInf fun q => ?_
  change barWasserstein B E ≤ _
  obtain ⟨ρ, b, D, hb, hρ, hb0, hBC⟩ := anchored_padding B C s t e
  obtain ⟨σ, a, A, ha, hσ, ha0, hEC⟩ := anchored_padding E C u t' q.symm
  let U := ↥(Finset.univ \ s)
  let V := ↥(Finset.univ \ u)
  let L := J ⊕ (U ⊕ V)
  let ι₁ : J ⊕ U ↪ L := ⟨Sum.elim Sum.inl (fun x => Sum.inr (Sum.inl x)), by
    rintro (j | x) (j' | x') h
    · exact congrArg Sum.inl (Sum.inl_injective h)
    · cases h
    · cases h
    · exact congrArg Sum.inr (Sum.inl_injective (Sum.inr_injective h))⟩
  let ι₃ : J ⊕ V ↪ L := ⟨Sum.elim Sum.inl (fun x => Sum.inr (Sum.inr x)), by
    rintro (j | x) (j' | x') h
    · exact congrArg Sum.inl (Sum.inl_injective h)
    · cases h
    · cases h
    · exact congrArg Sum.inr (Sum.inr_injective (Sum.inr_injective h))⟩
  let b₁ : L → ℝ := Sum.elim b (Sum.elim (fun i : U => (B i).birth) (fun i : V => (E i).birth))
  let b₂ : L → ℝ := Sum.elim (fun j => (C j).birth) (Sum.elim (fun i : U => (B i).birth) (fun i : V => (E i).birth))
  let b₃ : L → ℝ := Sum.elim a (Sum.elim (fun i : U => (B i).birth) (fun i : V => (E i).birth))
  let D₁ : L → WithTop ℝ := Sum.elim D (Sum.elim (fun i : U => (B i).death) (fun i : V => (E i).birth))
  let D₂ : L → WithTop ℝ := Sum.elim (fun j => (C j).death) (Sum.elim (fun i : U => (B i).birth) (fun i : V => (E i).birth))
  let D₃ : L → WithTop ℝ := Sum.elim A (Sum.elim (fun i : U => (B i).birth) (fun i : V => (E i).death))
  have h₁ (i : I) : b₁ (ι₁ (ρ i)) = (B i).birth ∧ D₁ (ι₁ (ρ i)) = (B i).death := by
    have h := hb i
    cases he : ρ i <;> rw [he] at h <;> exact h
  have h₃ (i : K) : b₃ (ι₃ (σ i)) = (E i).birth ∧ D₃ (ι₃ (σ i)) = (E i).death := by
    have h := ha i
    cases he : σ i <;> rw [he] at h <;> exact h
  have h₁₀ (l : L) (h : ¬∃ i, ι₁ (ρ i) = l) : D₁ l = b₁ l := by
    rcases l with j | i | i
    · exact hb0 j (fun ⟨i, hi⟩ => h ⟨i, congrArg ι₁ hi⟩)
    · exact (h ⟨i, congrArg ι₁ (hρ i)⟩).elim
    · rfl
  have h₃₀ (l : L) (h : ¬∃ i, ι₃ (σ i) = l) : D₃ l = b₃ l := by
    rcases l with j | i | i
    · exact ha0 j (fun ⟨i, hi⟩ => h ⟨i, congrArg ι₃ hi⟩)
    · rfl
    · exact (h ⟨i, congrArg ι₃ (hσ i)⟩).elim
  refine (barWasserstein_le_padded B E (ρ.trans ι₁) (σ.trans ι₃) b₁ b₃ D₁ D₃ h₁ h₃ h₁₀ h₃₀).trans ?_
  calc
    _ ≤ ∑ l : L, ((edist (b₁ l) (b₂ l) + endpointDist (D₁ l) (D₂ l)) +
        (edist (b₃ l) (b₂ l) + endpointDist (D₃ l) (D₂ l))) := by
      apply Finset.sum_le_sum
      intro l _
      calc
        _ ≤ (edist (b₁ l) (b₂ l) + edist (b₂ l) (b₃ l)) +
            (endpointDist (D₁ l) (D₂ l) + endpointDist (D₂ l) (D₃ l)) :=
          add_le_add (edist_triangle _ _ _) (endpointDist_triangle _ _ _)
        _ = _ := by
          rw [edist_comm (b₂ l) (b₃ l), endpointDist_symm (D₂ l) (D₃ l)]
          ac_rfl
    _ = _ := by
      rw [Finset.sum_add_distrib]
      have hl : (∑ l : L, (edist (b₁ l) (b₂ l) + endpointDist (D₁ l) (D₂ l))) =
          (∑ i : ↥s, (edist (B i).birth (C (e i)).birth + endpointDist (B i).death (C (e i)).death)) +
            (∑ i ∈ Finset.univ \ s, endpointDist (B i).birth (B i).death) +
            (∑ j ∈ Finset.univ \ t, endpointDist (C j).birth (C j).death) := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        change (∑ j, (edist (b j) (C j).birth + endpointDist (D j) (C j).death)) +
          ((∑ i : U, (edist (B i).birth (B i).birth + endpointDist (B i).death (B i).birth)) +
            ∑ i : V, (edist (E i).birth (E i).birth + endpointDist (E i).birth (E i).birth)) = _
        simp only [edist_self, zero_add, endpointDist_self, Finset.sum_const_zero, add_zero]
        rw [show (∑ i : U, endpointDist (B i).death (B i).birth) =
          ∑ i : U, endpointDist (B i).birth (B i).death from Finset.sum_congr rfl (fun _ _ => endpointDist_symm _ _)]
        exact hBC
      have hr : (∑ l : L, (edist (b₃ l) (b₂ l) + endpointDist (D₃ l) (D₂ l))) =
          (∑ j : ↥t', (edist (C j).birth (E (q j)).birth + endpointDist (C j).death (E (q j)).death)) +
            (∑ j ∈ Finset.univ \ t', endpointDist (C j).birth (C j).death) +
            (∑ i ∈ Finset.univ \ u, endpointDist (E i).birth (E i).death) := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        change (∑ j, (edist (a j) (C j).birth + endpointDist (A j) (C j).death)) +
          ((∑ i : U, (edist (B i).birth (B i).birth + endpointDist (B i).birth (B i).birth)) +
            ∑ i : V, (edist (E i).birth (E i).birth + endpointDist (E i).death (E i).birth)) = _
        simp only [edist_self, zero_add, endpointDist_self, Finset.sum_const_zero, add_zero]
        rw [show (∑ i : V, endpointDist (E i).death (E i).birth) =
          ∑ i : V, endpointDist (E i).birth (E i).death from Finset.sum_congr rfl (fun _ _ => endpointDist_symm _ _)]
        exact hEC.trans (matching_cost_symm C E t' u q)
      rw [hl, hr]

private theorem matching_padding {I J : Type} [Fintype I] [Fintype J]
    (B : I → HalfOpenBar) (C : J → HalfOpenBar) (s : Finset I) (t : Finset J) (e : ↥s ≃ ↥t) :
    let L := J ⊕ ↥(Finset.univ \ s)
    ∃ (ρ : I ↪ L) (σ : J ↪ L) (b b' : L → ℝ) (D D' : L → WithTop ℝ),
      (∀ i, b (ρ i) = (B i).birth ∧ D (ρ i) = (B i).death) ∧
      (∀ j, b' (σ j) = (C j).birth ∧ D' (σ j) = (C j).death) ∧
      (∀ l, (¬∃ i, ρ i = l) → D l = b l) ∧
      (∀ l, (¬∃ j, σ j = l) → D' l = b' l) ∧
      (∑ l : L, (edist (b l) (b' l) + endpointDist (D l) (D' l))) =
      (∑ i : ↥s, (edist (B i).birth (C (e i)).birth + endpointDist (B i).death (C (e i)).death)) +
        (∑ i ∈ Finset.univ \ s, endpointDist (B i).birth (B i).death) +
        (∑ j ∈ Finset.univ \ t, endpointDist (C j).birth (C j).death) := by
  classical
  obtain ⟨ρ, b, D, hb, hu, h0, hcost⟩ := anchored_padding B C s t e
  let U := ↥(Finset.univ \ s)
  let L := J ⊕ U
  let σ : J ↪ L := ⟨Sum.inl, Sum.inl_injective⟩
  refine ⟨ρ, σ, Sum.elim b (fun i : U => (B i).birth), Sum.elim (fun j => (C j).birth) (fun i : U => (B i).birth),
    Sum.elim D (fun i : U => (B i).death), Sum.elim (fun j => (C j).death) (fun i : U => (B i).birth),
    hb, fun _ => ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro l h
    cases l with
    | inl j => exact h0 j h
    | inr i => exact (h ⟨i, hu i⟩).elim
  · intro l h
    cases l with
    | inl j => exact (h ⟨j, rfl⟩).elim
    | inr i => rfl
  · rw [Fintype.sum_sum_type]
    change (∑ j, (edist (b j) (C j).birth + endpointDist (D j) (C j).death)) +
      (∑ i : U, (edist (B i).birth (B i).birth + endpointDist (B i).death (B i).birth)) = _
    simp only [edist_self, zero_add]
    rw [show (∑ i : U, endpointDist (B i).death (B i).birth) =
        ∑ i : U, endpointDist (B i).birth (B i).death from Finset.sum_congr rfl (fun _ _ => endpointDist_symm _ _)]
    exact hcost

private theorem barWasserstein_symm {I J : Type} [Fintype I] [Fintype J]
    (B : I → HalfOpenBar) (C : J → HalfOpenBar) : barWasserstein B C = barWasserstein C B := by
  classical
  have order {U V : Type} [Fintype U] [Fintype V] (E : U → HalfOpenBar) (F : V → HalfOpenBar) :
      barWasserstein F E ≤ barWasserstein E F := by
    refine le_iInf fun s => le_iInf fun t => le_iInf fun e => ?_
    obtain ⟨ρ, σ, b, b', D, D', hE, hF, hE0, hF0, hcost⟩ := matching_padding E F s t e
    refine (barWasserstein_le_padded F E σ ρ b' b D' D hF hE hF0 hE0).trans_eq ?_
    refine Eq.trans ?_ hcost
    apply Finset.sum_congr rfl
    intro l _
    exact congrArg₂ (· + ·) (edist_comm _ _) (endpointDist_symm _ _)
  exact le_antisymm (order C B) (order B C)

private theorem barWasserstein_reindex {I J U V : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype V]
    (B : I → HalfOpenBar) (C : J → HalfOpenBar) (E : U → HalfOpenBar) (F : V → HalfOpenBar)
    (p : I ≃ U) (q : J ≃ V) (hp : ∀ i, B i = E (p i)) (hq : ∀ j, C j = F (q j)) :
    barWasserstein B C = barWasserstein E F := by
  classical
  have order {I J U V : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype V]
      (B : I → HalfOpenBar) (C : J → HalfOpenBar) (E : U → HalfOpenBar) (F : V → HalfOpenBar)
      (p : I ≃ U) (q : J ≃ V) (hp : ∀ i, B i = E (p i)) (hq : ∀ j, C j = F (q j)) :
      barWasserstein B C ≤ barWasserstein E F := by
    refine le_iInf fun s => le_iInf fun t => le_iInf fun e => ?_
    obtain ⟨ρ, σ, b, b', D, D', hE, hF, hE0, hF0, hcost⟩ := matching_padding E F s t e
    refine (barWasserstein_le_padded B C (p.toEmbedding.trans ρ) (q.toEmbedding.trans σ) b b' D D'
      ?_ ?_ ?_ ?_).trans_eq hcost
    · intro i
      change b (ρ (p i)) = (B i).birth ∧ D (ρ (p i)) = (B i).death
      rw [hp i]
      exact hE (p i)
    · intro j
      change b' (σ (q j)) = (C j).birth ∧ D' (σ (q j)) = (C j).death
      rw [hq j]
      exact hF (q j)
    · intro l hl
      exact hE0 l (fun ⟨i, hi⟩ => hl ⟨p.symm i, by simpa using hi⟩)
    · intro l hl
      exact hF0 l (fun ⟨j, hj⟩ => hl ⟨q.symm j, by simpa using hj⟩)
  exact le_antisymm (order B C E F p q hp hq) (order E F B C p.symm q.symm
    (fun i => by simpa using (hp (p.symm i)).symm) (fun j => by simpa using (hq (q.symm j)).symm))

private theorem barWasserstein_self {I : Type} [Fintype I] (B : I → HalfOpenBar) : barWasserstein B B = 0 := by
  refine le_antisymm (le_trans (barWasserstein_le_padded B B (Function.Embedding.refl I) (Function.Embedding.refl I)
    (fun i => (B i).birth) (fun i => (B i).birth) (fun i => (B i).death) (fun i => (B i).death)
    (fun i => ⟨rfl, rfl⟩) (fun i => ⟨rfl, rfl⟩) (fun i h => (h ⟨i, rfl⟩).elim) (fun i h => (h ⟨i, rfl⟩).elim)) ?_) zero_le
  simp only [edist_self, endpointDist_self, add_zero, Finset.sum_const_zero, le_refl]

private theorem presents_finitelyPresented {k : Type} [Field k] {r c : ℕ} {f : Labels 1 r c}
    {A : Matrix (Fin r) (Fin c) k} {M : PM 1 k} (h : f.Presents A M) : FinitelyPresented M := by
  obtain ⟨hA, π, hπ, hEx⟩ := h
  exact ⟨⟨r, c, f.row, f.col, f.relation A hA, π, hπ, hEx⟩⟩

private theorem oneParameterSum_finitelyPresented {k : Type} [Field k] {I : Type} [Fintype I]
    (B : I → HalfOpenBar) : FinitelyPresented (oneParameterSum k B) := by
  classical
  let U := {i : I // (B i).death ≠ ⊤}
  let d (i : U) : ℝ := (WithTop.ne_top_iff_exists.mp i.property).choose
  have hd (i : U) : (d i : WithTop ℝ) = (B i).death := (WithTop.ne_top_iff_exists.mp i.property).choose_spec
  let δ : U ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  have hB (x : Grade 1) (i : I) :
      ((B i).birth ≤ x 0 ∧ ¬∃ j : U, δ j = i ∧ d j ≤ x 0) ↔
        ∃ j : I, (Function.Embedding.refl I) j = i ∧ x ∈ (B j).support := by
    have hh : (¬∃ j : U, δ j = i ∧ d j ≤ x 0) ↔ (x 0 : WithTop ℝ) < (B i).death := by
      constructor
      · intro h
        by_cases ht : (B i).death = ⊤
        · rw [ht]
          exact WithTop.coe_lt_top _
        · let j : U := ⟨i, ht⟩
          rw [← hd j, WithTop.coe_lt_coe, lt_iff_not_ge]
          exact fun h' => h ⟨j, rfl, h'⟩
      · rintro h ⟨j, hj, hx⟩
        change j.val = i at hj
        rw [← hj, ← hd j, WithTop.coe_lt_coe] at h
        exact h.not_ge hx
    rw [hh]
    exact ⟨fun h => ⟨i, rfl, h⟩, fun ⟨j, hj, h⟩ => by change j = i at hj; subst j; exact h⟩
  exact presents_finitelyPresented (padded_presents (Fintype.equivFin I) (Fintype.equivFin U)
    (Function.Embedding.refl I) δ B (fun i => (B i).birth) d
    (fun j => WithTop.coe_le_coe.mp ((hd j).symm ▸ (B j).nonempty.le)) hB)

private theorem barWasserstein_le_presentationDist {k : Type} [Field k] {I J : Type} [Fintype I] [Fintype J]
    (B : I → HalfOpenBar) (C : J → HalfOpenBar) :
    barWasserstein B C ≤ presentationDist (oneParameterSum k B) (oneParameterSum k C) := by
  classical
  let T (M : PM 1 k) (h : FinitelyPresented M) := (oneParameter_interval_decomposition h).choose
  let FT (M : PM 1 k) (h : FinitelyPresented M) : Fintype (T M h) :=
    (oneParameter_interval_decomposition h).choose_spec.choose
  let b (M : PM 1 k) (h : FinitelyPresented M) : T M h → HalfOpenBar :=
    (oneParameter_interval_decomposition h).choose_spec.choose_spec.choose
  have hb (M : PM 1 k) (h : FinitelyPresented M) :
      Nonempty (M ≅ @oneParameterSum k _ (T M h) (FT M h) (b M h)) :=
    (oneParameter_interval_decomposition h).choose_spec.choose_spec.choose_spec
  let D (M N : PM 1 k) (hM : FinitelyPresented M) (hN : FinitelyPresented N) :=
    @barWasserstein (T M hM) (T N hN) (FT M hM) (FT N hN) (b M hM) (b N hN)
  let d (M N : PM 1 k) : ℝ≥0∞ := if hM : FinitelyPresented M then
    if hN : FinitelyPresented N then D M N hM hN else ⊤ else if M = N then 0 else ⊤
  have hd : IsExtendedPseudodistance d := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro M
      by_cases hM : FinitelyPresented M
      · simpa [d, hM, D] using @barWasserstein_self (T M hM) (FT M hM) (b M hM)
      · simp [d, hM]
    · intro M N
      by_cases hM : FinitelyPresented M <;> by_cases hN : FinitelyPresented N
      · simpa [d, hM, hN, D] using @barWasserstein_symm (T M hM) (T N hN) (FT M hM) (FT N hN) (b M hM) (b N hN)
      · have hn : N ≠ M := fun h => hN (h.symm ▸ hM)
        simp [d, hM, hN, hn]
      · have hm : M ≠ N := fun h => hM (h.symm ▸ hN)
        simp [d, hM, hN, hm]
      · simp [d, hM, hN, eq_comm]
    · intro M N P
      by_cases hM : FinitelyPresented M <;> by_cases hN : FinitelyPresented N <;> by_cases hP : FinitelyPresented P
      · simpa [d, hM, hN, hP, D] using @barWasserstein_triangle (T M hM) (T N hN) (T P hP)
          (FT M hM) (FT N hN) (FT P hP) (b M hM) (b N hN) (b P hP)
      · simp [d, hM, hN, hP]
      · simp [d, hM, hN, hP]
      · simp [d, hM, hN, hP]
      · have hMN : M ≠ N := fun h => hM (h.symm ▸ hN)
        simp [d, hM, hN, hP, hMN]
      · have hMN : M ≠ N := fun h => hM (h.symm ▸ hN)
        simp [d, hM, hN, hP, hMN]
      · by_cases h : M = N
        · subst N
          simp [d, hM]
        · simp [d, hM, hN, h]
      · by_cases h : M = N
        · subst N
          simp [d, hM]
        · simp [d, hM, hN, h]
  have bound : ∀ M N, d M N ≤ presentationDist M N := lemma6_7 d hd (by
    intro r c A f g M N hM hN hfg
    have pM := presents_finitelyPresented hM
    have pN := presents_finitelyPresented hN
    let _ := FT M pM
    let _ := FT N pN
    simpa only [d, dite_eq_left pM, dite_eq_left pN, D] using
      barWasserstein_le_compatible_cost (b M pM) (b N pN) (hb M pM) (hb N pN) hM hN hfg)
  let M := oneParameterSum k B
  let N := oneParameterSum k C
  have pM : FinitelyPresented M := oneParameterSum_finitelyPresented B
  have pN : FinitelyPresented N := oneParameterSum_finitelyPresented C
  let _ := FT M pM
  let _ := FT N pN
  obtain ⟨e, he⟩ := bar_sums_iso_reindex B (b M pM) (hb M pM)
  obtain ⟨q, hq⟩ := bar_sums_iso_reindex C (b N pN) (hb N pN)
  rw [barWasserstein_reindex B C (b M pM) (b N pN) e q he hq]
  simpa only [d, dite_eq_left pM, dite_eq_left pN, D] using bound M N

/-- Section 6.3, p. 15. Source: arXiv:2106.13589, Theorem 1.7(iv), at p = 1.
The one-parameter presentation and endpoint-matching distances agree. -/
theorem oneParameter_presentation_isometry {k : Type} [Field k]
    {I J : Type} [Fintype I] [Fintype J] (B : I → HalfOpenBar) (C : J → HalfOpenBar) :
    presentationDist (oneParameterSum k B) (oneParameterSum k C) = barWasserstein B C := by
  exact le_antisymm (presentationDist_le_barWasserstein B C) (barWasserstein_le_presentationDist B C)

end P2112_11901

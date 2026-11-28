import P2410_22242.ExtIndep

/-!
# 2410.22242, Section 5.3: the theorem of Igusa and Zacharia

Source: Y. Luo, D. Morozov, L. Scoccola, *Computing Betti tables and minimal presentations of
zero-dimensional persistent homology*, arXiv:2410.22242v3, pages 19.
-/

open CategoryTheory Limits

noncomputable section

namespace P2410_22242

section Igusa

variable {P : Type} [PartialOrder P] {k : Type} [Field k]

/-- **Gap (error).** Theorem 5.8 (p. 19), as printed: for `y < x` with `I(x, y)` nonempty and
`i ≥ 2`, `Ext^i(S_x, S_y) ≅ H̃^{i-2}(|I(x, y)|; k)`. It is false with the covariant convention of
the paper. Counterexample: the diamond `y < z₁, z₂ < x`. `S_x = P_x` is projective, so
`Ext^2(S_x, S_y) = 0`, but `I(x, y) = {z₁, z₂}` has `H̃^0 = k`. `theorem5_8` gives the corrected
form, with the arguments of `Ext` swapped. -/
theorem theorem5_8_counterexample :
    ¬ ∀ (P : Type) [PartialOrder P] [Fintype P] (x y : P), y < x → (∃ z, y < z ∧ z < x) →
      ∀ i, 2 ≤ i → ∀ C : Resolution (simple ℚ x), C.IsRes (i + 1) →
        C.extDim (simple ℚ y) i = redCohomDim ℚ {z // y < z ∧ z < x} (i - 2) := by
  classical
  intro h
  let x : Finset (Fin 2) := Finset.univ
  let y : Finset (Fin 2) := ∅
  let f := freeMap (fun _ : Unit => x) (fun q : {q // x < q} => q.1)
    (fun _ => Finsupp.single () (1 : ℚ)) (simple_le x)
  have hmax : ∀ q : Finset (Fin 2), q ≤ x := by decide
  have hf : f = 0 := by
    apply free_hom_ext
    intro q
    exact False.elim ((not_le_of_gt q.2) (hmax q.1))
  haveI : IsIso (cokernel.π f) := cokernel.π_of_zero hf
  let C : Resolution (simple ℚ x) :=
    { I := fun i => if i = 0 then Unit else Empty
      g := fun _ _ => x
      ε := cokernel.π f
      d := fun _ => 0 }
  have hz (i : ℕ) (hi : i ≠ 0) (s : Finset (Fin 2)) :
      Subsingleton ((free ℚ (C.I i) (C.g i)).obj s) := by
    dsimp [C]
    rw [if_neg hi]
    change Subsingleton (Finsupp.supported ℚ ℚ {i : Empty | x ≤ s})
    infer_instance
  have hε (s : Finset (Fin 2)) : Function.Bijective (C.ε.app s).hom := by
    exact (asIso ((cokernel.π f).app s)).toLinearEquiv.bijective
  have hC : C.IsRes 3 := by
    refine ⟨?_, fun s => (hε s).2, ?_⟩
    · intro i _
      dsimp [C]
      split <;> infer_instance
    · intro i _ s
      change LinearMap.range (0 : _ →ₗ[ℚ] _) = C.kerAt i s
      rw [LinearMap.range_zero]
      cases i with
      | zero =>
        change ⊥ = LinearMap.ker (C.ε.app s).hom
        exact (LinearMap.ker_eq_bot.mpr (hε s).1).symm
      | succ i =>
        haveI := hz (i + 1) (by omega) s
        exact Subsingleton.elim _ _
  have hext : C.extDim (simple ℚ y) 2 = 0 := by
    haveI : Subsingleton (free ℚ (C.I 2) (C.g 2) ⟶ simple ℚ y) := by
      apply subsingleton_of_forall_eq 0
      intro φ
      apply free_hom_ext
      intro i
      exact Empty.elim (show Empty from i)
    exact Module.finrank_zero_of_subsingleton
  have hdisc : ∀ a b : {z : Finset (Fin 2) // y < z ∧ z < x}, ¬ a < b := by decide
  have hcard : Fintype.card {z : Finset (Fin 2) // y < z ∧ z < x} = 2 := by decide
  haveI : Nonempty {z : Finset (Fin 2) // y < z ∧ z < x} :=
    ⟨⟨{0}, by decide⟩⟩
  have hred : redCohomDim ℚ {z : Finset (Fin 2) // y < z ∧ z < x} 0 = 1 := by
    rw [redCohomDim_discrete ℚ _ hdisc, hcard]
  have hh := h (Finset (Fin 2)) x y (by decide) ⟨{0}, by decide⟩ 2 le_rfl C hC
  rw [hext, show 2 - 2 = 0 from rfl, hred] at hh
  exact Nat.zero_ne_one hh

theorem igusa_hom_simple_equiv {I : Type} (g : I → P) (x : P) :
    Nonempty ((free k I g ⟶ simple k x) ≃ₗ[k] ({a : I // g a = x} → k)) := by
  classical
  have := simple_finite (k := k) x x
  obtain ⟨e⟩ : Nonempty (((simple k x).obj x) ≃ₗ[k] k) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by
      rw [simple_finrank, ite_eq_left rfl, Module.finrank_self])
  obtain ⟨E⟩ := free_hom_equiv g (simple k x)
  let R : (∀ a, (simple k x).obj (g a)) →ₗ[k]
      (∀ a : {a : I // g a = x}, (simple k x).obj (g a.1)) :=
    { toFun := fun v a => v a.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hR : Function.Bijective R := by
    constructor
    · intro v w h
      funext a
      by_cases ha : g a = x
      · exact congrFun h ⟨a, ha⟩
      · have := simple_subsingleton (k := k) x (g a) ha
        exact Subsingleton.elim _ _
    · intro v
      refine ⟨fun a => if ha : g a = x then v ⟨a, ha⟩ else 0, ?_⟩
      funext a
      simp only [R, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left a.2]
  let F (a : {a : I // g a = x}) : (simple k x).obj (g a.1) ≃ₗ[k] k := by
    rw [a.2]
    exact e
  exact ⟨E.trans ((LinearEquiv.ofBijective R hR).trans (LinearEquiv.piCongrRight F))⟩

theorem igusa_endpoint_chains_equiv {x y : P} (hyx : y < x) (m : ℕ) :
    Nonempty ({c : Simplex P (m + 2) //
      c.1 0 = y ∧ c.1 (Fin.last (m + 2)) = x} ≃
        Simplex {z : P // y < z ∧ z < x} m) := by
  classical
  let restrict (c : {c : Simplex P (m + 2) //
      c.1 0 = y ∧ c.1 (Fin.last (m + 2)) = x}) :
      Simplex {z : P // y < z ∧ z < x} m :=
    ⟨fun j => ⟨c.1.1 j.castSucc.succ, by
      constructor
      · exact lt_of_eq_of_lt c.2.1.symm (c.1.2 (by simp))
      · exact lt_of_lt_of_eq (c.1.2 (by simp [Fin.lt_def]; omega)) c.2.2⟩,
      fun a b hab => c.1.2 (by simpa using hab)⟩
  let extend (c : Simplex {z : P // y < z ∧ z < x} m) :
      {c : Simplex P (m + 2) //
        c.1 0 = y ∧ c.1 (Fin.last (m + 2)) = x} := by
    let tail : Fin (m + 2) → P := Fin.snoc (fun j => (c.1 j).1) x
    have ht : StrictMono tail := by
      intro a b
      refine Fin.lastCases ?_ (fun a => ?_) a
      · intro hab
        exact False.elim ((not_lt_of_ge (Fin.le_last b)) hab)
      · refine Fin.lastCases ?_ (fun b => ?_) b
        · intro _
          simpa [tail] using (c.1 a).2.2
        · intro hab
          simpa [tail] using c.2 (by simpa using hab)
    have hy : ∀ j, y < tail j := by
      intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa [tail] using hyx
      · simpa [tail] using (c.1 j).2.1
    refine ⟨⟨Fin.cons y tail, Fin.strictMono_cons.mpr ⟨hy, ht⟩⟩, ?_, ?_⟩
    · rfl
    · change tail (Fin.last (m + 1)) = x
      simp [tail]
  refine ⟨{ toFun := restrict, invFun := extend, left_inv := ?_, right_inv := ?_ }⟩
  · intro c
    apply Subtype.ext
    apply Subtype.ext
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact c.2.1.symm
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa [extend] using c.2.2.symm
      · simp [extend, restrict]
  · intro c
    apply Subtype.ext
    funext j
    apply Subtype.ext
    simp [extend, restrict]

theorem igusa_chain_hom_equiv {x y : P} (hyx : y < x) (m : ℕ) :
    Nonempty ((free k {c : Simplex P (m + 2) // c.1 0 = y}
      (fun c => c.1.1 (Fin.last (m + 2))) ⟶ simple k x) ≃ₗ[k]
        (Simplex {z : P // y < z ∧ z < x} m → k)) := by
  obtain ⟨E⟩ := igusa_hom_simple_equiv (k := k)
    (fun c : {c : Simplex P (m + 2) // c.1 0 = y} => c.1.1 (Fin.last (m + 2))) x
  let F : {c : {c : Simplex P (m + 2) // c.1 0 = y} //
      c.1.1 (Fin.last (m + 2)) = x} ≃
      {c : Simplex P (m + 2) // c.1 0 = y ∧ c.1 (Fin.last (m + 2)) = x} :=
    { toFun := fun c => ⟨c.1.1, c.1.2, c.2⟩
      invFun := fun c => ⟨⟨c.1, c.2.1⟩, c.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨G⟩ := igusa_endpoint_chains_equiv hyx m
  exact ⟨E.trans (LinearEquiv.funCongrLeft k k (F.trans G).symm)⟩

theorem igusa_zero_chains_subsingleton (y : P) :
    Subsingleton {c : Simplex P 0 // c.1 0 = y} := by
  letI : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  constructor
  intro a b
  apply Subtype.ext
  apply Subtype.ext
  funext t
  calc
    a.1.1 t = a.1.1 0 := congrArg a.1.1 (Subsingleton.elim _ _)
    _ = y := a.2
    _ = b.1.1 0 := b.2.symm
    _ = b.1.1 t := congrArg b.1.1 (Subsingleton.elim _ _)

theorem igusa_positive_chain_hom_zero (y : P) (j : ℕ)
    (φ : free k {c : Simplex P (j + 1) // c.1 0 = y}
      (fun c => c.1.1 (Fin.last (j + 1))) ⟶ simple k y) : φ = 0 := by
  apply free_hom_ext
  intro c
  have hlt : y < c.1.1 (Fin.last (j + 1)) :=
    lt_of_eq_of_lt c.2.symm (c.1.2 (by simp [Fin.lt_def]))
  have := simple_subsingleton (k := k) y (c.1.1 (Fin.last (j + 1))) (ne_of_gt hlt)
  exact Subsingleton.elim _ _

theorem igusa_resolution_range_le_ker {M : PMod P k} (D : Resolution M)
    (hε : D.d 0 ≫ D.ε = 0) (hd : ∀ j, D.d (j + 1) ≫ D.d j = 0)
    (j : ℕ) (s : P) : LinearMap.range ((D.d j).app s).hom ≤ D.kerAt j s := by
  cases j with
  | zero =>
    apply LinearMap.range_le_ker_iff.mpr
    exact congrArg (fun φ => (φ.app s).hom) hε
  | succ j =>
    apply LinearMap.range_le_ker_iff.mpr
    exact congrArg (fun φ => (φ.app s).hom) (hd j)

theorem igusa_cohom_finrank_neg {A B C : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Module k A] [Module k B] [Module k C]
    (f : A →ₗ[k] B) (g : B →ₗ[k] C) :
    Module.finrank k (LinearMap.ker (-g) ⧸
      (LinearMap.range (-f)).comap (LinearMap.ker (-g)).subtype) =
    Module.finrank k (LinearMap.ker g ⧸
      (LinearMap.range f).comap (LinearMap.ker g).subtype) := by
  rw [LinearMap.ker_neg, LinearMap.range_neg]

theorem igusa_cohom_finrank_congr_neg {A B C A' B' C' : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']
    [Module k A] [Module k B] [Module k C]
    [Module k A'] [Module k B'] [Module k C']
    [FiniteDimensional k B] [FiniteDimensional k B']
    (f : A →ₗ[k] B) (g : B →ₗ[k] C)
    (f' : A' →ₗ[k] B') (g' : B' →ₗ[k] C')
    (eA : A ≃ₗ[k] A') (eB : B ≃ₗ[k] B') (eC : C ≃ₗ[k] C')
    (hf : ∀ a, eB (f a) = -(f' (eA a)))
    (hg : ∀ b, eC (g b) = -(g' (eB b))) :
    Module.finrank k (LinearMap.ker g ⧸
      (LinearMap.range f).comap (LinearMap.ker g).subtype) =
    Module.finrank k (LinearMap.ker g' ⧸
      (LinearMap.range f').comap (LinearMap.ker g').subtype) := by
  exact (cohom_finrank_congr f g (-f') (-g') eA eB eC hf hg).trans
    (igusa_cohom_finrank_neg f' g')

theorem igusa_ker_le_range_of_contraction {A B C : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module k A] [Module k B] [Module k C]
    (f : A →ₗ[k] B) (g : B →ₗ[k] C)
    (h : B →ₗ[k] A) (h' : C →ₗ[k] B)
    (hh : f.comp h + h'.comp g = LinearMap.id) :
    LinearMap.ker g ≤ LinearMap.range f := by
  intro b hb
  refine ⟨h b, ?_⟩
  have he := LinearMap.congr_fun hh b
  simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
    LinearMap.mem_ker.mp hb, map_zero, add_zero] using he

theorem igusa_face_commute {Q : Type} [Preorder Q] {m : ℕ}
    (i : Fin (m + 2)) (j : Fin (m + 3)) (h : j.val ≤ i.val)
    (c : Simplex Q (m + 2)) :
    face i (face j c) = face (Fin.castLT j (lt_of_le_of_lt h i.isLt)) (face i.succ c) := by
  apply Subtype.ext
  funext x
  apply congrArg c.val
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_castLT]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

theorem igusa_truncated_boundary_sq {V : Type} [AddCommGroup V] [Module k V]
    (j : ℕ) (a : Simplex P j → V) (c : Simplex P (j + 2)) :
    (∑ s : Fin (j + 2), ((-1 : k) ^ (s.val + 1)) •
      ∑ t : Fin (j + 1), ((-1 : k) ^ (t.val + 1)) •
        a (face t.succ (face s.succ c))) = 0 := by
  classical
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, ← Finset.sum_product']
  let T := Fin (j + 1) × Fin (j + 2)
  let S : Finset T := {ij : T | ij.2.val ≤ ij.1.val}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let φ : ∀ ij : T, ij ∈ S → T := fun ij hij =>
    (Fin.castLT ij.2 (lt_of_le_of_lt (Finset.mem_filter.mp hij).2 ij.1.isLt), ij.1.succ)
  apply Finset.sum_bij φ
  · intro ij hij
    simp only [S, φ, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.val_succ, Fin.val_castLT] at hij ⊢
    omega
  · rintro ⟨i, l⟩ hij ⟨i', l'⟩ hij' h
    rw [Prod.mk_inj]
    exact ⟨by simpa [φ] using congrArg Prod.snd h,
      by simpa [φ, Fin.castSucc_castLT] using congrArg (fun x => Fin.castSucc x.1) h⟩
  · rintro ⟨i', l'⟩ hij'
    simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      not_le] at hij'
    refine ⟨(l'.pred ?_, i'.castSucc), ?_, ?_⟩
    · intro hz
      subst l'
      simp at hij'
    · simpa [S] using Nat.le_sub_one_of_lt hij'
    · simp only [φ, Fin.castLT_castSucc, Fin.succ_pred]
  · rintro ⟨t, s⟩ hij
    dsimp only [φ]
    have hs : s.val ≤ t.val := (Finset.mem_filter.mp hij).2
    have hf : face t.succ (face s.succ c) =
        face (Fin.castLT s (lt_of_le_of_lt hs t.isLt)).succ (face t.succ.succ c) := by
      refine (igusa_face_commute t.succ s.succ (by simpa using hs) c).trans ?_
      congr 1
    rw [hf, ← neg_smul]
    congr 1
    simp only [Fin.val_succ, Fin.val_castLT, pow_succ]
    ring

theorem igusa_face_start {y : P} {j : ℕ} (c : Simplex P (j + 1))
    (hc : c.1 0 = y) (t : Fin (j + 1)) : (face t.succ c).1 0 = y := by
  simpa only [face, Function.comp_apply, Fin.succ_succAbove_zero] using hc

theorem igusa_face_grade_le {j : ℕ} (c : Simplex P (j + 1)) (t : Fin (j + 1)) :
    (face t.succ c).1 (Fin.last j) ≤ c.1 (Fin.last (j + 1)) := by
  exact c.2.monotone (Fin.le_last _)

theorem igusa_chain_differential (y : P) (j : ℕ) :
    ∃ d : free k {c : Simplex P (j + 1) // c.1 0 = y}
        (fun c => c.1.1 (Fin.last (j + 1))) ⟶
      free k {c : Simplex P j // c.1 0 = y} (fun c => c.1.1 (Fin.last j)),
      ∀ c : {c : Simplex P (j + 1) // c.1 0 = y},
        (((d.app (c.1.1 (Fin.last (j + 1)))).hom
          (gen _ (fun c => c.1.1 (Fin.last (j + 1))) c)).1) =
        ∑ t : Fin (j + 1), ((-1 : k) ^ (t.val + 1)) •
          Finsupp.single ⟨face t.succ c.1, igusa_face_start c.1 c.2 t⟩ 1 := by
  classical
  let I := {c : Simplex P j // c.1 0 = y}
  let J := {c : Simplex P (j + 1) // c.1 0 = y}
  let g : I → P := fun c => c.1.1 (Fin.last j)
  let h : J → P := fun c => c.1.1 (Fin.last (j + 1))
  let v (c : J) : (free k I g).obj (h c) :=
    ⟨∑ t : Fin (j + 1), ((-1 : k) ^ (t.val + 1)) •
      Finsupp.single ⟨face t.succ c.1, igusa_face_start c.1 c.2 t⟩ 1, by
      apply Submodule.sum_mem
      intro t _
      apply Submodule.smul_mem
      exact Finsupp.single_mem_supported k 1 (igusa_face_grade_le c.1 t)⟩
  refine ⟨freeDesc (free k I g) h v, fun c => ?_⟩
  rw [freeDesc_gen]

theorem igusa_free_hom_val {I J : Type} (g : I → P) (h : J → P)
    (d : free k J h ⟶ free k I g) (A : J → I →₀ k)
    (hd : ∀ j, (((d.app (h j)).hom (gen J h j)).1) = A j)
    (s : P) (v : (free k J h).obj s) :
    ((d.app s).hom v).1 = Finsupp.linearCombination k A v.1 := by
  classical
  let L : (free k J h).obj s →ₗ[k] (I →₀ k) :=
    (Finsupp.supported k k {i | g i ≤ s}).subtype.comp (d.app s).hom
  let R : (free k J h).obj s →ₗ[k] (I →₀ k) :=
    (Finsupp.linearCombination k A).comp (Finsupp.supported k k {j | h j ≤ s}).subtype
  have he : L = R := by
    apply LinearMap.ext
    intro w
    have hw : w = _ :=
      free_elt_eq_sum h s w.1 (fun j hj => w.2 (Finsupp.mem_support_iff.mpr hj)) w.2
    rw [hw]
    simp only [map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    change ((d.app s).hom (((free k J h).map
      (homOfLE (w.2 j.2))).hom (gen J h j.1))).1 =
      Finsupp.linearCombination k A (Finsupp.single j.1 1)
    rw [app_map_gen, free_map_val, hd, Finsupp.linearCombination_single, one_smul]
  exact LinearMap.congr_fun he v

theorem igusa_chain_complex (y : P)
    (d : ∀ j : ℕ, free k {c : Simplex P (j + 1) // c.1 0 = y}
        (fun c => c.1.1 (Fin.last (j + 1))) ⟶
      free k {c : Simplex P j // c.1 0 = y} (fun c => c.1.1 (Fin.last j)))
    (hd : ∀ j (c : {c : Simplex P (j + 1) // c.1 0 = y}),
      (((d j).app (c.1.1 (Fin.last (j + 1)))).hom
        (gen _ (fun c => c.1.1 (Fin.last (j + 1))) c)).1 =
        ∑ t : Fin (j + 1), ((-1 : k) ^ (t.val + 1)) •
          Finsupp.single ⟨face t.succ c.1, igusa_face_start c.1 c.2 t⟩ 1)
    (j : ℕ) : d (j + 1) ≫ d j = 0 := by
  classical
  let I (j : ℕ) := {c : Simplex P j // c.1 0 = y}
  let g (j : ℕ) (c : I j) := c.1.1 (Fin.last j)
  let A (j : ℕ) (c : I (j + 1)) : I j →₀ k :=
    ∑ t : Fin (j + 1), ((-1 : k) ^ (t.val + 1)) •
      Finsupp.single ⟨face t.succ c.1, igusa_face_start c.1 c.2 t⟩ 1
  apply free_hom_ext
  intro c
  apply Subtype.ext
  change (((d j).app (g (j + 2) c)).hom
    (((d (j + 1)).app (g (j + 2) c)).hom (gen _ (g (j + 2)) c))).1 = 0
  rw [igusa_free_hom_val (g j) (g (j + 1)) (d j) (A j) (hd j)]
  rw [hd (j + 1) c]
  simp only [map_sum, map_smul, Finsupp.linearCombination_single, one_smul]
  let a (c : Simplex P j) : I j →₀ k :=
    if hc : c.1 0 = y then Finsupp.single ⟨c, hc⟩ 1 else 0
  have hb := igusa_truncated_boundary_sq (k := k) j a c.1
  simpa only [A, a, face, Function.comp_apply, Fin.succ_succAbove_zero, c.2,
    dite_true] using hb

theorem igusa_append_simplex {j : ℕ} (c : Simplex P j) (s : P)
    (h : c.1 (Fin.last j) < s) :
    ∃ a : Simplex P (j + 1), a.1 = Fin.snoc c.1 s := by
  refine ⟨⟨Fin.snoc c.1 s, ?_⟩, rfl⟩
  intro a b
  refine Fin.lastCases ?_ (fun a => ?_) a
  · intro hab
    exact False.elim ((not_lt_of_ge (Fin.le_last b)) hab)
  · refine Fin.lastCases ?_ (fun b => ?_) b
    · intro _
      simpa using lt_of_le_of_lt (c.2.monotone (Fin.le_last a)) h
    · intro hab
      simpa using c.2 (by simpa using hab)

theorem igusa_append_face {j : ℕ} (c : Simplex P (j + 1)) (s : P)
    (a : Simplex P (j + 2)) (ha : a.1 = Fin.snoc c.1 s)
    (t : Fin (j + 1)) :
    (face t.succ.castSucc a).1 = Fin.snoc (face t.succ c).1 s := by
  funext u
  refine Fin.lastCases ?_ (fun u => ?_) u
  · change a.1 (t.succ.castSucc.succAbove (Fin.last (j + 1))) = _
    rw [ha, Fin.succAbove_of_le_castSucc _ _ (by simp)]
    simp
  · change a.1 (t.succ.castSucc.succAbove u.castSucc) = _
    rw [ha]
    have he : t.succ.castSucc.succAbove u.castSucc = (t.succ.succAbove u).castSucc := by
      apply Fin.ext
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> rfl
    rw [he]
    simp [face]

theorem igusa_chain_positive_exact (y : P)
    (d : ∀ j : ℕ, free k {c : Simplex P (j + 1) // c.1 0 = y}
        (fun c => c.1.1 (Fin.last (j + 1))) ⟶
      free k {c : Simplex P j // c.1 0 = y} (fun c => c.1.1 (Fin.last j)))
    (hd : ∀ j (c : {c : Simplex P (j + 1) // c.1 0 = y}),
      (((d j).app (c.1.1 (Fin.last (j + 1)))).hom
        (gen _ (fun c => c.1.1 (Fin.last (j + 1))) c)).1 =
        ∑ t : Fin (j + 1), ((-1 : k) ^ (t.val + 1)) •
          Finsupp.single ⟨face t.succ c.1, igusa_face_start c.1 c.2 t⟩ 1)
    (j : ℕ) (s : P) :
    LinearMap.ker ((d j).app s).hom ≤ LinearMap.range ((d (j + 1)).app s).hom := by
  classical
  let I (n : ℕ) := {c : Simplex P n // c.1 0 = y}
  let g (n : ℕ) (c : I n) := c.1.1 (Fin.last n)
  let F (n : ℕ) (t : Fin (n + 1)) (c : I (n + 1)) : I n :=
    ⟨face t.succ c.1, igusa_face_start c.1 c.2 t⟩
  let B (n : ℕ) (c : I (n + 1)) : I n →₀ k :=
    ∑ t : Fin (n + 1), ((-1 : k) ^ (t.val + 1)) • Finsupp.single (F n t c) 1
  choose a ha using fun n (c : I n) (h : g n c < s) => igusa_append_simplex c.1 s h
  let A (n : ℕ) (c : I n) (h : g n c < s) : I (n + 1) :=
    ⟨a n c h, by simpa [ha n c h] using c.2⟩
  have hA (n : ℕ) (c : I n) (h : g n c < s) :
      (A n c h).1.1 = Fin.snoc c.1.1 s := ha n c h
  let H (n : ℕ) (c : I n) : I (n + 1) →₀ k :=
    if h : g n c < s then ((-1 : k) ^ (n + 1)) • Finsupp.single (A n c h) 1 else 0
  have htop (n : ℕ) (c : I n) (h : g n c < s) :
      F n (Fin.last n) (A n c h) = c := by
    apply Subtype.ext
    apply Subtype.ext
    funext u
    change (A n c h).1.1 ((Fin.last n).succ.succAbove u) = c.1.1 u
    rw [hA]
    simp
  have hcross (n : ℕ) (c : I (n + 1)) (h : g (n + 1) c < s) (t : Fin (n + 1)) :
      H n (F n t c) = ((-1 : k) ^ (n + 1)) •
        Finsupp.single (F (n + 1) t.castSucc (A (n + 1) c h)) 1 := by
    have hlt : g n (F n t c) < s := lt_of_le_of_lt (igusa_face_grade_le c.1 t) h
    dsimp only [H]
    rw [dif_pos hlt]
    congr 2
    apply Subtype.ext
    apply Subtype.ext
    exact (hA n (F n t c) hlt).trans
      (igusa_append_face c.1 s (A (n + 1) c h).1 (hA _ _ _) t).symm
  have hidentity (c : I (j + 1)) (hc : g (j + 1) c ≤ s) :
      Finsupp.linearCombination k (B (j + 1)) (H (j + 1) c) +
        Finsupp.linearCombination k (H j) (B j c) = Finsupp.single c 1 := by
    by_cases hlt : g (j + 1) c < s
    · dsimp only [H]
      rw [dif_pos hlt]
      simp only [map_smul, Finsupp.linearCombination_single, one_smul]
      change ((-1 : k) ^ (j + 1 + 1)) • B (j + 1) (A (j + 1) c hlt) +
        Finsupp.linearCombination k (H j) (B j c) = _
      dsimp only [B]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, Fin.val_castSucc, Finset.smul_sum, smul_add,
        map_sum, map_smul, Finsupp.linearCombination_single, one_smul, htop]
      simp_rw [hcross j c hlt, smul_smul]
      have hsign (t : Fin (j + 1)) :
          ((-1 : k) ^ (j + 1 + 1)) * (-1) ^ (t.val + 1) =
            -((-1) ^ (t.val + 1) * (-1) ^ (j + 1)) := by
        rw [pow_succ]
        ring
      have hone : ((-1 : k) ^ (j + 1 + 1)) * (-1) ^ (j + 1 + 1) = 1 := by
        rw [← mul_pow]
        simp
      simp_rw [hsign, neg_smul]
      rw [hone, one_smul, Finset.sum_neg_distrib]
      abel
    · have heq : g (j + 1) c = s := (lt_or_eq_of_le hc).resolve_left hlt
      have hvan (t : Fin j) : H j (F j t.castSucc c) = 0 := by
        have hend : g j (F j t.castSucc c) = s := by
          change c.1.1 (t.castSucc.succ.succAbove (Fin.last j)) = s
          rw [Fin.succAbove_of_le_castSucc _ _ (by simp)]
          exact heq
        simp [H, hend]
      have hlastlt : g j (F j (Fin.last j) c) < s := by
        change c.1.1 ((Fin.last j).succ.succAbove (Fin.last j)) < s
        rw [Fin.succAbove_succ_self]
        exact lt_of_lt_of_eq (c.1.2 (by simp)) heq
      have hlast : A j (F j (Fin.last j) c) hlastlt = c := by
        apply Subtype.ext
        apply Subtype.ext
        funext u
        rw [hA]
        refine Fin.lastCases ?_ (fun u => ?_) u
        · simpa using heq.symm
        · simp [F, face]
      rw [show H (j + 1) c = 0 by simp only [H, dif_neg hlt], map_zero, zero_add]
      dsimp only [B]
      rw [Fin.sum_univ_castSucc]
      simp only [map_add, map_sum, map_smul, Finsupp.linearCombination_single, one_smul,
        hvan, smul_zero, Finset.sum_const_zero, zero_add, Fin.val_last]
      dsimp only [H]
      rw [dif_pos hlastlt, hlast, smul_smul, ← mul_pow]
      simp
  have hsupport (n : ℕ) (v : I n →₀ k) :
      Finsupp.linearCombination k (H n) v ∈ Finsupp.supported k k {c | g (n + 1) c ≤ s} := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    apply Submodule.sum_mem
    intro c _
    apply Submodule.smul_mem
    dsimp only [H]
    split_ifs with h
    · apply Submodule.smul_mem
      apply Finsupp.single_mem_supported
      change (A n c h).1.1 (Fin.last (n + 1)) ≤ s
      rw [hA]
      simp
    · exact Submodule.zero_mem _
  intro v hv
  let u : (free k (I (j + 2)) (g (j + 2))).obj s :=
    ⟨Finsupp.linearCombination k (H (j + 1)) v.1, hsupport _ _⟩
  refine ⟨u, ?_⟩
  apply Subtype.ext
  rw [igusa_free_hom_val (g (j + 1)) (g (j + 2)) (d (j + 1)) (B (j + 1)) (hd (j + 1))]
  change Finsupp.linearCombination k (B (j + 1))
    (Finsupp.linearCombination k (H (j + 1)) v.1) = v.1
  have hz : Finsupp.linearCombination k (B j) v.1 = 0 := by
    rw [← igusa_free_hom_val (g j) (g (j + 1)) (d j) (B j) (hd j) s v]
    have hv' : ((d j).app s).hom v = 0 := hv
    exact congrArg (fun w : (free k (I j) (g j)).obj s => w.1) hv'
  let L : (I (j + 1) →₀ k) →ₗ[k] (I (j + 1) →₀ k) :=
    (Finsupp.linearCombination k (B (j + 1))).comp
      (Finsupp.linearCombination k (H (j + 1))) +
    (Finsupp.linearCombination k (H j)).comp (Finsupp.linearCombination k (B j))
  have hLv : L v.1 = v.1 := by
    have hsum : v.1 = ∑ c ∈ v.1.support, v.1 c • Finsupp.single c 1 := by
      simpa only [Finsupp.sum, Finsupp.smul_single, smul_eq_mul, mul_one] using
        (Finsupp.sum_single v.1).symm
    rw [hsum, map_sum]
    apply Finset.sum_congr rfl
    intro c hc
    rw [map_smul]
    congr 1
    change Finsupp.linearCombination k (B (j + 1))
        (Finsupp.linearCombination k (H (j + 1)) (Finsupp.single c 1)) +
      Finsupp.linearCombination k (H j)
        (Finsupp.linearCombination k (B j) (Finsupp.single c 1)) = _
    simpa only [Finsupp.linearCombination_single, one_smul] using hidentity c (v.2 hc)
  change Finsupp.linearCombination k (B (j + 1))
      (Finsupp.linearCombination k (H (j + 1)) v.1) +
    Finsupp.linearCombination k (H j) (Finsupp.linearCombination k (B j) v.1) = _ at hLv
  simpa only [hz, map_zero, add_zero] using hLv

theorem igusa_eval_gen_zero {J : Type} (g : J → P) (a : J) (s : P)
    (hs : g a = s) (φ : free k J g ⟶ simple k s)
    (h : (φ.app s).hom ⟨Finsupp.single a 1,
      Finsupp.single_mem_supported k 1 (le_of_eq hs)⟩ = 0) :
    (φ.app (g a)).hom (gen J g a) = 0 := by
  subst s
  exact h

theorem igusa_eval_radical {J : Type} (g : J → P) (a : J) (x : P)
    (ha : g a ≤ x) (hne : g a ≠ x) (φ : free k J g ⟶ simple k x) :
    (φ.app x).hom ⟨Finsupp.single a 1,
      Finsupp.single_mem_supported k 1 ha⟩ = 0 := by
  classical
  apply hom_simple_zero_of_radical
  intro b hb
  exact Finsupp.single_eq_of_ne (fun h => hne (h ▸ hb))

theorem igusa_eval_bijective {J T : Type} [Finite J] [Finite T]
    (g : J → P) (x : P) (e : (simple k x).obj x ≃ₗ[k] k)
    (c : T → J) (hc : ∀ t, g (c t) = x)
    (hbij : Function.Bijective (fun t => (⟨c t, hc t⟩ : {a // g a = x}))) :
    Function.Bijective
      ({ toFun := fun φ t => e ((φ.app x).hom
            ⟨Finsupp.single (c t) 1, Finsupp.single_mem_supported k 1 (le_of_eq (hc t))⟩)
         map_add' := by
           intro φ ψ; funext t
           change e (_ + _) = e _ + e _
           exact e.map_add _ _
         map_smul' := by
           intro a φ; funext t
           change e (a • _) = a • e _
           exact e.map_smul a _ } :
        (free k J g ⟶ simple k x) →ₗ[k] (T → k)) := by
  classical
  let E : (free k J g ⟶ simple k x) →ₗ[k] (T → k) :=
    { toFun := fun φ t => e ((φ.app x).hom
        ⟨Finsupp.single (c t) 1, Finsupp.single_mem_supported k 1 (le_of_eq (hc t))⟩)
      map_add' := by
        intro φ ψ; funext t
        change e (_ + _) = e _ + e _
        exact e.map_add _ _
      map_smul' := by
        intro a φ; funext t
        change e (a • _) = a • e _
        exact e.map_smul a _ }
  have hinj : Function.Injective E := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro φ hφ
    apply show φ = 0 from ?_
    apply free_hom_ext
    intro a
    by_cases ha : g a = x
    · obtain ⟨t, ht⟩ := hbij.2 ⟨a, ha⟩
      have ht' : c t = a := congrArg Subtype.val ht
      have hz := congrFun hφ t
      change e ((φ.app x).hom _) = 0 at hz
      have hz' := e.injective (hz.trans e.map_zero.symm)
      have he : (⟨Finsupp.single (c t) 1,
          Finsupp.single_mem_supported k 1 (le_of_eq (hc t))⟩ : (free k J g).obj x) =
          ⟨Finsupp.single a 1, Finsupp.single_mem_supported k 1 (le_of_eq ha)⟩ :=
        Subtype.ext (congrArg (fun b => Finsupp.single b (1 : k)) ht')
      rw [he] at hz'
      exact igusa_eval_gen_zero g a x ha φ hz'
    · haveI := simple_subsingleton (k := k) x (g a) ha
      exact Subsingleton.elim _ _
  haveI : ∀ a, Module.Finite k ((simple k x).obj (g a)) := fun a => simple_finite x _
  obtain ⟨F⟩ := free_hom_equiv g (simple k x)
  haveI : Module.Finite k (free k J g ⟶ simple k x) := Module.Finite.equiv F.symm
  letI := Fintype.ofFinite T
  have hdim : Module.finrank k (free k J g ⟶ simple k x) = Module.finrank k (T → k) := by
    rw [finrank_hom_simple, fiberCard, Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (Equiv.ofBijective _ hbij)).symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

theorem igusa_extend_strictMono {x y : P} (hyx : y < x) {n : ℕ}
    (σ : Simplex {z : P // y < z ∧ z < x} n) :
    StrictMono (Fin.cons y (Fin.snoc (fun j => (σ.1 j).1) x)) := by
  have ht : StrictMono (Fin.snoc (fun j => (σ.1 j).1) x) := by
    intro a b
    refine Fin.lastCases ?_ (fun a => ?_) a
    · intro hab
      exact False.elim ((not_lt_of_ge (Fin.le_last b)) hab)
    · refine Fin.lastCases ?_ (fun b => ?_) b
      · intro _
        simpa using (σ.1 a).2.2
      · intro hab
        simpa using σ.2 (by simpa using hab)
  apply Fin.strictMono_cons.mpr
  refine ⟨?_, ht⟩
  intro j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simpa using hyx
  · simpa using (σ.1 j).2.1

theorem igusa_extend_bijective {x y : P} (hyx : y < x) (n : ℕ) :
    Function.Bijective (fun σ : Simplex {z : P // y < z ∧ z < x} n =>
      (⟨⟨⟨Fin.cons y (Fin.snoc (fun j => (σ.1 j).1) x),
        igusa_extend_strictMono hyx σ⟩, rfl⟩, by simp⟩ :
        {a : {c : Simplex P (n + 2) // c.1 0 = y} //
          a.1.1 (Fin.last (n + 2)) = x})) := by
  constructor
  · intro σ τ h
    apply Subtype.ext
    funext j
    apply Subtype.ext
    have hh := congrArg (fun a => a.1.1.1 j.castSucc.succ) h
    simpa using hh
  · intro a
    let σ : Simplex {z : P // y < z ∧ z < x} n :=
      ⟨fun j => ⟨a.1.1.1 j.castSucc.succ, by
        constructor
        · exact lt_of_eq_of_lt a.1.2.symm (a.1.1.2 (by simp))
        · exact lt_of_lt_of_eq (a.1.1.2 (by simp [Fin.lt_def]; omega)) a.2⟩,
        fun i j hij => a.1.1.2 (by simpa using hij)⟩
    refine ⟨σ, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact a.1.2.symm
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa using a.2.symm
      · simp [σ]

theorem igusa_extend_face {x y : P} (hyx : y < x) {n : ℕ}
    (σ : Simplex {z : P // y < z ∧ z < x} (n + 1)) (t : Fin (n + 2)) :
    face t.castSucc.succ
      (⟨Fin.cons y (Fin.snoc (fun j => (σ.1 j).1) x),
        igusa_extend_strictMono hyx σ⟩ : Simplex P (n + 3)) =
      ⟨Fin.cons y (Fin.snoc (fun j => ((face t σ).1 j).1) x),
        igusa_extend_strictMono hyx (face t σ)⟩ := by
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [face]
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · dsimp only [face, Function.comp_apply]
      rw [Fin.succ_succAbove_succ, Fin.cons_succ, Fin.cons_succ,
        Fin.succAbove_of_le_castSucc _ _ (by simpa using Fin.le_last t)]
      simp
    · change (Fin.cons y (Fin.snoc (fun j => (σ.1 j).1) x) : Fin (n + 4) → P)
          (t.castSucc.succ.succAbove i.castSucc.succ) = _
      rw [Fin.succ_succAbove_succ, Fin.castSucc_succAbove_castSucc]
      simp [face]

theorem igusa_eval_differential {x y : P} (j : ℕ)
    (d : free k {c : Simplex P (j + 1) // c.1 0 = y}
        (fun c => c.1.1 (Fin.last (j + 1))) ⟶
      free k {c : Simplex P j // c.1 0 = y} (fun c => c.1.1 (Fin.last j)))
    (hd : ∀ c : {c : Simplex P (j + 1) // c.1 0 = y},
      (((d.app (c.1.1 (Fin.last (j + 1)))).hom
        (gen _ (fun c => c.1.1 (Fin.last (j + 1))) c)).1) =
        ∑ t : Fin (j + 1), ((-1 : k) ^ (t.val + 1)) •
          Finsupp.single ⟨face t.succ c.1, igusa_face_start c.1 c.2 t⟩ 1)
    (φ : free k {c : Simplex P j // c.1 0 = y}
      (fun c => c.1.1 (Fin.last j)) ⟶ simple k x)
    (c : {c : Simplex P (j + 1) // c.1 0 = y})
    (hc : c.1.1 (Fin.last (j + 1)) ≤ x) :
    (φ.app x).hom ((d.app x).hom
      (⟨Finsupp.single c 1, Finsupp.single_mem_supported k 1 hc⟩ :
        (free k {c : Simplex P (j + 1) // c.1 0 = y}
          (fun c => c.1.1 (Fin.last (j + 1)))).obj x)) =
      ∑ t : Fin (j + 1), ((-1 : k) ^ (t.val + 1)) •
        (φ.app x).hom (⟨Finsupp.single
          ⟨face t.succ c.1, igusa_face_start c.1 c.2 t⟩ 1,
            Finsupp.single_mem_supported k 1 ((igusa_face_grade_le c.1 t).trans hc)⟩ :
          (free k {c : Simplex P j // c.1 0 = y}
            (fun c => c.1.1 (Fin.last j))).obj x) := by
  classical
  have hv : (d.app x).hom
      (⟨Finsupp.single c 1, Finsupp.single_mem_supported k 1 hc⟩ :
        (free k {c : Simplex P (j + 1) // c.1 0 = y}
          (fun c => c.1.1 (Fin.last (j + 1)))).obj x) =
      ∑ t : Fin (j + 1), ((-1 : k) ^ (t.val + 1)) •
        (⟨Finsupp.single ⟨face t.succ c.1, igusa_face_start c.1 c.2 t⟩ 1,
          Finsupp.single_mem_supported k 1 ((igusa_face_grade_le c.1 t).trans hc)⟩ :
            (free k {c : Simplex P j // c.1 0 = y}
              (fun c => c.1.1 (Fin.last j))).obj x) := by
    apply Subtype.ext
    erw [igusa_free_hom_val _ _ d _ hd]
    simp only [Finsupp.linearCombination_single, one_smul,
      Submodule.coe_sum, Submodule.coe_smul]
  rw [hv]
  erw [map_sum]
  apply Finset.sum_congr rfl
  intro t _
  exact (φ.app x).hom.map_smul _ _

theorem igusa_chain_cohom_finrank [Fintype P] {x y : P} (hyx : y < x)
    (d : ∀ j : ℕ, free k {c : Simplex P (j + 1) // c.1 0 = y}
        (fun c => c.1.1 (Fin.last (j + 1))) ⟶
      free k {c : Simplex P j // c.1 0 = y} (fun c => c.1.1 (Fin.last j)))
    (hd : ∀ j (c : {c : Simplex P (j + 1) // c.1 0 = y}),
      (((d j).app (c.1.1 (Fin.last (j + 1)))).hom
        (gen _ (fun c => c.1.1 (Fin.last (j + 1))) c)).1 =
        ∑ t : Fin (j + 1), ((-1 : k) ^ (t.val + 1)) •
          Finsupp.single ⟨face t.succ c.1, igusa_face_start c.1 c.2 t⟩ 1)
    (m : ℕ) :
    Module.finrank k (LinearMap.ker (Linear.leftComp k (simple k x) (d (m + 2))) ⧸
      (LinearMap.range (Linear.leftComp k (simple k x) (d (m + 1)))).comap
        (LinearMap.ker (Linear.leftComp k (simple k x) (d (m + 2)))).subtype) =
      redCohomDim k {z // y < z ∧ z < x} m := by
  classical
  let I := {z : P // y < z ∧ z < x}
  let J (n : ℕ) := {c : Simplex P n // c.1 0 = y}
  let g (n : ℕ) (c : J n) := c.1.1 (Fin.last n)
  let D (n : ℕ) := free k (J n) (g n)
  haveI := simple_finite (k := k) x x
  obtain ⟨e⟩ : Nonempty ((simple k x).obj x ≃ₗ[k] k) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by
      rw [simple_finrank, ite_eq_left rfl, Module.finrank_self])
  let C (n : ℕ) (σ : Simplex I n) : J (n + 2) :=
    ⟨⟨Fin.cons y (Fin.snoc (fun j => (σ.1 j).1) x),
      igusa_extend_strictMono hyx σ⟩, rfl⟩
  have hC (n : ℕ) (σ : Simplex I n) : g (n + 2) (C n σ) = x := by
    simp [g, C]
  let atx (n : ℕ) (c : J n) (hc : g n c ≤ x) : (D n).obj x :=
    ⟨Finsupp.single c 1, Finsupp.single_mem_supported k 1 hc⟩
  let E (n : ℕ) : (D (n + 2) ⟶ simple k x) →ₗ[k] (Simplex I n → k) :=
    { toFun := fun φ σ => e ((φ.app x).hom (atx _ (C n σ) (le_of_eq (hC n σ))))
      map_add' := by
        intro φ ψ; funext σ
        change e (_ + _) = e _ + e _
        exact e.map_add _ _
      map_smul' := by
        intro a φ; funext σ
        change e (a • _) = a • e _
        exact e.map_smul a _ }
  have hE (n : ℕ) : Function.Bijective (E n) :=
    igusa_eval_bijective (g (n + 2)) x e (C n) (hC n) (igusa_extend_bijective hyx n)
  let L (n : ℕ) := LinearEquiv.ofBijective (E n) (hE n)
  let c₀ : J 1 :=
    ⟨⟨Fin.cons y (fun _ : Fin 1 => x),
      Fin.strictMono_cons.mpr ⟨fun _ => hyx, Subsingleton.strictMono _⟩⟩, rfl⟩
  have hc₀ : g 1 c₀ = x := by simp [g, c₀]
  have hb₀ : Function.Bijective (fun _ : Unit => (⟨c₀, hc₀⟩ : {a : J 1 // g 1 a = x})) := by
    constructor
    · intro a b _
      exact Subsingleton.elim _ _
    · intro a
      refine ⟨(), ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · exact a.1.2.symm
      · have hj : j = Fin.last 0 := Subsingleton.elim _ _
        subst j
        simpa [c₀, g] using a.2.symm
  let E₀ : (D 1 ⟶ simple k x) →ₗ[k] (Unit → k) :=
    { toFun := fun φ _ => e ((φ.app x).hom (atx 1 c₀ (le_of_eq hc₀)))
      map_add' := by
        intro φ ψ; funext σ
        change e (_ + _) = e _ + e _
        exact e.map_add _ _
      map_smul' := by
        intro a φ; funext σ
        change e (a • _) = a • e _
        exact e.map_smul a _ }
  have hE₀ : Function.Bijective E₀ :=
    igusa_eval_bijective (g 1) x e (fun _ => c₀) (fun _ => hc₀) hb₀
  let L₀ := (LinearEquiv.ofBijective E₀ hE₀).trans (LinearEquiv.funUnique Unit k k)
  have hface (n : ℕ) (σ : Simplex I (n + 1)) (t : Fin (n + 2)) :
      (⟨face t.castSucc.succ (C (n + 1) σ).1,
        igusa_face_start _ (C (n + 1) σ).2 t.castSucc⟩ : J (n + 2)) = C n (face t σ) := by
    apply Subtype.ext
    exact igusa_extend_face hyx σ t
  have hS (n : ℕ) (φ : D (n + 2) ⟶ simple k x) :
      L (n + 1) (Linear.leftComp k (simple k x) (d (n + 2)) φ) =
        -(coboundary k I n (L n φ)) := by
    funext σ
    change e ((φ.app x).hom (((d (n + 2)).app x).hom
      (atx _ (C (n + 1) σ) (le_of_eq (hC _ _))))) = _
    rw [igusa_eval_differential (n + 2) (d (n + 2)) (hd (n + 2)) φ
      (C (n + 1) σ) (le_of_eq (hC _ _))]
    rw [map_sum, Fin.sum_univ_castSucc]
    have hz : (φ.app x).hom
        (atx _ ⟨face (Fin.last (n + 2)).succ (C (n + 1) σ).1,
          igusa_face_start _ (C (n + 1) σ).2 (Fin.last (n + 2))⟩
          ((igusa_face_grade_le _ _).trans (le_of_eq (hC _ _)))) = 0 := by
      apply igusa_eval_radical (g (n + 2))
        ⟨face (Fin.last (n + 2)).succ (C (n + 1) σ).1,
          igusa_face_start _ (C (n + 1) σ).2 (Fin.last (n + 2))⟩ x
        ((igusa_face_grade_le _ _).trans (le_of_eq (hC _ _)))
      have hh : g (n + 2)
          ⟨face (Fin.last (n + 2)).succ (C (n + 1) σ).1,
            igusa_face_start _ (C (n + 1) σ).2 (Fin.last (n + 2))⟩ =
          (σ.1 (Fin.last (n + 1))).1 := by
        dsimp only [g, face, C, Function.comp_apply]
        rw [Fin.succAbove_succ_self]
        change (Fin.snoc (fun j => (σ.1 j).1) x : Fin (n + 3) → P)
          (Fin.last (n + 1)).castSucc = _
        simp
      rw [hh]
      exact ne_of_lt (σ.1 (Fin.last (n + 1))).2.2
    simp only [map_smul]
    change (∑ t : Fin (n + 2), (-1 : k) ^ (t.castSucc.val + 1) •
      e ((φ.app x).hom (atx _
        ⟨face t.castSucc.succ (C (n + 1) σ).1,
          igusa_face_start _ (C (n + 1) σ).2 t.castSucc⟩
        ((igusa_face_grade_le _ _).trans (le_of_eq (hC _ _)))))) +
      (-1 : k) ^ ((Fin.last (n + 2)).val + 1) •
        e ((φ.app x).hom (atx _
          ⟨face (Fin.last (n + 2)).succ (C (n + 1) σ).1,
            igusa_face_start _ (C (n + 1) σ).2 _⟩
          ((igusa_face_grade_le _ _).trans (le_of_eq (hC _ _))))) = _
    rw [hz, map_zero, smul_zero, add_zero]
    change (∑ t : Fin (n + 2), (-1 : k) ^ (t.val + 1) •
      e ((φ.app x).hom (atx _
        ⟨face t.castSucc.succ (C (n + 1) σ).1,
          igusa_face_start _ (C (n + 1) σ).2 t.castSucc⟩
        ((igusa_face_grade_le _ _).trans (le_of_eq (hC _ _)))))) = _
    simp only [hface]
    simp only [coboundary, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.funLeft_apply, Pi.smul_apply, Pi.neg_apply, Finset.sum_apply,
      Finset.sum_neg_distrib]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro t _
    change (-1 : k) ^ (t.val + 1) • _ = -((-1 : k) ^ t.val • _)
    rw [pow_succ, mul_neg_one, neg_smul]
    rfl
  have hS₀ (φ : D 1 ⟶ simple k x) :
      L 0 (Linear.leftComp k (simple k x) (d 1) φ) = -(augment k I (L₀ φ)) := by
    funext σ
    change e ((φ.app x).hom (((d 1).app x).hom
      (atx _ (C 0 σ) (le_of_eq (hC _ _))))) = _
    rw [igusa_eval_differential 1 (d 1) (hd 1) φ (C 0 σ) (le_of_eq (hC _ _))]
    rw [map_sum, Fin.sum_univ_two]
    have hf₀ : (⟨face (0 : Fin 2).succ (C 0 σ).1,
        igusa_face_start _ (C 0 σ).2 0⟩ : J 1) = c₀ := by
      apply Subtype.ext
      apply Subtype.ext
      funext j
      fin_cases j <;> simp [C, c₀, face]
      change (Fin.snoc (fun j => (σ.1 j).1) x : Fin 2 → P) (Fin.last 1) = x
      exact Fin.snoc_last _ _
    have hz : (φ.app x).hom
        (atx 1 ⟨face (1 : Fin 2).succ (C 0 σ).1,
          igusa_face_start _ (C 0 σ).2 1⟩
          ((igusa_face_grade_le _ _).trans (le_of_eq (hC _ _)))) = 0 := by
      apply igusa_eval_radical (g 1)
        ⟨face (1 : Fin 2).succ (C 0 σ).1, igusa_face_start _ (C 0 σ).2 1⟩ x
        ((igusa_face_grade_le _ _).trans (le_of_eq (hC _ _)))
      change (σ.1 0).1 ≠ x
      exact ne_of_lt (σ.1 0).2.2
    change e ((-1 : k) ^ (0 + 1) • (φ.app x).hom (atx 1
        ⟨face (0 : Fin 2).succ (C 0 σ).1, igusa_face_start _ (C 0 σ).2 0⟩
        ((igusa_face_grade_le _ _).trans (le_of_eq (hC _ _))))) +
      e ((-1 : k) ^ (1 + 1) • (φ.app x).hom (atx 1
        ⟨face (1 : Fin 2).succ (C 0 σ).1, igusa_face_start _ (C 0 σ).2 1⟩
        ((igusa_face_grade_le _ _).trans (le_of_eq (hC _ _))))) = _
    simp only [hz, smul_zero, map_zero, add_zero, hf₀, Nat.zero_add,
      pow_one, neg_one_smul, map_neg]
    rfl
  haveI (n : ℕ) : Module.Finite k (D (n + 2) ⟶ simple k x) :=
    Module.Finite.equiv (L n).symm
  cases m with
  | zero =>
    exact igusa_cohom_finrank_congr_neg _ _ (augment k I) (coboundary k I 0)
      L₀ (L 0) (L 1) hS₀ (hS 0)
  | succ n =>
    exact igusa_cohom_finrank_congr_neg _ _ (coboundary k I n) (coboundary k I (n + 1))
      (L n) (L (n + 1)) (L (n + 2)) (hS n) (hS (n + 1))

/-- Theorem 5.8 (p. 19), from [30, Theorem 1.2]. For a finite poset, `y < x` with
`I(x, y) = {z : y < z < x}` nonempty, and `i ≥ 2`, `Ext^i(S_y, S_x) ≅ H̃^{i-2}(|I(x, y)|; k)`.

**Gap (error).** The printed formula orders the simple modules as `S_x, S_y` and uses ordinary cohomology.

**Change.** Reverses the arguments to `Ext` and uses reduced cohomology. -/
theorem theorem5_8 [Fintype P] {x y : P} (hyx : y < x) (hI : ∃ z, y < z ∧ z < x) {i : ℕ}
    (hi : 2 ≤ i) (C : Resolution (simple k y)) (hC : C.IsRes (i + 1)) :
    C.extDim (simple k x) i = redCohomDim k {z // y < z ∧ z < x} (i - 2) := by
  classical
  choose d hd using fun j => igusa_chain_differential (k := k) y j
  let I (j : ℕ) := {c : Simplex P j // c.1 0 = y}
  let g (j : ℕ) (c : I j) := c.1.1 (Fin.last j)
  let f := freeMap (fun _ : Unit => y) (fun q : {q // y < q} => q.1)
    (fun _ => Finsupp.single () (1 : k)) (simple_le y)
  let ε₀ : free k (I 0) (g 0) ⟶ free k Unit (fun _ => y) :=
    freeMap (fun _ : Unit => y) (g 0) (fun _ => Finsupp.single () (1 : k)) (by
      intro c _ _
      exact le_of_eq c.2.symm)
  let D : Resolution (simple k y) :=
    { I := I
      g := g
      ε := ε₀ ≫ cokernel.π f
      d := d }
  have hfin (j : ℕ) : Finite (D.I j) := by
    dsimp [D, I]
    infer_instance
  letI : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
  let c₀ : I 0 := ⟨⟨fun _ => y, Subsingleton.strictMono _⟩, rfl⟩
  let εinv : free k Unit (fun _ => y) ⟶ free k (I 0) (g 0) :=
    freeDesc (free k (I 0) (g 0)) (fun _ : Unit => y)
      (fun _ => gen (I 0) (g 0) c₀)
  have hεinv : εinv ≫ ε₀ = 𝟙 _ := by
    apply free_hom_ext
    intro u
    cases u
    change (ε₀.app y).hom ((εinv.app y).hom (gen Unit (fun _ => y) ())) =
      gen Unit (fun _ => y) ()
    rw [freeDesc_gen]
    exact freeDesc_gen (free k Unit (fun _ => y)) (g 0) _ c₀
  have hsurj : IsSurj D.ε := by
    intro r v
    have hπ : Function.Surjective ((cokernel.π f).app r).hom :=
      (ModuleCat.epi_iff_surjective _).mp inferInstance
    obtain ⟨u, rfl⟩ := hπ v
    refine ⟨(εinv.app r).hom u, ?_⟩
    have he := congrArg (fun φ : free k Unit (fun _ => y) ⟶ free k Unit (fun _ => y) =>
      (φ.app r).hom u) hεinv
    change ((cokernel.π f).app r).hom ((ε₀.app r).hom ((εinv.app r).hom u)) = _
    change (ε₀.app r).hom ((εinv.app r).hom u) = u at he
    rw [he]
  have hchain (j : ℕ) : D.d (j + 1) ≫ D.d j = 0 :=
    igusa_chain_complex y d hd j
  have haug : D.d 0 ≫ D.ε = 0 :=
    igusa_positive_chain_hom_zero y 0 (D.d 0 ≫ D.ε)
  have hle (j : ℕ) (s : P) :
      LinearMap.range ((D.d j).app s).hom ≤ D.kerAt j s :=
    igusa_resolution_range_le_ker D haug hchain j s
  have hzchains : Subsingleton (I 0) := igusa_zero_chains_subsingleton y
  have hzero (s : P) : D.kerAt 0 s ≤ LinearMap.range ((D.d 0).app s).hom := by
    intro v hv
    by_cases hys : y ≤ s
    · by_cases hsy : s = y
      · subst s
        haveI : Finite (I 0) := hfin 0
        letI : Unique (I 0) := ⟨⟨c₀⟩, fun _ => Subsingleton.elim _ _⟩
        letI : Fintype (I 0) := Fintype.ofFinite _
        haveI := simple_finite (k := k) y y
        haveI : Module.Finite k ((free k (I 0) (g 0)).obj y) :=
          inferInstanceAs (Module.Finite k (Finsupp.supported k k {c : I 0 | g 0 c ≤ y}))
        have hdim : Module.finrank k ((free k (I 0) (g 0)).obj y) =
            Module.finrank k ((simple k y).obj y) := by
          rw [simple_finrank, ite_eq_left rfl]
          change Module.finrank k (Finsupp.supported k k {c : I 0 | g 0 c ≤ y}) = 1
          rw [show {c : I 0 | g 0 c ≤ y} = Set.univ from
            Set.eq_univ_of_forall (fun c => le_of_eq c.2), Finsupp.supported_univ,
            finrank_top, Module.finrank_finsupp_self]
          simp
        have hinj : Function.Injective (D.ε.app y).hom :=
          (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr (hsurj y)
        have hv0 : v = 0 := hinj (hv.trans (map_zero _).symm)
        rw [hv0]
        exact Submodule.zero_mem _
      · have hlt : y < s := lt_of_le_of_ne hys (Ne.symm hsy)
        let c₁ : I 1 :=
          ⟨⟨Fin.cons y (fun _ : Fin 1 => s),
            Fin.strictMono_cons.mpr ⟨fun _ => hlt, Subsingleton.strictMono _⟩⟩, rfl⟩
        have hval : (((D.d 0).app s).hom (gen (I 1) (g 1) c₁)).1 =
            -(Finsupp.single c₀ (1 : k)) := by
          have he := hd 0 c₁
          change (((D.d 0).app s).hom (gen (I 1) (g 1) c₁)).1 =
            ∑ t : Fin 1, ((-1 : k) ^ (t.val + 1)) •
              Finsupp.single ⟨face t.succ c₁.1, igusa_face_start c₁.1 c₁.2 t⟩ 1 at he
          have hf : (⟨face (0 : Fin 1).succ c₁.1,
              igusa_face_start c₁.1 c₁.2 0⟩ : I 0) = c₀ := Subsingleton.elim _ _
          simpa only [Fin.sum_univ_one, Fin.val_zero, zero_add, pow_one,
            neg_one_smul, hf] using he
        let u : (free k (D.I 1) (D.g 1)).obj s := gen (I 1) (g 1) c₁
        refine ⟨-(v.1 c₀) • u, ?_⟩
        apply Subtype.ext
        rw [map_smul]
        change -(v.1 c₀) • (((D.d 0).app s).hom (gen (I 1) (g 1) c₁)).1 = v.1
        rw [hval, neg_smul_neg]
        apply Finsupp.ext
        intro c
        have hc : c = c₀ := Subsingleton.elim _ _
        subst c
        simp
    · have hv0 : v = 0 := by
        apply Subtype.ext
        apply Finsupp.ext
        intro c
        by_contra hc
        have hcs := v.2 (Finsupp.mem_support_iff.mpr hc)
        exact hys (le_of_eq c.2.symm |>.trans hcs)
      rw [hv0]
      exact Submodule.zero_mem _
  have hD : (∀ j, j + 1 < i + 1 → ∀ s,
      D.kerAt (j + 1) s ≤ LinearMap.range ((D.d (j + 1)).app s).hom) ∧
      D.extDim (simple k x) i = redCohomDim k {z // y < z ∧ z < x} (i - 2) := by
    constructor
    · intro j _ s
      exact igusa_chain_positive_exact y d hd j s
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
      change Module.finrank k (LinearMap.ker (Linear.leftComp k (simple k x) (d (m + 2))) ⧸
        (LinearMap.range (Linear.leftComp k (simple k x) (d (m + 1)))).comap
          (LinearMap.ker (Linear.leftComp k (simple k x) (d (m + 2)))).subtype) = _
      simpa only [Nat.add_sub_cancel] using igusa_chain_cohom_finrank hyx d hd m
  have hres : D.IsRes (i + 1) := by
    refine ⟨fun j _ => hfin j, hsurj, fun j hj s => le_antisymm (hle j s) ?_⟩
    cases j with
    | zero => exact hzero s
    | succ j => exact hD.1 j hj s
  exact (ext_indep hC hres (simple k x) (by omega)).trans hD.2

end Igusa

end P2410_22242

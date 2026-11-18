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

/-- **Gap (error).** Corrected form of Theorem 5.8 (p. 19). For a finite poset, `y < x` with
`I(x, y) = {z : y < z < x}` nonempty, and `i ≥ 2`, `Ext^i(S_y, S_x) ≅ H̃^{i-2}(|I(x, y)|; k)`.
Source: cited, [30, Theorem 1.2]. -/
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
  have hD : (∀ j < i + 1, Covers (D.d j) (D.kerAt j)) ∧
      D.extDim (simple k x) i = redCohomDim k {z // y < z ∧ z < x} (i - 2) := by
    sorry
  have hres : D.IsRes (i + 1) := ⟨fun j _ => hfin j, hsurj, hD.1⟩
  exact (ext_indep hC hres (simple k x) (by omega)).trans hD.2

end Igusa

end P2410_22242

import Persistence.Modules

open CategoryTheory

noncomputable section

namespace P2410_22242

variable {P : Type} [PartialOrder P] {k : Type} [Field k]

section Resolutions

theorem bool_le_false {b : Bool} (h : b ≤ false) : b = false := by
  cases b
  · rfl
  · exact absurd h (by decide)

theorem exists_S : ∃ (M : PMod Bool k) (uf : M.obj false) (ut : M.obj true),
    uf ≠ 0 ∧ ut ≠ 0 ∧ (∀ y : M.obj false, ∃ c : k, y = c • uf) ∧
      (∀ y : M.obj true, ∃ c : k, y = c • ut) ∧
      (∀ (h : false ⟶ true) (y : M.obj false), (M.map h).hom y = 0) := by
  refine ⟨{ obj := fun _ => ModuleCat.of k k
            map := fun {s t} _ => if s = t then 𝟙 _ else 0
            map_id := ?_
            map_comp := ?_ }, (1 : k), (1 : k), one_ne_zero, one_ne_zero,
    fun y => ⟨y, by show y = y • (1 : k); simp⟩, fun y => ⟨y, by show y = y • (1 : k); simp⟩, ?_⟩
  · intro X; simp
  · intro s t u f g
    have h1 := leOfHom f
    have h2 := leOfHom g
    cases s <;> cases t <;> cases u <;> simp_all <;> exact absurd ‹true ≤ false› (by decide)
  · intro h y
    show (if false = true then 𝟙 (ModuleCat.of k k) else 0 : ModuleCat.of k k ⟶ ModuleCat.of k k).hom y = 0
    simp

theorem covers_top_iso {X Y : PMod P k} (e : X ≅ Y) {I : Type} {g : I → P}
    {f : free k I g ⟶ X} (hf : Covers f (fun _ => ⊤)) : Covers (f ≫ e.hom) (fun _ => ⊤) := by
  intro r
  rw [LinearMap.range_eq_top]
  intro y
  obtain ⟨x, hx⟩ := LinearMap.range_eq_top.mp (hf r) ((e.inv.app r).hom y)
  refine ⟨x, ?_⟩
  show (e.hom.app r).hom ((f.app r).hom x) = y
  rw [hx]
  simpa using comp_eq_apply e.inv_hom_id r y

theorem kerAt_zero_transport {M N : PMod P k} (e : M ≅ N) {I : Type} {g : I → P}
    (ε : free k I g ⟶ M) (r : P) :
    LinearMap.ker ((ε ≫ e.hom).app r).hom = LinearMap.ker (ε.app r).hom := by
  ext x
  simp only [LinearMap.mem_ker]
  show (e.hom.app r).hom ((ε.app r).hom x) = 0 ↔ _
  constructor
  · intro h1
    have := comp_eq_apply e.hom_inv_id r ((ε.app r).hom x)
    rw [h1, map_zero] at this
    simpa using this.symm
  · intro hx
    rw [hx, map_zero]

theorem transport_minres {M N : PMod P k} (e : M ≅ N) {n : ℕ} (C : Resolution M)
    (hC : C.IsMinRes n) :
    ∃ C' : Resolution N, C'.IsMinRes n ∧ ∀ i, fiberCard (C'.g i) = fiberCard (C.g i) := by
  have hk : ∀ i, Resolution.kerAt (⟨C.I, C.g, C.ε ≫ e.hom, C.d⟩ : Resolution N) i
      = C.kerAt i := by
    intro i
    cases i with
    | zero => funext r; exact kerAt_zero_transport e C.ε r
    | succ i => rfl
  refine ⟨⟨C.I, C.g, C.ε ≫ e.hom, C.d⟩, ⟨hC.1, ?_, ?_⟩, fun i => rfl⟩
  · obtain ⟨hfin, hcov, hmin⟩ := hC.2.1
    refine ⟨hfin, covers_top_iso e hcov, fun J _ h f' hc => ?_⟩
    exact hmin J h (f' ≫ e.symm.hom) (covers_top_iso e.symm hc)
  · intro i hi
    have := hC.2.2 i hi
    show IsMinCover (C.d i) (Resolution.kerAt (⟨C.I, C.g, C.ε ≫ e.hom, C.d⟩ : Resolution N) i)
    rw [hk i]
    exact this

/-- Lemma A.1 (p. 23), first claim. A projective cover sends each generator to a nonzero
element. -/
theorem lemmaA_1 {M : PMod P k} {I : Type} {g : I → P} (f : free k I g ⟶ M) (hf : IsCover f)
    (j : I) : (f.app (g j)).hom (gen I g j) ≠ 0 := by
  intro h0
  obtain ⟨f', hf'⟩ := exists_restr f j
  exact not_mem_restr_range hf j f' hf' (by rw [h0]; exact Submodule.zero_mem _)

/-- **Gap (error).** Lemma A.1 (p. 23), second claim: "`{j}` is the only preimage of
`g_{f(j)}({j})`". It is false. Counterexample: `P = {b < a}`, `M = S_b ⊕ S_a`, cover
`P_b{β} ⊕ P_a{α} → M`; then `α` and `α + β` have the same image at `a`. -/
theorem lemmaA_1_counterexample : ¬ ∀ (M : PMod Bool k) (f : free k Bool id ⟶ M), IsCover f →
      ∀ (j : Bool) (x : (free k Bool id).obj j),
        (f.app j).hom x = (f.app j).hom (gen Bool id j) → x = gen Bool id j := by
  intro H
  obtain ⟨M, uf, ut, huf, hut, hcf, hct, hz⟩ := exists_S (k := k)
  let x0 : ∀ i : Bool, M.obj (id i) := fun i => Bool.rec (motive := fun i => M.obj (id i)) uf ut i
  obtain ⟨f, hf1, hf2⟩ : ∃ f : free k Bool id ⟶ M, (f.app false).hom (gen Bool id false) = uf ∧
      (f.app true).hom (gen Bool id true) = ut :=
    ⟨freeDesc M id x0, freeDesc_gen M id x0 false, freeDesc_gen M id x0 true⟩
  have hzb : ∀ b (hh : b ≤ true), b = false → ∀ y : M.obj b, (M.map (homOfLE hh)).hom y = 0 := by
    intro b hh hb
    subst hb
    exact hz _
  have hcover : IsCover f := by
    refine ⟨inferInstance, ?_, ?_⟩
    · intro r
      rw [LinearMap.range_eq_top]
      intro y
      cases r
      · obtain ⟨c, rfl⟩ := hcf y
        exact ⟨c • gen Bool id false, by rw [map_smul, hf1]⟩
      · obtain ⟨c, rfl⟩ := hct y
        exact ⟨c • gen Bool id true, by rw [map_smul, hf2]⟩
    · intro J _ h f' hc
      have hc1 := hc false
      have hc2 := hc true
      have e1 : ∃ j, h j = false := by
        by_contra hno
        push_neg at hno
        have : uf ∈ LinearMap.range (f'.app false).hom := by rw [hc1]; trivial
        obtain ⟨w, hw⟩ := this
        apply huf
        rw [← hw]
        have hw0 : w = 0 := by
          apply Subtype.ext
          refine Finsupp.ext fun i => ?_
          show w.1 i = (0 : J →₀ k) i
          by_contra hne
          have hle := w.2 (Finsupp.mem_support_iff.mpr hne)
          exact hno i (bool_le_false hle)
        rw [hw0, map_zero]
      have e2 : ∃ j, h j = true := by
        by_contra hno
        push_neg at hno
        have hfalse : ∀ j, h j = false := fun j => by
          cases hh : h j
          · rfl
          · exact absurd hh (hno j)
        have : ut ∈ LinearMap.range (f'.app true).hom := by rw [hc2]; trivial
        obtain ⟨w, hw⟩ := this
        apply hut
        rw [← hw]
        have hmem := mem_of_gens_supp f' true ⊥ w (fun i hh _ => by
          rw [Submodule.mem_bot]
          exact hzb _ hh (hfalse i) _)
        exact Submodule.mem_bot k |>.mp hmem
      obtain ⟨j1, hj1⟩ := e1
      obtain ⟨j2, hj2⟩ := e2
      have hinj : Function.Injective (fun b : Bool => if b then j2 else j1) := by
        intro a b hab
        cases a <;> cases b <;> simp at hab ⊢
        · have : h j1 = h j2 := by rw [hab]
          rw [hj1, hj2] at this
          exact absurd this (by decide)
        · have : h j1 = h j2 := by rw [hab]
          rw [hj1, hj2] at this
          exact absurd this (by decide)
      have := Nat.card_le_card_of_injective _ hinj
      simpa using this
  let x : (free k Bool id).obj true := gen Bool id true +
    ((free k Bool id).map (homOfLE (show id false ≤ true by decide))).hom (gen Bool id false)
  have h1 : (f.app true).hom x = (f.app true).hom (gen Bool id true) := by
    simp only [x, map_add]
    rw [app_map_gen f false (show id false ≤ true by decide)]
    have h0 : (M.map (homOfLE (show id false ≤ true by decide))).hom
        ((f.app (id false)).hom (gen Bool id false)) = 0 := hz _ _
    rw [h0, add_zero]
  have h2 := congrArg (fun z : (free k Bool id).obj true => Subtype.val z false) (H M f hcover true x h1)
  have h2' : ((Finsupp.single true (1 : k) + Finsupp.single false 1 : Bool →₀ k) false : k) =
      (Finsupp.single true (1 : k) : Bool →₀ k) false := h2
  simp at h2'

/-- **Gap (error).** Corrected form of Lemma A.1 (p. 23), second claim, which the proof of
Lemma 2.14 needs: an endomorphism `θ` of the domain of a projective cover `f` with
`θ ≫ f = f` is an isomorphism. Results used: `lemmaA_1`, `lemma2_4`. -/
theorem lemmaA_1_corrected {M : PMod P k} {I : Type} {g : I → P} (f : free k I g ⟶ M)
    (hf : IsCover f) (θ : free k I g ⟶ free k I g) (hθ : θ ≫ f = f) : IsIso θ :=
  isIso_of_comp_eq hf θ hθ

/-- Lemma 2.14 (p. 7), first claim. A finitely `n`-resolvable module has a minimal projective
`n`-resolution. -/
theorem lemma2_14_exists {M : PMod P k} {n : ℕ} (hM : Resolvable M n) :
    ∃ C : Resolution M, C.IsMinRes n := by
  obtain ⟨C0, h0⟩ := hM
  exact exists_min_res C0 h0

/-- Lemma 2.14 (p. 7), second claim. The stages of a minimal resolution have at most the
generators of any resolution, grade by grade. **Gap (error).** The source proof uses the false
second claim of Lemma A.1; `lemmaA_1_corrected` replaces it.
Results used: Lemma 2.4, `lemmaA_1_corrected`, Lemma 2.5. -/
theorem lemma2_14_le {M : PMod P k} {n : ℕ} {C C' : Resolution M} (hC : C.IsMinRes n)
    (hC' : C'.IsRes n) (i : ℕ) (hi : i ≤ n) (r : P) :
    fiberCard (C.g i) r ≤ fiberCard (C'.g i) r := by
  obtain ⟨hCfin, hCcov, hCmin⟩ := hC
  obtain ⟨hC'fin, hC'surj, hC'cov⟩ := hC'
  have hCcov' : IsMinCover C.ε (fun _ => ⊤) := hCcov
  have hCsurj : IsSurj C.ε := fun r => LinearMap.range_eq_top.mp (hCcov'.2.1 r)
  have main : ∀ j, j ≤ n → ∃ (φ : free k (C.I j) (C.g j) ⟶ free k (C'.I j) (C'.g j))
      (ψ : free k (C'.I j) (C'.g j) ⟶ free k (C.I j) (C.g j)), φ ≫ ψ = 𝟙 _ ∧
      (∀ r x, x ∈ C.kerAt j r → (φ.app r).hom x ∈ C'.kerAt j r) ∧
      (∀ r y, y ∈ C'.kerAt j r → (ψ.app r).hom y ∈ C.kerAt j r) := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨φ0, hφ0⟩ := lemma2_4 C'.ε hC'surj (C.g 0) C.ε
      obtain ⟨ψ0, hψ0⟩ := lemma2_4 C.ε hCsurj (C'.g 0) C'.ε
      have hθ : (φ0 ≫ ψ0) ≫ C.ε = C.ε := by rw [Category.assoc, hψ0, hφ0]
      haveI : IsIso (φ0 ≫ ψ0) := isIso_of_comp_eq hCcov' _ hθ
      obtain ⟨ψ1, hψ1, hψ1z⟩ := retract_fix φ0 ψ0
      refine ⟨φ0, ψ1, hψ1, ?_, ?_⟩
      · intro r x hx
        rw [mem_kerAt_zero] at hx ⊢
        rw [comp_eq_apply hφ0]; exact hx
      · intro r y hy
        rw [mem_kerAt_zero] at hy ⊢
        have h2 : ψ1 ≫ C.ε = C'.ε := by rw [hψ1z C.ε hθ, hψ0]
        rw [comp_eq_apply h2]; exact hy
    | succ j ih =>
      intro hj
      have hjn : j < n := hj
      obtain ⟨φ, ψ, hφψ, hφ, hψ⟩ := ih hjn.le
      obtain ⟨hfinj, hcovj, hminj⟩ := hCmin j hjn
      have hcov' := hC'cov j hjn
      obtain ⟨φ', hφ'⟩ := lift_through_cover hcov' (C.d j ≫ φ) (fun r x =>
        hφ r _ ((hcovj r).le ⟨x, rfl⟩))
      obtain ⟨ψ', hψ'⟩ := lift_through_cover hcovj (C'.d j ≫ ψ) (fun r y =>
        hψ r _ ((hcov' r).le ⟨y, rfl⟩))
      have hθ : (φ' ≫ ψ') ≫ C.d j = C.d j := by
        rw [Category.assoc, hψ', ← Category.assoc, hφ', Category.assoc, hφψ, Category.comp_id]
      haveI : IsIso (φ' ≫ ψ') := isIso_of_comp_eq ⟨hfinj, hcovj, hminj⟩ _ hθ
      obtain ⟨ψ'', hψ''1, hψ''z⟩ := retract_fix φ' ψ'
      have hψ''d : ψ'' ≫ C.d j = C'.d j ≫ ψ := by rw [hψ''z _ hθ, hψ']
      refine ⟨φ', ψ'', hψ''1, ?_, ?_⟩
      · intro r x hx
        rw [mem_kerAt_succ] at hx ⊢
        rw [comp_eq_apply hφ']
        show (φ.app r).hom (((C.d j).app r).hom x) = 0
        rw [hx, map_zero]
      · intro r y hy
        rw [mem_kerAt_succ] at hy ⊢
        rw [comp_eq_apply hψ''d]
        show (ψ.app r).hom (((C'.d j).app r).hom y) = 0
        rw [hy, map_zero]
  obtain ⟨φ, ψ, hφψ, -, -⟩ := main i hi
  haveI := hCfin i hi
  haveI := hC'fin i hi
  refine fiber_le_of_retract φ ψ r (fun x => ?_)
  have := comp_eq_apply hφψ r x
  simpa using this

/-- Section 2 (p. 7). The Betti tables do not depend on the minimal resolution.
Results used: Lemma 2.14. -/
theorem betti_eq_of_isMinRes {M : PMod P k} {n : ℕ} {C : Resolution M} (hC : C.IsMinRes n)
    (i : ℕ) (hi : i ≤ n) : betti M i = fiberCard (C.g i) := by
  classical
  have hCi : C.IsMinRes i :=
    ⟨fun j hj => hC.1 j (hj.trans hi), hC.2.1, fun j hj => hC.2.2 j (lt_of_lt_of_le hj hi)⟩
  have hex : ∃ C : Resolution M, C.IsMinRes i := ⟨C, hCi⟩
  have hbet : betti M i = fiberCard ((Classical.choose hex).g i) := by
    unfold betti; rw [dif_pos hex]
  rw [hbet]
  have h2 : (Classical.choose hex).IsMinRes i := Classical.choose_spec hex
  funext r
  apply le_antisymm
  · exact lemma2_14_le h2 (isRes_of_isMinRes hCi) i le_rfl r
  · exact lemma2_14_le hCi (isRes_of_isMinRes h2) i le_rfl r

/-- Betti tables are invariant under isomorphism. -/
theorem betti_congr {M N : PMod P k} (e : M ≅ N) (i : ℕ) : betti M i = betti N i := by
  classical
  by_cases h : ∃ C : Resolution M, C.IsMinRes i
  · obtain ⟨C, hC⟩ := h
    obtain ⟨C', hC', hg⟩ := transport_minres e C hC
    rw [betti_eq_of_isMinRes hC i le_rfl, betti_eq_of_isMinRes hC' i le_rfl, hg]
  · have h' : ¬ ∃ C : Resolution N, C.IsMinRes i := by
      rintro ⟨C, hC⟩
      obtain ⟨C', hC', -⟩ := transport_minres e.symm C hC
      exact h ⟨C', hC'⟩
    unfold betti
    rw [dif_neg h, dif_neg h']

end Resolutions

end P2410_22242

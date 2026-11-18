import P2410_22242.Graphs

/-!
# 2410.22242, Section 3: collapses and deletions preserve homology

Source: Y. Luo, D. Morozov, L. Scoccola, *Computing Betti tables and minimal presentations of
zero-dimensional persistent homology*, arXiv:2410.22242v3, pages 8–9.
-/

open CategoryTheory Limits

noncomputable section

namespace P2410_22242

namespace FGraph

variable {P : Type} [PartialOrder P] (k : Type) [Field k] (G : FGraph P)

theorem vertexClass_eq_of_comp_eq {r : P} {v w : G.V} {hv : G.fv v ≤ r}
    {hw : G.fv w ≤ r} (h : G.comp r v hv = G.comp r w hw) :
    G.vertexClass k r v hv = G.vertexClass k r w hw := by
  obtain ⟨φ, hφ⟩ := G.lemma2_1 k r
  rw [← hφ v hv, ← hφ w hw, h]

theorem h0_hom_ext {X : PMod P k} (φ ψ : G.H0 k ⟶ X)
    (h : ∀ v, (φ.app (G.fv v)).hom (G.vertexClass k (G.fv v) v le_rfl) =
      (ψ.app (G.fv v)).hom (G.vertexClass k (G.fv v) v le_rfl)) : φ = ψ := by
  apply (cancel_epi (cokernel.π (G.del1 k))).1
  apply free_hom_ext
  intro v
  exact h v

theorem h0_map_exists (H : FGraph P) (f : G.V → H.V)
    (hf : ∀ v, H.fv (f v) ≤ G.fv v)
    (hc : ∀ d, H.comp (G.fe d) (f (G.src d)) ((hf _).trans (G.le_src d)) =
      H.comp (G.fe d) (f (G.tgt d)) ((hf _).trans (G.le_tgt d))) :
    ∃ F : G.H0 k ⟶ H.H0 k, ∀ r v (hv : G.fv v ≤ r),
      (F.app r).hom (G.vertexClass k r v hv) =
        H.vertexClass k r (f v) ((hf v).trans hv) := by
  let L : G.C0 k ⟶ H.H0 k := freeDesc (H.H0 k) G.fv
    (fun v => H.vertexClass k (G.fv v) (f v) (hf v))
  have hL : ∀ r v (hv : G.fv v ≤ r),
      (L.app r).hom (((G.C0 k).map (homOfLE hv)).hom (gen G.V G.fv v)) =
        H.vertexClass k r (f v) ((hf v).trans hv) := by
    intro r v hv
    have hn := congrArg (fun t => t.hom (gen G.V G.fv v)) (L.naturality (homOfLE hv))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hn
    rw [hn, freeDesc_gen]
    exact H.lemma2_1_natural k hv (f v) (hf v)
  have hz : G.del1 k ≫ L = 0 := by
    apply free_hom_ext
    intro d
    change (L.app (G.fe d)).hom
      (((G.del1 k).app (G.fe d)).hom (gen G.E G.fe d)) = 0
    have hd : ((G.del1 k).app (G.fe d)).hom (gen G.E G.fe d) =
        ((G.C0 k).map (homOfLE (G.le_tgt d))).hom (gen G.V G.fv (G.tgt d)) -
        ((G.C0 k).map (homOfLE (G.le_src d))).hom (gen G.V G.fv (G.src d)) := by
      have hg := freeDesc_gen (G.C0 k) G.fe
        (fun c => (⟨G.bdry k c, freeMap_mem G.fv G.fe (G.bdry k) (G.bdry_grade k) c⟩ :
          (G.C0 k).obj (G.fe c))) d
      exact hg
    rw [hd, map_sub, hL, hL, sub_eq_zero]
    exact (H.vertexClass_eq_of_comp_eq k (hc d)).symm
  refine ⟨cokernel.desc (G.del1 k) L hz, ?_⟩
  intro r v hv
  have ht := congrArg (fun t => (t.app r).hom
    (((G.C0 k).map (homOfLE hv)).hom (gen G.V G.fv v)))
    (cokernel.π_desc (G.del1 k) L hz)
  exact ht.trans (hL r v hv)

theorem collapse_grade {e : G.E} (he : G.Collapsible e) (v : G.V) :
    G.fv (G.collapseVert he v).1 ≤ G.fv v := by
  classical
  unfold collapseVert
  split_ifs with h
  · have hf : G.fv (G.removed e) = G.fe e := by
      unfold removed
      split_ifs with hs
      · exact hs.symm
      · exact (he.2.resolve_left hs).symm
    rw [h, hf]
    unfold kept
    split_ifs
    · exact G.le_tgt e
    · exact G.le_src e
  · exact le_rfl

theorem collapse_comp_eq {e : G.E} (he : G.Collapsible e) (r : P)
    (v : G.V) (hv : G.fv v ≤ r) :
    G.comp r v hv = G.comp r (G.collapseVert he v).1
      ((G.collapse_grade he v).trans hv) := by
  classical
  by_cases h : v = G.removed e
  · subst v
    have hf : G.fv (G.removed e) = G.fe e := by
      unfold removed
      split_ifs with hs
      · exact hs.symm
      · exact (he.2.resolve_left hs).symm
    have hfe : G.fe e ≤ r := by rw [← hf]; exact hv
    have hconn : G.comp r (G.src e) ((G.le_src e).trans hfe) =
        G.comp r (G.tgt e) ((G.le_tgt e).trans hfe) :=
      Quot.sound ⟨e, hfe, rfl, rfl⟩
    by_cases hs : G.fe e = G.fv (G.src e)
    · simpa [removed, kept, collapseVert, hs] using hconn
    · simpa [removed, kept, collapseVert, hs] using hconn.symm
  · simp only [collapseVert, dite_eq_right h]

theorem collapse_h0_iso {e : G.E} (he : G.Collapsible e) :
    Nonempty (G.H0 k ≅ (G.collapse he).H0 k) := by
  classical
  obtain ⟨F, hF⟩ := G.h0_map_exists k (G.collapse he) (G.collapseVert he)
    (G.collapse_grade he) (by
      intro d
      by_cases hd : d = e
      · subst d
        have hp : G.collapseVert he (G.src e) = G.collapseVert he (G.tgt e) := by
          apply Subtype.ext
          by_cases hs : G.fe e = G.fv (G.src e)
          · simp [collapseVert, removed, kept, hs, he.1.symm]
          · simp [collapseVert, removed, kept, hs, he.1]
        simp only [hp]
      · exact Quot.sound ⟨⟨d, hd⟩, le_rfl, rfl, rfl⟩)
  obtain ⟨R, hR⟩ := (G.collapse he).h0_map_exists k G Subtype.val
    (fun _ => le_rfl) (by
      intro d
      have hs := G.collapse_comp_eq he (G.fe d.1) (G.src d.1) (G.le_src d.1)
      have ht := G.collapse_comp_eq he (G.fe d.1) (G.tgt d.1) (G.le_tgt d.1)
      have hc : G.comp (G.fe d.1) (G.src d.1) (G.le_src d.1) =
          G.comp (G.fe d.1) (G.tgt d.1) (G.le_tgt d.1) :=
        Quot.sound ⟨d.1, le_rfl, rfl, rfl⟩
      exact hs.symm.trans (hc.trans ht))
  refine ⟨⟨F, R, ?_, ?_⟩⟩
  · apply G.h0_hom_ext k
    intro v
    change (R.app _).hom ((F.app _).hom _) = _
    exact ((congrArg (R.app _).hom (hF _ v le_rfl)).trans
      (hR _ (G.collapseVert he v) (G.collapse_grade he v))).trans
      (G.vertexClass_eq_of_comp_eq k (G.collapse_comp_eq he _ v le_rfl)).symm
  · apply (G.collapse he).h0_hom_ext k
    intro v
    change (F.app _).hom ((R.app _).hom _) = _
    rw [hR, hF]
    have hv : G.collapseVert he v.1 = v := by
      apply Subtype.ext
      simp [collapseVert, v.2]
    simp only [hv]
    rfl

theorem delete_h0_iso {e : G.E} (he : G.Deletable e) :
    Nonempty (G.H0 k ≅ (G.delete e).H0 k) := by
  obtain ⟨F, hF⟩ := G.h0_map_exists k (G.delete e) id (fun _ => le_rfl) (by
    intro d
    by_cases hd : d = e
    · subst d
      exact he
    · exact Quot.sound ⟨⟨d, hd⟩, le_rfl, rfl, rfl⟩)
  obtain ⟨R, hR⟩ := (G.delete e).h0_map_exists k G id (fun _ => le_rfl) (by
    intro d
    exact Quot.sound ⟨d.1, le_rfl, rfl, rfl⟩)
  refine ⟨⟨F, R, ?_, ?_⟩⟩
  · apply G.h0_hom_ext k
    intro v
    change (R.app _).hom ((F.app _).hom _) = _
    exact (congrArg (R.app _).hom (hF _ v le_rfl)).trans (hR _ v le_rfl)
  · apply (G.delete e).h0_hom_ext k
    intro v
    change (F.app _).hom ((R.app _).hom _) = _
    exact (congrArg (F.app _).hom (hR _ v le_rfl)).trans (hF _ v le_rfl)

theorem kernel_split_iso {A B C Z : PMod P k} (dA : A ⟶ C) (dB : B ⟶ C)
    (i : A ⟶ B) (p : B ⟶ A) (s : Z ⟶ B) (q : B ⟶ Z)
    (hi : i ≫ dB = dA) (hp : p ≫ dA = dB) (hs : s ≫ dB = 0)
    (hip : i ≫ p = 𝟙 A) (hiq : i ≫ q = 0) (hsp : s ≫ p = 0)
    (hsq : s ≫ q = 𝟙 Z) (hpi : p ≫ i + q ≫ s = 𝟙 B) :
    Nonempty (kernel dB ≅ kernel dA ⊞ Z) := by
  let a : kernel dA ⟶ kernel dB := kernel.lift dB (kernel.ι dA ≫ i)
    (by rw [Category.assoc, hi]; exact kernel.condition dA)
  let b : Z ⟶ kernel dB := kernel.lift dB s hs
  let c : kernel dB ⟶ kernel dA := kernel.lift dA (kernel.ι dB ≫ p)
    (by rw [Category.assoc, hp]; exact kernel.condition dB)
  let d : kernel dB ⟶ Z := kernel.ι dB ≫ q
  have hac : a ≫ c = 𝟙 _ := by
    apply (cancel_mono (kernel.ι dA)).1
    simp [a, c, Category.assoc, hip]
  have had : a ≫ d = 0 := by
    simp [a, d, Category.assoc, hiq]
  have hbc : b ≫ c = 0 := by
    apply (cancel_mono (kernel.ι dA)).1
    simp [b, c, Category.assoc, hsp]
  have hbd : b ≫ d = 𝟙 _ := by
    simp [b, d, hsq]
  have hsum : c ≫ a + d ≫ b = 𝟙 _ := by
    apply (cancel_mono (kernel.ι dB)).1
    simp only [Preadditive.add_comp, Category.assoc, kernel.lift_ι, Category.id_comp, a, b]
    change (c ≫ kernel.ι dA) ≫ i + (kernel.ι dB ≫ q) ≫ s = kernel.ι dB
    rw [show c ≫ kernel.ι dA = kernel.ι dB ≫ p from kernel.lift_ι _ _ _]
    rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, hpi, Category.comp_id]
  refine ⟨⟨biprod.lift c d, biprod.desc a b, ?_, ?_⟩⟩
  · simpa only [biprod.lift_desc] using hsum
  · apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [Category.assoc, hac, had, hbc, hbd]

set_option backward.isDefEq.respectTransparency false in
theorem deletable_boundary_witness {e : G.E} (he : G.Deletable e) :
    ∃ t : ((G.delete e).C1 k).obj (G.fe e),
      (((G.delete e).del1 k).app (G.fe e)).hom t =
        ((G.C0 k).map (homOfLE (G.le_tgt e))).hom (gen G.V G.fv (G.tgt e)) -
        ((G.C0 k).map (homOfLE (G.le_src e))).hom (gen G.V G.fv (G.src e)) := by
  have hc := (G.delete e).vertexClass_eq_of_comp_eq k he
  obtain ⟨φ, hφ⟩ := ((G.delete e).lemma3_1 k (G.fe e)).1
  have hz : (((cokernel.π ((G.delete e).del1 k)).app (G.fe e))).hom
      (((G.C0 k).map (homOfLE (G.le_tgt e))).hom (gen G.V G.fv (G.tgt e)) -
        ((G.C0 k).map (homOfLE (G.le_src e))).hom (gen G.V G.fv (G.src e))) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact hc.symm
  have hq := congrArg (fun t => t.hom
      (((G.C0 k).map (homOfLE (G.le_tgt e))).hom (gen G.V G.fv (G.tgt e)) -
        ((G.C0 k).map (homOfLE (G.le_src e))).hom (gen G.V G.fv (G.src e)))) hφ
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hq
  rw [hz, map_zero] at hq
  exact (Submodule.Quotient.mk_eq_zero _).1 hq.symm

theorem kernel_split_of_boundary {A B C Z : PMod P k} (dA : A ⟶ C) (dB : B ⟶ C)
    (i : A ⟶ B) (p : B ⟶ A) (j : Z ⟶ B) (q : B ⟶ Z)
    (hi : i ≫ dB = dA)
    (hip : i ≫ p = 𝟙 A) (hiq : i ≫ q = 0) (hjp : j ≫ p = 0)
    (hjq : j ≫ q = 𝟙 Z) (hpi : p ≫ i + q ≫ j = 𝟙 B)
    (t : Z ⟶ A) (ht : t ≫ dA = j ≫ dB) :
    Nonempty (kernel dB ≅ kernel dA ⊞ Z) := by
  have hp : (p + q ≫ t) ≫ dA = dB := by
    rw [Preadditive.add_comp, Category.assoc, ht, ← Category.assoc,
      ← hi, ← Category.assoc, ← Preadditive.add_comp, hpi, Category.id_comp]
  have hs : (j - t ≫ i) ≫ dB = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, hi, ht, sub_self]
  apply kernel_split_iso k dA dB i (p + q ≫ t) (j - t ≫ i) q hi hp hs
  · simp [Preadditive.comp_add, ← Category.assoc, hip, hiq]
  · exact hiq
  · simp only [Preadditive.sub_comp, Preadditive.comp_add, Category.assoc,
      ← Category.assoc i q, ← Category.assoc j q,
      hip, hiq, hjp, hjq, Category.id_comp, Category.comp_id, comp_zero, zero_comp]
    abel
  · simp [Preadditive.sub_comp, Category.assoc, hiq, hjq]
  · simp only [Preadditive.add_comp, Preadditive.comp_sub, Category.assoc]
    calc
      _ = p ≫ i + q ≫ j := by abel
      _ = 𝟙 B := hpi

set_option backward.isDefEq.respectTransparency false in
theorem free_delete_split {I : Type} (g : I → P) (e : I) :
    ∃ (i : free k {d // d ≠ e} (fun d => g d.1) ⟶ free k I g)
      (p : free k I g ⟶ free k {d // d ≠ e} (fun d => g d.1))
      (j : proj k (g e) ⟶ free k I g) (q : free k I g ⟶ proj k (g e)),
      (∀ d, (i.app (g d.1)).hom (gen {d // d ≠ e} (fun d => g d.1) d) = gen I g d.1) ∧
      (j.app (g e)).hom (gen Unit (fun _ => g e) ()) = gen I g e ∧
      i ≫ p = 𝟙 _ ∧ i ≫ q = 0 ∧ j ≫ p = 0 ∧ j ≫ q = 𝟙 _ ∧
        p ≫ i + q ≫ j = 𝟙 _ := by
  classical
  let A := free k {d // d ≠ e} (fun d => g d.1)
  let B := free k I g
  let Z := proj k (g e)
  let i : A ⟶ B := freeDesc B (fun d : {d : I // d ≠ e} => g d.1)
    (fun d => gen I g d.1)
  let p : B ⟶ A := freeDesc A g (fun d => if h : d = e then 0 else
    ⟨Finsupp.single ⟨d, h⟩ 1, Finsupp.single_mem_supported k 1 le_rfl⟩)
  let j : Z ⟶ B := freeDesc B (fun _ : Unit => g e) (fun _ => gen I g e)
  let q : B ⟶ Z := freeDesc Z g (fun d => if h : d = e then
    ⟨Finsupp.single () 1, Finsupp.single_mem_supported k 1 (by change g e ≤ g d; exact le_of_eq (congrArg g h.symm))⟩ else 0)
  have hi : ∀ d, (i.app (g d.1)).hom (gen {d // d ≠ e} (fun d => g d.1) d) = gen I g d.1 :=
    fun d => freeDesc_gen _ _ _ d
  have hp : ∀ d (hd : d ≠ e), (p.app (g d)).hom (gen I g d) =
      gen {d // d ≠ e} (fun d => g d.1) ⟨d, hd⟩ := by
    intro d hd
    rw [show (p.app (g d)).hom (gen I g d) = _ from freeDesc_gen _ _ _ d]
    simp only [hd, dite_false]
    rfl
  have hpe : (p.app (g e)).hom (gen I g e) = 0 := by
    rw [show (p.app (g e)).hom (gen I g e) = _ from freeDesc_gen _ _ _ e]
    simp only [dite_true]
  have hj : (j.app (g e)).hom (gen Unit (fun _ => g e) ()) = gen I g e :=
    freeDesc_gen _ _ _ ()
  have hq : ∀ d, d ≠ e → (q.app (g d)).hom (gen I g d) = 0 := by
    intro d hd
    rw [show (q.app (g d)).hom (gen I g d) = _ from freeDesc_gen _ _ _ d]
    simp only [hd, dite_false]
  have hqe : (q.app (g e)).hom (gen I g e) = gen Unit (fun _ => g e) () := by
    rw [show (q.app (g e)).hom (gen I g e) = _ from freeDesc_gen _ _ _ e]
    simp only [dite_true]
    rfl
  refine ⟨i, p, j, q, hi, hj, ?_, ?_, ?_, ?_, ?_⟩
  · apply free_hom_ext
    intro d
    change (p.app _).hom ((i.app _).hom _) = _
    rw [hi, hp _ d.2]
    rfl
  · apply free_hom_ext
    intro d
    change (q.app _).hom ((i.app _).hom _) = 0
    rw [hi, hq _ d.2]
  · apply free_hom_ext
    intro u
    cases u
    change (p.app _).hom ((j.app _).hom _) = 0
    rw [hj, hpe]
  · apply free_hom_ext
    intro u
    cases u
    change (q.app _).hom ((j.app _).hom _) = _
    rw [hj, hqe]
    rfl
  · apply free_hom_ext
    intro d
    change (i.app _).hom ((p.app _).hom _) + (j.app _).hom ((q.app _).hom _) = _
    by_cases hd : d = e
    · subst d
      rw [hpe, hqe, hj, map_zero, zero_add]
      rfl
    · rw [hp d hd, hi ⟨d, hd⟩, hq d hd, map_zero, add_zero]
      rfl

set_option backward.isDefEq.respectTransparency false in
theorem delete_h1_iso {e : G.E} (he : G.Deletable e) :
    Nonempty (G.H1 k ≅ (G.delete e).H1 k ⊞ proj k (G.fe e)) := by
  obtain ⟨i, p, j, q, hi, hj, hip, hiq, hjp, hjq, hpi⟩ := free_delete_split k G.fe e
  have hd : i ≫ G.del1 k = (G.delete e).del1 k := by
    apply free_hom_ext
    intro d
    change ((G.del1 k).app _).hom ((i.app _).hom _) = _
    rw [hi]
    simp only [del1, freeMap, freeDesc_gen]
    exact (freeDesc_gen ((G.delete e).C0 k) (G.delete e).fe
      (fun c => (⟨(G.delete e).bdry k c,
        freeMap_mem (G.delete e).fv (G.delete e).fe ((G.delete e).bdry k)
          ((G.delete e).bdry_grade k) c⟩ : ((G.delete e).C0 k).obj ((G.delete e).fe c))) d).symm
  obtain ⟨w, hw⟩ := G.deletable_boundary_witness k he
  let t : proj k (G.fe e) ⟶ (G.delete e).C1 k :=
    freeDesc ((G.delete e).C1 k) (fun _ : Unit => G.fe e) (fun _ => w)
  have ht : t ≫ (G.delete e).del1 k = j ≫ G.del1 k := by
    apply free_hom_ext
    intro u
    cases u
    change (((G.delete e).del1 k).app _).hom ((t.app _).hom _) =
      ((G.del1 k).app _).hom ((j.app _).hom _)
    have htgen : (t.app (G.fe e)).hom (gen Unit (fun _ => G.fe e) ()) = w :=
      freeDesc_gen _ _ _ ()
    rw [htgen, hj, hw]
    have hg := freeDesc_gen (G.C0 k) G.fe
      (fun c => (⟨G.bdry k c, freeMap_mem G.fv G.fe (G.bdry k) (G.bdry_grade k) c⟩ :
        (G.C0 k).obj (G.fe c))) e
    exact hg.symm
  exact kernel_split_of_boundary k ((G.delete e).del1 k) (G.del1 k)
    i p j q hd hip hiq hjp hjq hpi t ht

theorem boundary_at {r : P} (d : G.E) (hd : G.fe d ≤ r) :
    ((G.del1 k).app r).hom (((G.C1 k).map (homOfLE hd)).hom (gen G.E G.fe d)) =
      ((G.C0 k).map (homOfLE ((G.le_tgt d).trans hd))).hom (gen G.V G.fv (G.tgt d)) -
      ((G.C0 k).map (homOfLE ((G.le_src d).trans hd))).hom (gen G.V G.fv (G.src d)) := by
  have hn := congrArg (fun t => t.hom (gen G.E G.fe d)) ((G.del1 k).naturality (homOfLE hd))
  have hg : ((G.del1 k).app (G.fe d)).hom (gen G.E G.fe d) =
      (⟨G.bdry k d, freeMap_mem G.fv G.fe (G.bdry k) (G.bdry_grade k) d⟩ :
        (G.C0 k).obj (G.fe d)) := freeDesc_gen _ _ _ d
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hn
  rw [hn, hg]
  apply Subtype.ext
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem collapse_chain_map_exists {e : G.E} (he : G.Collapsible e) :
    ∃ (i : (G.collapse he).C1 k ⟶ G.C1 k)
      (p : G.C1 k ⟶ (G.collapse he).C1 k)
      (j : proj k (G.fe e) ⟶ G.C1 k) (q : G.C1 k ⟶ proj k (G.fe e))
      (v : G.C0 k ⟶ (G.collapse he).C0 k),
      i ≫ p = 𝟙 _ ∧ i ≫ q = 0 ∧ j ≫ p = 0 ∧ j ≫ q = 𝟙 _ ∧
      p ≫ i + q ≫ j = 𝟙 _ ∧
      (j.app (G.fe e)).hom (gen Unit (fun _ => G.fe e) ()) = gen G.E G.fe e ∧
      (∀ r a (ha : G.fv a ≤ r),
        (v.app r).hom (((G.C0 k).map (homOfLE ha)).hom (gen G.V G.fv a)) =
          (⟨Finsupp.single (G.collapseVert he a) 1,
            Finsupp.single_mem_supported k 1 ((G.collapse_grade he a).trans ha)⟩ :
            ((G.collapse he).C0 k).obj r)) ∧
      p ≫ (G.collapse he).del1 k = G.del1 k ≫ v := by
  classical
  obtain ⟨i, p, j, q, hi, hj, hip, hiq, hjp, hjq, hpi⟩ := free_delete_split k G.fe e
  let v : G.C0 k ⟶ (G.collapse he).C0 k := freeDesc ((G.collapse he).C0 k) G.fv
    (fun a => ⟨Finsupp.single (G.collapseVert he a) 1,
      Finsupp.single_mem_supported k 1 (G.collapse_grade he a)⟩)
  have hv : ∀ r a (ha : G.fv a ≤ r),
      (v.app r).hom (((G.C0 k).map (homOfLE ha)).hom (gen G.V G.fv a)) =
        (⟨Finsupp.single (G.collapseVert he a) 1,
          Finsupp.single_mem_supported k 1 ((G.collapse_grade he a).trans ha)⟩ :
          ((G.collapse he).C0 k).obj r) := by
    intro r a ha
    have hn := congrArg (fun t => t.hom (gen G.V G.fv a)) (v.naturality (homOfLE ha))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hn
    rw [hn, show (v.app (G.fv a)).hom (gen G.V G.fv a) = _ from freeDesc_gen _ _ _ a]
    rfl
  have hp : ∀ d (hd : d ≠ e), (p.app (G.fe d)).hom (gen G.E G.fe d) =
      gen {d // d ≠ e} (fun d => G.fe d.1) ⟨d, hd⟩ := by
    intro d hd
    have ht := congrArg (fun F => (F.app (G.fe d)).hom
      (gen {d // d ≠ e} (fun d => G.fe d.1) ⟨d, hd⟩)) hip
    change (p.app _).hom ((i.app _).hom _) = _ at ht
    rw [hi ⟨d, hd⟩] at ht
    exact ht
  have hpe : (p.app (G.fe e)).hom (gen G.E G.fe e) = 0 := by
    have ht := congrArg (fun F => (F.app (G.fe e)).hom (gen Unit (fun _ => G.fe e) ())) hjp
    change (p.app _).hom ((j.app _).hom _) = 0 at ht
    rw [hj] at ht
    exact ht
  refine ⟨i, p, j, q, v, hip, hiq, hjp, hjq, hpi, hj, hv, ?_⟩
  apply free_hom_ext
  intro d
  change (((G.collapse he).del1 k).app _).hom ((p.app _).hom (gen G.E G.fe d)) =
    (v.app _).hom (((G.del1 k).app _).hom (gen G.E G.fe d))
  have hdG := G.boundary_at k d le_rfl
  change ((G.del1 k).app (G.fe d)).hom (gen G.E G.fe d) = _ at hdG
  rw [hdG, map_sub, hv, hv]
  by_cases hd : d = e
  · subst d
    rw [hpe, map_zero]
    have hc : G.collapseVert he (G.src e) = G.collapseVert he (G.tgt e) := by
      apply Subtype.ext
      by_cases hs : G.fe e = G.fv (G.src e)
      · simp [collapseVert, removed, kept, hs, he.1.symm]
      · simp [collapseVert, removed, kept, hs, he.1]
    apply Subtype.ext
    simp [hc]
  · rw [hp d hd]
    have hdH := (G.collapse he).boundary_at k ⟨d, hd⟩ le_rfl
    change (((G.collapse he).del1 k).app (G.fe d)).hom
      (gen {d // d ≠ e} (fun d => G.fe d.1) ⟨d, hd⟩) = _ at hdH
    rw [hdH]
    rfl

theorem kernel_pivot_iso {A B C D Z : PMod P k} (dA : A ⟶ D) (dB : B ⟶ C)
    (i : A ⟶ B) (p : B ⟶ A) (j : Z ⟶ B) (q : B ⟶ Z)
    (v : C ⟶ D) (u : D ⟶ C) (t : C ⟶ Z)
    (hip : i ≫ p = 𝟙 A) (hjp : j ≫ p = 0)
    (hpi : p ≫ i + q ≫ j = 𝟙 B) (hcomm : p ≫ dA = dB ≫ v)
    (hvt : v ≫ u + t ≫ j ≫ dB = 𝟙 C) (hjt : j ≫ dB ≫ t = 𝟙 Z) :
    Nonempty (kernel dB ≅ kernel dA) := by
  let s : A ⟶ B := i - i ≫ dB ≫ t ≫ j
  have hsp : s ≫ p = 𝟙 A := by
    simp [s, Preadditive.sub_comp, Category.assoc, hjp, hip]
  have hx : (kernel.ι dA ≫ i ≫ dB) ≫ v = 0 := by
    rw [Category.assoc, Category.assoc, ← hcomm, ← Category.assoc i p,
      hip, Category.id_comp, kernel.condition]
  have hxs : (kernel.ι dA ≫ i ≫ dB) =
      (kernel.ι dA ≫ i ≫ dB) ≫ t ≫ j ≫ dB := by
    have h := congrArg (fun f => (kernel.ι dA ≫ i ≫ dB) ≫ f) hvt
    rw [Preadditive.comp_add, Category.comp_id, ← Category.assoc _ v u, hx,
      zero_comp, zero_add] at h
    exact h.symm
  have hs : (kernel.ι dA ≫ s) ≫ dB = 0 := by
    simp only [s, Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc]
    rw [← Category.assoc (kernel.ι dA ≫ i ≫ dB) t (j ≫ dB)] at hxs
    simpa only [Category.assoc, sub_eq_zero] using hxs
  let f : kernel dB ⟶ kernel dA := kernel.lift dA (kernel.ι dB ≫ p)
    (by rw [Category.assoc, hcomm, ← Category.assoc, kernel.condition, zero_comp])
  let g : kernel dA ⟶ kernel dB := kernel.lift dB (kernel.ι dA ≫ s) hs
  have hq : kernel.ι dB ≫ q = -(kernel.ι dB ≫ p ≫ i ≫ dB ≫ t) := by
    have h := congrArg (fun f => kernel.ι dB ≫ f ≫ dB ≫ t) hpi
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
      hjt, Category.comp_id, Category.id_comp, kernel.condition_assoc, zero_comp] at h
    exact eq_neg_of_add_eq_zero_right h
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · apply (cancel_mono (kernel.ι dB)).1
    simp only [Category.assoc, f, g, kernel.lift_ι, kernel.lift_ι_assoc, Category.id_comp]
    simp only [s, Preadditive.comp_sub]
    have hhq := congrArg (fun f => f ≫ j) hq
    simp only [Preadditive.neg_comp, Category.assoc] at hhq
    calc
      _ = kernel.ι dB ≫ p ≫ i + kernel.ι dB ≫ q ≫ j := by
        rw [hhq, sub_eq_add_neg]
      _ = kernel.ι dB ≫ (p ≫ i + q ≫ j) := by rw [Preadditive.comp_add]
      _ = kernel.ι dB := by rw [hpi, Category.comp_id]
  · apply (cancel_mono (kernel.ι dA)).1
    simp [f, g, Category.assoc, hsp]

set_option backward.isDefEq.respectTransparency false in
theorem collapse_vertex_contraction {e : G.E} (he : G.Collapsible e)
    (j : proj k (G.fe e) ⟶ G.C1 k)
    (hj : (j.app (G.fe e)).hom (gen Unit (fun _ => G.fe e) ()) = gen G.E G.fe e)
    (v : G.C0 k ⟶ (G.collapse he).C0 k)
    (hv : ∀ r a (ha : G.fv a ≤ r),
      (v.app r).hom (((G.C0 k).map (homOfLE ha)).hom (gen G.V G.fv a)) =
        (⟨Finsupp.single (G.collapseVert he a) 1,
          Finsupp.single_mem_supported k 1 ((G.collapse_grade he a).trans ha)⟩ :
          ((G.collapse he).C0 k).obj r)) :
    ∃ (u : (G.collapse he).C0 k ⟶ G.C0 k) (t : G.C0 k ⟶ proj k (G.fe e)),
      v ≫ u + t ≫ j ≫ G.del1 k = 𝟙 _ ∧ j ≫ G.del1 k ≫ t = 𝟙 _ := by
  classical
  let σ : k := if G.fe e = G.fv (G.src e) then -1 else 1
  let u : (G.collapse he).C0 k ⟶ G.C0 k :=
    freeDesc (G.C0 k) (G.collapse he).fv (fun a => gen G.V G.fv a.1)
  let t : G.C0 k ⟶ proj k (G.fe e) := freeDesc (proj k (G.fe e)) G.fv
    (fun a => if h : a = G.removed e then
      σ • ⟨Finsupp.single () 1, Finsupp.single_mem_supported k 1
        (by change G.fe e ≤ G.fv a; rw [h, G.fv_removed he])⟩ else 0)
  have hU : ∀ r (a : (G.collapse he).V) (ha : G.fv a.1 ≤ r),
      (u.app r).hom (⟨Finsupp.single a 1, Finsupp.single_mem_supported k 1 ha⟩ :
        ((G.collapse he).C0 k).obj r) =
      (⟨Finsupp.single a.1 1, Finsupp.single_mem_supported k 1 ha⟩ : (G.C0 k).obj r) := by
    intro r a ha
    change (u.app r).hom ((((G.collapse he).C0 k).map (homOfLE ha)).hom
      (gen (G.collapse he).V (G.collapse he).fv a)) = _
    have hn := congrArg (fun f => f.hom (gen (G.collapse he).V (G.collapse he).fv a))
      (u.naturality (homOfLE ha))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hn
    refine hn.trans ?_
    rw [show (u.app (G.fv a.1)).hom
      (gen (G.collapse he).V (G.collapse he).fv a) = _ from freeDesc_gen _ _ _ a]
    rfl
  have hT : ∀ r a (ha : G.fv a ≤ r),
      (t.app r).hom (((G.C0 k).map (homOfLE ha)).hom (gen G.V G.fv a)) =
      if h : a = G.removed e then
        σ • (⟨Finsupp.single () 1, Finsupp.single_mem_supported k 1
          (by change G.fe e ≤ r; rw [← G.fv_removed he, ← h]; exact ha)⟩ :
          (proj k (G.fe e)).obj r) else 0 := by
    intro r a ha
    rw [app_map_gen, show (t.app (G.fv a)).hom (gen G.V G.fv a) = _ from freeDesc_gen _ _ _ a]
    split_ifs with h
    · rw [map_smul]
      rfl
    · exact map_zero _
  have hJ : ∀ r (hr : G.fe e ≤ r),
      ((G.del1 k).app r).hom ((j.app r).hom
        (⟨Finsupp.single () 1, Finsupp.single_mem_supported k 1 hr⟩ : (proj k (G.fe e)).obj r)) =
      ((G.C0 k).map (homOfLE ((G.le_tgt e).trans hr))).hom (gen G.V G.fv (G.tgt e)) -
      ((G.C0 k).map (homOfLE ((G.le_src e).trans hr))).hom (gen G.V G.fv (G.src e)) := by
    intro r hr
    change ((G.del1 k).app r).hom ((j.app r).hom
      (((proj k (G.fe e)).map (homOfLE hr)).hom (gen Unit (fun _ => G.fe e) ()))) = _
    have hn := congrArg (fun f => f.hom (gen Unit (fun _ => G.fe e) ()))
      (j.naturality (homOfLE hr))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hn
    have hn' := hn.trans (congrArg ((G.C1 k).map (homOfLE hr)).hom hj)
    exact (congrArg ((G.del1 k).app r).hom hn').trans (G.del1_gen k e hr)
  refine ⟨u, t, ?_, ?_⟩
  · apply free_hom_ext
    intro a
    change (u.app _).hom ((v.app _).hom (gen G.V G.fv a)) +
      ((G.del1 k).app _).hom ((j.app _).hom ((t.app _).hom (gen G.V G.fv a))) = gen G.V G.fv a
    have hVa := hv (G.fv a) a le_rfl
    change (v.app (G.fv a)).hom (gen G.V G.fv a) = _ at hVa
    have hTa := hT (G.fv a) a le_rfl
    change (t.app (G.fv a)).hom (gen G.V G.fv a) = _ at hTa
    rw [hVa, hU (G.fv a) (G.collapseVert he a) (G.collapse_grade he a), hTa]
    by_cases ha : a = G.removed e
    · subst a
      rw [dite_eq_left rfl, map_smul, map_smul,
        hJ (G.fv (G.removed e)) (G.fv_removed he).ge]
      apply Subtype.ext
      change Finsupp.single (G.collapseVert he (G.removed e)).1 (1 : k) +
        σ • (Finsupp.single (G.tgt e) 1 - Finsupp.single (G.src e) 1) =
        Finsupp.single (G.removed e) 1
      rw [G.collapseVert_removed he]
      by_cases hs : G.fe e = G.fv (G.src e)
      · simp only [kept, removed, σ, ite_eq_left hs, neg_one_smul]
        abel
      · simp only [kept, removed, σ, ite_eq_right hs, one_smul]
        abel
    · rw [dite_eq_right ha, map_zero, map_zero, add_zero]
      apply Subtype.ext
      simp [collapseVert, ha, gen]
  · apply free_hom_ext
    intro z
    cases z
    change (t.app (G.fe e)).hom (((G.del1 k).app (G.fe e)).hom
      ((j.app (G.fe e)).hom (gen Unit (fun _ => G.fe e) ()))) = gen Unit (fun _ => G.fe e) ()
    rw [hj]
    have hd := G.del1_gen k e le_rfl
    change ((G.del1 k).app (G.fe e)).hom (gen G.E G.fe e) = _ at hd
    rw [hd, map_sub, hT, hT]
    by_cases hs : G.fe e = G.fv (G.src e)
    · apply Subtype.ext
      simp [removed, σ, hs, he.1.symm, gen]
      all_goals
        change -(-Finsupp.single () (1 : k)) = Finsupp.single () 1
        exact neg_neg _
    · apply Subtype.ext
      simp [removed, σ, hs, he.1, gen]

/-- Lemma 3.6 (p. 8). Collapsing a collapsible edge preserves `H₀` and `H₁`.
Results used: Lemma 3.1. -/
theorem lemma3_6 {e : G.E} (he : G.Collapsible e) :
    Nonempty (G.H0 k ≅ (G.collapse he).H0 k) ∧ Nonempty (G.H1 k ≅ (G.collapse he).H1 k) := by
  refine ⟨G.collapse_h0_iso k he, ?_⟩
  obtain ⟨i, p, j, q, v, hip, hiq, hjp, hjq, hpi, hj, hv, hcomm⟩ :=
    G.collapse_chain_map_exists k he
  obtain ⟨u, t, hvt, hjt⟩ := G.collapse_vertex_contraction k he j hj v hv
  exact kernel_pivot_iso k ((G.collapse he).del1 k) (G.del1 k)
    i p j q v u t hip hjp hpi hcomm hvt hjt

/-- Lemma 3.7 (p. 8). Deleting a deletable edge `e` preserves `H₀`, and
`H₁(G, f) ≅ H₁(G \ e, f) ⊕ P_{f(e)}`. Results used: Lemma A.2, Lemma 2.1, Lemma 3.1,
Lemma 2.4. -/
theorem lemma3_7 {e : G.E} (he : G.Deletable e) :
    Nonempty (G.H0 k ≅ (G.delete e).H0 k) ∧
      Nonempty (G.H1 k ≅ (G.delete e).H1 k ⊞ proj k (G.fe e)) := by
  exact ⟨G.delete_h0_iso k he, G.delete_h1_iso k he⟩

end FGraph

end P2410_22242

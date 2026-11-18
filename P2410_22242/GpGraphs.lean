import P2410_22242.Igusa

/-!
# 2410.22242, Section 5.3: the graphs G_p and Betti tables of simple modules

Source: Y. Luo, D. Morozov, L. Scoccola, *Computing Betti tables and minimal presentations of
zero-dimensional persistent homology*, arXiv:2410.22242v3, pages 18–19.
-/

open CategoryTheory Limits

noncomputable section

namespace P2410_22242

section Graph

variable {P : Type} [PartialOrder P]

/-- Section 5.3 (p. 18). `n(p) = min({p}↑ \ {p})`, the minimal elements of `{q : p < q}`. -/
def nextSet (p : P) : Set P := {q | p < q ∧ ∀ q', p < q' → q' ≤ q → q' = q}

open scoped Classical in
/-- Section 5.3 (p. 18). The filtered graph `G_p`: `V = {a, b}` (`a = false`, `b = true`),
`E = n(p)`, `∂` constantly `(a, b)`, `f(a) = f(b) = p`, and `f(e) = e`. -/
def Gp [Fintype P] (p : P) : FGraph P where
  V := Bool
  E := {q // q ∈ nextSet p}
  src _ := false
  tgt _ := true
  fv _ := p
  fe q := q.1
  le_src q := q.2.1.le
  le_tgt q := q.2.1.le

theorem nextSet_le [Finite P] {p q : P} (hpq : p < q) :
    ∃ t ∈ nextSet p, t ≤ q := by
  obtain ⟨t, htq, hmin⟩ := exists_minimal_le_of_wellFoundedLT (fun t => p < t) q hpq
  exact ⟨t, ⟨hmin.1, fun s hs hst => le_antisymm hst (hmin.2 hs hst)⟩, htq⟩

theorem simple_generator_zero (k : Type) [Field k] {p q : P} (hpq : p < q) :
    ((cokernel.π (freeMap (fun _ : Unit => p) (fun t : {t // p < t} => t.1)
      (fun _ => Finsupp.single () (1 : k)) (simple_le p))).app q).hom
      (((proj k p).map (homOfLE hpq.le)).hom (gen Unit (fun _ => p) ())) = 0 := by
  let f := freeMap (fun _ : Unit => p) (fun t : {t // p < t} => t.1)
    (fun _ => Finsupp.single () (1 : k)) (simple_le p)
  have h := comp_eq_apply (cokernel.condition f) q
    (gen {t // p < t} (fun t => t.1) ⟨q, hpq⟩)
  have hg := freeDesc_gen (free k Unit (fun _ => p)) (fun t : {t // p < t} => t.1)
    (fun t => (⟨Finsupp.single () (1 : k), freeMap_mem _ _ _ (simple_le p) t⟩ :
      (free k Unit (fun _ => p)).obj t.1)) ⟨q, hpq⟩
  change (f.app q).hom _ = _ at hg
  rw [hg] at h
  exact h

theorem Gp_generator_eq [Fintype P] (k : Type) [Field k] {p q : P} (hpq : p < q) :
    ((cokernel.π ((Gp p).del1 k)).app q).hom
        ((((Gp p).C0 k).map (homOfLE hpq.le)).hom (gen Bool (fun _ => p) true)) =
      ((cokernel.π ((Gp p).del1 k)).app q).hom
        ((((Gp p).C0 k).map (homOfLE hpq.le)).hom (gen Bool (fun _ => p) false)) := by
  obtain ⟨t, ht, htq⟩ := nextSet_le hpq
  let e : (Gp p).E := ⟨t, ht⟩
  have htq' : (Gp p).fe e ≤ q := htq
  let z := (((Gp p).C1 k).map (homOfLE htq')).hom (gen (Gp p).E (Gp p).fe e)
  have h := comp_eq_apply (cokernel.condition ((Gp p).del1 k)) q z
  have hd : (((Gp p).del1 k).app q).hom z =
      (((Gp p).C0 k).map (homOfLE hpq.le)).hom (gen Bool (fun _ => p) true) -
      (((Gp p).C0 k).map (homOfLE hpq.le)).hom (gen Bool (fun _ => p) false) := by
    have hm := app_map_gen ((Gp p).del1 k) e htq'
    have hg := freeDesc_gen ((Gp p).C0 k) (Gp p).fe
      (fun e => (⟨(Gp p).bdry k e, freeMap_mem _ _ _ ((Gp p).bdry_grade k) e⟩ :
        ((Gp p).C0 k).obj ((Gp p).fe e))) e
    refine hm.trans ((congrArg
      (fun z : ((Gp p).C0 k).obj ((Gp p).fe e) =>
        (((Gp p).C0 k).map (homOfLE htq')).hom z) hg).trans ?_)
    apply Subtype.ext
    rfl
  rw [hd, map_sub] at h
  exact sub_eq_zero.mp h

/-- Lemma 5.6 (p. 19). For a finite poset, `H₀(G_p; k) ≅ S_p ⊕ P_p`. -/
theorem lemma5_6 [Fintype P] (k : Type) [Field k] (p : P) :
    Nonempty ((Gp p).H0 k ≅ simple k p ⊞ proj k p) := by
  classical
  let A := free k Unit (fun _ => p)
  let B := free k Bool (fun _ => p)
  let f := freeMap (fun _ : Unit => p) (fun t : {t // p < t} => t.1)
    (fun _ => Finsupp.single () (1 : k)) (simple_le p)
  let π : A ⟶ simple k p := cokernel.π f
  let ρ : B ⟶ (Gp p).H0 k := cokernel.π ((Gp p).del1 k)
  let u : A ⟶ B := freeDesc B (fun _ : Unit => p) (fun _ => gen Bool (fun _ => p) false)
  let v : A ⟶ B := freeDesc B (fun _ : Unit => p)
    (fun _ => gen Bool (fun _ => p) true - gen Bool (fun _ => p) false)
  let l : B ⟶ A := freeDesc A (fun _ : Bool => p) (fun _ => gen Unit (fun _ => p) ())
  let w : B ⟶ A := freeDesc A (fun _ : Bool => p)
    (fun b => if b then gen Unit (fun _ => p) () else 0)
  have hu : (u.app p).hom (gen Unit (fun _ => p) ()) = gen Bool (fun _ => p) false :=
    freeDesc_gen _ _ _ ()
  have hv : (v.app p).hom (gen Unit (fun _ => p) ()) =
      gen Bool (fun _ => p) true - gen Bool (fun _ => p) false := freeDesc_gen _ _ _ ()
  have hl (b : Bool) : (l.app p).hom (gen Bool (fun _ => p) b) = gen Unit (fun _ => p) () :=
    freeDesc_gen _ _ _ b
  have hw (b : Bool) : (w.app p).hom (gen Bool (fun _ => p) b) =
      if b then gen Unit (fun _ => p) () else 0 := freeDesc_gen _ _ _ b
  have hul : u ≫ l = 𝟙 A := by
    apply free_hom_ext
    intro i
    cases i
    change (l.app p).hom ((u.app p).hom (gen Unit (fun _ => p) ())) = _
    rw [hu, hl]
    rfl
  have hvl : v ≫ l = 0 := by
    apply free_hom_ext
    intro i
    cases i
    change (l.app p).hom ((v.app p).hom (gen Unit (fun _ => p) ())) = 0
    rw [hv, map_sub, hl, hl, sub_self]
  have huw : u ≫ w = 0 := by
    apply free_hom_ext
    intro i
    cases i
    change (w.app p).hom ((u.app p).hom (gen Unit (fun _ => p) ())) = 0
    rw [hu, hw]
    rfl
  have hvw : v ≫ w = 𝟙 A := by
    apply free_hom_ext
    intro i
    cases i
    change (w.app p).hom ((v.app p).hom (gen Unit (fun _ => p) ())) = _
    rw [hv, map_sub, hw, hw]
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
    rfl
  have hsum : w ≫ v + l ≫ u = 𝟙 B := by
    apply free_hom_ext
    intro b
    change Bool at b
    change (v.app p).hom ((w.app p).hom (gen Bool (fun _ => p) b)) +
      (u.app p).hom ((l.app p).hom (gen Bool (fun _ => p) b)) = _
    rw [hw, hl, hu]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, map_zero, zero_add, hv,
      sub_add_cancel]
    all_goals rfl
  have hfv : f ≫ v ≫ ρ = 0 := by
    apply free_hom_ext
    intro t
    have ht := Gp_generator_eq k t.2
    have hg := freeDesc_gen (free k Unit (fun _ => p)) (fun t : {t // p < t} => t.1)
      (fun t => (⟨Finsupp.single () (1 : k), freeMap_mem _ _ _ (simple_le p) t⟩ :
        (free k Unit (fun _ => p)).obj t.1)) t
    change (ρ.app t.1).hom ((v.app t.1).hom ((f.app t.1).hom
      (gen {t // p < t} (fun t => t.1) t))) = 0
    change (f.app t.1).hom _ = _ at hg
    rw [hg]
    change (ρ.app t.1).hom ((v.app t.1).hom
      (((free k Unit (fun _ => p)).map (homOfLE t.2.le)).hom (gen Unit (fun _ => p) ()))) = 0
    rw [app_map_gen, hv, map_sub, map_sub]
    exact sub_eq_zero.mpr ht
  have hdl : (Gp p).del1 k ≫ l = 0 := by
    apply free_hom_ext
    intro e
    have hg := freeDesc_gen B (Gp p).fe
      (fun e => (⟨(Gp p).bdry k e, freeMap_mem _ _ _ ((Gp p).bdry_grade k) e⟩ :
        B.obj ((Gp p).fe e))) e
    change (l.app e.1).hom ((((Gp p).del1 k).app e.1).hom
      (gen (Gp p).E (Gp p).fe e)) = 0
    change (((Gp p).del1 k).app e.1).hom _ = _ at hg
    rw [hg]
    change (l.app e.1).hom
      (((free k Bool (fun _ => p)).map (homOfLE e.2.1.le)).hom (gen Bool (fun _ => p) true) -
        ((free k Bool (fun _ => p)).map (homOfLE e.2.1.le)).hom (gen Bool (fun _ => p) false)) = 0
    rw [map_sub, app_map_gen, app_map_gen, hl, hl, sub_self]
  have hdw : (Gp p).del1 k ≫ w ≫ π = 0 := by
    apply free_hom_ext
    intro e
    have hg := freeDesc_gen B (Gp p).fe
      (fun e => (⟨(Gp p).bdry k e, freeMap_mem _ _ _ ((Gp p).bdry_grade k) e⟩ :
        B.obj ((Gp p).fe e))) e
    change (π.app e.1).hom ((w.app e.1).hom ((((Gp p).del1 k).app e.1).hom
      (gen (Gp p).E (Gp p).fe e))) = 0
    change (((Gp p).del1 k).app e.1).hom _ = _ at hg
    rw [hg]
    change (π.app e.1).hom ((w.app e.1).hom
      (((free k Bool (fun _ => p)).map (homOfLE e.2.1.le)).hom (gen Bool (fun _ => p) true) -
        ((free k Bool (fun _ => p)).map (homOfLE e.2.1.le)).hom (gen Bool (fun _ => p) false))) = 0
    rw [map_sub, app_map_gen, app_map_gen, hw, hw]
    simp only [Bool.false_eq_true, ↓reduceIte, map_zero, sub_zero]
    exact simple_generator_zero k e.2.1
  let c : simple k p ⟶ (Gp p).H0 k := cokernel.desc f (v ≫ ρ) hfv
  let d : (Gp p).H0 k ⟶ simple k p := cokernel.desc ((Gp p).del1 k) (w ≫ π) hdw
  let a : (Gp p).H0 k ⟶ A := cokernel.desc ((Gp p).del1 k) l hdl
  have hc : π ≫ c = v ≫ ρ := cokernel.π_desc _ _ _
  have hd : ρ ≫ d = w ≫ π := cokernel.π_desc _ _ _
  have ha : ρ ≫ a = l := cokernel.π_desc _ _ _
  haveI : Epi π := (inferInstance : Epi (cokernel.π f : _ ⟶ cokernel f))
  haveI : Epi ρ := (inferInstance : Epi
    (cokernel.π ((Gp p).del1 k) : _ ⟶ cokernel ((Gp p).del1 k)))
  change Nonempty ((Gp p).H0 k ≅ simple k p ⊞ A)
  refine ⟨⟨biprod.lift d a, biprod.desc c (u ≫ ρ), ?_, ?_⟩⟩
  · rw [biprod.lift_desc]
    apply (cancel_epi ρ).mp
    rw [Preadditive.comp_add, ← Category.assoc, hd, ← Category.assoc, ha,
      Category.assoc w π c, hc, ← Category.assoc w v ρ, ← Category.assoc l u ρ,
      ← Preadditive.add_comp, hsum, Category.id_comp, Category.comp_id]
  · have hcd : c ≫ d = 𝟙 _ := by
      apply (cancel_epi π).mp
      rw [← Category.assoc, hc, Category.assoc, hd, ← Category.assoc, hvw,
        Category.id_comp, Category.comp_id]
    have hca : c ≫ a = 0 := by
      apply (cancel_epi π).mp
      rw [← Category.assoc, hc, Category.assoc, ha, hvl, comp_zero]
    have hud : u ≫ ρ ≫ d = 0 := by
      rw [hd, ← Category.assoc, huw, zero_comp]
    have hua : u ≫ ρ ≫ a = 𝟙 _ := by
      rw [ha, hul]
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [Category.assoc, hcd, hca, hud, hua]

variable {k : Type} [Field k]

theorem finite_free_cover [Finite P] (M : PMod P k)
    (hM : ∀ r, FiniteDimensional k (M.obj r)) :
    ∃ (I : Type) (_ : Finite I) (g : I → P) (f : free k I g ⟶ M), IsSurj f := by
  classical
  letI : Fintype P := Fintype.ofFinite P
  letI : ∀ r, FiniteDimensional k (M.obj r) := hM
  let I := Σ r : P, Fin (Module.finrank k (M.obj r))
  let g : I → P := Sigma.fst
  let b (r : P) := Module.finBasis k (M.obj r)
  let f := freeDesc M g (fun i => b i.1 i.2)
  refine ⟨I, inferInstance, g, f, ?_⟩
  intro r x
  refine ⟨∑ i, (b r).repr x i • gen I g ⟨r, i⟩, ?_⟩
  rw [map_sum]
  have hgen (i : Fin (Module.finrank k (M.obj r))) :
      (f.app r).hom (gen I g ⟨r, i⟩) = b r i :=
    freeDesc_gen M g (fun i => b i.1 i.2) ⟨r, i⟩
  simp_rw [map_smul, hgen]
  exact (b r).sum_repr x

/-- Proof of Theorem D (p. 19): a pointwise finite-dimensional module over a finite poset is
finitely `n`-resolvable for every `n`. -/
theorem resolvable_of_finite [Finite P] (M : PMod P k) (hM : ∀ r, FiniteDimensional k (M.obj r))
    (n : ℕ) : Resolvable M n := by
  classical
  induction n generalizing M with
  | zero =>
    obtain ⟨I, hI, g, f, hf⟩ := finite_free_cover M hM
    letI := hI
    exact ⟨{ I := fun _ => I, g := fun _ => g, ε := f, d := fun _ => 0 },
      fun _ _ => hI, hf, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ n ih =>
    obtain ⟨I, hI, g, f, hf⟩ := finite_free_cover M hM
    letI := hI
    have hk (s : P) : ∃ e : (kernel f).obj s ≅
        ModuleCat.of k (LinearMap.ker (f.app s).hom),
        (kernel.ι f).app s = e.hom ≫ ModuleCat.ofHom (LinearMap.ker (f.app s).hom).subtype := by
      let E := (evaluation P (ModuleCat k)).obj s
      let i1 : (kernel f).obj s ≅ kernel (f.app s) := PreservesKernel.iso E f
      refine ⟨i1 ≪≫ ModuleCat.kernelIsoKer (f.app s), ?_⟩
      have h1 : i1.inv ≫ (kernel.ι f).app s = kernel.ι (f.app s) :=
        PreservesKernel.iso_inv_ι E f
      rw [Iso.trans_hom, Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype, ← h1]
      exact (Iso.hom_inv_id_assoc i1 _).symm
    have hK : ∀ s, FiniteDimensional k ((kernel f).obj s) := by
      intro s
      haveI : FiniteDimensional k ((free k I g).obj s) :=
        inferInstanceAs (FiniteDimensional k (Finsupp.supported k k {i | g i ≤ s}))
      obtain ⟨e, _⟩ := hk s
      exact Module.Finite.equiv e.toLinearEquiv.symm
    obtain ⟨D, hD⟩ := ih (kernel f) hK
    let C : Resolution M :=
      { I := fun i => match i with | 0 => I | i + 1 => D.I i
        g := fun i => match i with | 0 => g | i + 1 => D.g i
        ε := f
        d := fun i => match i with | 0 => D.ε ≫ kernel.ι f | i + 1 => D.d i }
    refine ⟨C, ?_, hf, ?_⟩
    · intro i hi
      cases i with
      | zero => exact hI
      | succ i => exact hD.1 i (by omega)
    · intro i hi s
      cases i with
      | zero =>
        change LinearMap.range ((D.ε ≫ kernel.ι f).app s).hom = LinearMap.ker (f.app s).hom
        obtain ⟨e, he⟩ := hk s
        ext x
        constructor
        · rintro ⟨a, rfl⟩
          change (f.app s).hom (((kernel.ι f).app s).hom ((D.ε.app s).hom a)) = 0
          rw [he]
          exact (e.hom.hom ((D.ε.app s).hom a)).2
        · intro hx
          obtain ⟨v, hv⟩ := e.toLinearEquiv.surjective ⟨x, hx⟩
          obtain ⟨a, ha⟩ := hD.2.1 s v
          refine ⟨a, ?_⟩
          change ((kernel.ι f).app s).hom ((D.ε.app s).hom a) = x
          rw [ha, he]
          exact congrArg Subtype.val hv
      | succ i =>
        have hh := hD.2.2 i (by omega) s
        change LinearMap.range ((D.d i).app s).hom = C.kerAt (i + 1) s
        rw [hh]
        cases i with
        | zero =>
          change LinearMap.ker (D.ε.app s).hom =
            LinearMap.ker ((D.ε ≫ kernel.ι f).app s).hom
          obtain ⟨e, he⟩ := hk s
          ext a
          change (D.ε.app s).hom a = 0 ↔
            ((kernel.ι f).app s).hom ((D.ε.app s).hom a) = 0
          have hinj : Function.Injective ((kernel.ι f).app s).hom := by
            rw [he]
            exact (LinearMap.ker (f.app s).hom).subtype_injective.comp e.toLinearEquiv.injective
          exact ⟨fun ha => by rw [ha, map_zero], fun ha => hinj (ha.trans (map_zero _).symm)⟩
        | succ i => rfl

theorem biprod_app_ext {M N : PMod P k} (r : P) (x y : (M ⊞ N).obj r)
    (hfst : ((biprod.fst : M ⊞ N ⟶ M).app r).hom x =
      ((biprod.fst : M ⊞ N ⟶ M).app r).hom y)
    (hsnd : ((biprod.snd : M ⊞ N ⟶ N).app r).hom x =
      ((biprod.snd : M ⊞ N ⟶ N).app r).hom y) : x = y := by
  have h (z : (M ⊞ N).obj r) :
      ((biprod.inl : M ⟶ M ⊞ N).app r).hom (((biprod.fst : M ⊞ N ⟶ M).app r).hom z) +
        ((biprod.inr : N ⟶ M ⊞ N).app r).hom (((biprod.snd : M ⊞ N ⟶ N).app r).hom z) = z :=
    congrArg (fun f : M ⊞ N ⟶ M ⊞ N => (f.app r).hom z) biprod.total
  exact (h x).symm.trans ((congrArg₂ (fun a b => a + b)
    (congrArg (fun z => ((biprod.inl : M ⟶ M ⊞ N).app r).hom z) hfst)
    (congrArg (fun z => ((biprod.inr : N ⟶ M ⊞ N).app r).hom z) hsnd)).trans (h y))

theorem biprod_app_pair {M N : PMod P k} (r : P) (x : M.obj r) (y : N.obj r) :
    ∃ z : (M ⊞ N).obj r,
      ((biprod.fst : M ⊞ N ⟶ M).app r).hom z = x ∧
      ((biprod.snd : M ⊞ N ⟶ N).app r).hom z = y := by
  refine ⟨((biprod.inl : M ⟶ M ⊞ N).app r).hom x +
    ((biprod.inr : N ⟶ M ⊞ N).app r).hom y, ?_, ?_⟩
  · rw [map_add, comp_eq_apply (biprod.inl_fst (X := M) (Y := N)),
      comp_eq_apply (biprod.inr_fst (X := M) (Y := N))]
    exact add_zero x
  · rw [map_add, comp_eq_apply (biprod.inl_snd (X := M) (Y := N)),
      comp_eq_apply (biprod.inr_snd (X := M) (Y := N))]
    exact zero_add y

theorem free_sum_iso {I J : Type} (g : I → P) (h : J → P) :
    ∃ e : free k (I ⊕ J) (Sum.elim g h) ≅ free k I g ⊞ free k J h,
      (∀ r x i, (((e.hom ≫ biprod.fst).app r).hom x).1 i = x.1 (Sum.inl i)) ∧
      (∀ r x j, (((e.hom ≫ biprod.snd).app r).hom x).1 j = x.1 (Sum.inr j)) := by
  classical
  let L : free k (I ⊕ J) (Sum.elim g h) ⟶ free k I g :=
    { app := fun r => ModuleCat.ofHom
        { toFun := fun x => ⟨Finsupp.lcomapDomain (R := k) Sum.inl Sum.inl_injective x.1,
            fun i hi => x.2 (by simpa using hi)⟩
          map_add' := by intro x y; apply Subtype.ext; ext i; rfl
          map_smul' := by intro a x; apply Subtype.ext; ext i; rfl }
      naturality := by intro r s hrs; ext x i; rfl }
  let R : free k (I ⊕ J) (Sum.elim g h) ⟶ free k J h :=
    { app := fun r => ModuleCat.ofHom
        { toFun := fun x => ⟨Finsupp.lcomapDomain (R := k) Sum.inr Sum.inr_injective x.1,
            fun j hj => x.2 (by simpa using hj)⟩
          map_add' := by intro x y; apply Subtype.ext; ext j; rfl
          map_smul' := by intro a x; apply Subtype.ext; ext j; rfl }
      naturality := by intro r s hrs; ext x j; rfl }
  let fst : free k I g ⊞ free k J h ⟶ free k I g := biprod.fst
  let snd : free k I g ⊞ free k J h ⟶ free k J h := biprod.snd
  let e := biprod.lift L R
  have hL : e ≫ biprod.fst = L := biprod.lift_fst _ _
  have hR : e ≫ biprod.snd = R := biprod.lift_snd _ _
  have hbij (r : P) : Function.Bijective (e.app r).hom := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      apply Finsupp.ext
      intro i
      cases i with
      | inl i =>
        exact congrArg (fun z => z.1 i)
          ((comp_eq_apply hL r x).symm.trans
            ((congrArg (fun z => (fst.app r).hom z) hxy).trans (comp_eq_apply hL r y)))
      | inr j =>
        exact congrArg (fun z => z.1 j)
          ((comp_eq_apply hR r x).symm.trans
            ((congrArg (fun z => (snd.app r).hom z) hxy).trans (comp_eq_apply hR r y)))
    · intro z
      let a := (fst.app r).hom z
      let b := (snd.app r).hom z
      let x : (free k (I ⊕ J) (Sum.elim g h)).obj r :=
        ⟨Finsupp.sumElim a.1 b.1, by
          intro i hi
          cases i with
          | inl i => exact a.2 (by simpa using hi)
          | inr j => exact b.2 (by simpa using hi)⟩
      refine ⟨x, biprod_app_ext r _ _ ?_ ?_⟩
      · rw [comp_eq_apply hL]
        apply Subtype.ext
        apply Finsupp.ext
        intro i
        rfl
      · rw [comp_eq_apply hR]
        apply Subtype.ext
        apply Finsupp.ext
        intro j
        rfl
  haveI : ∀ r, IsIso (e.app r) := fun r =>
    (ConcreteCategory.isIso_iff_bijective _).mpr (hbij r)
  haveI : IsIso e := NatIso.isIso_of_isIso_app e
  refine ⟨asIso e, ?_, ?_⟩
  · intro r x i
    exact congrArg (fun z => z.1 i) (comp_eq_apply hL r x)
  · intro r x j
    exact congrArg (fun z => z.1 j) (comp_eq_apply hR r x)

theorem sum_minCover {I J : Type} [Finite I] [Finite J] {g : I → P} {h : J → P}
    {X Y Z : PMod P k} (f : free k I g ⟶ X) (f' : free k J h ⟶ Y)
    (N : ∀ r, Submodule k (X.obj r)) (N' : ∀ r, Submodule k (Y.obj r))
    (hf : IsMinCover f N) (hf' : IsMinCover f' N')
    (e : free k (I ⊕ J) (Sum.elim g h) ≅ free k I g ⊞ free k J h)
    (heL : ∀ r x i, (((e.hom ≫ biprod.fst).app r).hom x).1 i = x.1 (Sum.inl i))
    (heR : ∀ r x j, (((e.hom ≫ biprod.snd).app r).hom x).1 j = x.1 (Sum.inr j))
    (F : free k (I ⊕ J) (Sum.elim g h) ⟶ Z) (a : Z ⟶ X) (b : Z ⟶ Y)
    (ha : F ≫ a = (e.hom ≫ biprod.fst) ≫ f)
    (hb : F ≫ b = (e.hom ≫ biprod.snd) ≫ f')
    (hext : ∀ r (x y : Z.obj r), (a.app r).hom x = (a.app r).hom y →
      (b.app r).hom x = (b.app r).hom y → x = y) :
    IsMinCover F (fun r => (N r).comap (a.app r).hom ⊓ (N' r).comap (b.app r).hom) := by
  apply FGraph.minCover_of_radical_kernel k
  · intro r
    apply le_antisymm
    · rintro z ⟨x, rfl⟩
      constructor
      · change (a.app r).hom ((F.app r).hom x) ∈ N r
        rw [comp_eq_apply ha]
        exact (hf.2.1 r).le ⟨_, rfl⟩
      · change (b.app r).hom ((F.app r).hom x) ∈ N' r
        rw [comp_eq_apply hb]
        exact (hf'.2.1 r).le ⟨_, rfl⟩
    · intro z hz
      obtain ⟨x, hx⟩ := (hf.2.1 r).ge hz.1
      obtain ⟨y, hy⟩ := (hf'.2.1 r).ge hz.2
      obtain ⟨w, hwx, hwy⟩ := biprod_app_pair r x y
      let v := (e.inv.app r).hom w
      have hv : (e.hom.app r).hom v = w := comp_eq_apply e.inv_hom_id r w
      refine ⟨v, hext r _ _ ?_ ?_⟩
      · rw [comp_eq_apply ha]
        change (f.app r).hom (((biprod.fst : free k I g ⊞ free k J h ⟶ _).app r).hom
          ((e.hom.app r).hom v)) = _
        rw [hv, hwx, hx]
      · rw [comp_eq_apply hb]
        change (f'.app r).hom (((biprod.snd : free k I g ⊞ free k J h ⟶ _).app r).hom
          ((e.hom.app r).hom v)) = _
        rw [hv, hwy, hy]
  · intro i r hir x hx
    cases i with
    | inl i =>
      have hz : (f.app r).hom (((e.hom ≫ biprod.fst).app r).hom x) = 0 := by
        have hz := comp_eq_apply ha r x
        rw [hx, map_zero] at hz
        exact hz.symm
      exact (heL r x i).symm.trans (ker_le_rad hf i r hir _ hz)
    | inr j =>
      have hz : (f'.app r).hom (((e.hom ≫ biprod.snd).app r).hom x) = 0 := by
        have hz := comp_eq_apply hb r x
        rw [hx, map_zero] at hz
        exact hz.symm
      exact (heR r x j).symm.trans (ker_le_rad hf' j r hir _ hz)

theorem kernel_pair {U X Y Z : PMod P k} (F : U ⟶ Z) (f : U ⟶ X) (g : U ⟶ Y)
    (a : Z ⟶ X) (b : Z ⟶ Y) (ha : F ≫ a = f) (hb : F ≫ b = g)
    (hext : ∀ r (x y : Z.obj r), (a.app r).hom x = (a.app r).hom y →
      (b.app r).hom x = (b.app r).hom y → x = y) (r : P) :
    LinearMap.ker (F.app r).hom = LinearMap.ker (f.app r).hom ⊓ LinearMap.ker (g.app r).hom := by
  ext x
  change (F.app r).hom x = 0 ↔ (f.app r).hom x = 0 ∧ (g.app r).hom x = 0
  constructor
  · intro hx
    constructor
    · rw [← comp_eq_apply ha, hx, map_zero]
    · rw [← comp_eq_apply hb, hx, map_zero]
  · rintro ⟨hx, hy⟩
    apply hext r
    · rw [comp_eq_apply ha, hx, map_zero]
    · rw [comp_eq_apply hb, hy, map_zero]

/-- Proof of Theorem D (p. 19): Betti tables are additive with respect to direct sums. -/
theorem betti_biprod {M N : PMod P k} {n : ℕ} (hM : Resolvable M n) (hN : Resolvable N n)
    {j : ℕ} (hj : j ≤ n) : betti (M ⊞ N) j = betti M j + betti N j := by
  classical
  obtain ⟨C, hC⟩ := lemma2_14_exists hM
  obtain ⟨D, hD⟩ := lemma2_14_exists hN
  choose e heL heR using fun i => free_sum_iso (k := k) (C.g i) (D.g i)
  let L := fun i => (e i).hom ≫ biprod.fst
  let R := fun i => (e i).hom ≫ biprod.snd
  let T : Resolution (M ⊞ N) :=
    { I := fun i => C.I i ⊕ D.I i
      g := fun i => Sum.elim (C.g i) (D.g i)
      ε := (e 0).hom ≫ biprod.map C.ε D.ε
      d := fun i => (e (i + 1)).hom ≫ biprod.map (C.d i) (D.d i) ≫ (e i).inv }
  have hext (i : ℕ) (r : P) (x y : (free k (T.I i) (T.g i)).obj r)
      (hx : ((L i).app r).hom x = ((L i).app r).hom y)
      (hy : ((R i).app r).hom x = ((R i).app r).hom y) : x = y := by
    apply ((e i).app r).toLinearEquiv.injective
    exact biprod_app_ext r _ _ hx hy
  have hεL : T.ε ≫ biprod.fst = L 0 ≫ C.ε := by simp [T, L, Category.assoc]
  have hεR : T.ε ≫ biprod.snd = R 0 ≫ D.ε := by simp [T, R, Category.assoc]
  have hdL (i : ℕ) : T.d i ≫ L i = L (i + 1) ≫ C.d i := by
    simp [T, L, Category.assoc]
  have hdR (i : ℕ) : T.d i ≫ R i = R (i + 1) ≫ D.d i := by
    simp [T, R, Category.assoc]
  have hker (i : ℕ) (r : P) : T.kerAt i r =
      (C.kerAt i r).comap ((L i).app r).hom ⊓
        (D.kerAt i r).comap ((R i).app r).hom := by
    cases i with
    | zero =>
      exact kernel_pair T.ε (L 0 ≫ C.ε) (R 0 ≫ D.ε)
        biprod.fst biprod.snd hεL hεR (fun r => biprod_app_ext r) r
    | succ i =>
      exact kernel_pair (T.d i) (L (i + 1) ≫ C.d i) (R (i + 1) ≫ D.d i)
        (L i) (R i) (hdL i) (hdR i) (hext i) r
  have hT : T.IsMinRes n := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      haveI := hC.1 i hi
      haveI := hD.1 i hi
      exact inferInstanceAs (Finite (C.I i ⊕ D.I i))
    · haveI := hC.1 0 (Nat.zero_le n)
      haveI := hD.1 0 (Nat.zero_le n)
      have ht := sum_minCover C.ε D.ε (fun _ => ⊤) (fun _ => ⊤) hC.2.1 hD.2.1
        (e 0) (heL 0) (heR 0) T.ε biprod.fst biprod.snd hεL hεR
        (fun r => biprod_app_ext r)
      simpa [IsCover] using ht
    · intro i hi
      haveI := hC.1 (i + 1) (by omega)
      haveI := hD.1 (i + 1) (by omega)
      have ht := sum_minCover (C.d i) (D.d i) (C.kerAt i) (D.kerAt i)
        (hC.2.2 i hi) (hD.2.2 i hi) (e (i + 1)) (heL (i + 1)) (heR (i + 1))
        (T.d i) (L i) (R i) (hdL i) (hdR i) (hext i)
      have hk : T.kerAt i = fun r => (C.kerAt i r).comap ((L i).app r).hom ⊓
          (D.kerAt i r).comap ((R i).app r).hom := funext (hker i)
      rw [hk]
      exact ht
  rw [betti_eq_of_isMinRes hT j hj, betti_eq_of_isMinRes hC j hj,
    betti_eq_of_isMinRes hD j hj]
  funext r
  haveI := hC.1 j hj
  haveI := hD.1 j hj
  change Nat.card {i : C.I j ⊕ D.I j // Sum.elim (C.g j) (D.g j) i = r} =
    Nat.card {i : C.I j // C.g j i = r} + Nat.card {i : D.I j // D.g j i = r}
  rw [Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
  rfl

/-- Proof of Theorem D (p. 19): the higher Betti tables of `P_r` are zero. -/
theorem betti_proj (r : P) {j : ℕ} (hj : 1 ≤ j) : betti (proj k r) j = 0 := by
  classical
  let C : Resolution (proj k r) :=
    { I := fun i => if i = 0 then Unit else Empty
      g := fun _ _ => r
      ε := 𝟙 _
      d := fun _ => 0 }
  have hz (i : ℕ) (hi : i ≠ 0) (s : P) :
      Subsingleton ((free k (C.I i) (C.g i)).obj s) := by
    dsimp [C]
    rw [if_neg hi]
    change Subsingleton (Finsupp.supported k k {i : Empty | r ≤ s})
    infer_instance
  have hC : C.IsRes j := by
    refine ⟨?_, ?_, ?_⟩
    · intro i _
      dsimp [C]
      split <;> infer_instance
    · intro s x
      exact ⟨x, rfl⟩
    · intro i _ s
      change LinearMap.range (0 : _ →ₗ[k] _) = C.kerAt i s
      rw [LinearMap.range_zero]
      cases i with
      | zero =>
        change ⊥ = LinearMap.ker (LinearMap.id : _ →ₗ[k] _)
        simp
      | succ i =>
        haveI := hz (i + 1) (by omega) s
        exact Subsingleton.elim _ _
  obtain ⟨D, hD⟩ := lemma2_14_exists ⟨C, hC⟩
  rw [betti_eq_of_isMinRes hD j le_rfl]
  funext s
  have hle := lemma2_14_le hD hC j le_rfl s
  have hempty : IsEmpty {i : C.I j // C.g j i = s} := by
    dsimp [C]
    rw [if_neg (by omega : j ≠ 0)]
    infer_instance
  have heq : fiberCard (C.g j) s = 0 := by
    unfold fiberCard
    exact Nat.card_of_isEmpty
  exact Nat.eq_zero_of_le_zero (heq ▸ hle)

theorem h0_finite (G : FGraph P) (k : Type) [Field k] (r : P) :
    FiniteDimensional k ((G.H0 k).obj r) := by
  haveI : FiniteDimensional k ((G.C0 k).obj r) :=
    inferInstanceAs (FiniteDimensional k (Finsupp.supported k k {v : G.V | G.fv v ≤ r}))
  obtain ⟨e, _⟩ := (G.lemma3_1 k r).1
  exact Module.Finite.equiv e.toLinearEquiv.symm

theorem Gp_betti [Fintype P] (k : Type) [Field k] (p : P) {j : ℕ} (hj : 1 ≤ j) :
    betti ((Gp p).H0 k) j = betti (simple k p) j := by
  obtain ⟨e⟩ := lemma5_6 k p
  rw [betti_congr e, betti_biprod
    (resolvable_of_finite (simple k p) (simple_finite p) j)
    (resolvable_of_finite (proj k p) (fun r =>
      inferInstanceAs (FiniteDimensional k (Finsupp.supported k k {u : Unit | p ≤ r}))) j)
    le_rfl, betti_proj p hj, add_zero]

theorem betti_simple_interval [Fintype P] (k : Type) [Field k] {x y : P}
    (hyx : y < x) (hI : ∃ z, y < z ∧ z < x) {i : ℕ} (hi : 2 ≤ i) :
    betti (simple k y) i x = redCohomDim k {z // y < z ∧ z < x} (i - 2) := by
  obtain ⟨C, hC⟩ := lemma2_14_exists
    (resolvable_of_finite (simple k y) (simple_finite y) (i + 1))
  exact (lemma5_7 hC (by omega) x).trans
    (theorem5_8 hyx hI hi C (isRes_of_isMinRes hC))

theorem bounded_interval_iso (Q : Type) [PartialOrder Q] :
    Nonempty (Q ≃o {z : WithBot (WithTop Q) //
      (⊥ : WithBot (WithTop Q)) < z ∧ z < ((⊤ : WithTop Q) : WithBot (WithTop Q))}) := by
  classical
  let f : Q → {z : WithBot (WithTop Q) //
      (⊥ : WithBot (WithTop Q)) < z ∧ z < ((⊤ : WithTop Q) : WithBot (WithTop Q))} :=
    fun q => ⟨((q : WithTop Q) : WithBot (WithTop Q)),
      WithBot.bot_lt_coe _, WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top q)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      simpa [f] using congrArg Subtype.val h
    · rintro ⟨z, hz⟩
      induction z using WithBot.recBotCoe with
      | bot => exact (not_lt_bot hz.1).elim
      | coe z =>
        induction z using WithTop.recTopCoe with
        | top => exact (lt_irrefl _ hz.2).elim
        | coe z => exact ⟨z, rfl⟩
  exact ⟨{ Equiv.ofBijective f hf with map_rel_iff' := by intros; simp [f] }⟩

end Graph

end P2410_22242

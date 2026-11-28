import P2410_22242.MinimalGraphs

/-!
# 2410.22242, Sections 4.1–4.2: Algorithms 1–3, Lemmas 4.3–4.4, Propositions 4.5–4.6, Theorem A

Source: Y. Luo, D. Morozov, L. Scoccola, *Computing Betti tables and minimal presentations of
zero-dimensional persistent homology*, arXiv:2410.22242v3, pages 11–15.

Algorithms 1 and 2 are modeled by their runs: the depth-first search forest, given by the parent
edge `up v` of each vertex, and its contraction to the roots, which is the output
`(V', E', (φ × φ) ∘ ∂, f)`. Algorithm 3 is modeled as a fold over the edges. Running times are
counting models: one unit per loop iteration, stack push, stack pop, and scanned incident edge,
with adjacency lists.
-/

open CategoryTheory Limits

noncomputable section

namespace P2410_22242

namespace FGraph

variable {P : Type} [PartialOrder P]

/-- Section 4.1 (p. 11). `(G, f)` and `(G', f')` are homology-equivalent over `k`. -/
def HomEquiv (k : Type) [Field k] (G G' : FGraph P) : Prop :=
  Nonempty (G.H0 k ≅ G'.H0 k) ∧ Nonempty (G.H1 k ≅ G'.H1 k)

theorem aux_free_induction {k : Type} [Field k] {I : Type} (g : I → P) (r : P)
    (p : (free k I g).obj r → Prop) (h0 : p 0)
    (hadd : ∀ x y, p x → p y → p (x + y))
    (hsmul : ∀ (a : k) x, p x → p (a • x))
    (hgen : ∀ i (hi : g i ≤ r), p (((free k I g).map (homOfLE hi)).hom (gen I g i))) :
    ∀ x, p x := by
  rintro ⟨y, hy⟩
  have key : ∃ hy : y ∈ Finsupp.supported k k {i | g i ≤ r}, p ⟨y, hy⟩ := by
    have hy' : y ∈ Submodule.span k ((fun i => Finsupp.single i (1:k)) '' {i | g i ≤ r}) := by
      rw [← Finsupp.supported_eq_span_single]; exact hy
    clear hy
    induction hy' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      exact ⟨Finsupp.single_mem_supported k 1 hi, hgen i hi⟩
    | zero => exact ⟨zero_mem _, h0⟩
    | add x y _ _ hx hy =>
      obtain ⟨hx1, hx2⟩ := hx
      obtain ⟨hy1, hy2⟩ := hy
      exact ⟨add_mem hx1 hy1, hadd ⟨x, hx1⟩ ⟨y, hy1⟩ hx2 hy2⟩
    | smul a x _ hx =>
      obtain ⟨hx1, hx2⟩ := hx
      exact ⟨Submodule.smul_mem _ a hx1, hsmul a ⟨x, hx1⟩ hx2⟩
  obtain ⟨hy2, hp⟩ := key
  exact hp

theorem aux_free_app_single {k : Type} [Field k] {I J : Type} {g : I → P} {h : J → P} (φ : free k I g ⟶ free k J h)
    {s : P} (i : I) (hi : g i ≤ s) :
    (φ.app s).hom ⟨Finsupp.single i (1 : k), Finsupp.single_mem_supported k 1 hi⟩ =
      ((free k J h).map (homOfLE hi)).hom ((φ.app (g i)).hom (gen I g i)) := by
  have hnat := φ.naturality (homOfLE hi)
  have := congrArg (fun f => f.hom (gen I g i)) hnat
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
  exact this

theorem aux_free_ext {k : Type} [Field k] {I : Type} (g : I → P) (r : P) {M : Type} [AddCommGroup M] [Module k M]
    (f f' : ↑((free k I g).obj r) →ₗ[k] M)
    (h : ∀ i (hi : g i ≤ r), f (((free k I g).map (homOfLE hi)).hom (gen I g i)) =
      f' (((free k I g).map (homOfLE hi)).hom (gen I g i))) : f = f' := by
  refine LinearMap.ext fun x => ?_
  refine aux_free_induction (k := k) g r (fun x => f x = f' x) ?_ ?_ ?_ h x
  · simp
  · intro x y hx hy
    beta_reduce at hx hy ⊢
    rw [map_add, map_add, hx, hy]
  · intro a x hx
    beta_reduce at hx ⊢
    rw [map_smul, map_smul, hx]

theorem aux_freeMap_lin {k : Type} [Field k] {I J : Type} (g : I → P) (h : J → P) (A : J → I →₀ k)
    (hA : ∀ j i, A j i ≠ 0 → g i ≤ h j) (s : P) :
    ((Submodule.subtype (Finsupp.supported k k {i | g i ≤ s}) : ↑((free k I g).obj s) →ₗ[k] (I →₀ k)).comp ((freeMap g h A hA).app s).hom) =
      (Finsupp.linearCombination k A).comp (Submodule.subtype (Finsupp.supported k k {j | h j ≤ s}) : ↑((free k J h).obj s) →ₗ[k] (J →₀ k)) := by
  refine aux_free_ext (k := k) h s _ _ ?_
  intro j hj
  have h1 := aux_free_app_single (k := k) (freeMap g h A hA) j hj
  have h2 : ((freeMap g h A hA).app (h j)).hom (gen J h j) =
      ⟨A j, freeMap_mem g h A hA j⟩ := freeDesc_gen _ _ _ j
  have h5 : ((((free k J h).map (homOfLE hj)).hom (gen J h j) : (free k J h).obj s)) =
      ⟨Finsupp.single j 1, Finsupp.single_mem_supported k 1 hj⟩ := rfl
  have h4 : ((freeMap g h A hA).app s).hom (((free k J h).map (homOfLE hj)).hom (gen J h j)) =
      ((free k I g).map (homOfLE hj)).hom (((freeMap g h A hA).app (h j)).hom (gen J h j)) := by
    rw [h5]; exact h1
  show (Submodule.subtype (Finsupp.supported k k {i | g i ≤ s}) : ↑((free k I g).obj s) →ₗ[k] (I →₀ k)) (((freeMap g h A hA).app s).hom (((free k J h).map (homOfLE hj)).hom (gen J h j))) = Finsupp.linearCombination k A ((Submodule.subtype (Finsupp.supported k k {j | h j ≤ s}) : ↑((free k J h).obj s) →ₗ[k] (J →₀ k)) (((free k J h).map (homOfLE hj)).hom (gen J h j)))
  rw [h4, h2]
  show A j = Finsupp.linearCombination k A (Finsupp.single j 1)
  rw [Finsupp.linearCombination_single, one_smul]

theorem aux_freeMap_val {k : Type} [Field k] {I J : Type} (g : I → P) (h : J → P) (A : J → I →₀ k)
    (hA : ∀ j i, A j i ≠ 0 → g i ≤ h j) {s : P} (x : (free k J h).obj s) :
    (Submodule.subtype (Finsupp.supported k k {i | g i ≤ s}) : ↑((free k I g).obj s) →ₗ[k] (I →₀ k)) (((freeMap g h A hA).app s).hom x) =
      Finsupp.linearCombination k A ((Submodule.subtype (Finsupp.supported k k {j | h j ≤ s}) : ↑((free k J h).obj s) →ₗ[k] (J →₀ k)) x) :=
  LinearMap.congr_fun (aux_freeMap_lin g h A hA s) x

theorem aux_hom_ext_val {k : Type} [Field k] {I J : Type} {g : I → P} {h : J → P} (φ ψ : free k J h ⟶ free k I g)
    (H : ∀ s (x : (free k J h).obj s), (Submodule.subtype (Finsupp.supported k k {i | g i ≤ s}) : ↑((free k I g).obj s) →ₗ[k] (I →₀ k)) ((φ.app s).hom x) = (Submodule.subtype (Finsupp.supported k k {i | g i ≤ s}) : ↑((free k I g).obj s) →ₗ[k] (I →₀ k)) ((ψ.app s).hom x)) : φ = ψ :=
  NatTrans.ext (funext fun s => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (H s x)))

theorem aux_free_iso {k : Type} [Field k] {I J : Type} (g : I → P) (h : J → P) (σ : J ≃ I) (hg : ∀ j, g (σ j) = h j)
    (u : J → k) (hu : ∀ j, u j * u j = 1) :
    ∃ φ : free k J h ≅ free k I g, ∀ s x, (Submodule.subtype (Finsupp.supported k k {i | g i ≤ s}) : ↑((free k I g).obj s) →ₗ[k] (I →₀ k)) ((φ.hom.app s).hom x) =
      Finsupp.linearCombination k (fun j => u j • Finsupp.single (σ j) (1 : k)) ((Submodule.subtype (Finsupp.supported k k {j | h j ≤ s}) : ↑((free k J h).obj s) →ₗ[k] (J →₀ k)) x) := by
  have hA : ∀ j i, (u j • Finsupp.single (σ j) (1 : k)) i ≠ 0 → g i ≤ h j := by
    intro j i hi
    by_cases hij : σ j = i
    · subst hij; exact (hg j).le
    · exfalso; apply hi; simp [Finsupp.single_apply, hij]
  have hB : ∀ i j, (u (σ.symm i) • Finsupp.single (σ.symm i) (1 : k)) j ≠ 0 → h j ≤ g i := by
    intro i j hj
    by_cases hij : σ.symm i = j
    · subst hij; simp [← hg]
    · exfalso; apply hj; simp [Finsupp.single_apply, hij]
  have key1 : (Finsupp.linearCombination k (fun i => u (σ.symm i) • Finsupp.single (σ.symm i) (1 : k))).comp
      (Finsupp.linearCombination k (fun j => u j • Finsupp.single (σ j) (1 : k))) = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro j c
    simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, map_smul, Equiv.symm_apply_apply, Equiv.apply_symm_apply, smul_smul, one_smul, LinearMap.id_apply, Finsupp.smul_single, smul_eq_mul]
    rw [show c * (u j * 1) * (u j * 1) = c by rw [mul_one, mul_assoc, hu, mul_one]]
  have key2 : (Finsupp.linearCombination k (fun j => u j • Finsupp.single (σ j) (1 : k))).comp
      (Finsupp.linearCombination k (fun i => u (σ.symm i) • Finsupp.single (σ.symm i) (1 : k))) = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro i c
    simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, map_smul, Equiv.symm_apply_apply, Equiv.apply_symm_apply, smul_smul, one_smul, LinearMap.id_apply, Finsupp.smul_single, smul_eq_mul]
    rw [show c * (u (σ.symm i) * 1) * (u (σ.symm i) * 1) = c by rw [mul_one, mul_assoc, hu, mul_one]]
  refine ⟨⟨freeMap g h _ hA, freeMap h g _ hB, ?_, ?_⟩, fun s x => aux_freeMap_val g h _ hA x⟩
  · apply aux_hom_ext_val
    intro s x
    show (Submodule.subtype (Finsupp.supported k k {i | h i ≤ s}) : ↑((free k J h).obj s) →ₗ[k] (J →₀ k)) ((((freeMap g h _ hA).app s) ≫ ((freeMap h g _ hB).app s)).hom x) = _
    rw [ModuleCat.hom_comp, LinearMap.comp_apply]
    have := aux_freeMap_val g h _ hA x
    have h' := aux_freeMap_val h g _ hB (((freeMap g h _ hA).app s).hom x)
    rw [h', this]
    exact LinearMap.congr_fun key1 x.1
  · apply aux_hom_ext_val
    intro s x
    show (Submodule.subtype (Finsupp.supported k k {i | g i ≤ s}) : ↑((free k I g).obj s) →ₗ[k] (I →₀ k)) ((((freeMap h g _ hB).app s) ≫ ((freeMap g h _ hA).app s)).hom x) = _
    rw [ModuleCat.hom_comp, LinearMap.comp_apply]
    have := aux_freeMap_val h g _ hB x
    have h' := aux_freeMap_val g h _ hA (((freeMap h g _ hB).app s).hom x)
    rw [h', this]
    exact LinearMap.congr_fun key2 x.1


theorem aux_lc_single_map {k : Type} [Field k] {I J : Type} (σ : I → J) (b : I →₀ k) :
    Finsupp.linearCombination k (fun i => (1 : k) • Finsupp.single (σ i) (1 : k)) b =
      Finsupp.mapDomain σ b := by
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, Finsupp.mapDomain_add]
  | single a c => simp [Finsupp.mapDomain_single]

theorem aux_del1_val {k : Type} [Field k] (G : FGraph P) {s : P} (x : (free k G.E G.fe).obj s) :
    (Submodule.subtype (Finsupp.supported k k {i | G.fv i ≤ s}) : ↑((free k G.V G.fv).obj s) →ₗ[k] (G.V →₀ k)) (((G.del1 k).app s).hom x) =
      Finsupp.linearCombination k (G.bdry k) ((Submodule.subtype (Finsupp.supported k k {j | G.fe j ≤ s}) : ↑((free k G.E G.fe).obj s) →ₗ[k] (G.E →₀ k)) x) :=
  aux_freeMap_val G.fv G.fe (G.bdry k) (G.bdry_grade k) x

theorem aux_transport {k : Type} [Field k] (G G' : FGraph P) (σV : G.V ≃ G'.V)
    (σE : G.E ≃ G'.E) (u : G.E → k) (hu : ∀ e, u e * u e = 1)
    (hfv : ∀ v, G'.fv (σV v) = G.fv v) (hfe : ∀ e, G'.fe (σE e) = G.fe e)
    (hb : ∀ e, G'.bdry k (σE e) = u e • Finsupp.mapDomain σV (G.bdry k e)) :
    HomEquiv k G G' := by
  unfold HomEquiv
  obtain ⟨φ0, hφ0⟩ := aux_free_iso (k := k) G'.fv G.fv σV hfv (fun _ => 1) (fun _ => by simp)
  obtain ⟨φ1, hφ1⟩ := aux_free_iso (k := k) G'.fe G.fe σE hfe u hu
  have hsq : G.del1 k ≫ φ0.hom = φ1.hom ≫ G'.del1 k := by
    apply aux_hom_ext_val
    intro s x
    show (Submodule.subtype (Finsupp.supported k k {i | G'.fv i ≤ s}) : ↑((free k G'.V G'.fv).obj s) →ₗ[k] (G'.V →₀ k))
        ((((G.del1 k).app s ≫ φ0.hom.app s)).hom x) =
      (Submodule.subtype (Finsupp.supported k k {i | G'.fv i ≤ s}) : ↑((free k G'.V G'.fv).obj s) →ₗ[k] (G'.V →₀ k))
        (((φ1.hom.app s ≫ (G'.del1 k).app s)).hom x)
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [hφ0 s, aux_del1_val G x, aux_del1_val G' _, hφ1 s x]
    have key : (Finsupp.linearCombination k (fun j : G.V => (fun _ : G.V => (1 : k)) j • Finsupp.single (σV j) (1 : k))).comp
        (Finsupp.linearCombination k (G.bdry k)) =
        (Finsupp.linearCombination k (G'.bdry k)).comp
        (Finsupp.linearCombination k (fun j => u j • Finsupp.single (σE j) (1 : k))) := by
      apply Finsupp.lhom_ext
      intro e c
      simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, map_smul, hb,
        aux_lc_single_map, smul_smul]
      rw [show c * u e * (1 * u e) = c by rw [one_mul, mul_assoc, hu, mul_one]]
    exact LinearMap.congr_fun key _
  exact ⟨⟨cokernel.mapIso (G.del1 k) (G'.del1 k) φ1 φ0 hsq⟩, ⟨kernel.mapIso (G.del1 k) (G'.del1 k) φ1 φ0 hsq⟩⟩


theorem aux_transport1 {k : Type} [Field k] (G G' : FGraph P) (σV : G.V ≃ G'.V) (σE : G.E ≃ G'.E)
    (hfv : ∀ v, G'.fv (σV v) = G.fv v) (hfe : ∀ e, G'.fe (σE e) = G.fe e)
    (hsrc : ∀ e, G'.src (σE e) = σV (G.src e)) (htgt : ∀ e, G'.tgt (σE e) = σV (G.tgt e)) :
    HomEquiv k G G' := by
  refine aux_transport G G' σV σE (fun _ => 1) (fun _ => by simp) hfv hfe ?_
  intro e
  unfold bdry
  rw [hsrc, htgt, one_smul]
  have h := map_sub (Finsupp.lmapDomain k k σV) (Finsupp.single (G.tgt e) (1 : k))
    (Finsupp.single (G.src e) 1)
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at h
  exact h.symm

theorem aux_homEquiv_trans {k : Type} [Field k] {G G' G'' : FGraph P} (h1 : HomEquiv k G G') (h2 : HomEquiv k G' G'') :
    HomEquiv k G G'' :=
  ⟨⟨h1.1.some ≪≫ h2.1.some⟩, ⟨h1.2.some ≪≫ h2.2.some⟩⟩

section Forests

variable (G : FGraph P)

/-- Section 4.1 (p. 11). A local collapsible edge: `e₀ ≠ e₁` and `f(e) = f(e₀) = f(e₁)`. -/
def LocalCollapsible (e : G.E) : Prop :=
  G.src e ≠ G.tgt e ∧ G.fe e = G.fv (G.src e) ∧ G.fe e = G.fv (G.tgt e)

/-- Two vertices joined by an edge of `E'` other than `e`. -/
def ForestAdj (E' : Set G.E) (e : G.E) (x y : G.V) : Prop :=
  ∃ d ∈ E', d ≠ e ∧ G.src d = x ∧ G.tgt d = y

/-- Definition 4.2 (p. 14). The edge `d` joins `v` to a vertex `w` with `f(w) < f(v)`. -/
def LowerAt (v : G.V) (d : G.E) : Prop :=
  (G.src d = v ∧ G.fv (G.tgt d) < G.fv v) ∨ (G.tgt d = v ∧ G.fv (G.src d) < G.fv v)

/-- Definition 4.2 (p. 14). `E'` is a monotonic forest: (1) the edges of `E'` span a forest (no
loop, and no edge of `E'` joins two vertices that the other edges of `E'` connect), and (2) every
vertex has at most one edge of `E'` to a vertex of lower grade. -/
def MonotonicForest (E' : Set G.E) : Prop :=
  (∀ e ∈ E', G.src e ≠ G.tgt e ∧ ¬ Relation.EqvGen (G.ForestAdj E' e) (G.src e) (G.tgt e)) ∧
    ∀ v, ∀ d₁ ∈ E', ∀ d₂ ∈ E', G.LowerAt v d₁ → G.LowerAt v d₂ → d₁ = d₂

/-- An edge of `G ↓ e`, as an edge of `G`. -/
def collapseOrig {e : G.E} (he : G.Collapsible e) (d : (G.collapse he).E) : G.E :=
  (d : {d : G.E // d ≠ e}).1

theorem aux_kept_removed_cases (e : G.E) :
    (G.kept e = G.tgt e ∧ G.removed e = G.src e) ∨
      (G.kept e = G.src e ∧ G.removed e = G.tgt e) := by
  unfold kept removed
  split_ifs
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

theorem aux_fv_removed {e : G.E} (he : G.Collapsible e) : G.fv (G.removed e) = G.fe e := by
  unfold removed
  split_ifs with h
  · exact h.symm
  · rcases he.2 with h' | h'
    · exact absurd h' h
    · exact h'.symm

theorem aux_fv_kept_le (e : G.E) : G.fv (G.kept e) ≤ G.fe e := by
  unfold kept
  split_ifs
  · exact G.le_tgt e
  · exact G.le_src e

theorem aux_collapseVert_removed {e : G.E} (he : G.Collapsible e) :
    (G.collapseVert he (G.removed e)).1 = G.kept e := by
  unfold collapseVert
  rw [dif_pos rfl]

theorem aux_collapseVert_of_ne {e : G.E} (he : G.Collapsible e) {v : G.V}
    (h : v ≠ G.removed e) : (G.collapseVert he v).1 = v := by
  unfold collapseVert
  rw [dif_neg h]

theorem eqvGen_of_edge {E' : Set G.E} {e d : G.E} (hdE : d ∈ E') (hd : d ≠ e) {x y : G.V}
    (hxy : (G.src d = x ∧ G.tgt d = y) ∨ (G.src d = y ∧ G.tgt d = x)) :
    Relation.EqvGen (G.ForestAdj E' e) x y := by
  rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Relation.EqvGen.rel _ _ ⟨d, hdE, hd, h1, h2⟩
  · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨d, hdE, hd, h1, h2⟩)

theorem lemma4_3_aux {E' : Set G.E} (hF : G.MonotonicForest E') {e : G.E} (he : G.Collapsible e)
    (heE : e ∈ E') {d : G.E} (hdE : d ∈ E') (hd : d ≠ e) {a b : G.V}
    (hab : (G.src d = a ∧ G.tgt d = b) ∨ (G.src d = b ∧ G.tgt d = a)) (hfa : G.fe d = G.fv a) :
    (G.collapseVert he a).1 ≠ (G.collapseVert he b).1 ∧
      (G.fe d = G.fv (G.collapseVert he a).1 ∨ G.fe d = G.fv (G.collapseVert he b).1) := by
  have hne : a ≠ b := by
    intro h
    apply (hF.1 d hdE).1
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, h]
    · rw [h1, h2, h]
  have hbd : G.fv b ≤ G.fe d := by
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h2]; exact G.le_tgt d
    · rw [← h1]; exact G.le_src d
  have hkr := G.aux_kept_removed_cases e
  have hr : G.fv (G.removed e) = G.fe e := G.aux_fv_removed he
  have hκ : G.fv (G.kept e) ≤ G.fe e := G.aux_fv_kept_le e
  have hcv_r : (G.collapseVert he (G.removed e)).1 = G.kept e := G.aux_collapseVert_removed he
  have hcv_n : ∀ x, x ≠ G.removed e → (G.collapseVert he x).1 = x :=
    fun x hx => G.aux_collapseVert_of_ne he hx
  have hcycle : ((a = G.removed e ∧ b = G.kept e) ∨ (a = G.kept e ∧ b = G.removed e)) → False := by
    intro h
    apply (hF.1 e heE).2
    have h1 := G.eqvGen_of_edge (E' := E') (e := e) hdE hd hab
    have hsd : (a = G.src e ∧ b = G.tgt e) ∨ (a = G.tgt e ∧ b = G.src e) := by
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hkr with ⟨hk, hr'⟩ | ⟨hk, hr'⟩
      · exact Or.inl ⟨ha.trans hr', hb.trans hk⟩
      · exact Or.inr ⟨ha.trans hr', hb.trans hk⟩
      · exact Or.inr ⟨ha.trans hk, hb.trans hr'⟩
      · exact Or.inl ⟨ha.trans hk, hb.trans hr'⟩
    rcases hsd with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb] at h1; exact h1
    · rw [ha, hb] at h1; exact Relation.EqvGen.symm _ _ h1
  refine ⟨?_, ?_⟩
  · intro h
    by_cases ha : a = G.removed e <;> by_cases hb : b = G.removed e
    · exact hne (ha.trans hb.symm)
    · have h1 : (G.collapseVert he a).1 = G.kept e := by rw [ha]; exact hcv_r
      have h2 := hcv_n b hb
      exact hcycle (Or.inl ⟨ha, (h1.symm.trans (h.trans h2)).symm⟩)
    · have h1 : (G.collapseVert he b).1 = G.kept e := by rw [hb]; exact hcv_r
      have h2 := hcv_n a ha
      exact hcycle (Or.inr ⟨(h2.symm.trans (h.trans h1)), hb⟩)
    · rw [hcv_n a ha, hcv_n b hb] at h
      exact hne h
  · by_cases ha : a = G.removed e
    · have hfae : G.fv a = G.fe e := by rw [ha]; exact hr
      by_cases hk : G.fv (G.kept e) = G.fv a
      · left
        have h1 : (G.collapseVert he a).1 = G.kept e := by rw [ha]; exact hcv_r
        rw [h1, hk]; exact hfa
      · right
        have hb : b ≠ G.removed e := fun h => hne (ha.trans h.symm)
        rw [hcv_n b hb]
        have hnlt : ¬ G.fv b < G.fv a := by
          intro hlt
          have hLd : G.LowerAt a d := by
            rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨h1, by rw [h2]; exact hlt⟩
            · exact Or.inr ⟨h2, by rw [h1]; exact hlt⟩
          have hlt2 : G.fv (G.kept e) < G.fv a :=
            lt_of_le_of_ne (hκ.trans hfae.symm.le) hk
          have hLe : G.LowerAt a e := by
            rcases hkr with ⟨hk', hr'⟩ | ⟨hk', hr'⟩
            · exact Or.inl ⟨(ha.trans hr').symm, by rw [← hk']; exact hlt2⟩
            · exact Or.inr ⟨(ha.trans hr').symm, by rw [← hk']; exact hlt2⟩
          exact hd (hF.2 a e heE d hdE hLe hLd).symm
        have hbd' : G.fv b ≤ G.fv a := hbd.trans hfa.le
        exact hfa.trans (eq_of_le_of_not_lt hbd' hnlt).symm
    · left
      rw [hcv_n a ha]; exact hfa

/-- Lemma 4.3 (p. 14), first claim. If `E'` is a monotonic forest of collapsible edges and
`e ∈ E'`, then every other edge of `E'` is collapsible in `G ↓ e`. -/
theorem lemma4_3 {E' : Set G.E} (hF : G.MonotonicForest E') (hc : ∀ e ∈ E', G.Collapsible e)
    {e : G.E} (heE : e ∈ E') {d : G.E} (hdE : d ∈ E') (hd : d ≠ e) :
    (G.collapse (hc e heE)).Collapsible (G.collapseEdge (hc e heE) d hd) := by
  have he := hc e heE
  have hdc := hc d hdE
  rcases hdc.2 with hfa | hfa
  · obtain ⟨h1, h2⟩ := G.lemma4_3_aux hF he heE hdE hd (a := G.src d) (b := G.tgt d)
      (Or.inl ⟨rfl, rfl⟩) hfa
    exact ⟨fun h => h1 (congrArg Subtype.val h), h2⟩
  · obtain ⟨h1, h2⟩ := G.lemma4_3_aux hF he heE hdE hd (a := G.tgt d) (b := G.src d)
      (Or.inr ⟨rfl, rfl⟩) hfa
    exact ⟨fun h => h1 (congrArg Subtype.val h.symm), h2.symm⟩

end Forests

/-- Lemma 4.3 (p. 14), last claim: the edges of `E'` can be collapsed in any order. Each edge of
`E'` is collapsible, and after the collapse of any one of them the rest of `E'` can again be
collapsed in any order. -/
inductive CollapsesInAnyOrder : (G : FGraph P) → Set G.E → Prop
  | intro (G : FGraph P) (E' : Set G.E) (hc : ∀ e ∈ E', G.Collapsible e)
      (hrec : ∀ (e : G.E) (_ : e ∈ E') (he : G.Collapsible e),
        CollapsesInAnyOrder (G.collapse he) {d | G.collapseOrig he d ∈ E'}) :
      CollapsesInAnyOrder G E'

theorem cai_elim {G : FGraph P} {E' : Set G.E} (h : CollapsesInAnyOrder G E') :
    (∀ e ∈ E', G.Collapsible e) ∧
      ∀ (e : G.E) (_ : e ∈ E') (he : G.Collapsible e),
        CollapsesInAnyOrder (G.collapse he) {d | G.collapseOrig he d ∈ E'} := by
  cases h with
  | intro _ _ hc hrec => exact ⟨hc, hrec⟩

theorem aux_removed_of_ne {G : FGraph P} {e : G.E} (h : ¬ G.fe e = G.fv (G.src e)) :
    G.removed e = G.tgt e := by
  unfold removed
  exact if_neg h

theorem aux_kept_of_ne {G : FGraph P} {e : G.E} (h : ¬ G.fe e = G.fv (G.src e)) :
    G.kept e = G.src e := by
  unfold kept
  exact if_neg h

theorem eqvGen_invariant {α : Type} {r : α → α → Prop} (g : α → Bool)
    (h : ∀ a b, r a b → g a = g b) {x y : α} (hxy : Relation.EqvGen r x y) : g x = g y := by
  induction hxy with
  | rel a b hab => exact h a b hab
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- The vertex source map of `ex43`: `a = 0 : w₁ → u`, `e = 1 : u → v`, `b = 2 : v → w₂`, with
`w₁ = 0`, `u = 1`, `v = 2`, `w₂ = 3`. -/
def ex43Src : Fin 3 → Fin 4 := ![0, 1, 2]

/-- The vertex target map of `ex43`. -/
def ex43Tgt : Fin 3 → Fin 4 := ![1, 2, 3]

/-- The vertex grades of `ex43`: `f(w₁) = f(w₂) = 0`, `f(u) = f(v) = 1`. -/
def ex43Fv : Fin 4 → ℕ := ![0, 1, 1, 0]

/-- Obligation of `ex43`. -/
theorem ex43_le_src (e : Fin 3) : ex43Fv (ex43Src e) ≤ 1 := by
  revert e; decide

/-- Obligation of `ex43`. -/
theorem ex43_le_tgt (e : Fin 3) : ex43Fv (ex43Tgt e) ≤ 1 := by
  revert e; decide

/-- The path `w₁ — u — v — w₂`, with all edges of grade `1`. -/
def ex43 : FGraph ℕ where
  V := Fin 4
  E := Fin 3
  src := ex43Src
  tgt := ex43Tgt
  fv := ex43Fv
  fe _ := 1
  le_src := ex43_le_src
  le_tgt := ex43_le_tgt

theorem ex43_src_ne (e : Fin 3) : ex43Src e ≠ ex43Tgt e := by
  revert e; decide

theorem ex43_not_conn_aux (e : Fin 3) (g : Fin 4 → Bool)
    (hg : ∀ d : Fin 3, d ≠ e → g (ex43Src d) = g (ex43Tgt d))
    (hne : g (ex43Src e) ≠ g (ex43Tgt e)) :
    ¬ Relation.EqvGen (ex43.ForestAdj Set.univ e) (ex43Src e) (ex43Tgt e) := fun hrel =>
  hne (eqvGen_invariant g (fun a b ⟨d, _, hd, h1, h2⟩ => by subst h1 h2; exact hg d hd) hrel)

theorem ex43_not_conn (e : Fin 3) :
    ¬ Relation.EqvGen (ex43.ForestAdj Set.univ e) (ex43Src e) (ex43Tgt e) := by
  fin_cases e
  · exact ex43_not_conn_aux _ (fun x => decide (x = 0)) (by decide) (by decide)
  · exact ex43_not_conn_aux _ (fun x => decide (x ≤ 1)) (by decide) (by decide)
  · exact ex43_not_conn_aux _ (fun x => decide (x = 3)) (by decide) (by decide)

theorem ex43_lower_unique : ∀ (v : Fin 4) (d₁ d₂ : Fin 3),
    ex43.LowerAt v d₁ → ex43.LowerAt v d₂ → d₁ = d₂ := by
  have h : ∀ (v : Fin 4) (d₁ d₂ : Fin 3),
      ((ex43Src d₁ = v ∧ ex43Fv (ex43Tgt d₁) < ex43Fv v) ∨
        (ex43Tgt d₁ = v ∧ ex43Fv (ex43Src d₁) < ex43Fv v)) →
      ((ex43Src d₂ = v ∧ ex43Fv (ex43Tgt d₂) < ex43Fv v) ∨
        (ex43Tgt d₂ = v ∧ ex43Fv (ex43Src d₂) < ex43Fv v)) → d₁ = d₂ := by decide
  exact h

theorem ex43_monotonic : ex43.MonotonicForest Set.univ :=
  ⟨fun e _ => ⟨ex43_src_ne e, ex43_not_conn e⟩,
    fun v d₁ _ d₂ _ h1 h2 => ex43_lower_unique v d₁ d₂ h1 h2⟩

theorem ex43_collapsible (e : Fin 3) : ex43.Collapsible e := by
  have h : ∀ e : Fin 3, ex43Src e ≠ ex43Tgt e ∧
      ((1 : ℕ) = ex43Fv (ex43Src e) ∨ (1 : ℕ) = ex43Fv (ex43Tgt e)) := by decide
  exact h e

theorem ex43_removed_one : ex43.removed (1 : Fin 3) = (1 : Fin 4) := by
  have hc : ex43.fe (1 : Fin 3) = ex43.fv (ex43.src (1 : Fin 3)) := by decide
  unfold removed
  exact (if_pos hc).trans (by show ex43Src 1 = (1 : Fin 4); decide)

theorem ex43_kept_one : ex43.kept (1 : Fin 3) = (2 : Fin 4) := by
  have hc : ex43.fe (1 : Fin 3) = ex43.fv (ex43.src (1 : Fin 3)) := by decide
  unfold kept
  exact (if_pos hc).trans (by show ex43Tgt 1 = (2 : Fin 4); decide)

/-- **Gap (error).** Lemma 4.3 (p. 14), last claim: "the whole forest `E'` can be collapsed (in
any order)". It is false. In `ex43`, all three edges are collapsible and form a monotonic forest.
Collapse `u — v`, then `w₁ — v`: the last edge joins `w₁` and `w₂`, both of grade `0`, at
grade `1`, so it is not collapsible. No order can collapse all three edges, since `H₀` at grade
`0` has dimension `2`. The proof only treats one collapse; after the collapse of a local edge,
condition (2) of Definition 4.2 can fail. `lemma4_3_contract` is the form that the proofs of
Lemma 4.4 and Proposition 4.5 use. -/
theorem lemma4_3_counterexample :
    ex43.MonotonicForest Set.univ ∧ (∀ e, ex43.Collapsible e) ∧
      ¬ CollapsesInAnyOrder ex43 Set.univ := by
  refine ⟨ex43_monotonic, ex43_collapsible, ?_⟩
  intro h
  have he1 : ex43.Collapsible (1 : Fin 3) := ex43_collapsible _
  obtain ⟨-, hrec1⟩ := cai_elim h
  have h2 := hrec1 (1 : Fin 3) (Set.mem_univ _) he1
  obtain ⟨-, hrec2⟩ := cai_elim h2
  have hvne : ∀ v : Fin 4, v ≠ 1 → (ex43.collapseVert he1 v).1 = v := fun v hv =>
    aux_collapseVert_of_ne ex43 he1 (by rw [ex43_removed_one]; exact hv)
  have hv1 : (ex43.collapseVert he1 (1 : Fin 4)).1 = (2 : Fin 4) := by
    unfold collapseVert
    rw [dif_pos ex43_removed_one.symm]
    exact ex43_kept_one
  set G1 := ex43.collapse he1 with hG1
  have e2' : ex43.E := (0 : Fin 3)
  let e2 : G1.E := ex43.collapseEdge he1 (0 : Fin 3) (by show (0 : Fin 3) ≠ 1; decide)
  have hs2 : (G1.src e2).1 = (0 : Fin 4) := hvne 0 (by decide)
  have ht2 : (G1.tgt e2).1 = (2 : Fin 4) := hv1
  have hcond : ¬ G1.fe e2 = G1.fv (G1.src e2) := by
    intro h
    have h' : (1 : ℕ) = ex43.fv (G1.src e2).1 := h
    rw [hs2] at h'
    exact absurd h' (by decide)
  have hrem2 : (G1.removed e2).1 = (2 : Fin 4) := by
    rw [aux_removed_of_ne hcond]
    exact ht2
  have hkept2 : (G1.kept e2).1 = (0 : Fin 4) := by
    rw [aux_kept_of_ne hcond]
    exact hs2
  have he2 : G1.Collapsible e2 := by
    refine ⟨?_, Or.inr ?_⟩
    · intro h
      have h' := congrArg Subtype.val h
      rw [hs2, ht2] at h'
      exact absurd h' (by show ¬ (0 : Fin 4) = 2; decide)
    · have h' : (1 : ℕ) = ex43.fv (G1.tgt e2).1 := by
        rw [ht2]; decide
      exact h'
  have h3 := hrec2 e2 (by simp [e2]) he2
  obtain ⟨hc3, -⟩ := cai_elim h3
  let e3' : G1.E := ex43.collapseEdge he1 (2 : Fin 3) (by show (2 : Fin 3) ≠ 1; decide)
  have hne3' : e3' ≠ e2 := fun h => absurd (congrArg Subtype.val h) (by show ¬ (2 : Fin 3) = 0; decide)
  let e3 : (G1.collapse he2).E := G1.collapseEdge he2 e3' hne3'
  have hs3' : (G1.src e3').1 = (2 : Fin 4) := hvne 2 (by decide)
  have ht3' : (G1.tgt e3').1 = (3 : Fin 4) := hvne 3 (by decide)
  have hx : G1.src e3' = G1.removed e2 := Subtype.ext (hs3'.trans hrem2.symm)
  have hsrc3 : ((G1.collapse he2).src e3).1.1 = (0 : Fin 4) :=
    have h1 : ((G1.collapse he2).src e3).1.1 = (G1.kept e2).1 := by
      show (G1.collapseVert he2 (G1.src e3')).1.1 = _
      rw [hx, aux_collapseVert_removed G1 he2]
    h1.trans hkept2
  have hne3 : G1.tgt e3' ≠ G1.removed e2 := by
    intro h
    have h' := congrArg Subtype.val h
    rw [ht3', hrem2] at h'
    exact absurd h' (by show ¬ (3 : Fin 4) = 2; decide)
  have htgt3 : ((G1.collapse he2).tgt e3).1.1 = (3 : Fin 4) :=
    have h1 : ((G1.collapse he2).tgt e3).1.1 = (G1.tgt e3').1 := by
      show (G1.collapseVert he2 (G1.tgt e3')).1.1 = _
      rw [aux_collapseVert_of_ne G1 he2 hne3]
    h1.trans ht3'
  obtain ⟨-, hfe⟩ := hc3 e3 (by simp [e3])
  rcases hfe with h | h
  · have h' : (1 : ℕ) = ex43.fv ((G1.collapse he2).src e3).1.1 := h
    rw [hsrc3] at h'
    exact absurd h' (by show ¬ (1 : ℕ) = ex43Fv 0; decide)
  · have h' : (1 : ℕ) = ex43.fv ((G1.collapse he2).tgt e3).1.1 := h
    rw [htgt3] at h'
    exact absurd h' (by show ¬ (1 : ℕ) = ex43Fv 3; decide)

section Contraction

variable (G : FGraph P)

open scoped Classical in
/-- The endpoint of `e` other than `v`. -/
def other (e : G.E) (v : G.V) : G.V := if G.src e = v then G.tgt e else G.src e

/-- Proofs of Lemma 4.4 and Proposition 4.5 (p. 15). A rooted forest of collapsible edges, given
by the parent edge `up v` of each non-root vertex `v`. Each parent edge has the grade of `v`,
the parent has grade `≤ f(v)`, and the depth decreases towards the root. -/
structure CollapseForest where
  up : G.V → Option G.E
  depth : G.V → ℕ
  up_inc : ∀ v e, up v = some e → G.src e = v ∨ G.tgt e = v
  up_ne : ∀ v e, up v = some e → G.src e ≠ G.tgt e
  up_fe : ∀ v e, up v = some e → G.fe e = G.fv v
  up_fv : ∀ v e, up v = some e → G.fv (G.other e v) ≤ G.fv v
  up_depth : ∀ v e, up v = some e → depth (G.other e v) < depth v

namespace CollapseForest

variable {G} (C : G.CollapseForest)

/-- The parent of `v`, or `v` if `v` is a root. -/
def parent (v : G.V) : G.V :=
  match C.up v with
  | none => v
  | some e => G.other e v

/-- The root `φ(v)` of the tree of `v`. -/
def root (v : G.V) : G.V := C.parent^[C.depth v] v

/-- The edges of the forest. -/
def edges : Set G.E := {e | ∃ v, C.up v = some e}

theorem parent_of_none {v : G.V} (h : C.up v = none) : C.parent v = v := by
  simp [parent, h]

theorem parent_of_some {v : G.V} {e : G.E} (h : C.up v = some e) : C.parent v = G.other e v := by
  simp [parent, h]

theorem up_iter (n : ℕ) : ∀ v, C.depth v ≤ n → C.up (C.parent^[n] v) = none := by
  induction n with
  | zero =>
    intro v hv
    simp only [Function.iterate_zero, id]
    by_contra h
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp h
    have := C.up_depth v e he
    omega
  | succ n ih =>
    intro v hv
    rw [Function.iterate_succ_apply]
    cases hu : C.up v with
    | none =>
      have hfix := C.parent_of_none hu
      rw [hfix, Function.iterate_fixed hfix]
      exact hu
    | some e =>
      rw [C.parent_of_some hu]
      refine ih _ ?_
      have := C.up_depth v e hu
      omega

theorem fv_parent_le (w : G.V) : G.fv (C.parent w) ≤ G.fv w := by
  cases hu : C.up w with
  | none => rw [C.parent_of_none hu]
  | some e =>
    rw [C.parent_of_some hu]
    exact C.up_fv w e hu

theorem fv_iter_le (n : ℕ) (v : G.V) : G.fv (C.parent^[n] v) ≤ G.fv v := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (C.fv_parent_le _).trans ih

/-- Obligation of `contract`: `φ(v)` is a root. -/
theorem up_root (v : G.V) : C.up (C.root v) = none :=
  C.up_iter _ v le_rfl

/-- Obligation of `contract`: `f(φ(v)) ≤ f(v)`. -/
theorem fv_root_le (v : G.V) : G.fv (C.root v) ≤ G.fv v :=
  C.fv_iter_le _ v

open scoped Classical in
/-- Algorithms 1 and 2 (p. 12–13), last lines. The contraction
`(V', E', (φ × φ) ∘ ∂, f)`: the roots, the edges outside the forest, and endpoints moved to
their roots. -/
def contract : FGraph P where
  V := {v // C.up v = none}
  E := {e // e ∉ C.edges}
  src e := ⟨C.root (G.src e.1), C.up_root _⟩
  tgt e := ⟨C.root (G.tgt e.1), C.up_root _⟩
  fv v := G.fv v.1
  fe e := G.fe e.1
  le_src e := (C.fv_root_le _).trans (G.le_src e.1)
  le_tgt e := (C.fv_root_le _).trans (G.le_tgt e.1)

theorem aux_mem_edges {w : G.V} {d : G.E} (h : C.up w = some d) : d ∈ C.edges :=
  Exists.intro w h

theorem aux_other_cases {w : G.V} {d : G.E} (h : C.up w = some d) :
    (G.src d = w ∧ G.other d w = G.tgt d) ∨ (G.tgt d = w ∧ G.other d w = G.src d) := by
  have hne := C.up_ne w d h
  rcases C.up_inc w d h with hs | ht
  · left
    refine ⟨hs, ?_⟩
    unfold other
    rw [if_pos hs]
  · right
    refine ⟨ht, ?_⟩
    unfold other
    rw [if_neg (fun h' => hne (h'.trans ht.symm))]

theorem aux_up_unique {w w' : G.V} {d : G.E} (h : C.up w = some d) (h' : C.up w' = some d) :
    w = w' := by
  have h1 := C.up_depth w d h
  have h2 := C.up_depth w' d h'
  rcases C.aux_other_cases h with ⟨hs, ho⟩ | ⟨ht, ho⟩ <;>
    rcases C.aux_other_cases h' with ⟨hs', ho'⟩ | ⟨ht', ho'⟩
  · exact hs.symm.trans hs'
  · rw [ho, ht'] at h1
    rw [ho', hs] at h2
    omega
  · rw [ho, hs'] at h1
    rw [ho', ht] at h2
    omega
  · exact ht.symm.trans ht'

theorem aux_root_of_none {x : G.V} (h : C.up x = none) : C.root x = x :=
  Function.iterate_fixed (C.parent_of_none h) _

theorem aux_root_parent (x : G.V) : C.root (C.parent x) = C.root x := by
  cases hu : C.up x with
  | none => rw [C.parent_of_none hu]
  | some e =>
    have hp := C.parent_of_some hu
    have hlt := C.up_depth x e hu
    rw [← hp] at hlt
    obtain ⟨m, hm⟩ : ∃ m, C.depth x = m + (C.depth (C.parent x) + 1) :=
      ⟨C.depth x - (C.depth (C.parent x) + 1), by omega⟩
    unfold root
    rw [hm, Function.iterate_add_apply, Function.iterate_succ_apply]
    have hfix : C.parent (C.parent^[C.depth (C.parent x)] (C.parent x)) =
        C.parent^[C.depth (C.parent x)] (C.parent x) := C.parent_of_none (C.up_root _)
    rw [Function.iterate_fixed hfix]

theorem aux_base (k : Type) [Field k] (h : ∀ w, C.up w = none) : HomEquiv k G C.contract := by
  have hE : ∀ e : G.E, e ∉ C.edges := by
    rintro e ⟨w, hw⟩
    rw [h w] at hw
    cases hw
  refine aux_transport1 G C.contract
    (Equiv.mk (fun w => Subtype.mk w (h w)) (fun x => Subtype.val x) (fun _ => rfl) (fun _ => rfl))
    (Equiv.mk (fun e => Subtype.mk e (hE e)) (fun e => Subtype.val e) (fun _ => rfl) (fun _ => rfl))
    (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · intro e
    exact Subtype.ext (C.aux_root_of_none (h (G.src e)))
  · intro e
    exact Subtype.ext (C.aux_root_of_none (h (G.tgt e)))

theorem aux_other_cases' (G : FGraph P) {e : G.E} {v : G.V} (hne : G.src e ≠ G.tgt e)
    (hinc : G.src e = v ∨ G.tgt e = v) :
    (G.src e = v ∧ G.other e v = G.tgt e) ∨ (G.tgt e = v ∧ G.other e v = G.src e) := by
  rcases hinc with hs | ht
  · left
    refine ⟨hs, ?_⟩
    unfold other
    rw [if_pos hs]
  · right
    refine ⟨ht, ?_⟩
    unfold other
    rw [if_neg (fun h' => hne (h'.trans ht.symm))]

theorem aux_equiv_sub {X Y : Type} (a : X) (σ : {x : X // x ≠ a} ≃ Y) (p : Y → Prop)
    (q : X → Prop) (haq : ¬ q a) (h : ∀ y, p y ↔ q (σ.symm y).1) :
    ∃ τ : {y // p y} ≃ {x // q x}, ∀ y, (τ y).1 = (σ.symm y.1).1 := by
  refine ⟨⟨fun y => ⟨(σ.symm y.1).1, (h y.1).1 y.2⟩,
    fun x => ⟨σ ⟨x.1, fun hx => haq (hx ▸ x.2)⟩,
      (h _).2 (by rw [Equiv.symm_apply_apply]; exact x.2)⟩, ?_, ?_⟩, fun _ => rfl⟩
  · intro y
    first
      | exact Subtype.ext (σ.apply_symm_apply y.1)
      | (apply Subtype.ext; simp)
  · intro x
    apply Subtype.ext
    simp

theorem aux_reorient (k : Type) [Field k] (G : FGraph P) (v : G.V) (e : G.E)
    (hinc : G.src e = v ∨ G.tgt e = v) (hne : G.src e ≠ G.tgt e)
    (hfe : G.fe e = G.fv v) (hfp : G.fv (G.other e v) ≤ G.fv v) :
    ∃ (G1 : FGraph P) (σV : {x : G.V // x ≠ v} ≃ G1.V) (σE : {d : G.E // d ≠ e} ≃ G1.E),
      HomEquiv k G G1 ∧ (∀ x, G1.fv (σV x) = G.fv x.1) ∧ (∀ d, G1.fe (σE d) = G.fe d.1) ∧
      (∀ d, (σV.symm (G1.src (σE d))).1 = if G.src d.1 = v then G.other e v else G.src d.1) ∧
      (∀ d, (σV.symm (G1.tgt (σE d))).1 = if G.tgt d.1 = v then G.other e v else G.tgt d.1) := by
  classical
  have hcases := aux_other_cases' G hne hinc
  let Gt : FGraph P := { G with
    src := fun d => if d = e then v else G.src d
    tgt := fun d => if d = e then G.other e v else G.tgt d
    le_src := fun d => by
      show G.fv (if d = e then v else G.src d) ≤ G.fe d
      by_cases hd : d = e
      · rw [if_pos hd, hd]; exact hfe.ge
      · rw [if_neg hd]; exact G.le_src d
    le_tgt := fun d => by
      show G.fv (if d = e then G.other e v else G.tgt d) ≤ G.fe d
      by_cases hd : d = e
      · rw [if_pos hd, hd]; exact hfp.trans hfe.ge
      · rw [if_neg hd]; exact G.le_tgt d }
  have hs_e : Gt.src e = v := by
    show (if e = e then v else G.src e) = v
    exact if_pos rfl
  have ht_e : Gt.tgt e = G.other e v := by
    show (if e = e then G.other e v else G.tgt e) = G.other e v
    exact if_pos rfl
  have hs_ne : ∀ d, d ≠ e → Gt.src d = G.src d := fun d hd => if_neg hd
  have ht_ne : ∀ d, d ≠ e → Gt.tgt d = G.tgt d := fun d hd => if_neg hd
  have hfc : Gt.fe e = Gt.fv (Gt.src e) := by
    rw [hs_e]
    exact hfe
  have hvp : v ≠ G.other e v := by
    rcases hcases with ⟨hs, hp⟩ | ⟨ht, hp⟩
    · rw [hp, ← hs]; exact hne
    · rw [hp, ← ht]; exact hne.symm
  have hcol : Gt.Collapsible e := ⟨by rw [hs_e, ht_e]; exact hvp, Or.inl hfc⟩
  have hrem : Gt.removed e = v := by
    unfold FGraph.removed
    rw [if_pos hfc]
    exact hs_e
  have hkept : Gt.kept e = G.other e v := by
    unfold FGraph.kept
    rw [if_pos hfc]
    exact ht_e
  obtain ⟨uu, huu⟩ : ∃ uu : G.E → k,
      ∀ d, uu d = if d = e then (if G.src e = v then 1 else -1) else 1 := ⟨_, fun _ => rfl⟩
  have huu2 : ∀ d, uu d * uu d = 1 := by
    intro d
    by_cases hd : d = e
    · by_cases hs : G.src e = v
      · simp [huu, hd, hs]
      · simp [huu, hd, hs]
    · simp [huu, hd]
  have hid : ∀ x : G.V →₀ k, Finsupp.mapDomain (⇑(Equiv.refl G.V)) x = x :=
    fun x => Finsupp.mapDomain_id
  have hb : ∀ d, Gt.bdry k ((Equiv.refl G.E) d) =
      uu d • Finsupp.mapDomain (⇑(Equiv.refl G.V)) (G.bdry k d) := by
    intro d
    rw [hid]
    show Gt.bdry k d = uu d • G.bdry k d
    by_cases hd : d = e
    · rw [hd, huu e, if_pos (rfl : e = e)]
      unfold FGraph.bdry
      rw [hs_e, ht_e]
      rcases hcases with ⟨hs, hp⟩ | ⟨ht, hp⟩
      · rw [if_pos hs, one_smul, hp, hs]
      · have hs' : ¬ G.src e = v := fun h => hne (h.trans ht.symm)
        rw [if_neg hs', neg_one_smul, hp, ht, neg_sub]
    · have hu1 : uu d = 1 := by rw [huu d, if_neg hd]
      rw [hu1, one_smul]
      unfold FGraph.bdry
      rw [hs_ne d hd, ht_ne d hd]
  have hGGt : HomEquiv k G Gt :=
    aux_transport G Gt (Equiv.refl G.V) (Equiv.refl G.E) uu huu2 (fun _ => rfl) (fun _ => rfl) hb
  let σV : {x : G.V // x ≠ v} ≃ (Gt.collapse hcol).V :=
    ⟨fun x => ⟨x.1, fun h => x.2 (h.trans hrem)⟩, fun y => ⟨y.1, fun h => y.2 (h.trans hrem.symm)⟩,
     fun _ => rfl, fun _ => rfl⟩
  refine ⟨Gt.collapse hcol, σV, Equiv.refl _,
    aux_homEquiv_trans (G' := Gt) hGGt (show HomEquiv k Gt (Gt.collapse hcol) from Gt.lemma3_6 k hcol),
    fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro d
    show (Gt.collapseVert hcol (Gt.src d.1)).1 = _
    by_cases hs : G.src d.1 = v
    · rw [if_pos hs]
      have h1 : Gt.src d.1 = Gt.removed e := by rw [hs_ne d.1 d.2, hs, hrem]
      rw [h1, Gt.collapseVert_removed hcol, hkept]
    · rw [if_neg hs]
      have h1 : Gt.src d.1 ≠ Gt.removed e := by rw [hs_ne d.1 d.2, hrem]; exact hs
      rw [Gt.collapseVert_of_ne hcol h1, hs_ne d.1 d.2]
  · intro d
    show (Gt.collapseVert hcol (Gt.tgt d.1)).1 = _
    by_cases hs : G.tgt d.1 = v
    · rw [if_pos hs]
      have h1 : Gt.tgt d.1 = Gt.removed e := by rw [ht_ne d.1 d.2, hs, hrem]
      rw [h1, Gt.collapseVert_removed hcol, hkept]
    · rw [if_neg hs]
      have h1 : Gt.tgt d.1 ≠ Gt.removed e := by rw [ht_ne d.1 d.2, hrem]; exact hs
      rw [Gt.collapseVert_of_ne hcol h1, ht_ne d.1 d.2]

theorem aux_step (k : Type) [Field k] (v : G.V) (e : G.E) (hv : C.up v = some e)
    (hleaf : ∀ w d, C.up w = some d → G.other d w ≠ v) :
    ∃ (G1 : FGraph P) (C1 : G1.CollapseForest), Fintype.card G1.V < Fintype.card G.V ∧
      HomEquiv k G G1 ∧ HomEquiv k C1.contract C.contract := by
  classical
  obtain ⟨G1, σV, σE, hH, hfv, hfe, hsrc, htgt⟩ := aux_reorient k G v e (C.up_inc v e hv)
    (C.up_ne v e hv) (C.up_fe v e hv) (C.up_fv v e hv)
  have hfv' : ∀ z, G1.fv z = G.fv (σV.symm z).1 := fun z => by
    have := hfv (σV.symm z)
    rwa [Equiv.apply_symm_apply] at this
  have hfe' : ∀ d, G1.fe d = G.fe (σE.symm d).1 := fun d => by
    have := hfe (σE.symm d)
    rwa [Equiv.apply_symm_apply] at this
  have hsrc' : ∀ d, (σV.symm (G1.src d)).1 =
      if G.src (σE.symm d).1 = v then G.other e v else G.src (σE.symm d).1 := fun d => by
    have := hsrc (σE.symm d)
    rwa [Equiv.apply_symm_apply] at this
  have htgt' : ∀ d, (σV.symm (G1.tgt d)).1 =
      if G.tgt (σE.symm d).1 = v then G.other e v else G.tgt (σE.symm d).1 := fun d => by
    have := htgt (σE.symm d)
    rwa [Equiv.apply_symm_apply] at this
  have hwv : ∀ w d, C.up w = some d → d ≠ e → w ≠ v := by
    intro w d hw hd hwv
    subst hwv
    rw [hv] at hw
    exact hd (Option.some.inj hw).symm
  have hend : ∀ w d, C.up w = some d → d ≠ e → G.src d ≠ v ∧ G.tgt d ≠ v := by
    intro w d hw hd
    have h1 := hleaf w d hw
    have h2 := hwv w d hw hd
    rcases C.aux_other_cases hw with ⟨hs, ho⟩ | ⟨ht, ho⟩
    · rw [ho] at h1
      exact ⟨by rw [hs]; exact h2, h1⟩
    · rw [ho] at h1
      exact ⟨h1, by rw [ht]; exact h2⟩
  obtain ⟨up1, hup1def⟩ : ∃ f : G1.V → Option G1.E, ∀ y, f y =
      (C.up (σV.symm y).1).bind (fun d => if h : d = e then none else some (σE ⟨d, h⟩)) :=
    ⟨_, fun _ => rfl⟩
  have hup1 : ∀ y d', up1 y = some d' ↔ C.up (σV.symm y).1 = some (σE.symm d').1 := by
    intro y d'
    rw [hup1def]
    cases hc : C.up (σV.symm y).1 with
    | none => simp
    | some d =>
      by_cases hd : d = e
      · have hne : d ≠ (σE.symm d').1 := fun h => (σE.symm d').2 (h.symm.trans hd)
        simp only [Option.bind_some, dif_pos hd]
        constructor
        · intro h
          cases h
        · intro h
          exact absurd (Option.some.inj h) hne
      · simp only [Option.bind_some, dif_neg hd]
        constructor
        · intro h
          have h2 : σE ⟨d, hd⟩ = d' := Option.some.inj h
          subst h2
          rw [Equiv.symm_apply_apply]
        · intro h
          have h2 : d = (σE.symm d').1 := Option.some.inj h
          have h3 : (⟨d, hd⟩ : {d // d ≠ e}) = σE.symm d' := Subtype.ext h2
          rw [h3, Equiv.apply_symm_apply]
  have hnone : ∀ y, up1 y = none ↔ C.up (σV.symm y).1 = none := by
    intro y
    rw [hup1def]
    cases hc : C.up (σV.symm y).1 with
    | none => simp
    | some d =>
      have hd : d ≠ e := by
        intro hde
        subst hde
        exact (σV.symm y).2 (C.aux_up_unique hc hv)
      simp only [Option.bind_some, dif_neg hd]
      simp
  have key : ∀ y d', up1 y = some d' →
      (G.src (σE.symm d').1 = (σV.symm y).1 ∧ G1.src d' = y ∧
        (σV.symm (G1.tgt d')).1 = G.tgt (σE.symm d').1 ∧
        G.other (σE.symm d').1 (σV.symm y).1 = G.tgt (σE.symm d').1) ∨
      (G.tgt (σE.symm d').1 = (σV.symm y).1 ∧ G1.tgt d' = y ∧
        (σV.symm (G1.src d')).1 = G.src (σE.symm d').1 ∧
        G.other (σE.symm d').1 (σV.symm y).1 = G.src (σE.symm d').1) := by
    intro y d' h
    have hw := (hup1 y d').1 h
    have hd := (σE.symm d').2
    obtain ⟨hs, ht⟩ := hend _ _ hw hd
    have h1 := hsrc' d'
    have h2 := htgt' d'
    rw [if_neg hs] at h1
    rw [if_neg ht] at h2
    rcases C.aux_other_cases hw with ⟨hs', ho⟩ | ⟨ht', ho⟩
    · left
      refine ⟨hs', ?_, h2, ho⟩
      apply σV.symm.injective
      exact Subtype.ext (h1.trans hs')
    · right
      refine ⟨ht', ?_, h1, ho⟩
      apply σV.symm.injective
      exact Subtype.ext (h2.trans ht')
  have hne1 : ∀ y d', up1 y = some d' → G1.src d' ≠ G1.tgt d' := by
    intro y d' h heq
    have hw := (hup1 y d').1 h
    have hne := C.up_ne _ _ hw
    rcases key y d' h with ⟨hs', hy, ht, -⟩ | ⟨ht', hy, hs, -⟩
    · exact hne (hs'.trans ((congrArg (fun z => (σV.symm z).1) (hy.symm.trans heq)).trans ht))
    · exact hne ((ht'.trans (congrArg (fun z => (σV.symm z).1) (heq.trans hy).symm)).trans hs).symm
  have hother : ∀ y d', up1 y = some d' →
      (σV.symm (G1.other d' y)).1 = G.other (σE.symm d').1 (σV.symm y).1 := by
    intro y d' h
    rcases key y d' h with ⟨hs', hy, ht, ho⟩ | ⟨ht', hy, hs, ho⟩
    · have e1 : G1.other d' y = G1.tgt d' := by
        unfold FGraph.other
        rw [if_pos hy]
      rw [e1]
      exact ht.trans ho.symm
    · have e1 : G1.other d' y = G1.src d' := by
        unfold FGraph.other
        rw [if_neg (fun hh => hne1 y d' h (hh.trans hy.symm))]
      rw [e1]
      exact hs.trans ho.symm
  have h_inc : ∀ y d', up1 y = some d' → G1.src d' = y ∨ G1.tgt d' = y := by
    intro y d' h
    rcases key y d' h with ⟨-, hy, -, -⟩ | ⟨-, hy, -, -⟩
    · exact Or.inl hy
    · exact Or.inr hy
  have h_fe : ∀ y d', up1 y = some d' → G1.fe d' = G1.fv y := by
    intro y d' h
    rw [hfe', hfv', C.up_fe _ _ ((hup1 y d').1 h)]
  have h_fv : ∀ y d', up1 y = some d' → G1.fv (G1.other d' y) ≤ G1.fv y := by
    intro y d' h
    rw [hfv', hfv', hother y d' h]
    exact C.up_fv _ _ ((hup1 y d').1 h)
  have h_depth : ∀ y d', up1 y = some d' →
      C.depth (σV.symm (G1.other d' y)).1 < C.depth (σV.symm y).1 := by
    intro y d' h
    rw [hother y d' h]
    exact C.up_depth _ _ ((hup1 y d').1 h)
  obtain ⟨C1, hC1up, hC1depth⟩ : ∃ C1 : G1.CollapseForest, (∀ y, C1.up y = up1 y) ∧
      (∀ y, C1.depth y = C.depth (σV.symm y).1) :=
    ⟨{ up := up1, depth := fun y => C.depth (σV.symm y).1, up_inc := h_inc, up_ne := hne1,
       up_fe := h_fe, up_fv := h_fv, up_depth := h_depth }, fun _ => rfl, fun _ => rfl⟩
  have hC1none : ∀ y, C1.up y = none ↔ C.up (σV.symm y).1 = none := by
    intro y
    rw [hC1up]
    exact hnone y
  have hC1some : ∀ y d', C1.up y = some d' ↔ C.up (σV.symm y).1 = some (σE.symm d').1 := by
    intro y d'
    rw [hC1up]
    exact hup1 y d'
  have hpar : ∀ y, (σV.symm (C1.parent y)).1 = C.parent (σV.symm y).1 := by
    intro y
    cases hc : C1.up y with
    | none =>
      rw [C1.parent_of_none hc, C.parent_of_none ((hC1none y).1 hc)]
    | some d' =>
      rw [C1.parent_of_some hc, C.parent_of_some ((hC1some y d').1 hc)]
      exact hother y d' ((hC1up y).symm.trans hc)
  have hiter : ∀ n y, (σV.symm (C1.parent^[n] y)).1 = C.parent^[n] (σV.symm y).1 := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih =>
      intro y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hpar, ih]
  have hroot : ∀ y, (σV.symm (C1.root y)).1 = C.root (σV.symm y).1 := by
    intro y
    show (σV.symm (C1.parent^[C1.depth y] y)).1 = C.parent^[C.depth (σV.symm y).1] (σV.symm y).1
    rw [hiter, hC1depth]
  have hedge : ∀ d', d' ∈ C1.edges ↔ (σE.symm d').1 ∈ C.edges := by
    intro d'
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨(σV.symm y).1, (hC1some y d').1 hy⟩
    · rintro ⟨w, hw⟩
      have hwv' : w ≠ v := hwv w _ hw (σE.symm d').2
      refine ⟨σV ⟨w, hwv'⟩, (hC1some _ d').2 ?_⟩
      rw [Equiv.symm_apply_apply]
      exact hw
  have hrootv : C.root (G.other e v) = C.root v := by
    rw [← C.parent_of_some hv]
    exact C.aux_root_parent v
  refine ⟨G1, C1, ?_, hH, ?_⟩
  · exact Fintype.card_lt_of_injective_not_surjective (fun y : G1.V => (σV.symm y).1)
      (fun a b h => σV.symm.injective (Subtype.ext h))
      (fun hs => by
        obtain ⟨y, hy⟩ := hs v
        exact (σV.symm y).2 hy)
  · obtain ⟨τV, hτV⟩ := aux_equiv_sub v σV (fun y => C1.up y = none) (fun x => C.up x = none)
      (by simp [hv]) hC1none
    obtain ⟨τE, hτE⟩ := aux_equiv_sub e σE (fun d => d ∉ C1.edges) (fun d => d ∉ C.edges)
      (fun h => h ⟨v, hv⟩) (fun d' => not_congr (hedge d'))
    obtain ⟨τV', hτV'⟩ : ∃ τ : C1.contract.V ≃ C.contract.V,
        ∀ y : C1.contract.V, (τ y).1 = (σV.symm y.1).1 := ⟨τV, hτV⟩
    obtain ⟨τE', hτE'⟩ : ∃ τ : C1.contract.E ≃ C.contract.E,
        ∀ d : C1.contract.E, (τ d).1 = (σE.symm d.1).1 := ⟨τE, hτE⟩
    refine aux_transport1 C1.contract C.contract τV' τE' ?_ ?_ ?_ ?_
    · intro y
      exact (congrArg G.fv (hτV' y)).trans (hfv' y.1).symm
    · intro d
      exact (congrArg G.fe (hτE' d)).trans (hfe' d.1).symm
    · intro d
      have e1 : (σV.symm (C1.contract.src d).1).1 = C.root (σV.symm (G1.src d.1)).1 := hroot _
      have e3 : C.root (G.src (σE.symm d.1).1) = C.root (σV.symm (G1.src d.1)).1 := by
        rw [hsrc' d.1]
        by_cases hs : G.src (σE.symm d.1).1 = v
        · rw [if_pos hs, hrootv, hs]
        · rw [if_neg hs]
      exact Subtype.ext ((congrArg (fun x => C.root (G.src x)) (hτE' d)).trans
        (e3.trans (e1.symm.trans (hτV' _).symm)))
    · intro d
      have e1 : (σV.symm (C1.contract.tgt d).1).1 = C.root (σV.symm (G1.tgt d.1)).1 := hroot _
      have e3 : C.root (G.tgt (σE.symm d.1).1) = C.root (σV.symm (G1.tgt d.1)).1 := by
        rw [htgt' d.1]
        by_cases hs : G.tgt (σE.symm d.1).1 = v
        · rw [if_pos hs, hrootv, hs]
        · rw [if_neg hs]
      exact Subtype.ext ((congrArg (fun x => C.root (G.tgt x)) (hτE' d)).trans
        (e3.trans (e1.symm.trans (hτV' _).symm)))

theorem aux_contract (k : Type) [Field k] : ∀ (n : ℕ) (G : FGraph P) (C : G.CollapseForest),
    Fintype.card G.V = n → HomEquiv k G C.contract := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G C hn
    classical
    by_cases hall : ∀ w, C.up w = none
    · exact C.aux_base k hall
    · push_neg at hall
      obtain ⟨w0, hw0⟩ := hall
      obtain ⟨v, hvmem, hvmax⟩ := Finset.exists_max_image
        (Finset.univ.filter (fun w => C.up w ≠ none)) C.depth ⟨w0, by simp [hw0]⟩
      have hvne : C.up v ≠ none := by simpa using hvmem
      obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp hvne
      have hleaf : ∀ w d, C.up w = some d → G.other d w ≠ v := by
        intro w d hw hov
        have h1 := C.up_depth w d hw
        rw [hov] at h1
        have := hvmax w (by simp [hw])
        omega
      obtain ⟨G1, C1, hlt, hG1, hC1⟩ := C.aux_step k v e he hleaf
      exact aux_homEquiv_trans hG1
        (aux_homEquiv_trans (ih (Fintype.card G1.V) (by omega) G1 C1 rfl) hC1)

/-- Lemma 4.3 (p. 14), last claim. The contraction of a rooted forest of collapsible edges is homology-equivalent to `(G, f)`.

**Gap (error).** An arbitrary collapse order need not preserve collapsibility of the remaining edges.

**Change.** Proves the contraction result using an order that collapses leaves. -/
theorem lemma4_3_contract (k : Type) [Field k] : HomEquiv k G C.contract :=
  aux_contract k _ G C rfl

end CollapseForest

/-- Algorithm 1 (p. 12). A run: the depth-first search forest uses only local collapsible edges,
and it spans the components of the subgraph of local collapsible edges. -/
def IsAlg1Run (C : G.CollapseForest) : Prop :=
  (∀ v e, C.up v = some e → G.LocalCollapsible e) ∧
    ∀ e, G.LocalCollapsible e → C.root (G.src e) = C.root (G.tgt e)

/-- Algorithm 2 (p. 13), line 6. `v` has an adjacent collapsible edge that decreases the
grade: an edge `e` to `u` with `f(e) = f(v) > f(u)`. Otherwise `v` is minimal. -/
def HasLowerNbr (v : G.V) : Prop :=
  ∃ e, (G.src e = v ∧ G.fe e = G.fv v ∧ G.fv (G.tgt e) < G.fv v) ∨
    (G.tgt e = v ∧ G.fe e = G.fv v ∧ G.fv (G.src e) < G.fv v)

/-- Algorithm 2 (p. 13), lines 2–18. A run: each parent edge goes strictly down in grade
(line 16), and the roots are the minimal vertices (lines 5–7). -/
def IsAlg2Run (C : G.CollapseForest) : Prop :=
  (∀ v e, C.up v = some e → G.fv (G.other e v) < G.fv v) ∧
    ∀ v, C.up v = none ↔ ¬ G.HasLowerNbr v

/-- Algorithm 3 (p. 13), lines 5–8. The breadth-first search test: `e₀` and `e₁` are connected
by edges of `S`, other than `e`, of grade `≤ f(e)`. -/
def DelTest (S : Set G.E) (e : G.E) : Prop :=
  Relation.EqvGen (fun x y => ∃ d ∈ S, d ≠ e ∧ G.fe d ≤ G.fe e ∧ G.src d = x ∧ G.tgt d = y)
    (G.src e) (G.tgt e)

open scoped Classical in
/-- Algorithm 3 (p. 13), lines 4–9, one iteration: delete `e` if the test passes. -/
def alg3Step (S : Set G.E) (e : G.E) : Set G.E := if G.DelTest S e then S \ {e} else S

/-- Algorithm 3 (p. 13), lines 4–9. The edges that remain after the loop over the list `L`. -/
def alg3Keep (L : List G.E) : Set G.E := L.foldl G.alg3Step Set.univ

open scoped Classical in
/-- The filtered graph `(V, S, ∂, f)` for a set of edges `S`. -/
def restrict (S : Set G.E) : FGraph P where
  V := G.V
  E := {e // e ∈ S}
  src e := G.src e.1
  tgt e := G.tgt e.1
  fv := G.fv
  fe e := G.fe e.1
  le_src e := G.le_src e.1
  le_tgt e := G.le_tgt e.1

/-- The size `|G| = |V| + |E|`. -/
def size : ℕ := Fintype.card G.V + Fintype.card G.E

/-- The number of edges incident to `v`. -/
def degree (v : G.V) : ℕ := Fintype.card {e // G.src e = v ∨ G.tgt e = v}

/-- Algorithm 1 (p. 12), time model: the outer loop and initial push for each vertex, and a scan,
a push, and a pop for each incidence of an edge with a visited vertex. -/
def alg1Cost : ℕ := 2 * Fintype.card G.V + 2 * ∑ v, G.degree v

/-- Algorithm 2 (p. 13), time model: Algorithm 1, the minimality test of line 6, and the
depth-first search, counted on the input graph. -/
def alg2Cost : ℕ := G.alg1Cost + 2 * Fintype.card G.V + 3 * ∑ v, G.degree v

/-- Algorithm 3 (p. 13), time model: Algorithm 2, one breadth-first search per edge, and the
output loops. -/
def alg3Cost : ℕ :=
  G.alg2Cost + Fintype.card G.E * (2 * Fintype.card G.V + 2 * ∑ v, G.degree v) +
    Fintype.card G.V + 2 * Fintype.card G.E

theorem sum_degree_le : ∑ v, G.degree v ≤ 2 * Fintype.card G.E := by
  classical
  have h1 : ∀ v, G.degree v ≤ (Finset.univ.filter (fun e => G.src e = v)).card +
      (Finset.univ.filter (fun e => G.tgt e = v)).card := by
    intro v
    have : G.degree v = (Finset.univ.filter (fun e => G.src e = v ∨ G.tgt e = v)).card := by
      unfold degree
      convert Fintype.card_subtype _
    rw [this, Finset.filter_or]
    exact Finset.card_union_le _ _
  have h2 : ∑ v, (Finset.univ.filter (fun e => G.src e = v)).card = Fintype.card G.E := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset G.E))
      (t := (Finset.univ : Finset G.V)) (f := G.src) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ] at this
    exact this.symm
  have h3 : ∑ v, (Finset.univ.filter (fun e => G.tgt e = v)).card = Fintype.card G.E := by
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset G.E))
      (t := (Finset.univ : Finset G.V)) (f := G.tgt) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ] at this
    exact this.symm
  calc ∑ v, G.degree v ≤ ∑ v, ((Finset.univ.filter (fun e => G.src e = v)).card +
      (Finset.univ.filter (fun e => G.tgt e = v)).card) := Finset.sum_le_sum (fun v _ => h1 v)
    _ = 2 * Fintype.card G.E := by rw [Finset.sum_add_distrib, h2, h3]; ring

theorem alg1Cost_le : G.alg1Cost ≤ 4 * G.size := by
  have := G.sum_degree_le
  unfold alg1Cost size
  omega

theorem alg2Cost_le : G.alg2Cost ≤ 10 * G.size := by
  have := G.sum_degree_le
  unfold alg2Cost alg1Cost size
  omega

theorem alg3Cost_le : G.alg3Cost ≤ 16 * G.size ^ 2 := by
  have hs := G.sum_degree_le
  have hm : Fintype.card G.E * (2 * Fintype.card G.V + 2 * ∑ v, G.degree v) ≤
      Fintype.card G.E * (2 * Fintype.card G.V + 4 * Fintype.card G.E) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 := G.alg2Cost_le
  have hV : Fintype.card G.V ≤ Fintype.card G.V * Fintype.card G.V := Nat.le_mul_self _
  have hE : Fintype.card G.E ≤ Fintype.card G.E * Fintype.card G.E := Nat.le_mul_self _
  unfold alg3Cost
  unfold size at *
  nlinarith [Nat.zero_le (Fintype.card G.V * Fintype.card G.E)]

theorem aux_eqvGen_map {α β : Type} (f : α → β) {r : α → α → Prop} {s : β → β → Prop}
    (h : ∀ a b, r a b → Relation.EqvGen s (f a) (f b)) {a b : α} (hab : Relation.EqvGen r a b) :
    Relation.EqvGen s (f a) (f b) := by
  induction hab with
  | rel a b hr => exact h a b hr
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

theorem aux_step_sub (H : FGraph P) (S : Set H.E) (e : H.E) : H.alg3Step S e ⊆ S := by
  unfold alg3Step
  split_ifs
  · exact Set.diff_subset
  · exact subset_rfl

theorem aux_foldl_sub (H : FGraph P) (L : List H.E) :
    ∀ S : Set H.E, L.foldl H.alg3Step S ⊆ S := by
  induction L with
  | nil => intro S; exact subset_rfl
  | cons a L ih => intro S; exact (ih _).trans (aux_step_sub H S a)

theorem aux_delTest_mono (H : FGraph P) {S S' : Set H.E} (hS : S ⊆ S') {e : H.E}
    (h : H.DelTest S e) : H.DelTest S' e := by
  refine aux_eqvGen_map id ?_ h
  rintro a b ⟨d, hd, hne, hfe, hs, ht⟩
  exact Relation.EqvGen.rel _ _ ⟨d, hS hd, hne, hfe, hs, ht⟩

theorem aux_deletable_delTest (H : FGraph P) (S : Set H.E) (e : {x // x ∈ S})
    (hd : (H.restrict S).Deletable e) : H.DelTest S e.1 := by
  have h : Quot.mk _ _ = Quot.mk _ _ := hd
  have h1 := Quot.eqvGen_exact h
  refine aux_eqvGen_map (fun x : {v : H.V // H.fv v ≤ H.fe e.1} => x.1) ?_ h1
  rintro a b ⟨d, hfe, hs, ht⟩
  exact Relation.EqvGen.rel _ _ ⟨d.1.1, d.1.2, fun h => d.2 (Subtype.ext h), hfe, hs, ht⟩

theorem aux_delTest_deletable (H : FGraph P) (S : Set H.E) (e : {x // x ∈ S})
    (h : H.DelTest S e.1) : (H.restrict S).Deletable e := by
  have key : ∀ a b, Relation.EqvGen
      (fun x y => ∃ d ∈ S, d ≠ e.1 ∧ H.fe d ≤ H.fe e.1 ∧ H.src d = x ∧ H.tgt d = y) a b →
      a = b ∨ ∃ (ha : H.fv a ≤ H.fe e.1) (hb : H.fv b ≤ H.fe e.1),
        ((H.restrict S).delete e).comp (H.fe e.1) a ha =
          ((H.restrict S).delete e).comp (H.fe e.1) b hb := by
    intro a b hab
    induction hab with
    | rel a b hr =>
      obtain ⟨d, hdS, hde, hfe, rfl, rfl⟩ := hr
      right
      refine ⟨(H.le_src d).trans hfe, (H.le_tgt d).trans hfe, ?_⟩
      exact Quot.sound ⟨⟨⟨d, hdS⟩, fun h => hde (congrArg Subtype.val h)⟩, hfe, rfl, rfl⟩
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with h | ⟨ha, hb, h⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨hb, ha, h.symm⟩
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with rfl | ⟨ha, hb, h1⟩
      · exact ih2
      · rcases ih2 with rfl | ⟨hb', hc, h2⟩
        · exact Or.inr ⟨ha, hb, h1⟩
        · exact Or.inr ⟨ha, hc, h1.trans h2⟩
  rcases key _ _ h with h' | ⟨ha, hb, h'⟩
  · exact congrArg (Quot.mk _) (Subtype.ext h')
  · exact h'

theorem aux_restrict_delete {k : Type} [Field k] (H : FGraph P) (S : Set H.E) (e : {x // x ∈ S}) :
    HomEquiv k ((H.restrict S).delete e) (H.restrict (S \ {e.1})) := by
  refine aux_transport1 _ _ (Equiv.refl _)
    ⟨fun d => ⟨d.1.1, d.1.2, fun h => d.2 (Subtype.ext h)⟩,
     fun x => ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val h)⟩, fun d => rfl, fun x => rfl⟩
    (fun v => rfl) (fun d => rfl) (fun d => rfl) (fun d => rfl)

theorem aux_step_iso {k : Type} [Field k] (H : FGraph P) (S : Set H.E) (e : H.E) :
    Nonempty ((H.restrict S).H0 k ≅ (H.restrict (H.alg3Step S e)).H0 k) := by
  unfold alg3Step
  by_cases hd : H.DelTest S e
  · rw [if_pos hd]
    by_cases he : e ∈ S
    · obtain ⟨⟨i1⟩, -⟩ := (H.restrict S).lemma3_7 k (aux_delTest_deletable H S ⟨e, he⟩ hd)
      obtain ⟨⟨i2⟩, -⟩ := aux_restrict_delete (k := k) H S ⟨e, he⟩
      exact ⟨i1 ≪≫ i2⟩
    · rw [Set.diff_singleton_eq_self he]
      exact ⟨Iso.refl _⟩
  · rw [if_neg hd]
    exact ⟨Iso.refl _⟩

theorem aux_foldl_iso {k : Type} [Field k] (H : FGraph P) (L : List H.E) :
    ∀ S : Set H.E, Nonempty ((H.restrict S).H0 k ≅ (H.restrict (L.foldl H.alg3Step S)).H0 k) := by
  induction L with
  | nil => intro S; exact ⟨Iso.refl _⟩
  | cons a L ih =>
    intro S
    obtain ⟨i1⟩ := aux_step_iso (k := k) H S a
    obtain ⟨i2⟩ := ih (H.alg3Step S a)
    exact ⟨i1 ≪≫ i2⟩

theorem aux_step_mem (H : FGraph P) (S : Set H.E) (e : H.E) (h : e ∈ H.alg3Step S e) :
    ¬ H.DelTest S e := by
  intro hd
  have h2 : H.alg3Step S e = S \ {e} := by
    unfold alg3Step
    exact if_pos hd
  rw [h2] at h
  exact h.2 (Set.mem_singleton e)

theorem aux_keep_edgeMin (H : FGraph P) (L : List H.E) (e : H.E) (heL : e ∈ L)
    (heK : e ∈ H.alg3Keep L) : ¬ (H.restrict (H.alg3Keep L)).Deletable ⟨e, heK⟩ := by
  intro hd
  have hT := aux_deletable_delTest H _ ⟨e, heK⟩ hd
  obtain ⟨L1, L2, rfl⟩ := List.append_of_mem heL
  have hK : H.alg3Keep (L1 ++ e :: L2) =
      L2.foldl H.alg3Step (H.alg3Step (L1.foldl H.alg3Step Set.univ) e) := by
    unfold alg3Keep
    rw [List.foldl_append, List.foldl_cons]
  have hsub2 : H.alg3Keep (L1 ++ e :: L2) ⊆ H.alg3Step (L1.foldl H.alg3Step Set.univ) e := by
    rw [hK]; exact aux_foldl_sub H L2 _
  have hsub1 := hsub2.trans (aux_step_sub H _ e)
  have heS2 := hsub2 heK
  have hnot : ¬ H.DelTest (L1.foldl H.alg3Step Set.univ) e :=
    aux_step_mem H _ e heS2
  exact hnot (aux_delTest_mono H hsub1 hT)

theorem aux_tree_exists {V : Type} (G0 : SimpleGraph V) :
    ∃ (rep : V → V) (d : V → ℕ),
      (∀ v w, G0.Adj v w → rep v = rep w) ∧
      ∀ v, rep v = v ∨ ∃ w, G0.Adj v w ∧ d w < d v := by
  classical
  have hrep : ∃ rep : V → V, (∀ v, G0.Reachable v (rep v)) ∧
      ∀ v w, G0.Reachable v w → rep v = rep w := by
    refine ⟨fun v => Quot.out (Quot.mk G0.Reachable v), ?_, ?_⟩
    · intro v
      have h := Quot.out_eq (Quot.mk G0.Reachable v)
      exact (SimpleGraph.ConnectedComponent.eq.mp h).symm
    · intro v w h
      have : Quot.mk G0.Reachable v = Quot.mk G0.Reachable w := Quot.sound h
      simp only [this]
  obtain ⟨rep, hr1, hr2⟩ := hrep
  refine ⟨rep, fun v => G0.dist v (rep v), fun v w h => hr2 v w h.reachable, ?_⟩
  intro v
  by_cases hv : rep v = v
  · exact Or.inl hv
  · right
    obtain ⟨p, hp⟩ := (hr1 v).exists_walk_length_eq_dist
    obtain ⟨w, h, q, rfl⟩ := p.exists_eq_cons_of_ne (fun h => hv h.symm)
    refine ⟨w, h, ?_⟩
    have hw : rep w = rep v := hr2 w v h.reachable.symm
    show G0.dist w (rep w) < G0.dist v (rep v)
    rw [hw, ← hp]
    have := SimpleGraph.dist_le q
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem aux_alg1_exists : ∃ C : G.CollapseForest, G.IsAlg1Run C := by
  classical
  let G0 : SimpleGraph G.V :=
    SimpleGraph.fromRel (fun v w => ∃ e, G.LocalCollapsible e ∧ G.src e = v ∧ G.tgt e = w)
  have hadj : ∀ e, G.LocalCollapsible e → ∀ w, (G.src e = w ∨ G.tgt e = w) →
      G0.Adj w (G.other e w) := by
    intro e he w hw
    rcases hw with h | h
    · subst h
      have : G.other e (G.src e) = G.tgt e := by unfold other; simp
      rw [this]
      exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨he.1, Or.inl ⟨e, he, rfl, rfl⟩⟩
    · subst h
      have : G.other e (G.tgt e) = G.src e := by unfold other; simp [he.1]
      rw [this]
      exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨he.1.symm, Or.inr ⟨e, he, rfl, rfl⟩⟩
  obtain ⟨rep, d, hrep, hd⟩ := aux_tree_exists G0
  have hedge : ∀ v, rep v ≠ v → ∃ e, G.LocalCollapsible e ∧ (G.src e = v ∨ G.tgt e = v) ∧
      d (G.other e v) < d v := by
    intro v hv
    rcases hd v with h | ⟨w, hadj', hlt⟩
    · exact absurd h hv
    · obtain ⟨hne, ⟨e, he, hs, ht⟩ | ⟨e, he, hs, ht⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).mp hadj'
      · refine ⟨e, he, Or.inl hs, ?_⟩
        have : G.other e v = w := by unfold other; rw [if_pos hs]; exact ht
        rw [this]; exact hlt
      · refine ⟨e, he, Or.inr ht, ?_⟩
        have : G.other e v = w := by
          unfold other; rw [if_neg (fun h => hne (h.symm.trans hs))]; exact hs
        rw [this]; exact hlt
  obtain ⟨up, hup, hnone⟩ : ∃ up : G.V → Option G.E,
      (∀ v e, up v = some e → rep v ≠ v ∧ G.LocalCollapsible e ∧ (G.src e = v ∨ G.tgt e = v) ∧
        d (G.other e v) < d v) ∧ (∀ v, up v = none → rep v = v) := by
    refine ⟨fun v => if h : rep v = v then none else some (Classical.choose (hedge v h)), ?_, ?_⟩
    · intro v e he
      have he' : (if h : rep v = v then none else some (Classical.choose (hedge v h))) = some e := he
      by_cases h : rep v = v
      · rw [dif_pos h] at he'
        exact absurd he' (by simp)
      · rw [dif_neg h] at he'
        have := Option.some.inj he'
        subst this
        exact ⟨h, Classical.choose_spec (hedge v h)⟩
    · intro v hv
      by_contra h
      have hv' : (if h : rep v = v then none else some (Classical.choose (hedge v h))) = none := hv
      rw [dif_neg h] at hv'
      exact absurd hv' (by simp)
  have hfe : ∀ v e, up v = some e → G.fe e = G.fv v := by
    intro v e he
    obtain ⟨-, ⟨-, h1, h2⟩, hinc, -⟩ := hup v e he
    rcases hinc with h | h
    · rw [h1, h]
    · rw [h2, h]
  have hfv : ∀ v e, up v = some e → G.fv (G.other e v) ≤ G.fv v := by
    intro v e he
    obtain ⟨-, ⟨-, h1, h2⟩, -, -⟩ := hup v e he
    rw [← hfe v e he]
    have : G.fv (G.other e v) = G.fe e := by
      unfold other
      split_ifs
      · exact h2.symm
      · exact h1.symm
    exact this.le
  let C : G.CollapseForest := ⟨up, d, fun v e he => (hup v e he).2.2.1,
    fun v e he => (hup v e he).2.1.1, hfe, hfv, fun v e he => (hup v e he).2.2.2⟩
  have hp : ∀ w, rep (C.parent w) = rep w := by
    intro w
    cases hu : C.up w with
    | none => rw [C.parent_of_none hu]
    | some e =>
      rw [C.parent_of_some hu]
      obtain ⟨-, he, hinc, -⟩ := hup w e hu
      exact (hrep w _ (hadj e he w hinc)).symm
  have hroot : ∀ v, C.root v = rep v := by
    intro v
    have h1 : ∀ n, rep (C.parent^[n] v) = rep v := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', hp, ih]
    have h2 := hnone _ (C.up_root v)
    exact h2.symm.trans (h1 (C.depth v))
  refine ⟨C, fun v e he => (hup v e he).2.1, fun e he => ?_⟩
  rw [hroot, hroot]
  exact hrep _ _ ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨he.1, Or.inl ⟨e, he, rfl, rfl⟩⟩)

theorem aux_alg2_exists (H : FGraph P) : ∃ C : H.CollapseForest, H.IsAlg2Run C := by
  classical
  have hlow : ∀ v, H.HasLowerNbr v → ∃ e, (H.src e = v ∨ H.tgt e = v) ∧ H.fe e = H.fv v ∧
      H.fv (H.other e v) < H.fv v := by
    rintro v ⟨e, h⟩
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · refine ⟨e, Or.inl h1, h2, ?_⟩
      have : H.other e v = H.tgt e := by unfold other; rw [if_pos h1]
      rw [this]; exact h3
    · refine ⟨e, Or.inr h1, h2, ?_⟩
      have hne : ¬ H.src e = v := fun h => by rw [h] at h3; exact lt_irrefl _ h3
      have : H.other e v = H.src e := by unfold other; rw [if_neg hne]
      rw [this]; exact h3
  obtain ⟨up, hup, hnone⟩ : ∃ up : H.V → Option H.E,
      (∀ v e, up v = some e → (H.src e = v ∨ H.tgt e = v) ∧ H.fe e = H.fv v ∧
        H.fv (H.other e v) < H.fv v) ∧ (∀ v, up v = none ↔ ¬ H.HasLowerNbr v) := by
    refine ⟨fun v => if h : H.HasLowerNbr v then some (Classical.choose (hlow v h)) else none,
      ?_, ?_⟩
    · intro v e he
      have he' : (if h : H.HasLowerNbr v then some (Classical.choose (hlow v h)) else none) =
          some e := he
      by_cases h : H.HasLowerNbr v
      · rw [dif_pos h] at he'
        have := Option.some.inj he'
        subst this
        exact Classical.choose_spec (hlow v h)
      · rw [dif_neg h] at he'
        exact absurd he' (by simp)
    · intro v
      show (if h : H.HasLowerNbr v then some (Classical.choose (hlow v h)) else none) = none ↔ _
      by_cases h : H.HasLowerNbr v
      · rw [dif_pos h]; simp [h]
      · rw [dif_neg h]; simp [h]
  have hne : ∀ v e, up v = some e → H.src e ≠ H.tgt e := by
    intro v e he heq
    obtain ⟨hinc, -, hlt⟩ := hup v e he
    have hs : H.src e = v := by
      rcases hinc with h | h
      · exact h
      · exact heq.trans h
    have : H.other e v = v := by
      unfold other; rw [if_pos hs]; exact heq.symm.trans hs
    rw [this] at hlt
    exact lt_irrefl _ hlt
  refine ⟨⟨up, fun v => (Finset.univ.filter (fun w => H.fv w < H.fv v)).card,
    fun v e he => (hup v e he).1, hne, fun v e he => (hup v e he).2.1,
    fun v e he => (hup v e he).2.2.le, ?_⟩, fun v e he => (hup v e he).2.2, hnone⟩
  intro v e he
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨H.other e v, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hup v e he).2.2
    · simp
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw.trans (hup v e he).2.2

theorem aux_alg2_min (H : FGraph P) (C : H.CollapseForest) (h2 : H.IsAlg2Run C)
    (hno : ∀ e, ¬ H.LocalCollapsible e) (e : H.E) (x y : H.V)
    (hinc : (H.src e = x ∧ H.tgt e = y) ∨ (H.tgt e = x ∧ H.src e = y))
    (hfe : H.fe e = H.fv (C.root x)) (hne : x ≠ y) : False := by
  have hr : H.fv (C.root x) ≤ H.fv x := C.fv_root_le x
  have hxe : H.fv x ≤ H.fe e := by
    rcases hinc with ⟨h, -⟩ | ⟨h, -⟩
    · rw [← h]; exact H.le_src e
    · rw [← h]; exact H.le_tgt e
  have hyf : H.fv y ≤ H.fe e := by
    rcases hinc with ⟨-, h⟩ | ⟨-, h⟩
    · rw [← h]; exact H.le_tgt e
    · rw [← h]; exact H.le_src e
  have hxx : H.fv x = H.fe e := le_antisymm hxe (hfe.le.trans hr)
  have hxroot : C.up x = none := by
    by_contra hn
    obtain ⟨e0, he0⟩ := Option.ne_none_iff_exists'.mp hn
    have hlt := h2.1 x e0 he0
    have hd := C.up_depth x e0 he0
    obtain ⟨m, hm⟩ : ∃ m, C.depth x = m + 1 := ⟨C.depth x - 1, by omega⟩
    have h3 : H.fv (C.root x) ≤ H.fv (C.parent x) := by
      show H.fv (C.parent^[C.depth x] x) ≤ _
      rw [hm, Function.iterate_succ_apply]
      exact C.fv_iter_le m _
    rw [C.parent_of_some he0] at h3
    have h4 := lt_of_le_of_lt h3 hlt
    rw [hxx, hfe] at h4
    exact lt_irrefl _ h4
  by_cases hlt : H.fv y < H.fv x
  · have hl : H.HasLowerNbr x := by
      rcases hinc with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
      · exact ⟨e, Or.inl ⟨h1, hxx.symm, by rw [h2']; exact hlt⟩⟩
      · exact ⟨e, Or.inr ⟨h1, hxx.symm, by rw [h2']; exact hlt⟩⟩
    exact (h2.2 x).1 hxroot hl
  · have hyx : H.fv y = H.fv x := eq_of_le_of_not_lt (hyf.trans hxx.ge) hlt
    apply hno e
    rcases hinc with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
    · refine ⟨?_, ?_, ?_⟩
      · rw [h1, h2']; exact hne
      · rw [h1]; exact hxx.symm
      · rw [h2']; exact hxx.symm.trans hyx.symm
    · refine ⟨?_, ?_, ?_⟩
      · rw [h1, h2']; exact hne.symm
      · rw [h2']; exact hxx.symm.trans hyx.symm
      · rw [h1]; exact hxx.symm

variable (k : Type) [Field k]

/-- Lemma 4.4 (p. 15). Algorithm 1 has a run, every run outputs a filtered graph
homology-equivalent to `(G, f)` and without local collapsible edges, and it takes time
`O(|G|)`. Results used: `lemma4_3_contract`, Lemma 3.5(1). -/
theorem lemma4_4 :
    (∃ C, G.IsAlg1Run C) ∧
      (∀ C, G.IsAlg1Run C → HomEquiv k G C.contract ∧ ∀ e, ¬ C.contract.LocalCollapsible e) ∧
      G.alg1Cost ≤ 4 * G.size := by
  refine ⟨aux_alg1_exists G, ?_, G.alg1Cost_le⟩
  intro C hC
  refine ⟨C.lemma4_3_contract k, ?_⟩
  intro e hle
  obtain ⟨hne, hf1, hf2⟩ := hle
  have h1 : G.fe e.1 = G.fv (C.root (G.src e.1)) := hf1
  have h2 : G.fe e.1 = G.fv (C.root (G.tgt e.1)) := hf2
  have a1 : G.fv (G.src e.1) = G.fe e.1 :=
    le_antisymm (G.le_src _) (h1.le.trans (C.fv_root_le _))
  have a2 : G.fv (G.tgt e.1) = G.fe e.1 :=
    le_antisymm (G.le_tgt _) (h2.le.trans (C.fv_root_le _))
  have loc : G.LocalCollapsible e.1 := by
    refine ⟨?_, a1.symm, a2.symm⟩
    intro h
    apply hne
    apply Subtype.ext
    show C.root (G.src e.1) = C.root (G.tgt e.1)
    rw [h]
  exact hne (Subtype.ext (hC.2 e.1 loc))

/-- Proposition 4.5 (p. 15). Algorithm 2 has a run, every run outputs a vertex-minimal filtered
graph `(G', f)` homology-equivalent to `(G, f)` and `β₀ H₀(G, f) = Σ_{v ∈ V'} δ_{f(v)}`, and it
takes time `O(|G|)`. Results used: Lemma 4.4, `lemma4_3_contract`, Lemma 3.5(1),
Theorem 3.8(1). -/
theorem prop4_5 :
    (∀ C₁ : G.CollapseForest, ∃ C₂, C₁.contract.IsAlg2Run C₂) ∧
      (∀ (C₁ : G.CollapseForest) (_ : G.IsAlg1Run C₁) (C₂ : C₁.contract.CollapseForest)
          (_ : C₁.contract.IsAlg2Run C₂),
        C₂.contract.VertexMinimal ∧ HomEquiv k G C₂.contract ∧
          betti (G.H0 k) 0 = fun r => ∑ v, delta (C₂.contract.fv v) r) ∧
      G.alg2Cost ≤ 10 * G.size := by
  refine ⟨fun C₁ => aux_alg2_exists C₁.contract, ?_, G.alg2Cost_le⟩
  intro C₁ h₁ C₂ h₂
  have hno : ∀ e, ¬ C₁.contract.LocalCollapsible e := ((G.lemma4_4 k).2.1 C₁ h₁).2
  have hHE : HomEquiv k G C₂.contract :=
    aux_homEquiv_trans (C₁.lemma4_3_contract k) (C₂.lemma4_3_contract k)
  have hvm : C₂.contract.VertexMinimal := by
    intro e' hc
    obtain ⟨hne, hcase⟩ := hc
    have hne' : C₁.contract.src e'.1 ≠ C₁.contract.tgt e'.1 := by
      intro h
      apply hne
      apply Subtype.ext
      show C₂.root (C₁.contract.src e'.1) = C₂.root (C₁.contract.tgt e'.1)
      rw [h]
    rcases hcase with hf | hf
    · exact aux_alg2_min C₁.contract C₂ h₂ hno e'.1 _ _ (Or.inl ⟨rfl, rfl⟩) hf hne'
    · exact aux_alg2_min C₁.contract C₂ h₂ hno e'.1 _ _ (Or.inr ⟨rfl, rfl⟩) hf hne'.symm
  refine ⟨hvm, hHE, ?_⟩
  have h8 := (FGraph.theorem3_8_1 k _ hvm).2
  exact (betti_congr hHE.1.some 0).trans h8

/-- Proposition 4.6 (p. 15). For any order `L` of the edges, Algorithm 3 outputs a minimal
filtered graph `(G'', f)` with `H₀(G'', f) ≅ H₀(G, f)` whose presentation `∂₁^{(G'',f)}`
(Lemma 3.1) is a minimal presentation, in time `O(|G|²)`. Results used: Proposition 4.5,
Lemma 3.5(2), Lemma 3.7, Theorem 3.8. -/
theorem prop4_6 (C₁ : G.CollapseForest) (h₁ : G.IsAlg1Run C₁)
    (C₂ : C₁.contract.CollapseForest) (h₂ : C₁.contract.IsAlg2Run C₂)
    (L : List C₂.contract.E) (hL : L.Nodup) (hL' : ∀ e, e ∈ L) :
    (C₂.contract.restrict (C₂.contract.alg3Keep L)).IsMinimal ∧
      Nonempty (G.H0 k ≅ (C₂.contract.restrict (C₂.contract.alg3Keep L)).H0 k) ∧
      ((C₂.contract.restrict (C₂.contract.alg3Keep L)).presentation k).IsMinRes 1 ∧
      G.alg3Cost ≤ 16 * G.size ^ 2 := by
  obtain ⟨hvm, hHE, -⟩ := (G.prop4_5 k).2.1 C₁ h₁ C₂ h₂
  have hmin : (C₂.contract.restrict (C₂.contract.alg3Keep L)).IsMinimal :=
    ⟨fun e hc => hvm e.1 hc, fun e hd => aux_keep_edgeMin C₂.contract L e.1 (hL' _) e.2 hd⟩
  have hiso0 : HomEquiv k C₂.contract (C₂.contract.restrict Set.univ) :=
    aux_transport1 _ _ (Equiv.refl _)
      ⟨fun x => ⟨x, Set.mem_univ _⟩, fun y => y.1, fun _ => rfl, fun _ => rfl⟩
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨i3⟩ := aux_foldl_iso (k := k) C₂.contract L Set.univ
  exact ⟨hmin, ⟨hHE.1.some ≪≫ hiso0.1.some ≪≫ i3⟩, (FGraph.theorem3_8_2 k _ hmin).1,
    G.alg3Cost_le⟩

/-- Theorem A (p. 15). Algorithm 2 computes `β₀ H₀(G, f)` in time `O(|G|)`, and Algorithm 3
computes a minimal presentation of `H₀(G, f)`, hence `β₀` and `β₁`, in time `O(|G|²)`.
Results used: Propositions 4.5 and 4.6, Lemma 2.14. -/
theorem theoremA (C₁ : G.CollapseForest) (h₁ : G.IsAlg1Run C₁)
    (C₂ : C₁.contract.CollapseForest) (h₂ : C₁.contract.IsAlg2Run C₂)
    (L : List C₂.contract.E) (hL : L.Nodup) (hL' : ∀ e, e ∈ L) :
    betti (G.H0 k) 0 = (fun r => ∑ v, delta (C₂.contract.fv v) r) ∧ G.alg2Cost ≤ 10 * G.size ∧
      betti (G.H0 k) 1 = (fun r => ∑ e : (C₂.contract.restrict (C₂.contract.alg3Keep L)).E,
        delta ((C₂.contract.restrict (C₂.contract.alg3Keep L)).fe e) r) ∧
      G.alg3Cost ≤ 16 * G.size ^ 2 := by
  obtain ⟨hmin, hiso, -, hc3⟩ := G.prop4_6 k C₁ h₁ C₂ h₂ L hL hL'
  obtain ⟨-, -, hb0⟩ := (G.prop4_5 k).2.1 C₁ h₁ C₂ h₂
  have hc2 := (G.prop4_5 k).2.2
  have h8 := FGraph.theorem3_8_2 k _ hmin
  exact ⟨hb0, hc2, (betti_congr hiso.some 1).trans h8.2, hc3⟩

end Contraction

end FGraph

end P2410_22242

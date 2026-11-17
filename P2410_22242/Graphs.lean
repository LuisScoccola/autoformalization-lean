import P2410_22242.Modules

/-!
# 2410.22242, Sections 2–3 and Lemma A.2: filtered graphs, their homology, collapses, deletions

Source: Y. Luo, D. Morozov, L. Scoccola, *Computing Betti tables and minimal presentations of
zero-dimensional persistent homology*, arXiv:2410.22242v3, pages 4–8 and 25.

`H₀` and `H₁` of a filtered graph are the cokernel and the kernel of the morphism `∂₁` of
Lemma 3.1. Lemma 3.1 identifies them grade by grade with the cokernel and the kernel of the
boundary map of the sublevel graph, which is the definition in Section 2.
-/

open CategoryTheory

noncomputable section

namespace P2410_22242

variable {P : Type} [PartialOrder P]

/-- Section 2 (p. 4). A finite `P`-filtered graph `(V, E, ∂, f)`: `∂ e = (src e, tgt e)`, and
`f(e₀), f(e₁) ≤ f(e)`. -/
structure FGraph (P : Type) [PartialOrder P] where
  V : Type
  E : Type
  [instFintypeV : Fintype V]
  [instFintypeE : Fintype E]
  [instDecEqV : DecidableEq V]
  [instDecEqE : DecidableEq E]
  src : E → V
  tgt : E → V
  fv : V → P
  fe : E → P
  le_src : ∀ e, fv (src e) ≤ fe e
  le_tgt : ∀ e, fv (tgt e) ≤ fe e

attribute [instance] FGraph.instFintypeV FGraph.instFintypeE FGraph.instDecEqV
  FGraph.instDecEqE

namespace FGraph

variable (G : FGraph P)

section Homology

variable (k : Type) [Field k]

/-- Lemma 3.1 (p. 7). The module `⊕_{v ∈ V} P_{f(v)} · {v}`. -/
abbrev C0 : PMod P k := free k G.V G.fv

/-- Lemma 3.1 (p. 7). The module `⊕_{e ∈ E} P_{f(e)} · {e}`. -/
abbrev C1 : PMod P k := free k G.E G.fe

/-- Equation (1) (p. 5). The boundary `e ↦ e₁ − e₀` as a vector in `⟨V⟩`. -/
def bdry (e : G.E) : G.V →₀ k := Finsupp.single (G.tgt e) 1 - Finsupp.single (G.src e) 1

/-- Obligation of `del1`: the boundary of `e` involves only vertices of grade `≤ f(e)`. -/
theorem bdry_grade (e : G.E) (v : G.V) (hv : G.bdry k e v ≠ 0) : G.fv v ≤ G.fe e := by
  by_cases h1 : v = G.tgt e
  · subst h1
    exact G.le_tgt e
  by_cases h2 : v = G.src e
  · subst h2
    exact G.le_src e
  exfalso
  apply hv
  simp [bdry, Finsupp.single_apply, Ne.symm h1, Ne.symm h2]

/-- Lemma 3.1 (p. 7). The morphism `∂₁^{(G,f)} : ⊕ P_{f(e)} · {e} → ⊕ P_{f(v)} · {v}`,
`{e} ↦ {e₁} − {e₀}`. -/
def del1 : G.C1 k ⟶ G.C0 k := freeMap G.fv G.fe (G.bdry k) (G.bdry_grade k)

/-- The kernel of `∂₁^{(G,f)}` at each grade. -/
def kerDel1 (r : P) : Submodule k ((G.C1 k).obj r) := LinearMap.ker ((G.del1 k).app r).hom

/-- Section 2 (p. 5). `H₀(G, f)`, as the cokernel of `∂₁` (Lemma 3.1). -/
def H0 : PMod P k := Limits.cokernel (G.del1 k)

/-- Section 2 (p. 5). `H₁(G, f)`, as the kernel of `∂₁` (Lemma 3.1). -/
def H1 : PMod P k := Limits.kernel (G.del1 k)

/-- Lemma 3.1 (p. 7). At each grade `r`, `H₀(G, f)(r)` is the cokernel and `H₁(G, f)(r)` is the
kernel of the boundary map `⟨E_r⟩ → ⟨V_r⟩` of the sublevel graph `(G, f)_r`. The value of
`∂₁` at `r` is that boundary map. -/
theorem lemma3_1 (r : P) :
    (∃ e : (G.H0 k).obj r ≅
        ModuleCat.of k ((G.C0 k).obj r ⧸ LinearMap.range ((G.del1 k).app r).hom),
      (Limits.cokernel.π (G.del1 k)).app r ≫ e.hom =
        ModuleCat.ofHom (LinearMap.range ((G.del1 k).app r).hom).mkQ) ∧
    (∃ e : (G.H1 k).obj r ≅ ModuleCat.of k (LinearMap.ker ((G.del1 k).app r).hom),
      (Limits.kernel.ι (G.del1 k)).app r =
        e.hom ≫ ModuleCat.ofHom (LinearMap.ker ((G.del1 k).app r).hom).subtype) := by
  let E : PMod P k ⥤ ModuleCat.{0} k := (evaluation P (ModuleCat.{0} k)).obj r
  constructor
  · let i1 : (G.H0 k).obj r ≅ Limits.cokernel ((G.del1 k).app r) :=
      Limits.PreservesCokernel.iso E (G.del1 k)
    refine ⟨i1 ≪≫ ModuleCat.cokernelIsoRangeQuotient ((G.del1 k).app r), ?_⟩
    have h1 : (Limits.cokernel.π (G.del1 k)).app r ≫ i1.hom =
        Limits.cokernel.π ((G.del1 k).app r) :=
      Limits.PreservesCokernel.π_iso_hom E (G.del1 k)
    have h2 := ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom ((G.del1 k).app r)
    rw [Iso.trans_hom]
    exact (Category.assoc ((Limits.cokernel.π (G.del1 k)).app r) i1.hom _).symm.trans
      ((congrArg (· ≫ (ModuleCat.cokernelIsoRangeQuotient ((G.del1 k).app r)).hom) h1).trans h2)
  · let i1 : (G.H1 k).obj r ≅ Limits.kernel ((G.del1 k).app r) :=
      Limits.PreservesKernel.iso E (G.del1 k)
    refine ⟨i1 ≪≫ ModuleCat.kernelIsoKer ((G.del1 k).app r), ?_⟩
    have h1 : i1.inv ≫ (Limits.kernel.ι (G.del1 k)).app r =
        Limits.kernel.ι ((G.del1 k).app r) :=
      Limits.PreservesKernel.iso_inv_ι E (G.del1 k)
    have h2 := ModuleCat.kernelIsoKer_hom_ker_subtype ((G.del1 k).app r)
    rw [Iso.trans_hom, Category.assoc, h2, ← h1]
    exact (Iso.hom_inv_id_assoc i1 _).symm

end Homology

section Components

/-- Section 2 (p. 5). Two vertices of the sublevel graph `(G, f)_r` joined by an edge of
grade `≤ r`. -/
def AdjAt (r : P) (x y : {v : G.V // G.fv v ≤ r}) : Prop :=
  ∃ e, G.fe e ≤ r ∧ G.src e = x.1 ∧ G.tgt e = y.1

/-- Section 2 (p. 5). The set `π₀((G, f)_r)` of connected components of the sublevel graph. -/
def pi0 (r : P) : Type := Quot (G.AdjAt r)

/-- Section 2 (p. 5). The component `[v] ∈ π₀((G, f)_r)` of a vertex `v` with `f(v) ≤ r`. -/
def comp (r : P) (v : G.V) (hv : G.fv v ≤ r) : G.pi0 r := Quot.mk _ ⟨v, hv⟩

variable (k : Type) [Field k]

/-- Section 2 (p. 5). The class `[v] ∈ H₀(G, f)(r)` of a vertex `v` with `f(v) ≤ r`. -/
def vertexClass (r : P) (v : G.V) (hv : G.fv v ≤ r) : (G.H0 k).obj r :=
  ((Limits.cokernel.π (G.del1 k)).app r).hom
    (((G.C0 k).map (homOfLE hv)).hom (gen (k := k) G.V G.fv v))

theorem free_induction {I : Type} (g : I → P) (r : P)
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

theorem free_ext {I : Type} (g : I → P) (r : P) {M : Type} [AddCommGroup M] [Module k M]
    (f f' : ↑((free k I g).obj r) →ₗ[k] M)
    (h : ∀ i (hi : g i ≤ r), f (((free k I g).map (homOfLE hi)).hom (gen I g i)) =
      f' (((free k I g).map (homOfLE hi)).hom (gen I g i))) : f = f' := by
  refine LinearMap.ext fun x => ?_
  refine free_induction k g r (fun x => f x = f' x) ?_ ?_ ?_ h x
  · simp
  · intro x y hx hy
    beta_reduce at hx hy ⊢
    rw [map_add, map_add, hx, hy]
  · intro a x hx
    beta_reduce at hx ⊢
    rw [map_smul, map_smul, hx]

theorem del1_gen {r : P} (c : G.E) (hc : G.fe c ≤ r) :
    ((G.del1 k).app r).hom (((G.C1 k).map (homOfLE hc)).hom (gen G.E G.fe c)) =
      ((G.C0 k).map (homOfLE ((G.le_tgt c).trans hc))).hom (gen G.V G.fv (G.tgt c)) -
      ((G.C0 k).map (homOfLE ((G.le_src c).trans hc))).hom (gen G.V G.fv (G.src c)) := by
  have nat := congrArg (fun t => t.hom (gen G.E G.fe c)) ((G.del1 k).naturality (homOfLE hc))
  have h1 : ((G.del1 k).app (G.fe c)).hom (gen G.E G.fe c) =
      (⟨G.bdry k c, freeMap_mem G.fv G.fe (G.bdry k) (G.bdry_grade k) c⟩ : (G.C0 k).obj (G.fe c)) :=
    freeDesc_gen _ _ _ c
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at nat
  refine nat.trans ?_
  rw [h1]
  apply Subtype.ext
  exact rfl

theorem comp_edge' (H : FGraph P) (c : H.E) {r : P} (hc : H.fe c ≤ r) :
    H.comp r (H.src c) ((H.le_src c).trans hc) = H.comp r (H.tgt c) ((H.le_tgt c).trans hc) :=
  Quot.sound ⟨c, hc, rfl, rfl⟩

/-- Lemma 2.1 (p. 5). The linear map `⟨π₀((G, f)_r)⟩ → H₀(G, f)(r)`, `[v] ↦ [v]`, is well
defined and an isomorphism. -/
theorem lemma2_1 (r : P) :
    ∃ φ : (G.pi0 r →₀ k) ≃ₗ[k] (G.H0 k).obj r,
      ∀ v hv, φ (Finsupp.single (G.comp r v hv) 1) = G.vertexClass k r v hv := by
  classical
  obtain ⟨e, he⟩ := (G.lemma3_1 k r).1
  have heT : ∀ z, e.hom (((Limits.cokernel.π (G.del1 k)).app r).hom z) =
      (LinearMap.range ((G.del1 k).app r).hom).mkQ z := fun z =>
    congrArg (fun t => ModuleCat.Hom.hom t z) he
  have hTD : ∀ z, ((Limits.cokernel.π (G.del1 k)).app r).hom (((G.del1 k).app r).hom z) = 0 := by
    intro z
    apply e.toLinearEquiv.injective
    show e.hom (((Limits.cokernel.π (G.del1 k)).app r).hom (((G.del1 k).app r).hom z)) = e.hom 0
    rw [heT, map_zero]
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨z, rfl⟩
  have hsurj : ∀ h, ∃ z, ((Limits.cokernel.π (G.del1 k)).app r).hom z = h := by
    intro h
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective (LinearMap.range ((G.del1 k).app r).hom)
      (e.hom h)
    refine ⟨z, e.toLinearEquiv.injective ?_⟩
    show e.hom _ = e.hom h
    rw [heT]; exact hz
  let f : G.pi0 r → (G.H0 k).obj r := Quot.lift (fun x => G.vertexClass k r x.1 x.2) (by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc, hsa, hta⟩
    have hsa' : G.src c = a := hsa
    have hta' : G.tgt c = b := hta
    subst hsa' hta'
    have h1 := G.del1_gen k c hc
    have h2 := hTD (((G.C1 k).map (homOfLE hc)).hom (gen G.E G.fe c))
    rw [h1, map_sub, sub_eq_zero] at h2
    exact h2.symm)
  let F : (G.pi0 r →₀ k) →ₗ[k] (G.H0 k).obj r := Finsupp.linearCombination k f
  have hF : ∀ c, F (Finsupp.single c 1) = f c := by
    intro c
    show Finsupp.linearCombination k f (Finsupp.single c 1) = f c
    rw [Finsupp.linearCombination_single, one_smul]
  let g : G.V → (G.pi0 r →₀ k) :=
    fun v => if h : G.fv v ≤ r then Finsupp.single (G.comp r v h) 1 else 0
  let L : (G.C0 k).obj r →ₗ[k] (G.pi0 r →₀ k) :=
    (Finsupp.linearCombination k g).comp (Finsupp.supported k k {i | G.fv i ≤ r}).subtype
  have hL : ∀ v hv, L (((G.C0 k).map (homOfLE hv)).hom (gen (k := k) G.V G.fv v)) =
      Finsupp.single (G.comp r v hv) 1 := by
    intro v hv
    show Finsupp.linearCombination k g (Finsupp.single v 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
    simp [g, hv]
  have hLD : L ∘ₗ ((G.del1 k).app r).hom = 0 := by
    refine free_ext k G.fe r _ _ ?_
    intro c hc
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [G.del1_gen k c hc, map_sub, hL, hL, sub_eq_zero, comp_edge' G c hc]
  let Q := (LinearMap.range ((G.del1 k).app r).hom).liftQ L (LinearMap.range_le_ker_iff.2 hLD)
  let G' : (G.H0 k).obj r →ₗ[k] (G.pi0 r →₀ k) := Q.comp e.hom.hom
  have hGT : ∀ z, G' (((Limits.cokernel.π (G.del1 k)).app r).hom z) = L z := by
    intro z
    show Q (e.hom (((Limits.cokernel.π (G.del1 k)).app r).hom z)) = _
    rw [heT]
    exact Submodule.liftQ_apply _ _ _
  have hGF : G' ∘ₗ F = LinearMap.id := by
    refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply]
    induction c using Quot.ind with
    | _ x =>
      have h1 := (hGT _).trans (hL x.1 x.2)
      have h2 : F (Finsupp.single (G.comp r x.1 x.2) 1) = G.vertexClass k r x.1 x.2 := hF _
      show G' (F (Finsupp.single (G.comp r x.1 x.2) 1)) = Finsupp.single (G.comp r x.1 x.2) 1
      rw [h2]; exact h1
  have hTFL : ((Limits.cokernel.π (G.del1 k)).app r).hom = F ∘ₗ L := by
    refine free_ext k G.fv r _ _ ?_
    intro v hv
    show ((Limits.cokernel.π (G.del1 k)).app r).hom (((G.C0 k).map (homOfLE hv)).hom (gen (k := k) G.V G.fv v)) = F (L (((G.C0 k).map (homOfLE hv)).hom (gen (k := k) G.V G.fv v)))
    rw [hL, hF]
    rfl
  have hbij : Function.Bijective F := by
    constructor
    · intro x y hxy
      have := congrArg G' hxy
      simpa [← LinearMap.comp_apply, hGF] using this
    · intro h
      obtain ⟨z, hz⟩ := hsurj h
      refine ⟨L z, ?_⟩
      rw [← hz, hTFL]
      rfl
  refine ⟨LinearEquiv.ofBijective F hbij, ?_⟩
  intro v hv
  show F _ = _
  rw [hF]
  rfl

/-- Lemma 2.1 (p. 5), naturality. The classes `[v]` are compatible with the structure maps,
so the isomorphisms of `lemma2_1` form an isomorphism of persistence modules
`⟨π₀(G, f)⟩ ≅ H₀(G, f)`. -/
theorem lemma2_1_natural {r s : P} (h : r ≤ s) (v : G.V) (hv : G.fv v ≤ r) :
    ((G.H0 k).map (homOfLE h)).hom (G.vertexClass k r v hv) =
      G.vertexClass k s v (hv.trans h) := by
  unfold FGraph.vertexClass
  have h2 := congrArg (fun t => t.hom (((G.C0 k).map (homOfLE hv)).hom (gen (k := k) G.V G.fv v)))
    ((Limits.cokernel.π (G.del1 k)).naturality (homOfLE h))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h2
  have e : (G.C0 k).map (homOfLE (hv.trans h)) = (G.C0 k).map (homOfLE hv) ≫ (G.C0 k).map (homOfLE h) := by
    rw [← Functor.map_comp]; rfl
  rw [e, ModuleCat.hom_comp, LinearMap.comp_apply]
  exact h2.symm

end Components

section Operations

theorem eqv_lift {α β : Type} {r : α → α → Prop} (f : α → β) (hf : ∀ a b, r a b → f a = f b)
    {a b : α} (h : Quot.mk r a = Quot.mk r b) : f a = f b := by
  have := Quot.eqvGen_exact h
  clear h
  induction this with
  | rel x y hxy => exact hf x y hxy
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem comp_congr (H : FGraph P) {r : P} {u w : H.V} (hu : H.fv u ≤ r) (hw : H.fv w ≤ r)
    (h : u = w) : H.comp r u hu = H.comp r w hw := by
  subst h
  rfl

theorem comp_edge (H : FGraph P) (c : H.E) {r : P} (hc : H.fe c ≤ r) :
    H.comp r (H.src c) ((H.le_src c).trans hc) = H.comp r (H.tgt c) ((H.le_tgt c).trans hc) :=
  Quot.sound ⟨c, hc, rfl, rfl⟩

theorem comp_mono (H : FGraph P) {s r : P} (hsr : s ≤ r) {u w : H.V} (hu : H.fv u ≤ s)
    (hw : H.fv w ≤ s) (h : H.comp s u hu = H.comp s w hw) :
    H.comp r u (hu.trans hsr) = H.comp r w (hw.trans hsr) := by
  refine eqv_lift (r := H.AdjAt s) (f := fun z => H.comp r z.1 (z.2.trans hsr)) ?_ h
  rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc, hsa, hta⟩
  have h3 := comp_edge H c (hc.trans hsr)
  have hs : H.src c = a := hsa
  have ht : H.tgt c = b := hta
  subst hs ht
  exact h3

/-- Construction 3.4 (p. 8). The simple deletion `G \ e := (V, E \ {e}, ∂)`. -/
def delete (e : G.E) : FGraph P where
  V := G.V
  E := {d // d ≠ e}
  src d := G.src d.1
  tgt d := G.tgt d.1
  fv := G.fv
  fe d := G.fe d.1
  le_src d := G.le_src d.1
  le_tgt d := G.le_tgt d.1

/-- An edge `d ≠ e` of `G`, as an edge of `G \ e`. -/
def deleteEdge (e d : G.E) (hd : d ≠ e) : (G.delete e).E := Subtype.mk d hd

/-- Definition 3.2 (p. 7). `e` is collapsible: `e₀ ≠ e₁` and `f(e) = f(eᵢ)` for some `i`. -/
def Collapsible (e : G.E) : Prop :=
  G.src e ≠ G.tgt e ∧ (G.fe e = G.fv (G.src e) ∨ G.fe e = G.fv (G.tgt e))

/-- Definition 3.2 (p. 8). `e` is deletable: `[e₀] = [e₁] ∈ π₀(V, E \ {e}, ∂, f)(f(e))`. -/
def Deletable (e : G.E) : Prop :=
  (G.delete e).comp (G.fe e) (G.src e) (G.le_src e) =
    (G.delete e).comp (G.fe e) (G.tgt e) (G.le_tgt e)

/-- Definition 3.2 (p. 8). No edge is collapsible. -/
def VertexMinimal : Prop := ∀ e, ¬ G.Collapsible e

/-- Definition 3.2 (p. 8). No edge is deletable. -/
def EdgeMinimal : Prop := ∀ e, ¬ G.Deletable e

/-- Definition 3.2 (p. 8). Vertex-minimal and edge-minimal. -/
def IsMinimal : Prop := G.VertexMinimal ∧ G.EdgeMinimal

open scoped Classical in
/-- Construction 3.4 (p. 8). The endpoint `eᵢ` that the collapse of `e` removes: `e₀` if
`f(e) = f(e₀)`, else `e₁`. -/
def removed (e : G.E) : G.V := if G.fe e = G.fv (G.src e) then G.src e else G.tgt e

open scoped Classical in
/-- Construction 3.4 (p. 8). The other endpoint `e_{1−i}`. -/
def kept (e : G.E) : G.V := if G.fe e = G.fv (G.src e) then G.tgt e else G.src e

/-- Obligation of `collapseVert`: the endpoints of a collapsible edge differ. -/
theorem kept_ne_removed {e : G.E} (he : G.Collapsible e) : G.kept e ≠ G.removed e := by
  unfold kept removed
  split_ifs with h
  · exact he.1.symm
  · exact he.1

theorem fv_removed {e : G.E} (he : G.Collapsible e) : G.fv (G.removed e) = G.fe e := by
  unfold removed
  split_ifs with h
  · exact h.symm
  · rcases he.2 with h' | h'
    · exact absurd h' h
    · exact h'.symm

theorem fv_kept_le (e : G.E) : G.fv (G.kept e) ≤ G.fe e := by
  unfold kept
  split_ifs
  · exact G.le_tgt e
  · exact G.le_src e

theorem kept_removed_cases (e : G.E) :
    (G.kept e = G.tgt e ∧ G.removed e = G.src e) ∨ (G.kept e = G.src e ∧ G.removed e = G.tgt e) := by
  unfold kept removed
  split_ifs
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- Construction 3.4 (p. 8). The map `φ : V → V \ {eᵢ}`, `eᵢ ↦ e_{1−i}`. -/
def collapseVert {e : G.E} (he : G.Collapsible e) (v : G.V) : {v // v ≠ G.removed e} :=
  if h : v = G.removed e then ⟨G.kept e, G.kept_ne_removed he⟩ else ⟨v, h⟩

theorem collapseVert_removed {e : G.E} (he : G.Collapsible e) :
    (G.collapseVert he (G.removed e)).1 = G.kept e := by
  unfold collapseVert
  rw [dif_pos rfl]

theorem collapseVert_of_ne {e : G.E} (he : G.Collapsible e) {v : G.V} (h : v ≠ G.removed e) :
    (G.collapseVert he v).1 = v := by
  unfold collapseVert
  rw [dif_neg h]

theorem fv_collapseVert_le {e : G.E} (he : G.Collapsible e) (v : G.V) :
    G.fv (G.collapseVert he v).1 ≤ G.fv v := by
  by_cases h : v = G.removed e
  · subst h
    rw [G.collapseVert_removed he, G.fv_removed he]
    exact G.fv_kept_le e
  · rw [G.collapseVert_of_ne he h]

/-- Obligation of `collapse`: `φ` does not raise grades above an edge grade. -/
theorem collapseVert_le {e : G.E} (he : G.Collapsible e) (d : G.E) (v : G.V)
    (hv : G.fv v ≤ G.fe d) : G.fv (G.collapseVert he v).1 ≤ G.fe d :=
  (G.fv_collapseVert_le he v).trans hv

/-- Construction 3.4 (p. 8). The simple collapse
`G ↓ e := (V \ {eᵢ}, E \ {e}, (φ × φ) ∘ ∂)`. -/
def collapse {e : G.E} (he : G.Collapsible e) : FGraph P where
  V := {v // v ≠ G.removed e}
  E := {d // d ≠ e}
  src d := G.collapseVert he (G.src d.1)
  tgt d := G.collapseVert he (G.tgt d.1)
  fv v := G.fv v.1
  fe d := G.fe d.1
  le_src d := G.collapseVert_le he d.1 _ (G.le_src d.1)
  le_tgt d := G.collapseVert_le he d.1 _ (G.le_tgt d.1)

/-- An edge `d ≠ e` of `G`, as an edge of `G ↓ e`. -/
def collapseEdge {e : G.E} (he : G.Collapsible e) (d : G.E) (hd : d ≠ e) :
    (G.collapse he).E :=
  Subtype.mk d hd

theorem collapse_conn {e : G.E} (he : G.Collapsible e) (d : G.E) (hde : d ≠ e) (r : P)
    (v : G.V) (hv : G.fv v ≤ r) :
    (G.delete d).comp r v hv =
      (G.delete d).comp r (G.collapseVert he v).1 ((G.fv_collapseVert_le he v).trans hv) := by
  by_cases hvr : v = G.removed e
  · subst hvr
    have hed : e ≠ d := fun h => hde h.symm
    have hfe : G.fe e ≤ r := by rw [← G.fv_removed he]; exact hv
    have hconn : (G.delete d).comp r (G.src e) ((G.le_src e).trans hfe) =
        (G.delete d).comp r (G.tgt e) ((G.le_tgt e).trans hfe) :=
      comp_edge (G.delete d) ⟨e, hed⟩ hfe
    obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := G.kept_removed_cases e
    · refine (comp_congr (G.delete d) _ _ h2).trans (hconn.trans (comp_congr (G.delete d) _ _ ?_))
      rw [G.collapseVert_removed he, h1]
    · refine (comp_congr (G.delete d) _ _ h2).trans (hconn.symm.trans (comp_congr (G.delete d) _ _ ?_))
      rw [G.collapseVert_removed he, h1]
  · exact comp_congr (G.delete d) _ _ (G.collapseVert_of_ne he hvr).symm

theorem collapse_delete_conn {e : G.E} (he : G.Collapsible e) (d : G.E) (hd : d ≠ e) (r : P)
    (x y : (G.collapse he).V) (hx : G.fv x.1 ≤ r) (hy : G.fv y.1 ≤ r)
    (h : ((G.collapse he).delete (G.collapseEdge he d hd)).comp r x hx =
      ((G.collapse he).delete (G.collapseEdge he d hd)).comp r y hy) :
    (G.delete d).comp r x.1 hx = (G.delete d).comp r y.1 hy := by
  refine eqv_lift (r := ((G.collapse he).delete (G.collapseEdge he d hd)).AdjAt r)
    (f := fun z => (G.delete d).comp r z.1.1 z.2) ?_ h
  rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc, hsa, hta⟩
  have hcd : c.1.1 ≠ d := fun h' => c.2 (Subtype.ext h')
  have hs : G.collapseVert he (G.src c.1.1) = a := hsa
  have ht : G.collapseVert he (G.tgt c.1.1) = b := hta
  have h1 := G.collapse_conn he d hd r (G.src c.1.1) ((G.le_src c.1.1).trans hc)
  have h2 := G.collapse_conn he d hd r (G.tgt c.1.1) ((G.le_tgt c.1.1).trans hc)
  have h3 := comp_edge (G.delete d) ⟨c.1.1, hcd⟩ hc
  subst hs ht
  exact h1.symm.trans (h3.trans h2)

/-- Lemma 3.5 (p. 8), part (1). Collapsing a collapsible edge `e` creates no new collapsible or
deletable edge. -/
theorem lemma3_5_collapse {e : G.E} (he : G.Collapsible e) (d : G.E) (hd : d ≠ e) :
    (¬ G.Collapsible d → ¬ (G.collapse he).Collapsible (G.collapseEdge he d hd)) ∧
      (¬ G.Deletable d → ¬ (G.collapse he).Deletable (G.collapseEdge he d hd)) := by
  constructor
  · intro hnd hc
    apply hnd
    obtain ⟨hne, hcase⟩ := hc
    have hle1 := G.fv_collapseVert_le he (G.src d)
    have hle2 := G.fv_collapseVert_le he (G.tgt d)
    refine ⟨fun h => hne (congrArg (G.collapseVert he) h), ?_⟩
    rcases hcase with h | h
    · left
      have h' : G.fe d = G.fv (G.collapseVert he (G.src d)).1 := h
      exact le_antisymm (by rw [h']; exact hle1) (G.le_src d)
    · right
      have h' : G.fe d = G.fv (G.collapseVert he (G.tgt d)).1 := h
      exact le_antisymm (by rw [h']; exact hle2) (G.le_tgt d)
  · intro hnd hdel
    apply hnd
    have key := G.collapse_delete_conn he d hd (G.fe d)
      (G.collapseVert he (G.src d)) (G.collapseVert he (G.tgt d))
      ((G.fv_collapseVert_le he _).trans (G.le_src d))
      ((G.fv_collapseVert_le he _).trans (G.le_tgt d)) hdel
    exact ((G.collapse_conn he d hd (G.fe d) (G.src d) (G.le_src d)).trans key).trans
      (G.collapse_conn he d hd (G.fe d) (G.tgt d) (G.le_tgt d)).symm

/-- Lemma 3.5 (p. 8), part (2). Deleting any edge `e` creates no new collapsible or deletable
edge. -/
theorem lemma3_5_delete (e d : G.E) (hd : d ≠ e) :
    (¬ G.Collapsible d → ¬ (G.delete e).Collapsible (G.deleteEdge e d hd)) ∧
      (¬ G.Deletable d → ¬ (G.delete e).Deletable (G.deleteEdge e d hd)) := by
  constructor
  · intro hnd hc
    exact hnd hc
  · intro hnd hdel
    apply hnd
    have hde : e ≠ d := fun h => hd h.symm
    refine eqv_lift (r := ((G.delete e).delete (G.deleteEdge e d hd)).AdjAt (G.fe d))
      (f := fun z => (G.delete d).comp (G.fe d) z.1 z.2) ?_ hdel
    rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc, hsa, hta⟩
    have hcd : c.1.1 ≠ d := fun h' => c.2 (Subtype.ext h')
    have hs : G.src c.1.1 = a := hsa
    have ht : G.tgt c.1.1 = b := hta
    have h3 := comp_edge (G.delete d) ⟨c.1.1, hcd⟩ hc
    show (G.delete d).comp (G.fe d) a ha = (G.delete d).comp (G.fe d) b hb
    subst hs ht
    exact h3

/-- Obligation of `pi0Incl`: an edge of `G \ e` is an edge of `G`. -/
theorem delete_adjAt (e : G.E) (r : P) ⦃x y : {v : (G.delete e).V // (G.delete e).fv v ≤ r}⦄
    (h : (G.delete e).AdjAt r x y) : G.AdjAt r ⟨x.1, x.2⟩ ⟨y.1, y.2⟩ := by
  obtain ⟨c, hc, hs, ht⟩ := h
  exact ⟨c.1, hc, hs, ht⟩

/-- Section 2 (p. 5). The map `π₀((G \ e, f)_r) → π₀((G, f)_r)` induced by the inclusion. -/
def pi0Incl (e : G.E) (r : P) : (G.delete e).pi0 r → G.pi0 r :=
  Quot.map (fun x => ⟨x.1, x.2⟩) (G.delete_adjAt e r)

/-- Lemma A.2 (p. 25). If `e` is deletable, the inclusion `G \ e → G` induces an isomorphism of
persistent sets `π₀(G \ e, f) → π₀(G, f)`. -/
theorem lemmaA_2 {e : G.E} (he : G.Deletable e) (r : P) : Function.Bijective (G.pi0Incl e r) := by
  constructor
  · intro a b hab
    induction a using Quot.ind with
    | _ x =>
    induction b using Quot.ind with
    | _ y =>
    have h : Quot.mk (G.AdjAt r) (⟨x.1, x.2⟩ : {v : G.V // G.fv v ≤ r}) =
        Quot.mk (G.AdjAt r) ⟨y.1, y.2⟩ := hab
    refine eqv_lift (r := G.AdjAt r)
      (f := fun z => (G.delete e).comp r z.1 z.2) ?_ h
    rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc, hsa, hta⟩
    have hs : G.src c = a := hsa
    have ht : G.tgt c = b := hta
    show (G.delete e).comp r a ha = (G.delete e).comp r b hb
    subst hs ht
    by_cases hce : c = e
    · subst hce
      exact comp_mono (G.delete c) hc _ _ he
    · exact comp_edge (G.delete e) ⟨c, hce⟩ hc
  · intro b
    induction b using Quot.ind with
    | _ x => exact ⟨Quot.mk _ ⟨x.1, x.2⟩, rfl⟩

end Operations

end FGraph

end P2410_22242

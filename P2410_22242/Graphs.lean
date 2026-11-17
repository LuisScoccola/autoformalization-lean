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
  sorry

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
  sorry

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

/-- Lemma 2.1 (p. 5). The linear map `⟨π₀((G, f)_r)⟩ → H₀(G, f)(r)`, `[v] ↦ [v]`, is well
defined and an isomorphism. -/
theorem lemma2_1 (r : P) :
    ∃ φ : (G.pi0 r →₀ k) ≃ₗ[k] (G.H0 k).obj r,
      ∀ v hv, φ (Finsupp.single (G.comp r v hv) 1) = G.vertexClass k r v hv := by
  sorry

/-- Lemma 2.1 (p. 5), naturality. The classes `[v]` are compatible with the structure maps,
so the isomorphisms of `lemma2_1` form an isomorphism of persistence modules
`⟨π₀(G, f)⟩ ≅ H₀(G, f)`. -/
theorem lemma2_1_natural {r s : P} (h : r ≤ s) (v : G.V) (hv : G.fv v ≤ r) :
    ((G.H0 k).map (homOfLE h)).hom (G.vertexClass k r v hv) =
      G.vertexClass k s v (hv.trans h) := by
  sorry

end Components

section Operations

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
  sorry

/-- Construction 3.4 (p. 8). The map `φ : V → V \ {eᵢ}`, `eᵢ ↦ e_{1−i}`. -/
def collapseVert {e : G.E} (he : G.Collapsible e) (v : G.V) : {v // v ≠ G.removed e} :=
  if h : v = G.removed e then ⟨G.kept e, G.kept_ne_removed he⟩ else ⟨v, h⟩

/-- Obligation of `collapse`: `φ` does not raise grades above an edge grade. -/
theorem collapseVert_le {e : G.E} (he : G.Collapsible e) (d : G.E) (v : G.V)
    (hv : G.fv v ≤ G.fe d) : G.fv (G.collapseVert he v).1 ≤ G.fe d := by
  sorry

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

/-- Lemma 3.5 (p. 8), part (1). Collapsing a collapsible edge `e` creates no new collapsible or
deletable edge. -/
theorem lemma3_5_collapse {e : G.E} (he : G.Collapsible e) (d : G.E) (hd : d ≠ e) :
    (¬ G.Collapsible d → ¬ (G.collapse he).Collapsible (G.collapseEdge he d hd)) ∧
      (¬ G.Deletable d → ¬ (G.collapse he).Deletable (G.collapseEdge he d hd)) := by
  sorry

/-- Lemma 3.5 (p. 8), part (2). Deleting any edge `e` creates no new collapsible or deletable
edge. -/
theorem lemma3_5_delete (e d : G.E) (hd : d ≠ e) :
    (¬ G.Collapsible d → ¬ (G.delete e).Collapsible (G.deleteEdge e d hd)) ∧
      (¬ G.Deletable d → ¬ (G.delete e).Deletable (G.deleteEdge e d hd)) := by
  sorry

/-- Obligation of `pi0Incl`: an edge of `G \ e` is an edge of `G`. -/
theorem delete_adjAt (e : G.E) (r : P) ⦃x y : {v : (G.delete e).V // (G.delete e).fv v ≤ r}⦄
    (h : (G.delete e).AdjAt r x y) : G.AdjAt r ⟨x.1, x.2⟩ ⟨y.1, y.2⟩ := by
  sorry

/-- Section 2 (p. 5). The map `π₀((G \ e, f)_r) → π₀((G, f)_r)` induced by the inclusion. -/
def pi0Incl (e : G.E) (r : P) : (G.delete e).pi0 r → G.pi0 r :=
  Quot.map (fun x => ⟨x.1, x.2⟩) (G.delete_adjAt e r)

/-- Lemma A.2 (p. 25). If `e` is deletable, the inclusion `G \ e → G` induces an isomorphism of
persistent sets `π₀(G \ e, f) → π₀(G, f)`. -/
theorem lemmaA_2 {e : G.E} (he : G.Deletable e) (r : P) : Function.Bijective (G.pi0Incl e r) := by
  sorry

end Operations

end FGraph

end P2410_22242

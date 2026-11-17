import P2410_22242.Graphs

/-!
# 2410.22242, Section 4.3: multi-critical filtrations

Source: Y. Luo, D. Morozov, L. Scoccola, *Computing Betti tables and minimal presentations of
zero-dimensional persistent homology*, arXiv:2410.22242v3, page 16.

The paper leaves the correctness of the construction to the reader and suggests a bijection of
the persistent sets `π₀`. The statements below are about these bijections at each grade.
-/

open CategoryTheory

noncomputable section

namespace P2410_22242

/-- Section 4.3 (p. 16). A finite multi-critical filtration of a graph by a lattice `P`:
`f_V : V → Parts_f(P)`, `f_E : E → Parts_f(P)`, such that for every `e` and `p ∈ f_E(e)` there are
`q₀ ∈ f_V(e₀)` and `q₁ ∈ f_V(e₁)` with `q₀, q₁ ≤ p`. -/
structure MGraph (P : Type) [Lattice P] where
  V : Type
  E : Type
  [instFintypeV : Fintype V]
  [instFintypeE : Fintype E]
  [instDecEqV : DecidableEq V]
  [instDecEqE : DecidableEq E]
  src : E → V
  tgt : E → V
  fv : V → Finset P
  fe : E → Finset P
  fv_ne : ∀ v, (fv v).Nonempty
  fe_ne : ∀ e, (fe e).Nonempty
  crit : ∀ e, ∀ p ∈ fe e, (∃ q ∈ fv (src e), q ≤ p) ∧ (∃ q ∈ fv (tgt e), q ≤ p)

attribute [instance] MGraph.instFintypeV MGraph.instFintypeE MGraph.instDecEqV
  MGraph.instDecEqE

namespace MGraph

variable {P : Type} [Lattice P] (G : MGraph P)

/-- Section 4.3 (p. 16). Two vertices of the sublevel graph at `r` joined by an edge born at some
grade `≤ r`. -/
def AdjAt (r : P) (x y : {v : G.V // ∃ p ∈ G.fv v, p ≤ r}) : Prop :=
  ∃ e, (∃ p ∈ G.fe e, p ≤ r) ∧ G.src e = x.1 ∧ G.tgt e = y.1

/-- Section 4.3 (p. 16). `π₀((G, f)_r)` for a multi-critical filtration. -/
def pi0 (r : P) : Type := Quot (G.AdjAt r)

open scoped Classical in
/-- Section 4.3 (p. 16). The set `E_v''` of pairs `(p, p')` with `p ≠ p' ∈ f_V(v)`. -/
def pairs (v : G.V) : Finset (P × P) := (G.fv v ×ˢ G.fv v).filter fun x => x.1 ≠ x.2

/-- Section 4.3 (p. 16). `φ(v, p, p') = p ∨ p'`. -/
def pairJoin (x : P × P) : P := x.1 ⊔ x.2

open scoped Classical in
/-- Section 4.3 (p. 16). `q` is a minimal element of `φ(E_v'')`. -/
def MinJoin (v : G.V) (q : P) : Prop :=
  q ∈ (G.pairs v).image pairJoin ∧ ∀ q' ∈ (G.pairs v).image pairJoin, q' ≤ q → q' = q

open scoped Classical in
/-- Section 4.3 (p. 16). `φ(S)` contains all the minimal elements of `φ(E_v'')`. -/
def CoversMinJoins (v : G.V) (S : Finset (P × P)) : Prop :=
  ∀ q, G.MinJoin v q → q ∈ S.image pairJoin

/-- Section 4.3 (p. 16). `V' = {(v, p) : v ∈ V, p ∈ f_V(v)}`. -/
abbrev V' : Type := Σ v : G.V, {p // p ∈ G.fv v}

/-- Section 4.3 (p. 16). `f_{V'}(v, p) = p`. -/
def fv' (w : G.V') : P := w.2.1

/-- Section 4.3 (p. 16). The choices of the construction: the sets `E_v' ⊆ E_v''`, and for each
edge copy `(e, p)` the grades `q₀ ∈ f_V(e₀)` and `q₁ ∈ f_V(e₁)` with `q₀, q₁ ≤ p`. -/
structure Choice where
  Ev : G.V → Finset (P × P)
  Ev_sub : ∀ v, Ev v ⊆ G.pairs v
  q0 : G.E → P → P
  q1 : G.E → P → P
  q0_mem : ∀ e p, p ∈ G.fe e → q0 e p ∈ G.fv (G.src e) ∧ q0 e p ≤ p
  q1_mem : ∀ e p, p ∈ G.fe e → q1 e p ∈ G.fv (G.tgt e) ∧ q1 e p ≤ p

namespace Choice

variable {G} (C : G.Choice)

/-- Section 4.3 (p. 16). The choice of the paper: `E_v'` has minimal cardinality among the
subsets `S ⊆ E_v''` such that `φ(S)` contains all the minimal elements of `φ(E_v'')`. -/
def PaperChoice : Prop :=
  ∀ v, G.CoversMinJoins v (C.Ev v) ∧
    ∀ S ⊆ G.pairs v, G.CoversMinJoins v S → (C.Ev v).card ≤ S.card

/-- Obligation of `src'` and `tgt'`: the grades of a pair of `E_v'` are in `f_V(v)`. -/
theorem mem_fv_of_mem_Ev {v : G.V} {x : P × P} (hx : x ∈ C.Ev v) :
    x.1 ∈ G.fv v ∧ x.2 ∈ G.fv v := by
  sorry

/-- Section 4.3 (p. 16). `E' = ⋃_v E_v' ∪ E'_edg`. -/
abbrev E' : Type := (Σ v : G.V, {x // x ∈ C.Ev v}) ⊕ (Σ e : G.E, {p // p ∈ G.fe e})

/-- Section 4.3 (p. 16). `∂'(v, p, p') = ((v, p), (v, p'))` and `∂'(e, p) = ((e₀, q₀), (e₁, q₁))`,
first component. -/
def src' : C.E' → G.V' :=
  Sum.elim (fun x => ⟨x.1, x.2.1.1, (C.mem_fv_of_mem_Ev x.2.2).1⟩)
    (fun y => ⟨G.src y.1, C.q0 y.1 y.2.1, (C.q0_mem y.1 y.2.1 y.2.2).1⟩)

/-- Section 4.3 (p. 16). `∂'`, second component. -/
def tgt' : C.E' → G.V' :=
  Sum.elim (fun x => ⟨x.1, x.2.1.2, (C.mem_fv_of_mem_Ev x.2.2).2⟩)
    (fun y => ⟨G.tgt y.1, C.q1 y.1 y.2.1, (C.q1_mem y.1 y.2.1 y.2.2).1⟩)

/-- Section 4.3 (p. 16). `f_{E'}(v, p, p') = p ∨ p'` and `f_{E'}(e, p) = p`. -/
def fe' : C.E' → P := Sum.elim (fun x => pairJoin x.2.1) (fun y => y.2.1)

/-- Obligation of `toFGraph`. -/
theorem le_src' (e : C.E') : G.fv' (C.src' e) ≤ C.fe' e := by
  sorry

/-- Obligation of `toFGraph`. -/
theorem le_tgt' (e : C.E') : G.fv' (C.tgt' e) ≤ C.fe' e := by
  sorry

open scoped Classical in
/-- Section 4.3 (p. 16). The 1-critical filtered graph `(V', E', ∂', f_{V'}, f_{E'})`. -/
def toFGraph : FGraph P where
  V := G.V'
  E := C.E'
  src := C.src'
  tgt := C.tgt'
  fv := G.fv'
  fe := C.fe'
  le_src := C.le_src'
  le_tgt := C.le_tgt'

/-- Section 4.3 (p. 16). The vertex map `(v, p) ↦ v` on sublevel sets. -/
def projVert (r : P) (x : {w : C.toFGraph.V // C.toFGraph.fv w ≤ r}) :
    {v : G.V // ∃ p ∈ G.fv v, p ≤ r} :=
  ⟨x.1.1, x.1.2.1, x.1.2.2, x.2⟩

/-- Obligation of `projPi0`: `(v, p) ↦ v` maps adjacent vertices to adjacent or equal vertices.
-/
theorem projVert_adj (r : P) (x y : {w : C.toFGraph.V // C.toFGraph.fv w ≤ r})
    (h : C.toFGraph.AdjAt r x y) :
    Relation.EqvGen (G.AdjAt r) (C.projVert r x) (C.projVert r y) := by
  sorry

/-- Section 4.3 (p. 16). The map `π₀(V', E', ∂', f_{V'}, f_{E'})_r → π₀(G, f)_r` induced by
`|(v, p)| ↦ |v|`, `|(v, p, p')| ↦ |v|`, `|(e, p)| ↦ |e|`. -/
def projPi0 (r : P) : C.toFGraph.pi0 r → G.pi0 r :=
  Quot.lift (fun x => Quot.mk _ (C.projVert r x))
    (fun x y h => Quot.eqvGen_sound (C.projVert_adj r x y h))

end Choice

/-- The vertex grades of `mc1`. -/
def mc1Fv (_ : Unit) : Finset ℝ := {0, 1, 2}

/-- Obligation of `mc1`. -/
theorem mc1_fv_ne (v : Unit) : (mc1Fv v).Nonempty := by
  sorry

/-- One vertex born at `0`, `1`, and `2`, and no edges, filtered by `ℝ`. -/
def mc1 : MGraph ℝ where
  V := Unit
  E := Empty
  src := Empty.elim
  tgt := Empty.elim
  fv := mc1Fv
  fe := Empty.elim
  fv_ne := mc1_fv_ne
  fe_ne e := e.elim
  crit e := e.elim

/-- **Gap (error).** Section 4.3 (p. 16): "the 0-dimensional persistent homology of the
1-critical filtered graph `(V', E', ∂', f_{V'}, f_{E'})` is isomorphic to that of `(G, f)`". It is
false. In `mc1`, the joins are `0 ∨ 1 = 1` and `0 ∨ 2 = 1 ∨ 2 = 2`, so the only minimal join is
`1`, and every choice of the paper has one edge at grade `1`. At grade `2`, the copy `(v, 2)` is
not connected to the others: `π₀` has two elements instead of one. A choice of the paper exists,
so the statement is not vacuous. `multicritical_allPairs` is a corrected form. -/
theorem multicritical_counterexample :
    (∃ C : mc1.Choice, C.PaperChoice) ∧
      ∀ C : mc1.Choice, C.PaperChoice → ¬ Function.Bijective (C.projPi0 2) := by
  sorry

/-- **Gap (error).** Corrected form of the claim of Section 4.3 (p. 16): with `E_v' = E_v''`
(all pairs), the map `π₀(V', E', ∂', f_{V'}, f_{E'})_r → π₀(G, f)_r` is a bijection at every
grade `r`, for every choice of `q₀` and `q₁`. -/
theorem multicritical_allPairs (C : G.Choice) (hC : ∀ v, C.Ev v = G.pairs v) (r : P) :
    Function.Bijective (C.projPi0 r) := by
  sorry

end MGraph

end P2410_22242

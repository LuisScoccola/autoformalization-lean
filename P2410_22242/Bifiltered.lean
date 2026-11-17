import P2410_22242.MinimalGraphs

/-!
# 2410.22242, Example 2.15, Definition 3.9, Theorem 3.10: bifiltered graphs

Source: Y. Luo, D. Morozov, L. Scoccola, *Computing Betti tables and minimal presentations of
zero-dimensional persistent homology*, arXiv:2410.22242v3, pages 7 and 10–11.
-/

open CategoryTheory Limits

noncomputable section

namespace P2410_22242

namespace FGraph

variable (G : FGraph (ℝ × ℝ))

/-- Definition 3.9 (p. 10). A total order `≺` on `E` that refines the lexicographic order of the
grades, given by a ranking `E ≃ Fin |E|`: `e ≺ e'` iff `rank e < rank e'`. -/
structure LexOrder where
  rank : G.E ≃ Fin (Fintype.card G.E)
  refines : ∀ e e', rank e < rank e' →
    (G.fe e).1 < (G.fe e').1 ∨ ((G.fe e).1 = (G.fe e').1 ∧ (G.fe e).2 ≤ (G.fe e').2)

/-- Definition 3.9 (p. 10). A signed walk from `x` to `y`: `(e, true)` is `+e`, from `e₀` to
`e₁`, and `(e, false)` is `−e`, from `e₁` to `e₀`. -/
def IsWalk : G.V → G.V → List (G.E × Bool) → Prop
  | x, y, [] => x = y
  | x, y, (e, true) :: w => G.src e = x ∧ IsWalk (G.tgt e) y w
  | x, y, (e, false) :: w => G.tgt e = x ∧ IsWalk (G.src e) y w

variable {G}

/-- Definition 3.9 (p. 10). An edge `e ≺ d` joins `x` and `y`. -/
def EarlierAdj (o : G.LexOrder) (d : G.E) (x y : G.V) : Prop :=
  ∃ e, o.rank e < o.rank d ∧ G.src e = x ∧ G.tgt e = y

/-- Definition 3.9 (p. 10). `d` is cycle-creating with respect to `≺`:
`[d₀] = [d₁] ∈ π₀(V, {e ∈ E : e ≺ d}, ∂)`. -/
def CycleCreating (o : G.LexOrder) (d : G.E) : Prop :=
  Relation.EqvGen (EarlierAdj o d) (G.src d) (G.tgt d)

/-- Definition 3.9 (p. 10). A witness for `d`: a signed walk from `d₀` to `d₁` through edges
`e ≺ d`. -/
def Witness (o : G.LexOrder) (d : G.E) (w : List (G.E × Bool)) : Prop :=
  G.IsWalk (G.src d) (G.tgt d) w ∧ ∀ p ∈ w, o.rank p.1 < o.rank d

/-- Definition 3.9 (p. 10). `d` is cycle-creating iff it has a witness. -/
theorem cycleCreating_iff (o : G.LexOrder) (d : G.E) :
    CycleCreating o d ↔ ∃ w, Witness o d w := by
  sorry

/-- Definition 3.9 (p. 10). `f_y(w) = max_i f_y(eᵢ)`. The fold starts at `f_y(d)`; for a
witness of an edge of a minimal graph this gives the same value (`remark3_9`). -/
def wy (d : G.E) (w : List (G.E × Bool)) : ℝ :=
  w.foldr (fun p m => max (G.fe p.1).2 m) (G.fe d).2

/-- Definition 3.9 (p. 10). `f(w) = (f_x(d), max_i f_y(eᵢ))`. -/
def witGrade (d : G.E) (w : List (G.E × Bool)) : ℝ × ℝ := ((G.fe d).1, wy d w)

/-- Definition 3.9 (p. 10). A minimal witness: a witness `w` with `f_y(w)` as small as
possible. -/
def MinWitness (o : G.LexOrder) (d : G.E) (w : List (G.E × Bool)) : Prop :=
  Witness o d w ∧ ∀ w', Witness o d w' → wy d w ≤ wy d w'

/-- Definition 3.9 (p. 10). A cycle-creating edge has a minimal witness. -/
theorem exists_minWitness (o : G.LexOrder) {d : G.E} (hd : CycleCreating o d) :
    ∃ w, MinWitness o d w := by
  sorry

/-- Definition 3.9 (p. 10), remark after the definition. In a minimal graph, every witness `w`
of `d` has `max_i f_y(eᵢ) > f_y(d)`, so `f(d) < f(w)`. -/
theorem remark3_9 (hG : G.IsMinimal) (o : G.LexOrder) {d : G.E} {w : List (G.E × Bool)}
    (hw : Witness o d w) : G.fe d < witGrade d w := by
  sorry

variable (k : Type) [Field k]

/-- Theorem 3.10 (p. 10). The signed sum `s₁{e₁} + ⋯ + s_k{e_k}` of a walk. -/
def signedSum (w : List (G.E × Bool)) : G.E →₀ k :=
  (w.map fun p => (if p.2 then (1 : k) else -1) • Finsupp.single p.1 (1 : k)).sum

/-- Theorem 3.10 (p. 10). The column `{d} − (s₁{e₁} + ⋯ + s_k{e_k})` of `κ`. -/
def kappaCol (o : G.LexOrder) (wit : {d // CycleCreating o d} → List (G.E × Bool))
    (d : {d // CycleCreating o d}) : G.E →₀ k :=
  Finsupp.single d.1 1 - signedSum k (wit d)

/-- Obligation of `kappa`: the column of `d` involves only edges of grade `≤ f(w_d)`. -/
theorem kappaCol_grade (o : G.LexOrder) (wit : {d // CycleCreating o d} → List (G.E × Bool))
    (hwit : ∀ d, Witness o d.1 (wit d)) (d : {d // CycleCreating o d}) (e : G.E)
    (he : kappaCol k o wit d e ≠ 0) : G.fe e ≤ witGrade d.1 (wit d) := by
  sorry

/-- Theorem 3.10 (p. 10). The morphism
`κ^{(G,f)} : ⊕_{d cycle-creating} P_{f(w_d)} · {d} → ⊕_{e ∈ E} P_{f(e)} · {e}`. -/
def kappa (o : G.LexOrder) (wit : {d // CycleCreating o d} → List (G.E × Bool))
    (hwit : ∀ d, Witness o d.1 (wit d)) :
    free k {d // CycleCreating o d} (fun d => witGrade d.1 (wit d)) ⟶ G.C1 k :=
  freeMap G.fe (fun d => witGrade d.1 (wit d)) (kappaCol k o wit) (kappaCol_grade k o wit hwit)

/-- Theorem 3.10 (p. 10), first claim. For a minimal `ℝ²`-filtered graph and minimal witnesses
`w_d`, `κ^{(G,f)}` is injective with image `ker ∂₁^{(G,f)}`.
Results used: Lemma 3.5(2), Lemma 3.1, `remark3_9`. -/
theorem theorem3_10 (hG : G.IsMinimal) (o : G.LexOrder)
    (wit : {d // CycleCreating o d} → List (G.E × Bool))
    (hwit : ∀ d, MinWitness o d.1 (wit d)) :
    IsInj (G.kappa k o wit (fun d => (hwit d).1)) ∧
      Covers (G.kappa k o wit (fun d => (hwit d).1)) (G.kerDel1 k) := by
  sorry

open scoped Classical in
/-- Theorem 3.10 (p. 11), Betti tables. `H₀(G, f)` and `H₁(G, f)` are `n`-resolvable for all `n`,
`β₀ H₀ = Σ_v δ_{f(v)}`, `β₁ H₀ = Σ_e δ_{f(e)}`,
`β₀ H₁ = β₂ H₀ = Σ_{d cycle-creating} δ_{f(w_d)}`, `βᵢ H₀ = 0` for `i ≥ 3`, and `βᵢ H₁ = 0`
for `i ≥ 1`. Results used: first claim, Theorem 3.8, `betti_H0_add_two`. -/
theorem theorem3_10_betti (hG : G.IsMinimal) (o : G.LexOrder)
    (wit : {d // CycleCreating o d} → List (G.E × Bool))
    (hwit : ∀ d, MinWitness o d.1 (wit d)) :
    (∀ n, Resolvable (G.H0 k) n) ∧ (∀ n, Resolvable (G.H1 k) n) ∧
      betti (G.H0 k) 0 = (fun r => ∑ v, delta (G.fv v) r) ∧
      betti (G.H0 k) 1 = (fun r => ∑ e, delta (G.fe e) r) ∧
      betti (G.H1 k) 0 = (fun r => ∑ d : {d // CycleCreating o d}, delta (witGrade d.1 (wit d)) r) ∧
      betti (G.H0 k) 2 = (fun r => ∑ d : {d // CycleCreating o d}, delta (witGrade d.1 (wit d)) r) ∧
      (∀ i, 3 ≤ i → betti (G.H0 k) i = 0) ∧ (∀ i, 1 ≤ i → betti (G.H1 k) i = 0) := by
  sorry

end FGraph

/-- Example 2.15 (p. 7). The grade of the edges: `a = false ↦ (0, 1)`, `b = true ↦ (1, 0)`. -/
def ex215Fe (e : Bool) : ℝ × ℝ := if e then (1, 0) else (0, 1)

/-- Obligation of `ex215`: the vertices have grade `(0, 0) ≤ f(e)`. -/
theorem ex215_le (e : Bool) : ((0 : ℝ), (0 : ℝ)) ≤ ex215Fe e := by
  sorry

/-- Example 2.15 (p. 7). The graph with `V = {x, y}` (`x = false`, `y = true`), `E = {a, b}`,
`∂ a = ∂ b = (x, y)`, `f(x) = f(y) = (0, 0)`, `f(a) = (0, 1)`, `f(b) = (1, 0)`. -/
def ex215 : FGraph (ℝ × ℝ) where
  V := Bool
  E := Bool
  src _ := false
  tgt _ := true
  fv _ := (0, 0)
  fe := ex215Fe
  le_src := ex215_le
  le_tgt := ex215_le

/-- Example 3.3 (p. 8). The graph of Example 2.15 is minimal. -/
theorem ex215_isMinimal : ex215.IsMinimal := by
  sorry

/-- Example 2.15 (p. 7). `β₀ H₀ = 2 δ_{(0,0)}`, `β₁ H₀ = δ_{(1,0)} + δ_{(0,1)}`, and
`β₂ H₀ = δ_{(1,1)}`. Results used: Theorem 3.8, Theorem 3.10. -/
theorem example2_15 (k : Type) [Field k] :
    betti (ex215.H0 k) 0 = (fun r => 2 * delta ((0 : ℝ), (0 : ℝ)) r) ∧
      betti (ex215.H0 k) 1 = (fun r => delta ((1 : ℝ), (0 : ℝ)) r + delta ((0 : ℝ), (1 : ℝ)) r) ∧
      betti (ex215.H0 k) 2 = delta ((1 : ℝ), (1 : ℝ)) := by
  sorry

end P2410_22242

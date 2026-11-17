import P2410_22242.MinimalGraphs

/-!
# 2410.22242, Section 5.2: field dependence of the second Betti table

Source: Y. Luo, D. Morozov, L. Scoccola, *Computing Betti tables and minimal presentations of
zero-dimensional persistent homology*, arXiv:2410.22242v3, pages 17–18.

The diagram `M` of abelian groups is defined directly over the field `k`, as `M ⊗ k`. The posets
`ℝ³` and `ℝ⁴` are type synonyms of `Fin n → ℝ`, so that their only category structure is the one
of the order.
-/

open CategoryTheory Limits

noncomputable section

namespace P2410_22242

/-- Section 5.2 (p. 17). The poset `{a, b, c, d}`. -/
inductive Q4
  | a
  | b
  | c
  | d
  deriving DecidableEq

namespace Q4

/-- Section 5.2 (p. 17). The order of `Q4`: `a`, `b`, and `c` are incomparable and smaller than
`d`. -/
def Le (x y : Q4) : Prop := x = y ∨ y = .d

/-- Obligation of the order of `Q4`. -/
theorem le_refl' (x : Q4) : Le x x := by
  sorry

/-- Obligation of the order of `Q4`. -/
theorem le_trans' (x y z : Q4) : Le x y → Le y z → Le x z := by
  sorry

/-- Obligation of the order of `Q4`. -/
theorem le_antisymm' (x y : Q4) : Le x y → Le y x → x = y := by
  sorry

instance : PartialOrder Q4 where
  le := Le
  le_refl := le_refl'
  le_trans := le_trans'
  le_antisymm := le_antisymm'

variable (k : Type) [Field k]

/-- Section 5.2 (p. 17). The values of `M_k`: `k` at `a`, `b`, `c`, and `k³` at `d`. -/
def mkObj : Q4 → ModuleCat.{0} k
  | .d => ModuleCat.of k (Fin 3 → k)
  | _ => ModuleCat.of k k

/-- Section 5.2 (p. 17). The images of `1` under the structure maps `a ≤ d`, `b ≤ d`, `c ≤ d`:
`(0, 1, 1)`, `(1, 1, 0)`, `(1, 0, 1)`. -/
def mkVec : Q4 → Fin 3 → k
  | .a => ![0, 1, 1]
  | .b => ![1, 1, 0]
  | .c => ![1, 0, 1]
  | .d => 0

/-- Section 5.2 (p. 17). The structure maps of `M_k`: identities, the maps `k → k³` given by
`mkVec`, and `0` between incomparable elements. -/
def mkMap : (x y : Q4) → mkObj k x ⟶ mkObj k y
  | .a, .a => 𝟙 _
  | .b, .b => 𝟙 _
  | .c, .c => 𝟙 _
  | .d, .d => 𝟙 _
  | .a, .d => ModuleCat.ofHom (LinearMap.toSpanSingleton k (Fin 3 → k) (mkVec k .a))
  | .b, .d => ModuleCat.ofHom (LinearMap.toSpanSingleton k (Fin 3 → k) (mkVec k .b))
  | .c, .d => ModuleCat.ofHom (LinearMap.toSpanSingleton k (Fin 3 → k) (mkVec k .c))
  | _, _ => 0

/-- Obligation of `mk`. -/
theorem mkMap_id (x : Q4) : mkMap k x x = 𝟙 _ := by
  sorry

/-- Obligation of `mk`. -/
theorem mkMap_comp {x y z : Q4} (hxy : x ≤ y) (hyz : y ≤ z) :
    mkMap k x z = mkMap k x y ≫ mkMap k y z := by
  sorry

/-- Section 5.2 (p. 17). The persistence module `M_k : Q4 → Vec_k`. -/
def mk : PMod Q4 k where
  obj := mkObj k
  map {x y} _ := mkMap k x y
  map_id x := mkMap_id k x
  map_comp f g := mkMap_comp k (leOfHom f) (leOfHom g)

/-- Lemma 5.3 (p. 17). If the characteristic of `k` is not `2`, the minimal presentation of
`M_k` is `0 → P_a ⊕ P_b ⊕ P_c`. If it is `2`, the minimal presentation is
`(1, 1, 1, 0)ᵀ : P_d → P_a ⊕ P_b ⊕ P_c ⊕ P_d`. Stated with the Betti tables. -/
theorem lemma5_3 :
    Resolvable (mk k) 1 ∧
      (ringChar k ≠ 2 →
        betti (mk k) 0 = (fun r => delta a r + delta b r + delta c r) ∧ betti (mk k) 1 = 0) ∧
      (ringChar k = 2 →
        betti (mk k) 0 = (fun r => delta a r + delta b r + delta c r + delta d r) ∧
          betti (mk k) 1 = delta d) := by
  sorry

end Q4

/-- Section 5.2 (p. 18). The poset `ℝ⁴` with the product order. -/
def R4 : Type := Fin 4 → ℝ

instance : PartialOrder R4 := inferInstanceAs (PartialOrder (Fin 4 → ℝ))

/-- The point `(x₀, x₁, x₂, x₃) ∈ ℝ⁴`. -/
def r4 (x₀ x₁ x₂ x₃ : ℝ) : R4 := ![x₀, x₁, x₂, x₃]

/-- Section 5.2 (p. 18). The inclusion `ι : Q4 → ℝ⁴`, `a ↦ (0, 1, 1, 1)`, `b ↦ (1, 0, 1, 1)`,
`c ↦ (1, 1, 0, 1)`, `d ↦ (1, 1, 1, 1)`. -/
def iota : Q4 → R4
  | .a => r4 0 1 1 1
  | .b => r4 1 0 1 1
  | .c => r4 1 1 0 1
  | .d => r4 1 1 1 1

/-- Obligation of `lemma5_4`: `ι` is monotone. -/
theorem iota_mono : Monotone iota := by
  sorry

/-- Lemma 5.4 (p. 18). For every left Kan extension `N_k` of `M_k` along `ι`, the zeroth and first
Betti tables of `N_k` depend on the characteristic of `k`, as in Lemma 5.3. Results used:
Lemma 5.3. -/
theorem lemma5_4 (k : Type) [Field k] (N : PMod R4 k) (α : Q4.mk k ⟶ iota_mono.functor ⋙ N)
    [N.IsLeftKanExtension α] :
    Resolvable N 1 ∧
      (ringChar k ≠ 2 →
        betti N 0 = (fun r => delta (iota .a) r + delta (iota .b) r + delta (iota .c) r) ∧
          betti N 1 = 0) ∧
      (ringChar k = 2 →
        betti N 0 = (fun r => delta (iota .a) r + delta (iota .b) r + delta (iota .c) r +
          delta (iota .d) r) ∧ betti N 1 = delta (iota .d)) := by
  sorry

/-- Section 5.2 (p. 18). The grades of the edges `r = 0`, `s = 1`, `t = 2`, `u = 3`. -/
def g55Fe : Fin 4 → R4
  | 0 => r4 0 0 1 1
  | 1 => r4 0 1 0 1
  | 2 => r4 1 0 0 1
  | 3 => r4 1 1 1 0

/-- Obligation of `g55`. -/
theorem g55_le (e : Fin 4) : r4 0 0 0 0 ≤ g55Fe e := by
  sorry

/-- Section 5.2 (p. 18), Figure 2. The `ℝ⁴`-filtered graph with `V = {x, y}` (`x = false`,
`y = true`), `E = {r, s, t, u}`, `∂` constantly `(x, y)`, vertices at `0`, and `f(r) = (0,0,1,1)`,
`f(s) = (0,1,0,1)`, `f(t) = (1,0,0,1)`, `f(u) = (1,1,1,0)`. -/
def g55 : FGraph R4 where
  V := Bool
  E := Fin 4
  src _ := false
  tgt _ := true
  fv _ := r4 0 0 0 0
  fe := g55Fe
  le_src := g55_le
  le_tgt := g55_le

/-- **Gap (error).** Lemma 5.5 (p. 18): "The second and third Betti tables of `H₀(G, f; k)` depend
on the field `k`". It is false. The proof claims `ker ∂₁ ≅ N_k`, but at `(1,1,1,1)` the images of
`r − s`, `r − t`, `s − t` span a space of dimension `2` in every characteristic, while in `N_k`
the images of `a`, `b`, `c` span `k³` when the characteristic is not `2`. For every field,
`β₂ = δ_{0111} + δ_{1011} + δ_{1101} + δ_{1111}` and `β₃ = δ_{1111}`.
`lemma5_5_corrected` gives a filtered graph with the claimed property. -/
theorem lemma5_5_counterexample (k : Type) [Field k] :
    g55.IsMinimal ∧ Resolvable (g55.H0 k) 3 ∧
      betti (g55.H0 k) 2 = (fun r => delta (r4 0 1 1 1) r + delta (r4 1 0 1 1) r +
        delta (r4 1 1 0 1) r + delta (r4 1 1 1 1) r) ∧
      betti (g55.H0 k) 3 = delta (r4 1 1 1 1) := by
  sorry

/-- The finite poset `{0, 1}³` with the product order, with `0 = false` and `1 = true`. -/
def B3 : Type := Fin 3 → Bool

instance : PartialOrder B3 := inferInstanceAs (PartialOrder (Fin 3 → Bool))

instance : Fintype B3 := inferInstanceAs (Fintype (Fin 3 → Bool))

instance : DecidableEq B3 := inferInstanceAs (DecidableEq (Fin 3 → Bool))

/-- The point `(x₀, x₁, x₂) ∈ {0, 1}³`. -/
def b3 (x₀ x₁ x₂ : Bool) : B3 := ![x₀, x₁, x₂]

/-- The source vertices of the edges of `k4`: the edges are `01, 23` (grade `001`), `02, 13`
(grade `100`), and `03, 12` (grade `010`). -/
def k4Src : Fin 6 → Fin 4 := ![0, 2, 0, 1, 0, 1]

/-- The target vertices of the edges of `k4`. -/
def k4Tgt : Fin 6 → Fin 4 := ![1, 3, 2, 3, 3, 2]

/-- The grades of the edges of `k4`. -/
def k4Fe : Fin 6 → B3
  | 0 => b3 false false true
  | 1 => b3 false false true
  | 2 => b3 true false false
  | 3 => b3 true false false
  | 4 => b3 false true false
  | 5 => b3 false true false

/-- Obligation of `k4`. -/
theorem k4_le (e : Fin 6) : b3 false false false ≤ k4Fe e := by
  sorry

/-- The complete graph on four vertices at grade `000`, filtered by `{0, 1}³`: each of the three
perfect matchings sits at a unit vector. -/
def k4 : FGraph B3 where
  V := Fin 4
  E := Fin 6
  src := k4Src
  tgt := k4Tgt
  fv _ := b3 false false false
  fe := k4Fe
  le_src := k4_le
  le_tgt := k4_le

/-- **Gap (error).** Corrected form of Lemma 5.5 (p. 18): the second and third Betti tables of
`H₀(k4; k)` depend on the characteristic of `k`, over the finite poset `{0, 1}³`. The three
`4`-cycles, at `011`, `101`, and `110`, are independent at `111` if and only if the characteristic
is not `2`. Results used: Theorem 3.8, `betti_H0_add_two`. -/
theorem lemma5_5_corrected (k : Type) [Field k] :
    k4.IsMinimal ∧ Resolvable (k4.H0 k) 3 ∧
      betti (k4.H0 k) 2 = (fun r => delta (b3 false true true) r + delta (b3 true false true) r +
        delta (b3 true true false) r + if ringChar k = 2 then delta (b3 true true true) r else 0) ∧
      betti (k4.H0 k) 3 = (fun r => if ringChar k = 2 then delta (b3 true true true) r else 0) := by
  sorry

end P2410_22242

import P2410_22242.FieldIndep
import P2410_22242.FieldDep2

/-!
# 2410.22242, Section 5.3: field dependence of the higher Betti tables

Source: Y. Luo, D. Morozov, L. Scoccola, *Computing Betti tables and minimal presentations of
zero-dimensional persistent homology*, arXiv:2410.22242v3, pages 18–20.

`Ext` is the cohomology of `Hom(C_•, N)` for a projective resolution `C_•` (p. 19). The reduced
cohomology of the geometric realization of a finite poset is the reduced cohomology of its order
complex, with simplices the strictly increasing chains. The topological input of the proof of
Theorem D (a triangulation of `ℝPⁿ` [51, Theorem 7] and its cohomology [50, Example 12.2.3]) is
replaced by `exists_poset_cohom`, a statement about order complexes.
-/

open CategoryTheory Limits

noncomputable section

namespace P2410_22242

section Simple

variable {P : Type} [PartialOrder P] {k : Type} [Field k]

/-- Obligation of `simple`. -/
theorem simple_le (p : P) (j : {q // p < q}) (i : Unit) (_ : Finsupp.single () (1 : k) i ≠ 0) :
    p ≤ j.1 := by
  sorry

variable (k) in
/-- Section 5.3 (p. 18). The module `S_p`, the cokernel of `⊕_{q > p} P_q · {q} → P_p`,
`{q} ↦ {∗}`. -/
def simple (p : P) : PMod P k :=
  cokernel (freeMap (fun _ : Unit => p) (fun q : {q // p < q} => q.1)
    (fun _ => Finsupp.single () (1 : k)) (simple_le p))

open scoped Classical in
/-- Section 5.3 (p. 18). `S_p(p) = k` and `S_p(r) = 0` for `r ≠ p`. -/
theorem simple_finrank (p r : P) :
    Module.finrank k ((simple k p).obj r) = if r = p then 1 else 0 := by
  sorry

namespace Resolution

variable {M : PMod P k} (C : Resolution M) (N : PMod P k)

/-- Section 5.3 (p. 19). The differential `Hom(C_i, N) → Hom(C_{i+1}, N)`, `φ ↦ φ ∘ d_i`. -/
def cobdry (i : ℕ) :
    (free k (C.I i) (C.g i) ⟶ N) →ₗ[k] (free k (C.I (i + 1)) (C.g (i + 1)) ⟶ N) :=
  Linear.leftComp k N (C.d i)

/-- Section 5.3 (p. 19). `dim_k Ext^i(M, N)`, the dimension of the `i`th cohomology of
`Hom(C_•, N)`. -/
def extDim : ℕ → ℕ
  | 0 => Module.finrank k (LinearMap.ker (C.cobdry N 0))
  | i + 1 => Module.finrank k (LinearMap.ker (C.cobdry N (i + 1)) ⧸
      (LinearMap.range (C.cobdry N i)).comap (LinearMap.ker (C.cobdry N (i + 1))).subtype)

end Resolution

/-- Section 5.3 (p. 19). The isomorphism type of `Ext^i(M, N)` does not depend on the projective
resolution. Source: cited, [44]. -/
theorem ext_indep {M : PMod P k} {n : ℕ} {C C' : Resolution M} (hC : C.IsRes n)
    (hC' : C'.IsRes n) (N : PMod P k) {i : ℕ} (hi : i < n) :
    C.extDim N i = C'.extDim N i := by
  sorry

/-- Lemma 5.7 (p. 19). For a finite poset, `β_i^M(p) = dim_k Ext^i(M, S_p)`.
Source: cited, [8, Lemma 5.20]. -/
theorem lemma5_7 [Finite P] {M : PMod P k} {n : ℕ} {C : Resolution M} (hC : C.IsMinRes n)
    {i : ℕ} (hi : i < n) (p : P) : betti M i p = C.extDim (simple k p) i := by
  sorry

end Simple

section OrderComplex

variable (k : Type) [Field k] (Q : Type) [Preorder Q]

/-- Section 5.3 (p. 19). The `m`-simplices of the order complex of `Q`: the chains
`c₀ < c₁ < ⋯ < c_m`. -/
abbrev Simplex (m : ℕ) : Type := {c : Fin (m + 1) → Q // StrictMono c}

variable {Q} in
/-- The `j`th face of an `(m + 1)`-simplex: remove `c_j`. -/
def face {m : ℕ} (j : Fin (m + 2)) (c : Simplex Q (m + 1)) : Simplex Q m :=
  ⟨c.1 ∘ j.succAbove, c.2.comp (Fin.strictMono_succAbove j)⟩

/-- The simplicial coboundary `δ : C^m → C^{m+1}`,
`(δφ)(c) = Σ_j (-1)^j φ(c ∘ succAbove j)`. -/
def coboundary (m : ℕ) : (Simplex Q m → k) →ₗ[k] (Simplex Q (m + 1) → k) :=
  ∑ j : Fin (m + 2), ((-1 : k) ^ (j : ℕ)) • LinearMap.funLeft k k (face (Q := Q) j)

/-- The augmentation `k → C^0`, `a ↦ (c ↦ a)`. -/
def augment : k →ₗ[k] (Simplex Q 0 → k) := LinearMap.pi fun _ => LinearMap.id

/-- Section 5.3 (p. 19). `dim_k H̃^m(|Q|; k)`, the dimension of the reduced cohomology of the
order complex of `Q`. -/
def redCohomDim : ℕ → ℕ
  | 0 => Module.finrank k (LinearMap.ker (coboundary k Q 0) ⧸
      (LinearMap.range (augment k Q)).comap (LinearMap.ker (coboundary k Q 0)).subtype)
  | m + 1 => Module.finrank k (LinearMap.ker (coboundary k Q (m + 1)) ⧸
      (LinearMap.range (coboundary k Q m)).comap (LinearMap.ker (coboundary k Q (m + 1))).subtype)

end OrderComplex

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
  sorry

/-- **Gap (error).** Corrected form of Theorem 5.8 (p. 19). For a finite poset, `y < x` with
`I(x, y) = {z : y < z < x}` nonempty, and `i ≥ 2`, `Ext^i(S_y, S_x) ≅ H̃^{i-2}(|I(x, y)|; k)`.
Source: cited, [30, Theorem 1.2]. -/
theorem theorem5_8 [Fintype P] {x y : P} (hyx : y < x) (hI : ∃ z, y < z ∧ z < x) {i : ℕ}
    (hi : 2 ≤ i) (C : Resolution (simple k y)) (hC : C.IsRes (i + 1)) :
    C.extDim (simple k x) i = redCohomDim k {z // y < z ∧ z < x} (i - 2) := by
  sorry

end Igusa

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

/-- Lemma 5.6 (p. 19). For a finite poset, `H₀(G_p; k) ≅ S_p ⊕ P_p`. -/
theorem lemma5_6 [Fintype P] (k : Type) [Field k] (p : P) :
    Nonempty ((Gp p).H0 k ≅ simple k p ⊞ proj k p) := by
  sorry

variable {k : Type} [Field k]

/-- Proof of Theorem D (p. 19): a pointwise finite-dimensional module over a finite poset is
finitely `n`-resolvable for every `n`. -/
theorem resolvable_of_finite [Finite P] (M : PMod P k) (hM : ∀ r, FiniteDimensional k (M.obj r))
    (n : ℕ) : Resolvable M n := by
  sorry

/-- Proof of Theorem D (p. 19): Betti tables are additive with respect to direct sums. -/
theorem betti_biprod {M N : PMod P k} {n : ℕ} (hM : Resolvable M n) (hN : Resolvable N n)
    {j : ℕ} (hj : j ≤ n) : betti (M ⊞ N) j = betti M j + betti N j := by
  sorry

/-- Proof of Theorem D (p. 19): the higher Betti tables of `P_r` are zero. -/
theorem betti_proj (r : P) {j : ℕ} (hj : 1 ≤ j) : betti (proj k r) j = 0 := by
  sorry

end Graph

/-- Proof of Theorem D (p. 19). For every `m ≥ 1` there is a finite nonempty poset `Q` whose
reduced cohomology in degree `m` has different dimensions over `𝔽₂` and over `ℚ`. It replaces the
face poset of a triangulation of `ℝP^{m+1}`. Source: cited, [51, Theorem 7] and
[50, Example 12.2.3], for the source argument. -/
theorem exists_poset_cohom (m : ℕ) (hm : 1 ≤ m) :
    ∃ (Q : Type) (_ : PartialOrder Q) (_ : Fintype Q),
      Nonempty Q ∧ redCohomDim (ZMod 2) Q m ≠ redCohomDim ℚ Q m := by
  sorry

/-- Theorem D (p. 19), first claim. For every `j ≥ 2` there is a finite poset and a finite filtered
graph whose `j`th Betti table of `H₀` depends on the characteristic of the field.
**Gap (error).** The source proof is for `j ≥ 3` and uses `G_p` for the maximum `p`; then
`S_p = P_p` is projective and `β_j^{S_p} = 0`. The proof works with `G_q` for the minimum `q`, by
`theorem5_8` at `(y, x) = (q, p)`. The case `j = 2` uses `lemma5_5_corrected`, since Lemma 5.5 is
false (`lemma5_5_counterexample`). Results used: Lemma 5.6, Lemma 5.7, Theorem 5.8,
`exists_poset_cohom`, `betti_biprod`, `betti_proj`, `resolvable_of_finite`, Lemma 5.5. -/
theorem theoremD_1 (j : ℕ) (hj : 2 ≤ j) :
    ∃ (P : Type) (_ : PartialOrder P) (_ : Fintype P) (G : FGraph P),
      Resolvable (G.H0 (ZMod 2)) j ∧ Resolvable (G.H0 ℚ) j ∧
        betti (G.H0 (ZMod 2)) j ≠ betti (G.H0 ℚ) j := by
  sorry

/-- Theorem D (p. 19), second claim. If `k` and `k'` have the same characteristic and
`H₀(G, f; k)` is finitely `n`-resolvable, then so is `H₀(G, f; k')`, with the same Betti tables in
degrees `≤ n`. **Gap (imprecise).** The source does not state the resolvability hypothesis;
Definition 2.12 defines Betti tables only for resolvable modules. Proposition 5.2 goes from a
field to an extension; the claim also needs the step from `k` down to its prime field.
Results used: Proposition 5.2. -/
theorem theoremD_2 {P : Type} [PartialOrder P] (G : FGraph P) {k k' : Type} [Field k]
    [Field k'] (hchar : ringChar k = ringChar k') (n : ℕ) (h : Resolvable (G.H0 k) n) :
    Resolvable (G.H0 k') n ∧ ∀ j ≤ n, betti (G.H0 k) j = betti (G.H0 k') j := by
  sorry

end P2410_22242

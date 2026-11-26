# Differentiability and Optimization of Multiparameter Persistent Homology

Luis Scoccola, Siddharth Setlur, David Loiseaux, Mathieu Carrière and Steve Oudot. [arXiv:2406.07224](https://arxiv.org/abs/2406.07224).

Build with `lake build P2406_07224`.

The formalization covers Sections 2–3 and Appendices A, C, D and E. Filtrations, homology and the
Hilbert decomposition signed measure come from the `Persistence`, `P2112_11901` and `P2306_03801`
libraries. The rank decomposition signed measure (Definition A.3), the semialgebraic and
o-minimal versions, the convergence result Proposition B.2 (Davis et al. 2020) and the
experiments are not stated.

## Main results

<!-- BEGIN GENERATED: main -->

| Result | Lean | Open `sorry` declarations | Status |
|:---|:---|---:|:---|
| Theorem 1.1 (semilinearity and cellwise factorization) | `theorem1_1` | 1 | open (contains `sorry`) |
| Theorem 1.2 (Hilbert decomposition and landscape determined on grids) | `theorem1_2` | 1 | open (contains `sorry`) |
| Theorem 3.19 (determined on grids implies semilinear) | `theorem3_19` | 1 | open (contains `sorry`) |
| Corollary 3.13 (cells are open convex semilinear) | `corollary3_13` | 1 | open (contains `sorry`) |
| Proposition D.5 (sorted Hilbert decomposition) | `propositionD_5` | 1 | open (contains `sorry`) |
| Proposition D.8 (evaluated landscape) | `propositionD_8` | 1 | open (contains `sorry`) |
| Proposition E.3 (Lipschitz Hilbert decomposition) | `propositionE_3` | 1 | open (contains `sorry`) |
| Proposition E.4 (locally Lipschitz objectives) | `propositionE_4` | 1 | open (contains `sorry`) |

*Open `sorry` declarations* counts distinct declarations in this project that contain `sorry`
and are reached through the result's statement or proof, including the result itself when it
contains `sorry`. A **proved** result uses only `propext`,
`Classical.choice` and `Quot.sound`, unless other axioms are listed.

<!-- END GENERATED: main -->

## Source gaps

<!-- BEGIN GENERATED: gaps -->

| Severity | Where | Kind | Lean | Status | Note |
|:---|:---|:---|:---|:---|:---|
| low | — | imprecise | [`IsSemilinearSet`](Basic.lean#L27) | formalized | The paper defines a semilinear set as a finite union of sets `{P = 0}` and `{P > 0}` with `deg P ≤ 1`. Under that reading the open quadrant `{x > 0, y > 0}` of `ℝ²` is not semilinear, but the proofs of Lemmas 3.5 and 3.9 use finite intersections of such sets. This outline uses the standard definition, which allows finite intersections. |
| low | Proposition 3.20 | imprecise | [`proposition3_20`](Descriptors.lean#L38) | open (`sorry`) | The paper speaks of the Clarke differential of `α&#124;cell(f)`, but `cell(f)` is not open in `(ℝⁿ)^K` in general, and the paper does not define the Clarke differential of a function on a non-open set. This outline states the factorization through the linear bijection, from which the pullback of Clarke differentials follows. Results used: Corollary 3.13, Proposition 3.15. |
| low | Proposition 3.15 | typo | [`proposition3_15`](Descriptors.lean#L21) | open (`sorry`) | The proof writes `ord_h = h` where `ord_f = h` is meant. |
| low | Theorem 1.1 | typo | [`theorem1_1`](Descriptors.lean#L53) | open (`sorry`) | Proposition B.2 writes the loss as `L := Φ ∘ E ∘ α`, where `E ∘ α ∘ Φ` is meant. |

*Severity*: **high** means the printed statement is false or needs an unstated assumption;
**medium** means the statement is right but its proof is wrong, incomplete or missing;
**low** means an ambiguity or typo that a careful reader resolves. *Status* is *formalized*
when the declaration carrying the note is `sorry`-free.

<!-- END GENERATED: gaps -->

## Changes from the source

<!-- BEGIN GENERATED: changes -->

_No changes recorded yet._

<!-- END GENERATED: changes -->

## Proof status

<!-- BEGIN GENERATED: stats -->

| Prefix | File | Lines | Statements | Defs | Types | `sorry`s | Max statement DAG (statement) | Max proof DAG (proof) | Max proof dependency footprint | Theorems with `sorry` |
|:---|:---|---:|---:|---:|---:|---:|:---|:---|:---|:---|
|  | [Basic.lean](Basic.lean) | 266 | 3 | 46 | 3 | 0 | 135 (<code>cstar._proof_2</code>) | 1,029 (<code>sub_le_add_of_nonneg</code>) | [<code>sub_le_add_of_nonneg</code>](Basic.lean#L229) | — |
|  | [Cells.lean](Cells.lean) | 76 | 11 | 0 | 0 | 11 | 226 (<code>corollary3_13</code>) | 298 (<code>corollary3_13</code>) | — | <code>cell_subset_fil</code>, <code>corollary3_13</code>, <code>corollary3_6</code>, <code>exists_carrier</code>, <code>lemma3_12</code>, <code>lemma3_4</code>, <code>lemma3_4_equiv</code>, <code>lemma3_4_surj</code>, <code>lemma3_5</code>, <code>lemma3_9</code>, <code>lemmaC_1</code> |
|  | [Descriptors.lean](Descriptors.lean) | 65 | 4 | 0 | 0 | 4 | 355 (<code>proposition3_20</code>) | 427 (<code>proposition3_20</code>) | — | <code>proposition3_15</code>, <code>proposition3_20</code>, <code>theorem1_1</code>, <code>theorem3_19</code> |
|  | [Hilbert.lean](Hilbert.lean) | 47 | 4 | 0 | 0 | 4 | 181 (<code>definition2_5</code>) | 252 (<code>definition2_5</code>) | — | <code>definition2_5</code>, <code>lemmaD_1</code>, <code>lemmaD_2</code>, <code>propositionD_5</code> |
|  | [Landscape.lean](Landscape.lean) | 32 | 2 | 0 | 0 | 2 | 193 (<code>propositionD_8</code>) | 261 (<code>propositionD_8</code>) | — | <code>propositionD_8</code>, <code>theorem1_2</code> |
|  | [Stability.lean](Stability.lean) | 80 | 8 | 0 | 0 | 8 | 163 (<code>propositionA_6</code>) | 234 (<code>propositionA_6</code>) | — | <code>corollaryE_2</code>, <code>example3_22</code>, <code>example3_22_mass</code>, <code>example3_23</code>, <code>lemmaE_1</code>, <code>propositionA_6</code>, <code>propositionE_3</code>, <code>propositionE_4</code> |
|  | [P2406_07224.lean](../P2406_07224.lean) | 6 | 0 | 0 | 0 | 0 | — | — | — | — |
| **Total / maximum** | | **572** | **32** | **46** | **3** | **29** | **355** (<code>proposition3_20</code>) | **1,029** (<code>sub_le_add_of_nonneg</code>) | | |

The shared **Prefix** is the chapter/section; append **File** to recover the filename. The root
module appears last.

- **Lines** includes blank lines and comments.
- **Statements** counts `theorem`, `lemma` and `instance` commands, including private ones.
- **Defs** counts `def`, `abbrev` and `opaque`; **Types** counts `inductive`, `structure` and
  `class`. Generated declarations, constructors and fields are not counted.
- **`sorry`s** counts explicit tokens outside comments, strings and quoted identifiers.
- **Max statement DAG (statement)** is the size of the largest elaborated theorem type;
  **Max proof DAG (proof)** the largest theorem body (hash-consed expression DAG), each with
  the declaration's name. Both include compiler-generated theorems.
- **Max proof dependency footprint** shows the highest absolute proof/vocabulary DAG ratio among
  sorry-free user-written theorems in the file, excluding projections, Lean-recognized
  automatic declarations and names absent from their reported source location. Each cell links to the selected theorem.
  This measures the chosen proof's dependency footprint, not mathematical value or shortest-proof
  complexity. Both sides recursively include dependencies
  from the work, Mathlib and Lean, counting each declaration once per side. The numerator
  expands proof bodies, dependency types and definitions; the denominator expands the statement
  and its vocabulary (including definition bodies, but excluding theorem proofs). Inductive
  constructors and recursor rules count too. Expression DAG sizes are summed per declaration;
  axioms contribute their types but no proof bodies. The name links to the Lean statement.
- **Theorems with `sorry`** lists declarations (of any kind) whose own term contains `sorryAx`.

Generated by [`scripts/update_stats.py`](../scripts/update_stats.py).

<!-- END GENERATED: stats -->

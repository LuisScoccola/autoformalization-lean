# Stable Vectorization of Multiparameter Persistent Homology using Signed Barcodes as Measures

David Loiseaux, Luis Scoccola, Mathieu Carrière, Magnus Bakke Botnan, and Steve Oudot. [arXiv:2306.03801v2](https://arxiv.org/abs/2306.03801v2).

Build with `lake build P2306_03801`.

The formalization covers Sections 2 and 3 and Appendix A. It does not cover the numerical
experiments of Section 4 and Appendices C and D.

## Main results

<!-- BEGIN GENERATED: main -->

| Result | Lean | Open `sorry` declarations | Status |
|:---|:---|---:|:---|
| Theorem 1 (1.) (Hilbert measure stability) | `theorem1_hilbert` | 1 | open (contains `sorry`) |
| Theorem 1 (2.) (Euler measure stability) | `theorem1_euler` | 1 | open (contains `sorry`) |
| Lemma 1 (Euler measure formula) | `lemma1` | 1 | open (contains `sorry`) |
| Proposition 3 (Hilbert decomposition signed measure) | `proposition3` | 1 | open (contains `sorry`) |
| Theorem 2 (convolution stability) | `theorem2` | 1 | open (contains `sorry`) |
| Theorem 3 (sliced Wasserstein stability) | `theorem3_stability` | 1 | open (contains `sorry`) |
| Theorem 3 (sliced Wasserstein kernel, corrected) | `theorem3_kernel` | 1 | open (contains `sorry`) |

*Open `sorry` declarations* counts distinct declarations in this project that contain `sorry`
and are reached through the result's statement or proof, including the result itself when it
contains `sorry`. A **proved** result uses only `propext`,
`Classical.choice` and `Quot.sound`, unless other axioms are listed.

<!-- END GENERATED: main -->

## Source gaps

<!-- BEGIN GENERATED: gaps -->

| Severity | Where | Kind | Lean | Status | Note |
|:---|:---|:---|:---|:---|:---|
| high | — | error | [`theorem3_kernel`](Sliced.lean#L33) | open (`sorry`) | The source claims `‖Φ(μ) - Φ(ν)‖ ≤ 2 SW^α(μ, ν)`. The proof shows `‖Φ(μ) - Φ(ν)‖² = 2 - 2 k_SW^α(μ, ν) ≤ 2 SW^α(μ, ν)`, with the square that the source omits. `theorem3_printed_counterexample` refutes the printed bound. |
| medium | — | proof gap | [`proposition4`](Convolution.lean#L27) | open (`sorry`) | The proof computes `‖K‖₂² = 1 / (π^{n/2} det(Σ)^{1/2})`, but the value is `1 / (2^n π^{n/2} det(Σ)^{1/2})`. The same factor `2^n` is missing from `⟨K_y, K_z⟩`. The best constant is `2^{n/2}` times smaller, so the printed constant remains valid. |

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
|  | [Basic.lean](Basic.lean) | 113 | 0 | 21 | 0 | 0 | 114 (<code>IsKernelFunction._proof_1</code>) | 134 (<code>IsKernelFunction._proof_1</code>) | — | — |
|  | [Convolution.lean](Convolution.lean) | 46 | 3 | 0 | 0 | 3 | 1,080 (<code>proposition4</code>) | 1,145 (<code>proposition4</code>) | — | <code>proposition4</code>, <code>proposition5</code>, <code>theorem2</code> |
|  | [HilbertMeasure.lean](HilbertMeasure.lean) | 65 | 7 | 0 | 0 | 7 | 133 (<code>proposition2</code>) | 202 (<code>proposition2</code>) | — | <code>example4</code>, <code>hilbertMeasure_spec</code>, <code>lemma3</code>, <code>lemma4</code>, <code>lemma5</code>, <code>proposition2</code>, <code>proposition3</code> |
|  | [PointMeasures.lean](PointMeasures.lean) | 46 | 4 | 0 | 0 | 4 | 191 (<code>proposition1</code>) | 261 (<code>proposition1</code>) | — | <code>proposition1</code>, <code>proposition1_line</code>, <code>remark1_mono</code>, <code>remark1_one</code> |
|  | [Simplicial.lean](Simplicial.lean) | 39 | 3 | 0 | 0 | 3 | 165 (<code>euler_characteristic</code>) | 233 (<code>euler_characteristic</code>) | — | <code>euler_characteristic</code>, <code>lemma1</code>, <code>lemma2</code> |
|  | [Sliced.lean](Sliced.lean) | 57 | 4 | 0 | 0 | 4 | 355 (<code>theorem3_kernel</code>) | 420 (<code>theorem3_kernel</code>) | — | <code>lemma6</code>, <code>theorem3_kernel</code>, <code>theorem3_printed_counterexample</code>, <code>theorem3_stability</code> |
|  | [Stability.lean](Stability.lean) | 39 | 3 | 0 | 0 | 3 | 164 (<code>theorem1_hilbert</code>) | 229 (<code>theorem1_hilbert</code>) | — | <code>presentation_stability</code>, <code>theorem1_euler</code>, <code>theorem1_hilbert</code> |
|  | [P2306_03801.lean](../P2306_03801.lean) | 7 | 0 | 0 | 0 | 0 | — | — | — | — |
| **Total / maximum** | | **412** | **24** | **21** | **0** | **24** | **1,080** (<code>proposition4</code>) | **1,145** (<code>proposition4</code>) | | |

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

# Stable and Consistent Density-Based Clustering via Multiparameter Persistence

Alexander Rolle and Luis Scoccola. [arXiv:2005.09048](https://arxiv.org/abs/2005.09048).

Build with `lake build P2005_09048`.

The formalization covers Sections 2–6 and Appendix A, including the probabilistic consistency
results. Hierarchical clusterings are functions `ℝⁿ → Clustering X`, and parameters that the paper
orders in reverse are negated. Corollary 40 (Gromov–Hausdorff–Wasserstein) is not stated because
Mathlib has no Wasserstein distance. Algorithm 2, Theorem 113 (cited), Lemmas 99, 100, 102, 105,
106, 113–117 and 123, Proposition 71 and Remark 127 are not stated.

## Main results

<!-- BEGIN GENERATED: main -->

| Result | Lean | Open `sorry` declarations | Status |
|:---|:---|---:|:---|
| Theorem 38 (kernel linkage is uniformly continuous) | `theorem38` | 1 | open (contains `sorry`) |
| Corollary 39 (degree-Rips is 2-Lipschitz) | `corollary39` | 1 | open (contains `sorry`) |
| Theorem 58 (λ-linkage is consistent) | `theorem58` | 1 | open (contains `sorry`) |
| Theorem 67 (barcodes of hierarchical clusterings) | `theorem67_exists` | 1 | open (contains `sorry`) |
| Proposition 69 (bottleneck stability) | `proposition69_dist` | 1 | open (contains `sorry`) |
| Theorem 84 (stability of persistence-based flattening) | `theorem84` | 1 | open (contains `sorry`) |
| Theorem 108 (γ-linkage is consistent) | `theorem108` | 1 | open (contains `sorry`) |

*Open `sorry` declarations* counts distinct declarations in this project that contain `sorry`
and are reached through the result's statement or proof, including the result itself when it
contains `sorry`. A **proved** result uses only `propext`,
`Classical.choice` and `Quot.sound`, unless other axioms are listed.

<!-- END GENERATED: main -->

## Source gaps

<!-- BEGIN GENERATED: gaps -->

| Severity | Where | Kind | Lean | Status | Note |
|:---|:---|:---|:---|:---|:---|
| low | — | imprecise | [`comap`](Defs.lean#L97) | formalized | The paper calls `{ψ⁻¹(Cᵢ)}` a clustering, but a preimage can be empty when `ψ` is not surjective. We discard empty preimages. The paper applies `ψ^*` only to the surjective projections of a correspondence, where nothing is discarded. |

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
|  | [Clustering.lean](Clustering.lean) | 68 | 7 | 0 | 0 | 7 | 165 (<code>proposition14</code>) | 235 (<code>proposition14</code>) | — | <code>lemma87</code>, <code>proposition13</code>, <code>proposition14</code>, <code>proposition18_refl</code>, <code>proposition18_symm</code>, <code>proposition18_triangle</code>, <code>proposition21</code> |
|  | [Consistency.lean](Consistency.lean) | 72 | 7 | 0 | 0 | 7 | 315 (<code>lemma92</code>) | 385 (<code>lemma92</code>) | — | <code>lemma101</code>, <code>lemma107</code>, <code>lemma92</code>, <code>lemma96</code>, <code>proposition56</code>, <code>theorem108</code>, <code>theorem58</code> |
|  | [Defs.lean](Defs.lean) | 587 | 2 | 93 | 6 | 0 | 243 (<code>FilteredGraph.mk.injEq</code>) | 1,102 (<code>uniformKernel_integral</code>) | [<code>uniformKernel_integral</code>](Defs.lean#L199) | — |
|  | [Flattening.lean](Flattening.lean) | 81 | 7 | 0 | 0 | 7 | 476 (<code>corollary85</code>) | 540 (<code>corollary85</code>) | — | <code>corollary85</code>, <code>corollary86</code>, <code>lemma120</code>, <code>lemma124</code>, <code>lemma126</code>, <code>proposition83</code>, <code>theorem84</code> |
|  | [Stability.lean](Stability.lean) | 135 | 16 | 1 | 0 | 16 | 257 (<code>lemma89</code>) | 329 (<code>lemma89</code>) | — | <code>corollary39</code>, <code>corollary42_con</code>, <code>corollary42_cov</code>, <code>lemma88</code>, <code>lemma89</code>, <code>proposition43_con</code>, <code>proposition43_cov</code>, <code>proposition44</code>, <code>proposition45</code>, <code>proposition46</code>, <code>proposition47</code>, <code>proposition48</code>, <code>proposition90</code>, <code>proposition91</code>, <code>theorem38</code>, <code>theorem38_uniform</code> |
|  | [Structure.lean](Structure.lean) | 124 | 17 | 0 | 0 | 17 | 125 (<code>lemma125</code>) | 196 (<code>lemma125</code>) | — | <code>corollary118</code>, <code>example65</code>, <code>lemma110</code>, <code>lemma111</code>, <code>lemma119_density</code>, <code>lemma119_lambda</code>, <code>lemma125</code>, <code>lemma73</code>, <code>lemma78</code>, <code>lemma81</code>, <code>proposition121</code>, <code>proposition121_self</code>, <code>proposition69</code>, <code>proposition69_dist</code>, <code>proposition74</code>, <code>theorem67_exists</code>, <code>theorem67_unique</code> |
|  | [P2005_09048.lean](../P2005_09048.lean) | 6 | 0 | 0 | 0 | 0 | — | — | — | — |
| **Total / maximum** | | **1,073** | **56** | **94** | **6** | **54** | **476** (<code>corollary85</code>) | **1,102** (<code>uniformKernel_integral</code>) | | |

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

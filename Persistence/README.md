# Shared persistence library

Common definitions and results used by more than one formalized work. `Persistence.Modules` provides common definitions for persistence modules and their resolutions.

## Main results

<!-- BEGIN GENERATED: main -->

| Result | Lean | Open `sorry` declarations | Status |
|:---|:---|---:|:---|
| Free-module lifting (2410.22242, Lemma 2.4) | [`lemma2_4`](Modules.lean#L168) | 0 | **proved** |

*Open `sorry` declarations* counts distinct declarations in this project that contain `sorry`
and are reached through the result's statement or proof, including the result itself when it
contains `sorry`. A **proved** result uses only `propext`,
`Classical.choice` and `Quot.sound`, unless other axioms are listed. A **partial** result covers
only the stated portion of the source result and is not counted as proved in the index.

<!-- END GENERATED: main -->

## Formalization gaps

<!-- BEGIN GENERATED: gaps -->

_No gaps recorded yet._

<!-- END GENERATED: gaps -->

## Changes from sources

<!-- BEGIN GENERATED: changes -->

_No changes recorded yet._

<!-- END GENERATED: changes -->

## Proof statistics

<!-- BEGIN GENERATED: stats -->

| Prefix | File | Lines | Statements | Defs | Types | `sorry`s | Max statement DAG (statement) | Max proof DAG (proof) | Max proof dependency footprint | Theorems with `sorry` |
|:---|:---|---:|---:|---:|---:|---:|:---|:---|:---|:---|
|  | [Basic.lean](Basic.lean) | 135 | 6 | 29 | 3 | 0 | 1,030 (<code>P2112_11901.AsymInterleaving.mk.inj</code>) | 2,197 (<code>P2112_11901.AsymInterleaving.mk.injEq</code>) | — | — |
|  | [ExactClass.lean](ExactClass.lean) | 135 | 3 | 16 | 4 | 0 | 648 (<code>P2208_00300.FiniteRelativeResolution.mk.injEq</code>) | 2,154 (<code>P2208_00300.FiniteRelativeResolution.mk.injEq</code>) | [<code>P2208_00300.ConvexSupport.value_coe_eq_zero</code>](ExactClass.lean#L27) | — |
|  | [FinitePresentation.lean](FinitePresentation.lean) | 16 | 0 | 2 | 0 | 0 | — | — | — | — |
|  | [FreeCoefficients.lean](FreeCoefficients.lean) | 91 | 3 | 0 | 1 | 0 | 840 (<code>P2112_11901.FreeInterleavingCoefficients.mk.inj</code>) | 4,022 (<code>P2112_11901.exists_evaluatedCoefficients</code>) | [<code>P2112_11901.free_pointwiseFinite_iff</code>](FreeCoefficients.lean#L20) | — |
|  | [FreeMatching.lean](FreeMatching.lean) | 175 | 11 | 1 | 0 | 0 | 362 (<code>P2112_11901.exists_column_ne_zero</code>) | 4,047 (<code>P2112_11901.free_hall_of_radius</code>) | [<code>P2112_11901.free_matching_of_radius</code>](FreeMatching.lean#L112) | — |
|  | [Interleaving.lean](Interleaving.lean) | 242 | 15 | 0 | 0 | 0 | 713 (<code>P2112_11901.biproduct_round_trip</code>) | 2,774 (<code>P2112_11901.biproduct_round_trip</code>) | [<code>P2112_11901.asymInterleaving_biproduct</code>](Interleaving.lean#L186) | — |
|  | [Intervals.lean](Intervals.lean) | 290 | 7 | 9 | 1 | 0 | 352 (<code>P2112_11901.intervalMap_coe</code>) | 10,894 (<code>P2112_11901.intervalMultiplicity_le</code>) | [<code>P2112_11901.intervalMultiplicity_le</code>](Intervals.lean#L109) | — |
|  | [Modules.lean](Modules.lean) | 799 | 42 | 23 | 1 | 0 | 1,374 (<code>step_full</code>) | 39,792 (<code>exists_min_res</code>) | [<code>lemma2_5</code>](Modules.lean#L242) | — |
|  | [Rank.lean](Rank.lean) | 23 | 1 | 2 | 0 | 0 | 273 (<code>P2208_00300.rankAtOfFinite_eq_rankAt</code>) | 263 (<code>P2208_00300.rankAtOfFinite_eq_rankAt</code>) | [<code>P2208_00300.rankAtOfFinite_eq_rankAt</code>](Rank.lean#L19) | — |
|  | [Relative.lean](Relative.lean) | 943 | 45 | 15 | 3 | 0 | 1,186 (<code>P2112_11901.relPullbacksInterleave</code>) | 15,652 (<code>P2112_11901.relFreeSumIso</code>) | [<code>P2112_11901.relUnshiftedInterleaved</code>](Relative.lean#L831) | — |
|  | [Simplicial.lean](Simplicial.lean) | 165 | 3 | 9 | 2 | 0 | 306 (<code>P2505_13412.FiniteSimplicialComplex.erase._proof_2</code>) | 7,451 (<code>P2505_13412.SimplicialFiltration.diff_squared</code>) | [<code>P2505_13412.SimplicialFiltration.erase_sign_swap</code>](Simplicial.lean#L63) | — |
|  | [Spread.lean](Spread.lean) | 35 | 0 | 9 | 1 | 0 | 88 (<code>P2506_01828.Spread.mk.sizeOf_spec</code>) | 114 (<code>P2506_01828.Spread.mk.injEq</code>) | — | — |
|  | [Persistence.lean](../Persistence.lean) | 12 | 0 | 0 | 0 | 0 | — | — | — | — |
| **Total / maximum** | | **3,061** | **136** | **115** | **16** | **0** | **1,374** (<code>step_full</code>) | **39,792** (<code>exists_min_res</code>) | | |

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

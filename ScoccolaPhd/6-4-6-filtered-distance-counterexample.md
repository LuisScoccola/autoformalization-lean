# Counterexample to Theorem 6.4.6

The claimed equality fails even for the canonical locally persistent structure on dissimilarity-valued diagrams, with `v = (1, 1)`.
Lean records the example as `ghInterleaving_filteredDist_counterexample` and the valid direction as `ghInterleaving_le_filteredDist`.
The corrected equality `ghInterleaving_birthPreserving_eq_filteredDist` restricts covers to lifts with the same birth grade as their images and remains unproved.

Let `X = {a, b}` have `d(a, b) = 1`, with filtration values `f(a) = 0` and `f(b) = 10`.
Let `Y = {y}` have filtration value `f(y) = 0`. Sublevel sets use strict inequalities.

Every correspondence between `X` and `Y` contains both `(a, y)` and `(b, y)`. Its spatial
distortion is `1` and its filtration distortion is `10`, so `FFMet.dist X Y = 10`.

Define a dissimilarity-valued diagram `V` on two possible vertices `u, v`:

- `V(r)` is empty for `r ≤ 0`;
- `V(r) = {u}` for `0 < r ≤ 9`;
- `V(r) = {u, v}` for `9 < r`.

Every distance in `V(r)` is zero, and its structure maps are inclusions. Sending every
vertex to `y` gives a natural transformation `V → Y.sublevel`. At every parameter this
map is surjective and distance preserving, so it is levelwise acyclic.

The following maps give a `1`-interleaving between `X.sublevel` and `V`:

- `X.sublevel(r) → V(r + 1)` sends `a ↦ u` and `b ↦ v` when present;
- `V(r) → X.sublevel(r + 1)` sends `u ↦ a` and `v ↦ b` when present.

The second map is well defined on `v` because `r > 9` implies `r + 1 > 10`. Both maps
are natural. The first does not increase distances, and the second increases them by
at most `1`. Their shifted composites are exactly the structure maps to parameter `r + 2`.

Consequently, replacing `Y.sublevel` by its acyclic cover `V` gives quotient interleaving
distance at most `1`, while the claimed equal quantity is `10`.

The invalid step in the source proof is on thesis page 142: equality of images under an
acyclic map does not identify two distinct, distance-zero lifts. Here `u` and `v` have
the same image `y`, while only `u` exists at early parameters.

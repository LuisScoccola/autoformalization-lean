import P2411_19319.Prop51Iso
import P2411_19319.Prop51Indec

/-!
# 2411.19319, Section 5: Proposition 5.1

Source: arXiv:2411.19319v2, pages 15–16.
-/

open CategoryTheory Limits

noncomputable section

namespace P2411_19319

variable (k : Type) [Field k]

/-- Proposition 5.1 (p. 15), correctness.

**Change.** Proves correctness for the version of Algorithm 1 that also checks `f_T(x) = f_T(y)` in line 9. -/
theorem prop5_1 : Alg1Correct k true :=
  fun Q T sel h => ⟨prop5_1_iso k Q T sel h, prop5_1_indec k Q T sel h⟩

end P2411_19319

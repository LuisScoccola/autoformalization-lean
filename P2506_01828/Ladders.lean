import P2506_01828.Stabilization

open P2208_00300
open scoped ENat

noncomputable section

namespace P2506_01828

/-- The two endpoint certificates needed for Corollary D over any field. -/
theorem ladder_dim_endpoints {k : Type} [Field k] :
    spreadGlobalDim (Fin 4 × Fin 2) k = 2 ∧ spreadGlobalDim (Fin 9 × Fin 2) k = 2 := by
  sorry

/-- AENY23, Example 4.10. The two finite computations needed for stabilization over the binary field. -/
theorem ladder_dim_binary_endpoints :
    spreadGlobalDim (Fin 4 × Fin 2) (ZMod 2) = 2 ∧
    spreadGlobalDim (Fin 9 × Fin 2) (ZMod 2) = 2 := by
  sorry

/-- Corollary D over the field used in the cited computations. -/
theorem corollaryD_binary (t : ℕ) (ht : 4 ≤ t) : spreadGlobalDim (Fin t × Fin 2) (ZMod 2) = 2 := by
  sorry

/-- Corollary D. **Gap (proof gap).** AENY23, Example 4.10 computes only over the binary field. The printed statement needs field-independent endpoint calculations. -/
theorem corollaryD {k : Type} [Field k] (t : ℕ) (ht : 4 ≤ t) : spreadGlobalDim (Fin t × Fin 2) k = 2 := by
  sorry

end P2506_01828

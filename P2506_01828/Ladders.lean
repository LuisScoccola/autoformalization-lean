import P2506_01828.Stabilization
import P2506_01828.LadderCertificate.WidthFour.Lower
import P2506_01828.LadderCertificate.WidthNine.SweepUpperEndpoint

open P2208_00300
open scoped ENat

noncomputable section

namespace P2506_01828

/-- The two endpoint certificates needed for Corollary D over any field. -/
theorem ladder_dim_endpoints {k : Type} [Field k] :
    spreadGlobalDim (Fin 4 × Fin 2) k = 2 ∧ spreadGlobalDim (Fin 9 × Fin 2) k = 2 := by
  have h4 := LadderCertificate.WidthFour.lower_bound k
  have h9 := LadderCertificate.WidthNine.spreadGlobalDim_le_two k
  have h49 : spreadGlobalDim (Fin 4 × Fin 2) k ≤ spreadGlobalDim (Fin 9 × Fin 2) k :=
    spreadGlobalDim_mono (OrderEmbedding.ofMapLEIff
      (fun x : Fin 4 × Fin 2 => (Fin.castLE (by decide : 4 ≤ 9) x.1, x.2)) (fun _ _ => Iff.rfl))
  exact ⟨le_antisymm (h49.trans h9) h4, le_antisymm h9 (h4.trans h49)⟩

private theorem ladder_dim_le {k : Type} [Field k] {s t : ℕ} (h : s ≤ t) :
    spreadGlobalDim (Fin s × Fin 2) k ≤ spreadGlobalDim (Fin t × Fin 2) k :=
  spreadGlobalDim_mono (OrderEmbedding.ofMapLEIff
    (fun x : Fin s × Fin 2 => (Fin.castLE h x.1, x.2)) (fun _ _ => Iff.rfl))

private theorem ladder_dim_of_endpoints {k : Type} [Field k]
    (h4 : spreadGlobalDim (Fin 4 × Fin 2) k = 2)
    (h9 : spreadGlobalDim (Fin 9 × Fin 2) k = 2)
    (t : ℕ) (ht : 4 ≤ t) : spreadGlobalDim (Fin t × Fin 2) k = 2 := by
  by_cases h : t ≤ 9
  · exact le_antisymm ((ladder_dim_le h).trans_eq h9) (h4.ge.trans (ladder_dim_le ht))
  · exact (corollaryE (k := k) 2 t (by decide) (le_of_not_ge h)).trans h9

/-- AENY23, Example 4.10. The two finite computations needed for stabilization over the binary field. -/
theorem ladder_dim_binary_endpoints :
    spreadGlobalDim (Fin 4 × Fin 2) (ZMod 2) = 2 ∧
    spreadGlobalDim (Fin 9 × Fin 2) (ZMod 2) = 2 := by
  exact ladder_dim_endpoints

/-- Corollary D over the field used in the cited computations. -/
theorem corollaryD_binary (t : ℕ) (ht : 4 ≤ t) : spreadGlobalDim (Fin t × Fin 2) (ZMod 2) = 2 := by
  exact ladder_dim_of_endpoints ladder_dim_binary_endpoints.1 ladder_dim_binary_endpoints.2 t ht

/-- Corollary D. **Gap (proof gap).** AENY23, Example 4.10 computes only over the binary field. The printed statement needs field-independent endpoint calculations. -/
theorem corollaryD {k : Type} [Field k] (t : ℕ) (ht : 4 ≤ t) : spreadGlobalDim (Fin t × Fin 2) k = 2 := by
  exact ladder_dim_of_endpoints ladder_dim_endpoints.1 ladder_dim_endpoints.2 t ht

end P2506_01828

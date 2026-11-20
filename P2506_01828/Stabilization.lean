import P2506_01828.SupportControl

open CategoryTheory P2410_22242 P2208_00300
open scoped Classical ENat

noncomputable section

namespace P2506_01828

variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {k : Type} [Field k]

def stabilizedDim (k : Type) [Field k] (Q : Type) [PartialOrder Q] : ℕ∞ :=
  ⨆ m : ℕ, spreadGlobalDim (Fin m × Q) k

/-- Theorem C, grid case. The supremum is realized at the stated chain length. -/
theorem theoremC_grid {G : Type} [PartialOrder G] [Finite G] (hG : IsGrid G) :
    stabilizedDim k G = spreadGlobalDim (Fin (1 + 4 * Nat.card G) × G) k := by
  sorry

/-- Theorem C. The spread-global dimensions of finite chain products are uniformly finite. -/
theorem theoremC [Finite Q] : stabilizedDim k Q < ⊤ := by
  sorry

/-- Corollary E. For a fixed positive second chain length, the function stabilizes by one plus four times that length. -/
theorem corollaryE (m t : ℕ) (hm : 1 ≤ m) (ht : 1 + 4 * m ≤ t) :
    spreadGlobalDim (Fin t × Fin m) k = spreadGlobalDim (Fin (1 + 4 * m) × Fin m) k := by
  sorry

/-- Corollary F. The same finite bound controls an arbitrary chain times a finite grid. -/
theorem corollaryF {G T : Type} [PartialOrder G] [Finite G] [LinearOrder T] (hG : IsGrid G) :
    spreadGlobalDim (T × G) k ≤ stabilizedDim k G ∧ stabilizedDim k G < ⊤ := by
  sorry

def Question1 (k : Type) [Field k] : Prop :=
  ∀ (Q T : Type) [PartialOrder Q] [Finite Q] [LinearOrder T],
    spreadGlobalDim (T × Q) k < ⊤

end P2506_01828

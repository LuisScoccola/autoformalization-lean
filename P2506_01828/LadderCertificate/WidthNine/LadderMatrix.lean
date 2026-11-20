import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Exact.Basic

open Matrix

namespace P2506_01828.LadderCertificate.WidthNine

def literal {r c : ℕ} (entries : Array (Array ℤ)) : Matrix (Fin r) (Fin c) ℤ :=
  fun i j => (entries[i.val]!)[j.val]!

theorem exact_of_contract {k : Type*} [Field k] {a b c : ℕ}
    (D : Matrix (Fin a) (Fin b) ℤ) (E : Matrix (Fin b) (Fin c) ℤ)
    (H : Matrix (Fin b) (Fin a) ℤ) (J : Matrix (Fin c) (Fin b) ℤ)
    (zero : D * E = 0) (contract : E * J + H * D = 1) :
    Function.Exact (E.map (Int.castRingHom k)).mulVecLin
      (D.map (Int.castRingHom k)).mulVecLin := by
  let φ := Int.castRingHom k
  change Function.Exact (E.map φ).mulVecLin (D.map φ).mulVecLin
  have hzero : D.map φ * E.map φ = 0 := by
    rw [← Matrix.map_mul (f := φ), zero]
    ext i j
    exact φ.map_zero
  have hcontract : E.map φ * J.map φ + H.map φ * D.map φ = 1 := by
    rw [← Matrix.map_mul (f := φ), ← Matrix.map_mul (f := φ),
      ← Matrix.map_add φ φ.map_add, contract, Matrix.map_one φ φ.map_zero φ.map_one]
  intro y
  change D.map φ *ᵥ y = 0 ↔ y ∈ Set.range (fun z => E.map φ *ᵥ z)
  constructor
  · intro hy
    refine ⟨J.map φ *ᵥ y, ?_⟩
    have h := congrArg (fun M : Matrix (Fin b) (Fin b) k => M *ᵥ y) hcontract
    simpa only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.one_mulVec,
      hy, Matrix.mulVec_zero, add_zero] using h
  · rintro ⟨z, rfl⟩
    rw [Matrix.mulVec_mulVec, hzero, Matrix.zero_mulVec]

end P2506_01828.LadderCertificate.WidthNine

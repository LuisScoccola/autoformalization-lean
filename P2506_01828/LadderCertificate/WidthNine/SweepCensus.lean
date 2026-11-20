import P2506_01828.LadderCertificate.WidthNine.SweepShapes
import P2506_01828.LadderCertificate.WidthNine.SweepHom

namespace P2506_01828.LadderCertificate.WidthNine
set_option maxRecDepth 10000
set_option maxHeartbeats 0
theorem census_eq : census = (shapes 9).map Subtype.val := by decide +kernel
theorem mem_census (u : Shape 9) (hu : u.Valid) : u ∈ census := by
  rw [census_eq]
  exact List.mem_map.mpr ⟨⟨u, hu⟩, mem_shapes ⟨u, hu⟩, rfl⟩
theorem Certificate.hom_exact_valid (c : Certificate census)
    (k : Type) [Field k] (u : Shape 9) (hu : u.Valid) : c.series.HomExact u k :=
  c.hom_exact k (mem_census u hu)
end P2506_01828.LadderCertificate.WidthNine

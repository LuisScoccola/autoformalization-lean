import P2506_01828.LadderCertificate.WidthNine.SweepCore
import P2506_01828.LadderCertificate.WidthNine.ScalarBridge
import P2506_01828.LadderCertificate.WidthNine.HomEndpoints

namespace P2506_01828.LadderCertificate.WidthNine

theorem Certificate.windows_exact {census : List (Shape 9)} (c : Certificate census)
    (k : Type) [Field k] {u : Shape 9} (h : u ∈ census) :
    ∀ p ∈ c.series.windows u, denseExact k p.1 p.2 := by
  rw [← c.covers] at h
  obtain ⟨⟨v, profile⟩, hm, (he : v = u)⟩ := List.mem_map.mp h
  subst v
  exact verifyFastWindow_exact k _ profile.blocks
    (List.all_eq_true.mp c.windows_ok (u, profile) hm)
    (fun b hb => scalarCheck_check b (List.all_eq_true.mp profile.scalar_ok b hb))

theorem Certificate.hom_exact {census : List (Shape 9)} (c : Certificate census)
    (k : Type) [Field k] {u : Shape 9} (h : u ∈ census) : c.series.HomExact u k :=
  c.series.homExact u (c.windows_exact k h)

theorem Certificate.summand_valid {census : List (Shape 9)} (c : Certificate census)
    (s : FastStep 9) (hs : s ∈ c.series.steps) (u : Shape 9) (hu : u ∈ s.summands.toList) :
    u.Valid :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp c.valid s hs) u hu)


end P2506_01828.LadderCertificate.WidthNine

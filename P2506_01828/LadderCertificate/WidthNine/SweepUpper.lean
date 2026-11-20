import P2506_01828.LadderCertificate.WidthNine.FastUpperComplete
import P2506_01828.LadderCertificate.WidthNine.SweepCensus

open P2506_01828

namespace P2506_01828.LadderCertificate.WidthNine

theorem Certificate.resolution (c : Certificate census) (k : Type) [Field k] (hr : c.series.target.Valid) :
    AmbientSimpleResolution (k := k) (c.series.target.asSpread hr) 4 :=
  c.series.ambientSimpleResolution_of_windows hr
    (fun s hs u hu => c.summand_valid s hs u (Array.mem_toList_iff.mpr hu))
    (fun u hu => c.windows_exact k (mem_census u hu)) 4 c.degree (by decide)

theorem spreadGlobalDim_le_two_of_coverage (k : Type) [Field k]
    (coverage : ∀ t : Shape 9, t.Valid → ∃ c : Certificate census, c.series.target = t) :
    spreadGlobalDim (Grade 9) k ≤ 2 := by
  apply spreadGlobalDim_le_of_fastWindows 2
  intro T hT
  obtain ⟨c, hc⟩ := coverage T hT
  exact ⟨c.series, hc, c.degree, fun s hs t ht => c.summand_valid s hs t (Array.mem_toList_iff.mpr ht),
    fun u hu => c.windows_exact k (mem_census u hu)⟩

end P2506_01828.LadderCertificate.WidthNine

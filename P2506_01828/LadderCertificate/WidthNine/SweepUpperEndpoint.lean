import P2506_01828.LadderCertificate.WidthNine.SweepUpper
import P2506_01828.LadderCertificate.WidthNine.SweepEndpoint

open P2506_01828

namespace P2506_01828.LadderCertificate.WidthNine

theorem spreadGlobalDim_le_two (k : Type) [Field k] : spreadGlobalDim (Grade 9) k ≤ 2 :=
  spreadGlobalDim_le_two_of_coverage k (fun t ht => by
    obtain ⟨c, hc, _⟩ := endpoint k t ht
    exact ⟨c, hc⟩)

end P2506_01828.LadderCertificate.WidthNine

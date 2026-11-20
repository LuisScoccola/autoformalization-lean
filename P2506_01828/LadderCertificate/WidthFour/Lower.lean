import P2506_01828.LadderCertificate.WidthFour.Endpoint
import P2506_01828.LadderCertificate.WidthFour.Tests0
import P2506_01828.LadderCertificate.WidthFour.Tests1
import P2506_01828.LadderCertificate.WidthFour.Tests2
import P2506_01828.LadderCertificate.WidthFour.Tests3
import P2506_01828.LadderCertificate.WidthFour.Tests4
import P2506_01828.LadderCertificate.WidthFour.Tests5
import P2506_01828.LadderCertificate.WidthFour.Tests6

open CategoryTheory P2506_01828
namespace P2506_01828.LadderCertificate.WidthFour

theorem lower_bound (k : Type) [Field k] : 2 ≤ spreadGlobalDim Grade k := by
  refine lower_bound_of_mask_tests ?_ ?_ Test54.diagonal
  · intro m h hm
    simp only [lowerMasks, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Test1.exactTest
    · exact Test2.exactTest
    · exact Test3.exactTest
    · exact Test4.exactTest
    · exact Test6.exactTest
    · exact Test7.exactTest
    · exact Test8.exactTest
    · exact Test12.exactTest
    · exact Test14.exactTest
    · exact Test15.exactTest
    · exact Test16.exactTest
    · exact Test17.exactTest
    · exact Test19.exactTest
    · exact Test23.exactTest
    · exact Test31.exactTest
    · exact Test32.exactTest
    · exact Test34.exactTest
    · exact Test38.exactTest
    · exact Test46.exactTest
    · exact Test48.exactTest
    · exact Test50.exactTest
    · exact Test51.exactTest
    · exact Test54.exactTest
    · exact Test55.exactTest
    · exact Test62.exactTest
    · exact Test63.exactTest
    · exact Test64.exactTest
    · exact Test68.exactTest
    · exact Test76.exactTest
    · exact Test96.exactTest
    · exact Test100.exactTest
    · exact Test102.exactTest
    · exact Test108.exactTest
    · exact Test110.exactTest
    · exact Test112.exactTest
    · exact Test116.exactTest
    · exact Test118.exactTest
    · exact Test119.exactTest
    · exact Test124.exactTest
    · exact Test126.exactTest
    · exact Test127.exactTest
    · exact Test128.exactTest
    · exact Test136.exactTest
    · exact Test192.exactTest
    · exact Test200.exactTest
    · exact Test204.exactTest
    · exact Test224.exactTest
    · exact Test232.exactTest
    · exact Test236.exactTest
    · exact Test238.exactTest
    · exact Test240.exactTest
    · exact Test248.exactTest
    · exact Test252.exactTest
    · exact Test254.exactTest
    · exact Test255.exactTest
  · intro m h hne hm
    simp only [lowerMasks, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Test1.surj
    · exact Test2.surj
    · exact Test3.surj
    · exact Test4.surj
    · exact Test6.surj
    · exact Test7.surj
    · exact Test8.surj
    · exact Test12.surj
    · exact Test14.surj
    · exact Test15.surj
    · exact Test16.surj
    · exact Test17.surj
    · exact Test19.surj
    · exact Test23.surj
    · exact Test31.surj
    · exact Test32.surj
    · exact Test34.surj
    · exact Test38.surj
    · exact Test46.surj
    · exact Test48.surj
    · exact Test50.surj
    · exact Test51.surj
    · exact (hne rfl).elim
    · exact Test55.surj
    · exact Test62.surj
    · exact Test63.surj
    · exact Test64.surj
    · exact Test68.surj
    · exact Test76.surj
    · exact Test96.surj
    · exact Test100.surj
    · exact Test102.surj
    · exact Test108.surj
    · exact Test110.surj
    · exact Test112.surj
    · exact Test116.surj
    · exact Test118.surj
    · exact Test119.surj
    · exact Test124.surj
    · exact Test126.surj
    · exact Test127.surj
    · exact Test128.surj
    · exact Test136.surj
    · exact Test192.surj
    · exact Test200.surj
    · exact Test204.surj
    · exact Test224.surj
    · exact Test232.surj
    · exact Test236.surj
    · exact Test238.surj
    · exact Test240.surj
    · exact Test248.surj
    · exact Test252.surj
    · exact Test254.surj
    · exact Test255.surj

end P2506_01828.LadderCertificate.WidthFour

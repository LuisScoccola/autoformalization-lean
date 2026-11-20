import P2506_01828.LadderCertificate.WidthNine.SweepShapes
import P2506_01828.LadderCertificate.WidthNine.SweepProfiles

namespace P2506_01828.LadderCertificate.WidthNine.B028
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace T15888
def series : FastSeries 9 := ⟨s220, [⟨#[s340, s221], #[[⟨0, 0, 15376, 1⟩], [⟨0, 0, 15888, 1⟩]]⟩, ⟨#[s341], #[[⟨0, 0, 15376, -1⟩, ⟨1, 0, 15408, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p3, p3, p3, p3, p3, p3, p3, p3, p4]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p4, p4, p4, p3, p3, p3, p3, p3, p3]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p3, p3, p3, p3, p1, p1, p1, p1, p1]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p3, p3, p3, p5, p5, p5, p5, p5, p3]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p3, p5, p5, p5, p5, p5, p3, p5, p5]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p5, p5, p5, p5, p5, p5, p5, p5, p3]
theorem c8_ok : c8.all (verify series) = true := by decide +kernel
def c9 : List Evaluation := a9.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c9_ok : c9.all (verify series) = true := by decide +kernel
def c10 : List Evaluation := a10.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c10_ok : c10.all (verify series) = true := by decide +kernel
def c11 : List Evaluation := a11.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c11_ok : c11.all (verify series) = true := by decide +kernel
def c12 : List Evaluation := a12.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c12_ok : c12.all (verify series) = true := by decide +kernel
def c13 : List Evaluation := a13.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c13_ok : c13.all (verify series) = true := by decide +kernel
def c14 : List Evaluation := a14.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c14_ok : c14.all (verify series) = true := by decide +kernel
def c15 : List Evaluation := a15.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c15_ok : c15.all (verify series) = true := by decide +kernel
def c16 : List Evaluation := a16.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c16_ok : c16.all (verify series) = true := by decide +kernel
def c17 : List Evaluation := a17.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c17_ok : c17.all (verify series) = true := by decide +kernel
def c18 : List Evaluation := a18.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c18_ok : c18.all (verify series) = true := by decide +kernel
def c19 : List Evaluation := a19.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c19_ok : c19.all (verify series) = true := by decide +kernel
def c20 : List Evaluation := a20.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c20_ok : c20.all (verify series) = true := by decide +kernel
def c21 : List Evaluation := a21.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c21_ok : c21.all (verify series) = true := by decide +kernel
def c22 : List Evaluation := a22.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p3, p3, p3, p3, p0, p1, p1, p1, p1]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p1, p1, p1, p1, p1, p1, p1, p1, p1]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p1, p14, p14, p14, p14, p14, p14, p14, p14]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p14, p14, p1, p1, p1, p1, p1, p1, p1]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p1, p1, p1, p3, p3, p3, p3, p3, p3]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p3, p3, p3, p3, p3, p3, p3, p1, p5]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p5, p5, p5, p5, p5, p5, p5, p5, p5]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p5, p5, p5, p5, p48, p48, p48, p48, p48]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p48, p48, p48, p48, p48, p5, p5, p5, p5]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p5, p5, p5, p5, p5, p5, p3, p3, p3]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p3, p1, p5, p5, p5, p5, p5, p5, p5]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p5, p5, p5, p5, p5, p5, p5, p48, p48]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p48, p48, p48, p48, p48, p48, p48, p48, p5]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p5, p5, p5, p5, p5, p5, p5, p5, p5]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p3, p3, p3, p1, p5, p5, p5, p5, p5]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p5, p5, p5, p5, p5, p5, p5, p5, p5]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p48, p48, p48, p48, p48, p48, p48, p48, p48]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p48, p5, p5, p5, p5, p5, p5, p5, p5]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p5, p5, p1, p5, p5, p5, p5, p5, p5]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p5, p5, p5, p5, p5, p5, p5, p5, p48]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p48, p48, p48, p48, p48, p48, p48, p48, p48]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p5, p5, p5, p5, p5, p5, p5, p5, p5]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p5, p4, p4, p4, p4, p4, p4, p4, p4]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p4, p4, p3, p3, p3, p3, p3, p3, p3]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c63_ok : c63.all (verify series) = true := by decide +kernel
def c64 : List Evaluation := a64.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c64_ok : c64.all (verify series) = true := by decide +kernel
def evaluations : List Evaluation := [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47, c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59, c60, c61, c62, c63, c64].flatten
def cert : Certificate census where
  series := series
  evaluations := evaluations
  windows_ok := by
    simp only [evaluations, List.flatten_cons, List.flatten_nil, List.all_append,
      List.all_nil, Bool.true_and, c0_ok, c1_ok, c2_ok, c3_ok, c4_ok, c5_ok, c6_ok, c7_ok, c8_ok, c9_ok, c10_ok, c11_ok, c12_ok, c13_ok, c14_ok, c15_ok, c16_ok, c17_ok, c18_ok, c19_ok, c20_ok, c21_ok, c22_ok, c23_ok, c24_ok, c25_ok, c26_ok, c27_ok, c28_ok, c29_ok, c30_ok, c31_ok, c32_ok, c33_ok, c34_ok, c35_ok, c36_ok, c37_ok, c38_ok, c39_ok, c40_ok, c41_ok, c42_ok, c43_ok, c44_ok, c45_ok, c46_ok, c47_ok, c48_ok, c49_ok, c50_ok, c51_ok, c52_ok, c53_ok, c54_ok, c55_ok, c56_ok, c57_ok, c58_ok, c59_ok, c60_ok, c61_ok, c62_ok, c63_ok, c64_ok]
  covers := by decide +kernel
  degree := by decide +kernel
  valid := by decide +kernel
end T15888
namespace T15920
def series : FastSeries 9 := ⟨s221, [⟨#[s225, s341, s222], #[[⟨0, 0, 15920, 1⟩], [⟨0, 0, 15408, 1⟩], [⟨0, 0, 15920, 1⟩]]⟩, ⟨#[s345, s226, s342, s235], #[[⟨0, 0, 31792, -1⟩, ⟨1, 0, 15408, 1⟩], [⟨0, 0, 32304, -1⟩, ⟨2, 0, 15984, 1⟩], [⟨1, 0, 15408, -1⟩, ⟨2, 0, 15472, 1⟩], [⟨0, 0, 32288, -1⟩, ⟨1, 0, 32, 1⟩, ⟨2, 0, 15872, 1⟩]]⟩, ⟨#[s346, s355, s236], #[[⟨0, 0, 31792, 1⟩, ⟨1, 0, 31856, -1⟩, ⟨2, 0, 15472, 1⟩], [⟨0, 0, 31776, -1⟩, ⟨2, 0, 15360, -1⟩, ⟨3, 0, 31776, 1⟩], [⟨1, 0, 32352, -1⟩, ⟨2, 0, 96, 1⟩, ⟨3, 0, 32288, 1⟩]]⟩, ⟨#[s356], #[[⟨0, 0, 31840, -1⟩, ⟨1, 0, 31776, -1⟩, ⟨2, 0, 31840, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p49, p49, p49, p49, p49, p49, p49, p49, p50]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p51, p51, p51, p52, p52, p52, p49, p49, p49]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p49, p49, p49, p49, p50, p53, p53, p53, p53]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p49, p49, p49, p51, p54, p54, p54, p54, p49]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p49, p51, p54, p54, p54, p54, p49, p51, p54]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p54, p54, p54, p51, p54, p54, p54, p54, p55]
theorem c8_ok : c8.all (verify series) = true := by decide +kernel
def c9 : List Evaluation := a9.zip [p55, p55, p55, p49, p49, p49, p49, p49, p49]
theorem c9_ok : c9.all (verify series) = true := by decide +kernel
def c10 : List Evaluation := a10.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c10_ok : c10.all (verify series) = true := by decide +kernel
def c11 : List Evaluation := a11.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c11_ok : c11.all (verify series) = true := by decide +kernel
def c12 : List Evaluation := a12.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c12_ok : c12.all (verify series) = true := by decide +kernel
def c13 : List Evaluation := a13.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c13_ok : c13.all (verify series) = true := by decide +kernel
def c14 : List Evaluation := a14.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c14_ok : c14.all (verify series) = true := by decide +kernel
def c15 : List Evaluation := a15.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c15_ok : c15.all (verify series) = true := by decide +kernel
def c16 : List Evaluation := a16.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c16_ok : c16.all (verify series) = true := by decide +kernel
def c17 : List Evaluation := a17.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c17_ok : c17.all (verify series) = true := by decide +kernel
def c18 : List Evaluation := a18.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c18_ok : c18.all (verify series) = true := by decide +kernel
def c19 : List Evaluation := a19.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c19_ok : c19.all (verify series) = true := by decide +kernel
def c20 : List Evaluation := a20.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c20_ok : c20.all (verify series) = true := by decide +kernel
def c21 : List Evaluation := a21.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c21_ok : c21.all (verify series) = true := by decide +kernel
def c22 : List Evaluation := a22.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p49, p49, p49, p49, p49, p56, p50, p50, p50]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p50, p51, p51, p51, p51, p51, p51, p51, p51]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p51, p57, p58, p58, p58, p58, p58, p58, p58]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p58, p58, p59, p59, p59, p59, p59, p59, p53]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p53, p53, p53, p49, p49, p49, p49, p49, p49]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p49, p49, p49, p49, p49, p49, p49, p49, p50]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p51, p51, p51, p51, p60, p60, p60, p60, p60]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p60, p60, p60, p60, p61, p62, p62, p62, p62]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p62, p62, p62, p62, p62, p63, p63, p63, p63]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p63, p63, p54, p54, p54, p54, p49, p49, p49]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p49, p49, p50, p51, p51, p51, p51, p60, p60]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p60, p60, p60, p60, p60, p60, p60, p61, p62]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p62, p62, p62, p62, p62, p62, p62, p62, p63]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p63, p63, p63, p63, p63, p54, p54, p54, p54]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p49, p49, p49, p49, p50, p51, p51, p51, p51]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p60, p60, p60, p60, p60, p60, p60, p60, p60]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p61, p62, p62, p62, p62, p62, p62, p62, p62]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p62, p63, p63, p63, p63, p63, p63, p54, p54]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p54, p54, p49, p50, p51, p51, p51, p51, p60]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p60, p60, p60, p60, p60, p60, p60, p60, p61]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p62, p62, p62, p62, p62, p62, p62, p62, p62]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p63, p63, p63, p63, p63, p63, p54, p54, p54]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p54, p53, p64, p64, p64, p64, p64, p64, p64]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p64, p64, p65, p65, p65, p65, p65, p65, p55]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p55, p55, p55, p52, p52, p52, p52, p52, p52]
theorem c63_ok : c63.all (verify series) = true := by decide +kernel
def c64 : List Evaluation := a64.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c64_ok : c64.all (verify series) = true := by decide +kernel
def evaluations : List Evaluation := [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47, c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59, c60, c61, c62, c63, c64].flatten
def cert : Certificate census where
  series := series
  evaluations := evaluations
  windows_ok := by
    simp only [evaluations, List.flatten_cons, List.flatten_nil, List.all_append,
      List.all_nil, Bool.true_and, c0_ok, c1_ok, c2_ok, c3_ok, c4_ok, c5_ok, c6_ok, c7_ok, c8_ok, c9_ok, c10_ok, c11_ok, c12_ok, c13_ok, c14_ok, c15_ok, c16_ok, c17_ok, c18_ok, c19_ok, c20_ok, c21_ok, c22_ok, c23_ok, c24_ok, c25_ok, c26_ok, c27_ok, c28_ok, c29_ok, c30_ok, c31_ok, c32_ok, c33_ok, c34_ok, c35_ok, c36_ok, c37_ok, c38_ok, c39_ok, c40_ok, c41_ok, c42_ok, c43_ok, c44_ok, c45_ok, c46_ok, c47_ok, c48_ok, c49_ok, c50_ok, c51_ok, c52_ok, c53_ok, c54_ok, c55_ok, c56_ok, c57_ok, c58_ok, c59_ok, c60_ok, c61_ok, c62_ok, c63_ok, c64_ok]
  covers := by decide +kernel
  degree := by decide +kernel
  valid := by decide +kernel
end T15920
namespace T15984
def series : FastSeries 9 := ⟨s222, [⟨#[s226, s342, s223], #[[⟨0, 0, 15984, 1⟩], [⟨0, 0, 15472, 1⟩], [⟨0, 0, 15984, 1⟩]]⟩, ⟨#[s346, s227, s343, s236], #[[⟨0, 0, 31856, -1⟩, ⟨1, 0, 15472, 1⟩], [⟨0, 0, 32368, -1⟩, ⟨2, 0, 16112, 1⟩], [⟨1, 0, 15472, -1⟩, ⟨2, 0, 15600, 1⟩], [⟨0, 0, 32352, -1⟩, ⟨1, 0, 96, 1⟩, ⟨2, 0, 15872, 1⟩]]⟩, ⟨#[s347, s356, s237], #[[⟨0, 0, 31856, 1⟩, ⟨1, 0, 31984, -1⟩, ⟨2, 0, 15600, 1⟩], [⟨0, 0, 31840, -1⟩, ⟨2, 0, 15360, -1⟩, ⟨3, 0, 31840, 1⟩], [⟨1, 0, 32480, -1⟩, ⟨2, 0, 224, 1⟩, ⟨3, 0, 32352, 1⟩]]⟩, ⟨#[s357], #[[⟨0, 0, 31968, -1⟩, ⟨1, 0, 31840, -1⟩, ⟨2, 0, 31968, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p50, p51, p51, p53, p64, p64, p52, p52, p49]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p49, p49, p49, p49, p50, p53, p53, p53, p53]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p49, p49, p49, p51, p54, p54, p54, p54, p49]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p49, p51, p54, p54, p54, p54, p49, p51, p54]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p54, p54, p54, p51, p54, p54, p54, p54, p55]
theorem c8_ok : c8.all (verify series) = true := by decide +kernel
def c9 : List Evaluation := a9.zip [p55, p55, p55, p49, p49, p49, p49, p49, p49]
theorem c9_ok : c9.all (verify series) = true := by decide +kernel
def c10 : List Evaluation := a10.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c10_ok : c10.all (verify series) = true := by decide +kernel
def c11 : List Evaluation := a11.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c11_ok : c11.all (verify series) = true := by decide +kernel
def c12 : List Evaluation := a12.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c12_ok : c12.all (verify series) = true := by decide +kernel
def c13 : List Evaluation := a13.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c13_ok : c13.all (verify series) = true := by decide +kernel
def c14 : List Evaluation := a14.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c14_ok : c14.all (verify series) = true := by decide +kernel
def c15 : List Evaluation := a15.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c15_ok : c15.all (verify series) = true := by decide +kernel
def c16 : List Evaluation := a16.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c16_ok : c16.all (verify series) = true := by decide +kernel
def c17 : List Evaluation := a17.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c17_ok : c17.all (verify series) = true := by decide +kernel
def c18 : List Evaluation := a18.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c18_ok : c18.all (verify series) = true := by decide +kernel
def c19 : List Evaluation := a19.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c19_ok : c19.all (verify series) = true := by decide +kernel
def c20 : List Evaluation := a20.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c20_ok : c20.all (verify series) = true := by decide +kernel
def c21 : List Evaluation := a21.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c21_ok : c21.all (verify series) = true := by decide +kernel
def c22 : List Evaluation := a22.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p49, p49, p49, p49, p49, p49, p56, p50, p50]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p49, p50, p51, p51, p50, p51, p51, p51, p51]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p51, p50, p57, p58, p58, p57, p58, p58, p58]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p58, p58, p66, p67, p67, p67, p67, p67, p59]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p59, p59, p53, p49, p49, p49, p49, p49, p49]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p50, p51, p51, p49, p51, p60, p60, p51, p60]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p60, p60, p60, p60, p51, p61, p62, p62, p61]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p62, p62, p62, p62, p62, p68, p69, p69, p69]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p69, p69, p63, p63, p63, p54, p49, p49, p49]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p49, p49, p49, p50, p51, p51, p49, p51, p60]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p60, p51, p60, p60, p60, p60, p60, p51, p61]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p62, p62, p61, p62, p62, p62, p62, p62, p68]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p69, p69, p69, p69, p69, p63, p63, p63, p54]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p49, p49, p49, p49, p49, p50, p51, p51, p49]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p51, p60, p60, p51, p60, p60, p60, p60, p60]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p51, p61, p62, p62, p61, p62, p62, p62, p62]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p62, p68, p69, p69, p69, p69, p69, p63, p63]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p63, p54, p49, p49, p50, p51, p51, p49, p51]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p60, p60, p51, p60, p60, p60, p60, p60, p51]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p61, p62, p62, p61, p62, p62, p62, p62, p62]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p68, p69, p69, p69, p69, p69, p63, p63, p63]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p54, p49, p53, p64, p64, p53, p64, p64, p64]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p64, p64, p70, p71, p71, p71, p71, p71, p65]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p65, p65, p55, p53, p64, p64, p64, p64, p64]
theorem c63_ok : c63.all (verify series) = true := by decide +kernel
def c64 : List Evaluation := a64.zip [p52, p52, p52, p49, p52, p52, p52, p49, p49]
theorem c64_ok : c64.all (verify series) = true := by decide +kernel
def evaluations : List Evaluation := [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47, c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59, c60, c61, c62, c63, c64].flatten
def cert : Certificate census where
  series := series
  evaluations := evaluations
  windows_ok := by
    simp only [evaluations, List.flatten_cons, List.flatten_nil, List.all_append,
      List.all_nil, Bool.true_and, c0_ok, c1_ok, c2_ok, c3_ok, c4_ok, c5_ok, c6_ok, c7_ok, c8_ok, c9_ok, c10_ok, c11_ok, c12_ok, c13_ok, c14_ok, c15_ok, c16_ok, c17_ok, c18_ok, c19_ok, c20_ok, c21_ok, c22_ok, c23_ok, c24_ok, c25_ok, c26_ok, c27_ok, c28_ok, c29_ok, c30_ok, c31_ok, c32_ok, c33_ok, c34_ok, c35_ok, c36_ok, c37_ok, c38_ok, c39_ok, c40_ok, c41_ok, c42_ok, c43_ok, c44_ok, c45_ok, c46_ok, c47_ok, c48_ok, c49_ok, c50_ok, c51_ok, c52_ok, c53_ok, c54_ok, c55_ok, c56_ok, c57_ok, c58_ok, c59_ok, c60_ok, c61_ok, c62_ok, c63_ok, c64_ok]
  covers := by decide +kernel
  degree := by decide +kernel
  valid := by decide +kernel
end T15984
namespace T16112
def series : FastSeries 9 := ⟨s223, [⟨#[s227, s343, s224], #[[⟨0, 0, 16112, 1⟩], [⟨0, 0, 15600, 1⟩], [⟨0, 0, 16112, 1⟩]]⟩, ⟨#[s347, s228, s344, s237], #[[⟨0, 0, 31984, -1⟩, ⟨1, 0, 15600, 1⟩], [⟨0, 0, 32496, -1⟩, ⟨2, 0, 16368, 1⟩], [⟨1, 0, 15600, -1⟩, ⟨2, 0, 15856, 1⟩], [⟨0, 0, 32480, -1⟩, ⟨1, 0, 224, 1⟩, ⟨2, 0, 15872, 1⟩]]⟩, ⟨#[s348, s357, s238], #[[⟨0, 0, 31984, 1⟩, ⟨1, 0, 32240, -1⟩, ⟨2, 0, 15856, 1⟩], [⟨0, 0, 31968, -1⟩, ⟨2, 0, 15360, -1⟩, ⟨3, 0, 31968, 1⟩], [⟨1, 0, 32736, -1⟩, ⟨2, 0, 480, 1⟩, ⟨3, 0, 32480, 1⟩]]⟩, ⟨#[s358], #[[⟨0, 0, 32224, -1⟩, ⟨1, 0, 31968, -1⟩, ⟨2, 0, 32224, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p49, p50, p51, p49, p53, p64, p53, p64, p52]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p49, p49, p49, p49, p50, p53, p53, p53, p53]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p49, p49, p49, p51, p54, p54, p54, p54, p49]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p49, p51, p54, p54, p54, p54, p49, p51, p54]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p54, p54, p54, p51, p54, p54, p54, p54, p55]
theorem c8_ok : c8.all (verify series) = true := by decide +kernel
def c9 : List Evaluation := a9.zip [p55, p55, p55, p49, p49, p49, p49, p49, p49]
theorem c9_ok : c9.all (verify series) = true := by decide +kernel
def c10 : List Evaluation := a10.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c10_ok : c10.all (verify series) = true := by decide +kernel
def c11 : List Evaluation := a11.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c11_ok : c11.all (verify series) = true := by decide +kernel
def c12 : List Evaluation := a12.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c12_ok : c12.all (verify series) = true := by decide +kernel
def c13 : List Evaluation := a13.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c13_ok : c13.all (verify series) = true := by decide +kernel
def c14 : List Evaluation := a14.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c14_ok : c14.all (verify series) = true := by decide +kernel
def c15 : List Evaluation := a15.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c15_ok : c15.all (verify series) = true := by decide +kernel
def c16 : List Evaluation := a16.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c16_ok : c16.all (verify series) = true := by decide +kernel
def c17 : List Evaluation := a17.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c17_ok : c17.all (verify series) = true := by decide +kernel
def c18 : List Evaluation := a18.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c18_ok : c18.all (verify series) = true := by decide +kernel
def c19 : List Evaluation := a19.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c19_ok : c19.all (verify series) = true := by decide +kernel
def c20 : List Evaluation := a20.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c20_ok : c20.all (verify series) = true := by decide +kernel
def c21 : List Evaluation := a21.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c21_ok : c21.all (verify series) = true := by decide +kernel
def c22 : List Evaluation := a22.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p49, p49, p49, p49, p49, p49, p49, p56, p50]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p49, p49, p50, p51, p49, p50, p51, p50, p51]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p51, p50, p50, p57, p58, p50, p57, p58, p57]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p58, p58, p53, p66, p67, p66, p67, p67, p66]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p67, p67, p59, p49, p49, p49, p49, p49, p49]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p49, p50, p51, p49, p49, p51, p60, p49, p51]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p60, p51, p60, p60, p51, p51, p61, p62, p51]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p61, p62, p61, p62, p62, p54, p68, p69, p68]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p69, p69, p68, p69, p69, p63, p49, p49, p49]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p49, p49, p49, p49, p50, p51, p49, p49, p51]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p60, p49, p51, p60, p51, p60, p60, p51, p51]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p61, p62, p51, p61, p62, p61, p62, p62, p54]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p68, p69, p68, p69, p69, p68, p69, p69, p63]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p49, p49, p49, p49, p49, p49, p50, p51, p49]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p49, p51, p60, p49, p51, p60, p51, p60, p60]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p51, p51, p61, p62, p51, p61, p62, p61, p62]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p62, p54, p68, p69, p68, p69, p69, p68, p69]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p69, p63, p49, p49, p49, p50, p51, p49, p49]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p51, p60, p49, p51, p60, p51, p60, p60, p51]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p51, p61, p62, p51, p61, p62, p61, p62, p62]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p54, p68, p69, p68, p69, p69, p68, p69, p69]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p63, p49, p49, p53, p64, p49, p53, p64, p53]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p64, p64, p55, p70, p71, p70, p71, p71, p70]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p71, p71, p65, p49, p53, p64, p53, p64, p64]
theorem c63_ok : c63.all (verify series) = true := by decide +kernel
def c64 : List Evaluation := a64.zip [p53, p64, p64, p52, p53, p64, p64, p52, p52]
theorem c64_ok : c64.all (verify series) = true := by decide +kernel
def evaluations : List Evaluation := [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47, c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59, c60, c61, c62, c63, c64].flatten
def cert : Certificate census where
  series := series
  evaluations := evaluations
  windows_ok := by
    simp only [evaluations, List.flatten_cons, List.flatten_nil, List.all_append,
      List.all_nil, Bool.true_and, c0_ok, c1_ok, c2_ok, c3_ok, c4_ok, c5_ok, c6_ok, c7_ok, c8_ok, c9_ok, c10_ok, c11_ok, c12_ok, c13_ok, c14_ok, c15_ok, c16_ok, c17_ok, c18_ok, c19_ok, c20_ok, c21_ok, c22_ok, c23_ok, c24_ok, c25_ok, c26_ok, c27_ok, c28_ok, c29_ok, c30_ok, c31_ok, c32_ok, c33_ok, c34_ok, c35_ok, c36_ok, c37_ok, c38_ok, c39_ok, c40_ok, c41_ok, c42_ok, c43_ok, c44_ok, c45_ok, c46_ok, c47_ok, c48_ok, c49_ok, c50_ok, c51_ok, c52_ok, c53_ok, c54_ok, c55_ok, c56_ok, c57_ok, c58_ok, c59_ok, c60_ok, c61_ok, c62_ok, c63_ok, c64_ok]
  covers := by decide +kernel
  degree := by decide +kernel
  valid := by decide +kernel
end T16112
namespace T16368
def series : FastSeries 9 := ⟨s224, [⟨#[s49, s228, s344], #[[⟨0, 0, 15872, 1⟩], [⟨0, 0, 16368, 1⟩], [⟨0, 0, 15856, 1⟩]]⟩, ⟨#[s57, s348, s238], #[[⟨0, 0, 15360, -1⟩, ⟨2, 0, 15360, 1⟩], [⟨1, 0, 32240, -1⟩, ⟨2, 0, 15856, 1⟩], [⟨0, 0, 15872, 1⟩, ⟨1, 0, 32736, -1⟩, ⟨2, 0, 480, 1⟩]]⟩, ⟨#[s358], #[[⟨0, 0, 15360, 1⟩, ⟨1, 0, 32224, -1⟩, ⟨2, 0, 32224, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p15, p15, p16, p15, p15, p19, p15, p19, p19]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p15, p15, p15, p15, p16, p25, p25, p25, p25]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p15, p15, p15, p17, p26, p26, p26, p26, p15]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p15, p17, p26, p26, p26, p26, p15, p17, p26]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p26, p26, p26, p17, p26, p26, p26, p26, p20]
theorem c8_ok : c8.all (verify series) = true := by decide +kernel
def c9 : List Evaluation := a9.zip [p20, p20, p20, p15, p15, p15, p15, p15, p15]
theorem c9_ok : c9.all (verify series) = true := by decide +kernel
def c10 : List Evaluation := a10.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c10_ok : c10.all (verify series) = true := by decide +kernel
def c11 : List Evaluation := a11.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c11_ok : c11.all (verify series) = true := by decide +kernel
def c12 : List Evaluation := a12.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c12_ok : c12.all (verify series) = true := by decide +kernel
def c13 : List Evaluation := a13.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c13_ok : c13.all (verify series) = true := by decide +kernel
def c14 : List Evaluation := a14.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c14_ok : c14.all (verify series) = true := by decide +kernel
def c15 : List Evaluation := a15.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c15_ok : c15.all (verify series) = true := by decide +kernel
def c16 : List Evaluation := a16.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c16_ok : c16.all (verify series) = true := by decide +kernel
def c17 : List Evaluation := a17.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c17_ok : c17.all (verify series) = true := by decide +kernel
def c18 : List Evaluation := a18.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c18_ok : c18.all (verify series) = true := by decide +kernel
def c19 : List Evaluation := a19.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c19_ok : c19.all (verify series) = true := by decide +kernel
def c20 : List Evaluation := a20.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c20_ok : c20.all (verify series) = true := by decide +kernel
def c21 : List Evaluation := a21.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c21_ok : c21.all (verify series) = true := by decide +kernel
def c22 : List Evaluation := a22.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p15, p15, p15, p15, p15, p15, p15, p15, p21]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p15, p15, p15, p16, p15, p15, p16, p15, p16]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p16, p16, p16, p16, p72, p16, p16, p72, p16]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p72, p72, p25, p25, p73, p25, p73, p73, p25]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p73, p73, p73, p15, p15, p15, p15, p15, p15]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p15, p15, p16, p15, p15, p15, p17, p15, p15]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p17, p15, p17, p17, p17, p17, p17, p74, p17]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p17, p74, p17, p74, p74, p26, p26, p75, p26]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p75, p75, p26, p75, p75, p75, p15, p15, p15]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p15, p15, p15, p15, p15, p16, p15, p15, p15]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p17, p15, p15, p17, p15, p17, p17, p17, p17]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p17, p74, p17, p17, p74, p17, p74, p74, p26]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p26, p75, p26, p75, p75, p26, p75, p75, p75]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p15, p15, p15, p15, p15, p15, p15, p16, p15]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p15, p15, p17, p15, p15, p17, p15, p17, p17]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p17, p17, p17, p74, p17, p17, p74, p17, p74]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p74, p26, p26, p75, p26, p75, p75, p26, p75]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p75, p75, p15, p15, p15, p15, p16, p15, p15]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p15, p17, p15, p15, p17, p15, p17, p17, p17]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p17, p17, p74, p17, p17, p74, p17, p74, p74]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p26, p26, p75, p26, p75, p75, p26, p75, p75]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p75, p15, p15, p15, p19, p15, p15, p19, p15]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p19, p19, p20, p20, p76, p20, p76, p76, p20]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p76, p76, p76, p15, p15, p19, p15, p19, p19]
theorem c63_ok : c63.all (verify series) = true := by decide +kernel
def c64 : List Evaluation := a64.zip [p15, p19, p19, p19, p15, p19, p19, p19, p19]
theorem c64_ok : c64.all (verify series) = true := by decide +kernel
def evaluations : List Evaluation := [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47, c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59, c60, c61, c62, c63, c64].flatten
def cert : Certificate census where
  series := series
  evaluations := evaluations
  windows_ok := by
    simp only [evaluations, List.flatten_cons, List.flatten_nil, List.all_append,
      List.all_nil, Bool.true_and, c0_ok, c1_ok, c2_ok, c3_ok, c4_ok, c5_ok, c6_ok, c7_ok, c8_ok, c9_ok, c10_ok, c11_ok, c12_ok, c13_ok, c14_ok, c15_ok, c16_ok, c17_ok, c18_ok, c19_ok, c20_ok, c21_ok, c22_ok, c23_ok, c24_ok, c25_ok, c26_ok, c27_ok, c28_ok, c29_ok, c30_ok, c31_ok, c32_ok, c33_ok, c34_ok, c35_ok, c36_ok, c37_ok, c38_ok, c39_ok, c40_ok, c41_ok, c42_ok, c43_ok, c44_ok, c45_ok, c46_ok, c47_ok, c48_ok, c49_ok, c50_ok, c51_ok, c52_ok, c53_ok, c54_ok, c55_ok, c56_ok, c57_ok, c58_ok, c59_ok, c60_ok, c61_ok, c62_ok, c63_ok, c64_ok]
  covers := by decide +kernel
  degree := by decide +kernel
  valid := by decide +kernel
end T16368
namespace T32304
def series : FastSeries 9 := ⟨s225, [⟨#[s345, s226, s235], #[[⟨0, 0, 31792, 1⟩], [⟨0, 0, 32304, 1⟩], [⟨0, 0, 32288, 1⟩]]⟩, ⟨#[s346, s355, s236], #[[⟨0, 0, 31792, -1⟩, ⟨1, 0, 31856, 1⟩], [⟨0, 0, 31776, -1⟩, ⟨2, 0, 31776, 1⟩], [⟨1, 0, 32352, -1⟩, ⟨2, 0, 32288, 1⟩]]⟩, ⟨#[s356], #[[⟨0, 0, 31840, 1⟩, ⟨1, 0, 31776, -1⟩, ⟨2, 0, 31840, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p15, p15, p15, p35, p35, p35, p15, p15, p15]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p15, p15, p15, p15, p15, p17, p17, p17, p17]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p15, p15, p15, p15, p36, p36, p36, p36, p15]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p15, p15, p36, p36, p36, p36, p15, p15, p36]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p36, p36, p36, p15, p36, p36, p36, p36, p36]
theorem c8_ok : c8.all (verify series) = true := by decide +kernel
def c9 : List Evaluation := a9.zip [p36, p36, p36, p15, p15, p15, p15, p15, p15]
theorem c9_ok : c9.all (verify series) = true := by decide +kernel
def c10 : List Evaluation := a10.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c10_ok : c10.all (verify series) = true := by decide +kernel
def c11 : List Evaluation := a11.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c11_ok : c11.all (verify series) = true := by decide +kernel
def c12 : List Evaluation := a12.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c12_ok : c12.all (verify series) = true := by decide +kernel
def c13 : List Evaluation := a13.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c13_ok : c13.all (verify series) = true := by decide +kernel
def c14 : List Evaluation := a14.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c14_ok : c14.all (verify series) = true := by decide +kernel
def c15 : List Evaluation := a15.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c15_ok : c15.all (verify series) = true := by decide +kernel
def c16 : List Evaluation := a16.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c16_ok : c16.all (verify series) = true := by decide +kernel
def c17 : List Evaluation := a17.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c17_ok : c17.all (verify series) = true := by decide +kernel
def c18 : List Evaluation := a18.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c18_ok : c18.all (verify series) = true := by decide +kernel
def c19 : List Evaluation := a19.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c19_ok : c19.all (verify series) = true := by decide +kernel
def c20 : List Evaluation := a20.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c20_ok : c20.all (verify series) = true := by decide +kernel
def c21 : List Evaluation := a21.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c21_ok : c21.all (verify series) = true := by decide +kernel
def c22 : List Evaluation := a22.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p21, p16, p16, p16, p16, p16, p16, p16, p16]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p16, p16, p17, p17, p17, p17, p17, p17, p17]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p17, p17, p77, p77, p77, p77, p77, p77, p17]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p17, p17, p17, p15, p15, p15, p15, p15, p15]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p15, p15, p15, p16, p17, p17, p17, p17, p17]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p17, p17, p17, p17, p17, p36, p36, p36, p36]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p36, p36, p36, p36, p36, p40, p40, p40, p40]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p40, p40, p36, p36, p36, p36, p15, p15, p15]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p15, p15, p15, p15, p15, p15, p16, p17, p17]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p17, p17, p17, p17, p17, p17, p17, p17, p36]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p36, p36, p36, p36, p36, p36, p36, p36, p40]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p40, p40, p40, p40, p40, p36, p36, p36, p36]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p15, p15, p15, p15, p15, p15, p15, p15, p16]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p17, p17, p17, p17, p17, p17, p17, p17, p17]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p17, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p36, p40, p40, p40, p40, p40, p40, p36, p36]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p36, p36, p15, p15, p15, p15, p15, p16, p17]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p17, p17, p17, p17, p17, p17, p17, p17, p17]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p36, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p40, p40, p40, p40, p40, p40, p36, p36, p36]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p36, p17, p36, p36, p36, p36, p36, p36, p36]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p36, p36, p40, p40, p40, p40, p40, p40, p36]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p36, p36, p36, p35, p35, p35, p35, p35, p35]
theorem c63_ok : c63.all (verify series) = true := by decide +kernel
def c64 : List Evaluation := a64.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c64_ok : c64.all (verify series) = true := by decide +kernel
def evaluations : List Evaluation := [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47, c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59, c60, c61, c62, c63, c64].flatten
def cert : Certificate census where
  series := series
  evaluations := evaluations
  windows_ok := by
    simp only [evaluations, List.flatten_cons, List.flatten_nil, List.all_append,
      List.all_nil, Bool.true_and, c0_ok, c1_ok, c2_ok, c3_ok, c4_ok, c5_ok, c6_ok, c7_ok, c8_ok, c9_ok, c10_ok, c11_ok, c12_ok, c13_ok, c14_ok, c15_ok, c16_ok, c17_ok, c18_ok, c19_ok, c20_ok, c21_ok, c22_ok, c23_ok, c24_ok, c25_ok, c26_ok, c27_ok, c28_ok, c29_ok, c30_ok, c31_ok, c32_ok, c33_ok, c34_ok, c35_ok, c36_ok, c37_ok, c38_ok, c39_ok, c40_ok, c41_ok, c42_ok, c43_ok, c44_ok, c45_ok, c46_ok, c47_ok, c48_ok, c49_ok, c50_ok, c51_ok, c52_ok, c53_ok, c54_ok, c55_ok, c56_ok, c57_ok, c58_ok, c59_ok, c60_ok, c61_ok, c62_ok, c63_ok, c64_ok]
  covers := by decide +kernel
  degree := by decide +kernel
  valid := by decide +kernel
end T32304
namespace T32368
def series : FastSeries 9 := ⟨s226, [⟨#[s229, s346, s227, s236], #[[⟨0, 0, 32368, 1⟩], [⟨0, 0, 31856, 1⟩], [⟨0, 0, 32368, 1⟩], [⟨0, 0, 32352, 1⟩]]⟩, ⟨#[s349, s230, s347, s239, s356, s237], #[[⟨0, 0, 64624, -1⟩, ⟨1, 0, 31856, 1⟩], [⟨0, 0, 65136, -1⟩, ⟨2, 0, 32496, 1⟩], [⟨1, 0, 31856, -1⟩, ⟨2, 0, 31984, 1⟩], [⟨0, 0, 65120, -1⟩, ⟨3, 0, 32352, 1⟩], [⟨1, 0, 31840, -1⟩, ⟨3, 0, 31840, 1⟩], [⟨2, 0, 32480, -1⟩, ⟨3, 0, 32352, 1⟩]]⟩, ⟨#[s350, s359, s240, s357], #[[⟨0, 0, 64624, 1⟩, ⟨1, 0, 64752, -1⟩, ⟨2, 0, 31984, 1⟩], [⟨0, 0, 64608, 1⟩, ⟨3, 0, 64608, -1⟩, ⟨4, 0, 31840, 1⟩], [⟨1, 0, 65248, 1⟩, ⟨3, 0, 65120, -1⟩, ⟨5, 0, 32480, 1⟩], [⟨2, 0, 31968, 1⟩, ⟨4, 0, 31840, -1⟩, ⟨5, 0, 31968, 1⟩]]⟩, ⟨#[s360], #[[⟨0, 0, 64736, -1⟩, ⟨1, 0, 64608, 1⟩, ⟨2, 0, 64736, -1⟩, ⟨3, 0, 31968, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p49, p49, p49, p51, p60, p60, p78, p78, p49]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p49, p49, p49, p49, p49, p51, p60, p60, p60]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p49, p49, p49, p49, p60, p79, p79, p79, p49]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p49, p49, p60, p79, p79, p79, p49, p49, p60]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p79, p79, p79, p49, p60, p79, p79, p79, p60]
theorem c8_ok : c8.all (verify series) = true := by decide +kernel
def c9 : List Evaluation := a9.zip [p79, p79, p79, p80, p80, p80, p49, p49, p49]
theorem c9_ok : c9.all (verify series) = true := by decide +kernel
def c10 : List Evaluation := a10.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c10_ok : c10.all (verify series) = true := by decide +kernel
def c11 : List Evaluation := a11.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c11_ok : c11.all (verify series) = true := by decide +kernel
def c12 : List Evaluation := a12.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c12_ok : c12.all (verify series) = true := by decide +kernel
def c13 : List Evaluation := a13.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c13_ok : c13.all (verify series) = true := by decide +kernel
def c14 : List Evaluation := a14.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c14_ok : c14.all (verify series) = true := by decide +kernel
def c15 : List Evaluation := a15.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c15_ok : c15.all (verify series) = true := by decide +kernel
def c16 : List Evaluation := a16.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c16_ok : c16.all (verify series) = true := by decide +kernel
def c17 : List Evaluation := a17.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c17_ok : c17.all (verify series) = true := by decide +kernel
def c18 : List Evaluation := a18.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c18_ok : c18.all (verify series) = true := by decide +kernel
def c19 : List Evaluation := a19.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c19_ok : c19.all (verify series) = true := by decide +kernel
def c20 : List Evaluation := a20.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c20_ok : c20.all (verify series) = true := by decide +kernel
def c21 : List Evaluation := a21.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c21_ok : c21.all (verify series) = true := by decide +kernel
def c22 : List Evaluation := a22.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p49, p56, p50, p50, p50, p51, p51, p51, p51]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p51, p49, p50, p51, p51, p51, p60, p60, p60]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p60, p60, p81, p82, p82, p82, p82, p82, p83]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p83, p83, p60, p49, p49, p49, p49, p49, p49]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p49, p49, p49, p49, p50, p51, p51, p51, p60]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p60, p60, p60, p60, p49, p51, p60, p60, p60]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p79, p79, p79, p79, p79, p84, p85, p85, p85]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p85, p85, p86, p86, p86, p79, p49, p49, p49]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p49, p49, p49, p49, p49, p49, p49, p50, p51]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p51, p51, p60, p60, p60, p60, p60, p49, p51]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p60, p60, p60, p79, p79, p79, p79, p79, p84]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p85, p85, p85, p85, p85, p86, p86, p86, p79]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p50, p51, p51, p51, p60, p60, p60, p60, p60]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p49, p51, p60, p60, p60, p79, p79, p79, p79]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p79, p84, p85, p85, p85, p85, p85, p86, p86]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p86, p79, p49, p49, p49, p49, p49, p49, p50]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p51, p51, p51, p60, p60, p60, p60, p60, p49]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p51, p60, p60, p60, p79, p79, p79, p79, p79]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p84, p85, p85, p85, p85, p85, p86, p86, p86]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p79, p49, p51, p60, p60, p60, p79, p79, p79]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p79, p79, p84, p85, p85, p85, p85, p85, p86]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p86, p86, p79, p60, p79, p79, p79, p79, p79]
theorem c63_ok : c63.all (verify series) = true := by decide +kernel
def c64 : List Evaluation := a64.zip [p87, p87, p87, p80, p78, p78, p78, p49, p49]
theorem c64_ok : c64.all (verify series) = true := by decide +kernel
def evaluations : List Evaluation := [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47, c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59, c60, c61, c62, c63, c64].flatten
def cert : Certificate census where
  series := series
  evaluations := evaluations
  windows_ok := by
    simp only [evaluations, List.flatten_cons, List.flatten_nil, List.all_append,
      List.all_nil, Bool.true_and, c0_ok, c1_ok, c2_ok, c3_ok, c4_ok, c5_ok, c6_ok, c7_ok, c8_ok, c9_ok, c10_ok, c11_ok, c12_ok, c13_ok, c14_ok, c15_ok, c16_ok, c17_ok, c18_ok, c19_ok, c20_ok, c21_ok, c22_ok, c23_ok, c24_ok, c25_ok, c26_ok, c27_ok, c28_ok, c29_ok, c30_ok, c31_ok, c32_ok, c33_ok, c34_ok, c35_ok, c36_ok, c37_ok, c38_ok, c39_ok, c40_ok, c41_ok, c42_ok, c43_ok, c44_ok, c45_ok, c46_ok, c47_ok, c48_ok, c49_ok, c50_ok, c51_ok, c52_ok, c53_ok, c54_ok, c55_ok, c56_ok, c57_ok, c58_ok, c59_ok, c60_ok, c61_ok, c62_ok, c63_ok, c64_ok]
  covers := by decide +kernel
  degree := by decide +kernel
  valid := by decide +kernel
end T32368
namespace T32496
def series : FastSeries 9 := ⟨s227, [⟨#[s230, s347, s228, s237], #[[⟨0, 0, 32496, 1⟩], [⟨0, 0, 31984, 1⟩], [⟨0, 0, 32496, 1⟩], [⟨0, 0, 32480, 1⟩]]⟩, ⟨#[s350, s231, s348, s240, s357, s238], #[[⟨0, 0, 64752, -1⟩, ⟨1, 0, 31984, 1⟩], [⟨0, 0, 65264, -1⟩, ⟨2, 0, 32752, 1⟩], [⟨1, 0, 31984, -1⟩, ⟨2, 0, 32240, 1⟩], [⟨0, 0, 65248, -1⟩, ⟨3, 0, 32480, 1⟩], [⟨1, 0, 31968, -1⟩, ⟨3, 0, 31968, 1⟩], [⟨2, 0, 32736, -1⟩, ⟨3, 0, 32480, 1⟩]]⟩, ⟨#[s351, s360, s241, s358], #[[⟨0, 0, 64752, 1⟩, ⟨1, 0, 65008, -1⟩, ⟨2, 0, 32240, 1⟩], [⟨0, 0, 64736, 1⟩, ⟨3, 0, 64736, -1⟩, ⟨4, 0, 31968, 1⟩], [⟨1, 0, 65504, 1⟩, ⟨3, 0, 65248, -1⟩, ⟨5, 0, 32736, 1⟩], [⟨2, 0, 32224, 1⟩, ⟨4, 0, 31968, -1⟩, ⟨5, 0, 32224, 1⟩]]⟩, ⟨#[s361], #[[⟨0, 0, 64992, -1⟩, ⟨1, 0, 64736, 1⟩, ⟨2, 0, 64992, -1⟩, ⟨3, 0, 32224, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p49, p49, p49, p49, p51, p60, p60, p79, p78]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p49, p49, p49, p49, p49, p51, p60, p60, p60]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p49, p49, p49, p49, p60, p79, p79, p79, p49]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p49, p49, p60, p79, p79, p79, p49, p49, p60]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p79, p79, p79, p49, p60, p79, p79, p79, p60]
theorem c8_ok : c8.all (verify series) = true := by decide +kernel
def c9 : List Evaluation := a9.zip [p79, p79, p79, p80, p80, p80, p49, p49, p49]
theorem c9_ok : c9.all (verify series) = true := by decide +kernel
def c10 : List Evaluation := a10.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c10_ok : c10.all (verify series) = true := by decide +kernel
def c11 : List Evaluation := a11.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c11_ok : c11.all (verify series) = true := by decide +kernel
def c12 : List Evaluation := a12.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c12_ok : c12.all (verify series) = true := by decide +kernel
def c13 : List Evaluation := a13.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c13_ok : c13.all (verify series) = true := by decide +kernel
def c14 : List Evaluation := a14.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c14_ok : c14.all (verify series) = true := by decide +kernel
def c15 : List Evaluation := a15.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c15_ok : c15.all (verify series) = true := by decide +kernel
def c16 : List Evaluation := a16.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c16_ok : c16.all (verify series) = true := by decide +kernel
def c17 : List Evaluation := a17.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c17_ok : c17.all (verify series) = true := by decide +kernel
def c18 : List Evaluation := a18.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c18_ok : c18.all (verify series) = true := by decide +kernel
def c19 : List Evaluation := a19.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c19_ok : c19.all (verify series) = true := by decide +kernel
def c20 : List Evaluation := a20.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c20_ok : c20.all (verify series) = true := by decide +kernel
def c21 : List Evaluation := a21.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c21_ok : c21.all (verify series) = true := by decide +kernel
def c22 : List Evaluation := a22.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p49, p49, p56, p50, p49, p50, p51, p50, p51]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p51, p49, p49, p50, p51, p49, p51, p60, p51]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p60, p60, p51, p81, p82, p81, p82, p82, p88]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p89, p89, p83, p49, p49, p49, p49, p49, p49]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p49, p49, p49, p49, p49, p50, p51, p49, p51]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p60, p51, p60, p60, p49, p49, p51, p60, p49]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p60, p79, p60, p79, p79, p60, p84, p85, p84]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p85, p85, p90, p91, p91, p86, p49, p49, p49]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p49, p49, p49, p49, p49, p49, p49, p49, p50]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p51, p49, p51, p60, p51, p60, p60, p49, p49]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p51, p60, p49, p60, p79, p60, p79, p79, p60]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p84, p85, p84, p85, p85, p90, p91, p91, p86]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p49, p50, p51, p49, p51, p60, p51, p60, p60]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p49, p49, p51, p60, p49, p60, p79, p60, p79]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p79, p60, p84, p85, p84, p85, p85, p90, p91]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p91, p86, p49, p49, p49, p49, p49, p49, p49]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p50, p51, p49, p51, p60, p51, p60, p60, p49]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p49, p51, p60, p49, p60, p79, p60, p79, p79]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p60, p84, p85, p84, p85, p85, p90, p91, p91]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p86, p49, p49, p51, p60, p49, p60, p79, p60]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p79, p79, p60, p84, p85, p84, p85, p85, p90]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p91, p91, p86, p49, p60, p79, p60, p79, p79]
theorem c63_ok : c63.all (verify series) = true := by decide +kernel
def c64 : List Evaluation := a64.zip [p92, p93, p93, p87, p60, p79, p79, p78, p78]
theorem c64_ok : c64.all (verify series) = true := by decide +kernel
def evaluations : List Evaluation := [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37, c38, c39, c40, c41, c42, c43, c44, c45, c46, c47, c48, c49, c50, c51, c52, c53, c54, c55, c56, c57, c58, c59, c60, c61, c62, c63, c64].flatten
def cert : Certificate census where
  series := series
  evaluations := evaluations
  windows_ok := by
    simp only [evaluations, List.flatten_cons, List.flatten_nil, List.all_append,
      List.all_nil, Bool.true_and, c0_ok, c1_ok, c2_ok, c3_ok, c4_ok, c5_ok, c6_ok, c7_ok, c8_ok, c9_ok, c10_ok, c11_ok, c12_ok, c13_ok, c14_ok, c15_ok, c16_ok, c17_ok, c18_ok, c19_ok, c20_ok, c21_ok, c22_ok, c23_ok, c24_ok, c25_ok, c26_ok, c27_ok, c28_ok, c29_ok, c30_ok, c31_ok, c32_ok, c33_ok, c34_ok, c35_ok, c36_ok, c37_ok, c38_ok, c39_ok, c40_ok, c41_ok, c42_ok, c43_ok, c44_ok, c45_ok, c46_ok, c47_ok, c48_ok, c49_ok, c50_ok, c51_ok, c52_ok, c53_ok, c54_ok, c55_ok, c56_ok, c57_ok, c58_ok, c59_ok, c60_ok, c61_ok, c62_ok, c63_ok, c64_ok]
  covers := by decide +kernel
  degree := by decide +kernel
  valid := by decide +kernel
end T32496
def certificates : List (Certificate census) := [T15888.cert, T15920.cert, T15984.cert, T16112.cert, T16368.cert, T32304.cert, T32368.cert, T32496.cert]
end P2506_01828.LadderCertificate.WidthNine.B028

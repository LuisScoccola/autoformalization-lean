import P2506_01828.LadderCertificate.WidthNine.SweepShapes
import P2506_01828.LadderCertificate.WidthNine.SweepProfiles

namespace P2506_01828.LadderCertificate.WidthNine.B017
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace T65535
def series : FastSeries 9 := ⟨s131, [⟨#[s133, s167], #[[⟨0, 0, 65535, 1⟩], [⟨0, 0, 65534, 1⟩]]⟩, ⟨#[s169], #[[⟨0, 0, 131070, -1⟩, ⟨1, 0, 65534, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p3, p3, p3, p3, p3, p3, p3, p1, p5]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p3, p3, p3, p3, p3, p3, p1, p5, p5]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p3, p3, p3, p3, p3, p1, p5, p5, p3]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p3, p3, p3, p1, p5, p5, p3, p3, p3]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p1, p5, p5, p3, p3, p1, p5, p5, p3]
theorem c8_ok : c8.all (verify series) = true := by decide +kernel
def c9 : List Evaluation := a9.zip [p1, p5, p5, p1, p5, p5, p2, p2, p3]
theorem c9_ok : c9.all (verify series) = true := by decide +kernel
def c10 : List Evaluation := a10.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c10_ok : c10.all (verify series) = true := by decide +kernel
def c11 : List Evaluation := a11.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c11_ok : c11.all (verify series) = true := by decide +kernel
def c12 : List Evaluation := a12.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c12_ok : c12.all (verify series) = true := by decide +kernel
def c13 : List Evaluation := a13.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c13_ok : c13.all (verify series) = true := by decide +kernel
def c14 : List Evaluation := a14.zip [p3, p3, p3, p3, p3, p0, p3, p1, p1]
theorem c14_ok : c14.all (verify series) = true := by decide +kernel
def c15 : List Evaluation := a15.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c15_ok : c15.all (verify series) = true := by decide +kernel
def c16 : List Evaluation := a16.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c16_ok : c16.all (verify series) = true := by decide +kernel
def c17 : List Evaluation := a17.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c17_ok : c17.all (verify series) = true := by decide +kernel
def c18 : List Evaluation := a18.zip [p3, p3, p3, p3, p3, p1, p3, p5, p5]
theorem c18_ok : c18.all (verify series) = true := by decide +kernel
def c19 : List Evaluation := a19.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c19_ok : c19.all (verify series) = true := by decide +kernel
def c20 : List Evaluation := a20.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c20_ok : c20.all (verify series) = true := by decide +kernel
def c21 : List Evaluation := a21.zip [p3, p3, p3, p3, p3, p3, p1, p3, p5]
theorem c21_ok : c21.all (verify series) = true := by decide +kernel
def c22 : List Evaluation := a22.zip [p5, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p1, p3, p5, p5, p3, p3, p3, p3, p3]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p3, p3, p3, p3, p3, p3, p1, p3, p5]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p5, p3, p3, p3, p3, p3, p3, p1, p3]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p5, p5, p3, p3, p1, p3, p5, p5, p1]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p46, p46, p33, p3, p3, p3, p3, p3, p3]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p3, p3, p3, p3, p3, p3, p3, p3, p1]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p3, p5, p5, p3, p3, p3, p3, p3, p3]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p1, p3, p5, p5, p3, p3, p3, p3, p3]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p3, p3, p3, p1, p3, p5, p5, p3, p3]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p1, p3, p5, p5, p3, p3, p3, p3, p3]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p3, p1, p3, p5, p5, p3, p3, p1, p3]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p5, p5, p1, p46, p46, p33, p3, p3, p3]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p3, p3, p3, p1, p3, p5, p5, p3, p3]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p3, p3, p3, p3, p3, p3, p1, p3, p5]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p5, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p3, p3, p3, p1, p3, p5, p5, p3, p3]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p3, p3, p3, p3, p1, p3, p5, p5, p3]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p3, p1, p3, p5, p5, p1, p46, p46, p33]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p3, p3, p3, p3, p3, p3, p3, p3, p1]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p3, p5, p5, p3, p3, p3, p3, p3, p3]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p3, p3, p3, p3, p3, p1, p3, p5, p5]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p3, p3, p3, p3, p3, p3, p1, p3, p5]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p5, p3, p3, p1, p3, p5, p5, p1, p46]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p46, p33, p3, p3, p3, p3, p3, p3, p3]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p3, p3, p3, p3, p1, p3, p5, p5, p3]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p3, p3, p3, p3, p3, p1, p3, p5, p5]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p3, p3, p1, p3, p5, p5, p1, p46, p46]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p33, p3, p3, p3, p3, p3, p3, p1, p3]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p5, p5, p3, p3, p1, p3, p5, p5, p1]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p46, p46, p33, p3, p3, p1, p3, p5, p5]
theorem c63_ok : c63.all (verify series) = true := by decide +kernel
def c64 : List Evaluation := a64.zip [p1, p46, p46, p33, p3, p5, p5, p47, p5]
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
end T65535
namespace T130815
def series : FastSeries 9 := ⟨s132, [⟨#[s133, s168], #[[⟨0, 0, 130815, 1⟩], [⟨0, 0, 130814, 1⟩]]⟩, ⟨#[s169], #[[⟨0, 0, 131070, -1⟩, ⟨1, 0, 130814, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p3, p3, p3, p3, p3, p3, p3, p3, p2]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p3, p3, p3, p3, p3, p3, p3, p5, p5]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p3, p3, p3, p3, p3, p3, p5, p5, p3]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p3, p3, p3, p3, p5, p5, p3, p3, p3]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p3, p5, p5, p3, p3, p3, p5, p5, p3]
theorem c8_ok : c8.all (verify series) = true := by decide +kernel
def c9 : List Evaluation := a9.zip [p3, p5, p5, p3, p5, p5, p5, p5, p3]
theorem c9_ok : c9.all (verify series) = true := by decide +kernel
def c10 : List Evaluation := a10.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c10_ok : c10.all (verify series) = true := by decide +kernel
def c11 : List Evaluation := a11.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c11_ok : c11.all (verify series) = true := by decide +kernel
def c12 : List Evaluation := a12.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c12_ok : c12.all (verify series) = true := by decide +kernel
def c13 : List Evaluation := a13.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c13_ok : c13.all (verify series) = true := by decide +kernel
def c14 : List Evaluation := a14.zip [p3, p3, p3, p3, p3, p3, p0, p1, p1]
theorem c14_ok : c14.all (verify series) = true := by decide +kernel
def c15 : List Evaluation := a15.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c15_ok : c15.all (verify series) = true := by decide +kernel
def c16 : List Evaluation := a16.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c16_ok : c16.all (verify series) = true := by decide +kernel
def c17 : List Evaluation := a17.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c17_ok : c17.all (verify series) = true := by decide +kernel
def c18 : List Evaluation := a18.zip [p3, p3, p3, p3, p3, p3, p1, p5, p5]
theorem c18_ok : c18.all (verify series) = true := by decide +kernel
def c19 : List Evaluation := a19.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c19_ok : c19.all (verify series) = true := by decide +kernel
def c20 : List Evaluation := a20.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c20_ok : c20.all (verify series) = true := by decide +kernel
def c21 : List Evaluation := a21.zip [p3, p3, p3, p3, p3, p3, p3, p1, p5]
theorem c21_ok : c21.all (verify series) = true := by decide +kernel
def c22 : List Evaluation := a22.zip [p5, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p3, p1, p5, p5, p3, p3, p3, p3, p3]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p3, p3, p3, p3, p3, p3, p3, p1, p5]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p5, p3, p3, p3, p3, p3, p3, p3, p1]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p5, p5, p3, p3, p3, p1, p5, p5, p1]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p5, p5, p34, p3, p3, p3, p3, p3, p3]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p1, p5, p5, p3, p3, p3, p3, p3, p3]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p3, p1, p5, p5, p3, p3, p3, p3, p3]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p3, p3, p3, p3, p1, p5, p5, p3, p3]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p3, p1, p5, p5, p3, p3, p3, p3, p3]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p3, p3, p1, p5, p5, p3, p3, p3, p1]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p5, p5, p1, p5, p5, p34, p3, p3, p3]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p3, p3, p3, p3, p1, p5, p5, p3, p3]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p3, p3, p3, p3, p3, p3, p3, p1, p5]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p5, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p3, p3, p3, p3, p1, p5, p5, p3, p3]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p3, p3, p3, p3, p3, p1, p5, p5, p3]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p3, p3, p1, p5, p5, p1, p5, p5, p34]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p1, p5, p5, p3, p3, p3, p3, p3, p3]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p3, p3, p3, p3, p3, p3, p1, p5, p5]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p3, p3, p3, p3, p3, p3, p3, p1, p5]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p5, p3, p3, p3, p1, p5, p5, p1, p5]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p5, p34, p3, p3, p3, p3, p3, p3, p3]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p3, p3, p3, p3, p3, p1, p5, p5, p3]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p3, p3, p3, p3, p3, p3, p1, p5, p5]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p3, p3, p3, p1, p5, p5, p1, p5, p5]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p34, p3, p3, p3, p3, p3, p3, p3, p1]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p5, p5, p3, p3, p3, p1, p5, p5, p1]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p5, p5, p34, p3, p3, p3, p1, p5, p5]
theorem c63_ok : c63.all (verify series) = true := by decide +kernel
def c64 : List Evaluation := a64.zip [p1, p5, p5, p34, p1, p5, p5, p34, p2]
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
end T130815
namespace T131071
def series : FastSeries 9 := ⟨s133, [⟨#[s134, s169], #[[⟨0, 0, 131071, 1⟩], [⟨0, 0, 131070, 1⟩]]⟩, ⟨#[s170], #[[⟨0, 0, 262142, -1⟩, ⟨1, 0, 131070, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p3, p3, p3, p3, p3, p3, p3, p3, p1]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p3, p3, p3, p3, p3, p3, p3, p1, p5]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p3, p3, p3, p3, p3, p3, p1, p5, p3]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p3, p3, p3, p3, p1, p5, p3, p3, p3]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p3, p1, p5, p3, p3, p3, p1, p5, p3]
theorem c8_ok : c8.all (verify series) = true := by decide +kernel
def c9 : List Evaluation := a9.zip [p3, p1, p5, p3, p1, p5, p1, p5, p2]
theorem c9_ok : c9.all (verify series) = true := by decide +kernel
def c10 : List Evaluation := a10.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c10_ok : c10.all (verify series) = true := by decide +kernel
def c11 : List Evaluation := a11.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c11_ok : c11.all (verify series) = true := by decide +kernel
def c12 : List Evaluation := a12.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c12_ok : c12.all (verify series) = true := by decide +kernel
def c13 : List Evaluation := a13.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c13_ok : c13.all (verify series) = true := by decide +kernel
def c14 : List Evaluation := a14.zip [p3, p3, p3, p3, p3, p3, p3, p0, p1]
theorem c14_ok : c14.all (verify series) = true := by decide +kernel
def c15 : List Evaluation := a15.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c15_ok : c15.all (verify series) = true := by decide +kernel
def c16 : List Evaluation := a16.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c16_ok : c16.all (verify series) = true := by decide +kernel
def c17 : List Evaluation := a17.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c17_ok : c17.all (verify series) = true := by decide +kernel
def c18 : List Evaluation := a18.zip [p3, p3, p3, p3, p3, p3, p3, p1, p5]
theorem c18_ok : c18.all (verify series) = true := by decide +kernel
def c19 : List Evaluation := a19.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c19_ok : c19.all (verify series) = true := by decide +kernel
def c20 : List Evaluation := a20.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c20_ok : c20.all (verify series) = true := by decide +kernel
def c21 : List Evaluation := a21.zip [p3, p3, p3, p3, p3, p3, p3, p3, p1]
theorem c21_ok : c21.all (verify series) = true := by decide +kernel
def c22 : List Evaluation := a22.zip [p5, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p3, p3, p1, p5, p3, p3, p3, p3, p3]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p3, p3, p3, p3, p3, p3, p3, p3, p1]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p5, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p1, p5, p3, p3, p3, p3, p1, p5, p3]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p1, p5, p46, p3, p3, p3, p3, p3, p3]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p3, p1, p5, p3, p3, p3, p3, p3, p3]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p3, p3, p1, p5, p3, p3, p3, p3, p3]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p3, p3, p3, p3, p3, p1, p5, p3, p3]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p3, p3, p1, p5, p3, p3, p3, p3, p3]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p3, p3, p3, p1, p5, p3, p3, p3, p3]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p1, p5, p3, p1, p5, p46, p3, p3, p3]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p3, p3, p3, p3, p3, p1, p5, p3, p3]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p3, p3, p3, p3, p3, p3, p3, p3, p1]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p5, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p3, p3, p3, p3, p3, p1, p5, p3, p3]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p3, p3, p3, p3, p3, p3, p1, p5, p3]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p3, p3, p3, p1, p5, p3, p1, p5, p46]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p3, p1, p5, p3, p3, p3, p3, p3, p3]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p3, p3, p3, p3, p3, p3, p3, p1, p5]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p3, p3, p3, p3, p3, p3, p3, p3, p1]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p5, p3, p3, p3, p3, p1, p5, p3, p1]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p5, p46, p3, p3, p3, p3, p3, p3, p3]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p3, p3, p3, p3, p3, p3, p1, p5, p3]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p3, p3, p3, p3, p3, p3, p3, p1, p5]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p3, p3, p3, p3, p1, p5, p3, p1, p5]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p46, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p1, p5, p3, p3, p3, p3, p1, p5, p3]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p1, p5, p46, p3, p3, p3, p3, p1, p5]
theorem c63_ok : c63.all (verify series) = true := by decide +kernel
def c64 : List Evaluation := a64.zip [p3, p1, p5, p46, p3, p1, p5, p46, p5]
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
end T131071
namespace T262143
def series : FastSeries 9 := ⟨s134, [⟨#[s170], #[[⟨0, 0, 262142, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p9, p9, p9, p9, p9, p9, p9, p9, p9]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p9, p9, p9, p9, p9, p9, p9, p9, p9]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p9, p9, p9, p9, p9, p9, p9, p9, p9]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p9, p9, p9, p9, p9, p9, p9, p9, p9]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p9, p9, p9, p9, p9, p9, p9, p9, p9]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p9, p9, p9, p9, p9, p9, p9, p9, p11]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p9, p9, p9, p9, p9, p9, p9, p11, p9]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p9, p9, p9, p9, p9, p11, p9, p9, p9]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p9, p9, p11, p9, p9, p9, p9, p11, p9]
theorem c8_ok : c8.all (verify series) = true := by decide +kernel
def c9 : List Evaluation := a9.zip [p9, p9, p11, p9, p9, p11, p9, p11, p11]
theorem c9_ok : c9.all (verify series) = true := by decide +kernel
def c10 : List Evaluation := a10.zip [p9, p9, p9, p9, p9, p9, p9, p9, p9]
theorem c10_ok : c10.all (verify series) = true := by decide +kernel
def c11 : List Evaluation := a11.zip [p9, p9, p9, p9, p9, p9, p9, p9, p9]
theorem c11_ok : c11.all (verify series) = true := by decide +kernel
def c12 : List Evaluation := a12.zip [p9, p9, p9, p9, p9, p9, p9, p9, p9]
theorem c12_ok : c12.all (verify series) = true := by decide +kernel
def c13 : List Evaluation := a13.zip [p9, p9, p9, p9, p9, p9, p9, p9, p9]
theorem c13_ok : c13.all (verify series) = true := by decide +kernel
def c14 : List Evaluation := a14.zip [p9, p9, p9, p9, p9, p9, p9, p9, p10]
theorem c14_ok : c14.all (verify series) = true := by decide +kernel
def c15 : List Evaluation := a15.zip [p9, p9, p9, p9, p9, p9, p9, p9, p9]
theorem c15_ok : c15.all (verify series) = true := by decide +kernel
def c16 : List Evaluation := a16.zip [p9, p9, p9, p9, p9, p9, p9, p9, p9]
theorem c16_ok : c16.all (verify series) = true := by decide +kernel
def c17 : List Evaluation := a17.zip [p9, p9, p9, p9, p9, p9, p9, p9, p9]
theorem c17_ok : c17.all (verify series) = true := by decide +kernel
def c18 : List Evaluation := a18.zip [p9, p9, p9, p9, p9, p9, p9, p9, p11]
theorem c18_ok : c18.all (verify series) = true := by decide +kernel
def c19 : List Evaluation := a19.zip [p9, p9, p9, p9, p9, p9, p9, p9, p9]
theorem c19_ok : c19.all (verify series) = true := by decide +kernel
def c20 : List Evaluation := a20.zip [p9, p9, p9, p9, p9, p9, p9, p9, p9]
theorem c20_ok : c20.all (verify series) = true := by decide +kernel
def c21 : List Evaluation := a21.zip [p9, p9, p9, p9, p9, p9, p9, p9, p9]
theorem c21_ok : c21.all (verify series) = true := by decide +kernel
def c22 : List Evaluation := a22.zip [p11, p9, p9, p9, p9, p9, p9, p9, p9]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p9, p9, p9, p9, p9, p9, p9, p9, p9]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p9, p9, p9, p11, p9, p9, p9, p9, p9]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p9, p9, p9, p9, p9, p9, p9, p9, p9]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p11, p9, p9, p9, p9, p9, p9, p9, p9]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p9, p11, p9, p9, p9, p9, p9, p11, p9]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p9, p11, p11, p9, p9, p9, p9, p9, p9]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p9, p9, p9, p9, p9, p9, p9, p9, p9]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p9, p9, p9, p9, p9, p9, p9, p9, p9]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p9, p9, p9, p9, p9, p9, p9, p9, p9]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p9, p9, p11, p9, p9, p9, p9, p9, p9]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p9, p9, p9, p9, p9, p9, p9, p9, p9]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p9, p9, p9, p9, p9, p9, p9, p9, p9]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p9, p9, p9, p11, p9, p9, p9, p9, p9]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p9, p9, p9, p9, p9, p9, p9, p9, p9]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p9, p9, p9, p9, p9, p9, p11, p9, p9]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p9, p9, p9, p9, p9, p9, p9, p9, p9]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p9, p9, p9, p11, p9, p9, p9, p9, p9]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p9, p9, p9, p9, p11, p9, p9, p9, p9]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p9, p11, p9, p9, p11, p11, p9, p9, p9]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p9, p9, p9, p9, p9, p9, p9, p9, p9]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p9, p9, p9, p9, p9, p9, p9, p9, p9]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p9, p9, p9, p9, p9, p9, p11, p9, p9]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p9, p9, p9, p9, p9, p9, p9, p9, p9]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p9, p9, p9, p9, p9, p9, p9, p9, p9]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p11, p9, p9, p9, p9, p9, p9, p9, p9]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p9, p9, p9, p9, p9, p9, p11, p9, p9]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p9, p9, p9, p9, p9, p9, p9, p11, p9]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p9, p9, p9, p9, p11, p9, p9, p11, p11]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p9, p9, p9, p9, p9, p9, p9, p9, p9]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p9, p9, p9, p9, p9, p9, p9, p9, p9]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p9, p9, p11, p9, p9, p9, p9, p9, p9]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p9, p9, p9, p9, p9, p9, p9, p9, p11]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p9, p9, p9, p9, p9, p9, p9, p9, p9]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p11, p9, p9, p9, p9, p9, p11, p9, p9]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p11, p11, p9, p9, p9, p9, p9, p9, p9]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p9, p9, p9, p9, p9, p9, p9, p11, p9]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p9, p9, p9, p9, p9, p9, p9, p9, p11]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p9, p9, p9, p9, p9, p11, p9, p9, p11]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p11, p9, p9, p9, p9, p9, p9, p9, p9]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p9, p11, p9, p9, p9, p9, p9, p11, p9]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p9, p11, p11, p9, p9, p9, p9, p9, p11]
theorem c63_ok : c63.all (verify series) = true := by decide +kernel
def c64 : List Evaluation := a64.zip [p9, p9, p11, p11, p9, p9, p11, p11, p11]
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
end T262143
namespace T1538
def series : FastSeries 9 := ⟨s135, [⟨#[s255, s136], #[[⟨0, 0, 1026, 1⟩], [⟨0, 0, 1538, 1⟩]]⟩, ⟨#[s256], #[[⟨0, 0, 1026, -1⟩, ⟨1, 0, 1030, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p3, p3, p3, p3, p3, p3, p3, p3, p4]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p4, p4, p4, p4, p4, p4, p3, p3, p3]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p3, p1, p1, p1, p1, p1, p1, p1, p1]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p5, p5, p5, p5, p5, p5, p5, p5, p3]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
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
def c15 : List Evaluation := a15.zip [p0, p1, p1, p1, p1, p1, p1, p1, p1]
theorem c15_ok : c15.all (verify series) = true := by decide +kernel
def c16 : List Evaluation := a16.zip [p1, p1, p1, p1, p1, p1, p1, p1, p1]
theorem c16_ok : c16.all (verify series) = true := by decide +kernel
def c17 : List Evaluation := a17.zip [p1, p1, p1, p1, p1, p1, p1, p1, p1]
theorem c17_ok : c17.all (verify series) = true := by decide +kernel
def c18 : List Evaluation := a18.zip [p1, p1, p1, p1, p1, p1, p1, p1, p1]
theorem c18_ok : c18.all (verify series) = true := by decide +kernel
def c19 : List Evaluation := a19.zip [p14, p14, p14, p14, p14, p14, p14, p14, p14]
theorem c19_ok : c19.all (verify series) = true := by decide +kernel
def c20 : List Evaluation := a20.zip [p14, p14, p14, p14, p14, p14, p14, p14, p14]
theorem c20_ok : c20.all (verify series) = true := by decide +kernel
def c21 : List Evaluation := a21.zip [p14, p14, p14, p14, p14, p14, p14, p14, p14]
theorem c21_ok : c21.all (verify series) = true := by decide +kernel
def c22 : List Evaluation := a22.zip [p14, p1, p1, p1, p1, p1, p1, p1, p1]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p1, p1, p1, p1, p1, p1, p1, p1, p1]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p1, p1, p1, p1, p1, p1, p1, p1, p1]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p1, p1, p1, p1, p1, p1, p1, p1, p1]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p1, p1, p1, p1, p1, p1, p1, p1, p1]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p1, p1, p1, p1, p1, p1, p1, p1, p1]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p1, p1, p1, p1, p5, p5, p5, p5, p5]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p5, p5, p5, p5, p5, p5, p5, p5, p5]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p5, p5, p5, p5, p5, p5, p5, p5, p5]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p5, p5, p5, p5, p5, p5, p5, p5, p5]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p5, p5, p5, p48, p48, p48, p48, p48, p48]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p48, p48, p48, p48, p48, p48, p48, p48, p48]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p48, p48, p48, p48, p48, p48, p48, p48, p48]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p48, p48, p48, p48, p5, p5, p5, p5, p5]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p5, p5, p5, p5, p5, p5, p5, p5, p5]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p5, p5, p5, p5, p5, p5, p5, p5, p5]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p5, p5, p5, p5, p5, p5, p5, p5, p5]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p5, p5, p5, p5, p5, p5, p5, p5, p5]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p5, p5, p5, p5, p5, p5, p5, p5, p5]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p5, p5, p5, p5, p5, p5, p4, p4, p4]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p4, p4, p4, p4, p4, p4, p4, p4, p4]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p4, p4, p4, p4, p4, p4, p4, p4, p4]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p4, p4, p4, p4, p4, p4, p4, p3, p3]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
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
end T1538
namespace T1542
def series : FastSeries 9 := ⟨s136, [⟨#[s143, s256, s137], #[[⟨0, 0, 1542, 1⟩], [⟨0, 0, 1030, 1⟩], [⟨0, 0, 1542, 1⟩]]⟩, ⟨#[s263, s144, s257, s171], #[[⟨0, 0, 3078, -1⟩, ⟨1, 0, 1030, 1⟩], [⟨0, 0, 3590, -1⟩, ⟨2, 0, 1550, 1⟩], [⟨1, 0, 1030, -1⟩, ⟨2, 0, 1038, 1⟩], [⟨0, 0, 3588, -1⟩, ⟨1, 0, 4, 1⟩, ⟨2, 0, 1536, 1⟩]]⟩, ⟨#[s264, s291, s172], #[[⟨0, 0, 3078, 1⟩, ⟨1, 0, 3086, -1⟩, ⟨2, 0, 1038, 1⟩], [⟨0, 0, 3076, -1⟩, ⟨2, 0, 1024, -1⟩, ⟨3, 0, 3076, 1⟩], [⟨1, 0, 3596, -1⟩, ⟨2, 0, 12, 1⟩, ⟨3, 0, 3588, 1⟩]]⟩, ⟨#[s292], #[[⟨0, 0, 3084, -1⟩, ⟨1, 0, 3076, -1⟩, ⟨2, 0, 3084, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p49, p49, p49, p49, p49, p49, p49, p49, p50]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p51, p51, p51, p51, p51, p51, p52, p52, p52]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p52, p52, p52, p49, p49, p49, p49, p49, p49]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p49, p50, p53, p53, p53, p53, p53, p53, p53]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p51, p54, p54, p54, p54, p54, p54, p54, p55]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p55, p55, p55, p55, p55, p55, p49, p49, p49]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c8_ok : c8.all (verify series) = true := by decide +kernel
def c9 : List Evaluation := a9.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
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
def c15 : List Evaluation := a15.zip [p49, p56, p50, p50, p50, p50, p50, p50, p50]
theorem c15_ok : c15.all (verify series) = true := by decide +kernel
def c16 : List Evaluation := a16.zip [p51, p51, p51, p51, p51, p51, p51, p51, p51]
theorem c16_ok : c16.all (verify series) = true := by decide +kernel
def c17 : List Evaluation := a17.zip [p51, p51, p51, p51, p51, p51, p51, p51, p51]
theorem c17_ok : c17.all (verify series) = true := by decide +kernel
def c18 : List Evaluation := a18.zip [p51, p51, p51, p51, p51, p51, p51, p51, p51]
theorem c18_ok : c18.all (verify series) = true := by decide +kernel
def c19 : List Evaluation := a19.zip [p57, p58, p58, p58, p58, p58, p58, p58, p58]
theorem c19_ok : c19.all (verify series) = true := by decide +kernel
def c20 : List Evaluation := a20.zip [p58, p58, p58, p58, p58, p58, p58, p58, p58]
theorem c20_ok : c20.all (verify series) = true := by decide +kernel
def c21 : List Evaluation := a21.zip [p58, p58, p58, p58, p58, p58, p58, p58, p58]
theorem c21_ok : c21.all (verify series) = true := by decide +kernel
def c22 : List Evaluation := a22.zip [p58, p59, p59, p59, p59, p59, p59, p59, p59]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p59, p59, p59, p59, p59, p59, p59, p59, p59]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p59, p59, p59, p59, p53, p53, p53, p53, p53]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p53, p53, p53, p53, p53, p53, p53, p53, p53]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p53, p53, p53, p53, p53, p53, p53, p53, p53]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p53, p53, p53, p53, p53, p53, p53, p53, p53]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p53, p53, p53, p49, p50, p51, p51, p51, p51]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p51, p51, p51, p60, p60, p60, p60, p60, p60]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p60, p60, p60, p60, p60, p60, p60, p60, p60]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p60, p60, p60, p60, p60, p60, p60, p60, p60]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p60, p60, p60, p61, p62, p62, p62, p62, p62]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p62, p62, p62, p62, p62, p62, p62, p62, p62]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p62, p62, p62, p62, p62, p62, p62, p62, p62]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p62, p62, p62, p62, p63, p63, p63, p63, p63]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p63, p63, p63, p63, p63, p63, p63, p63, p63]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p63, p63, p63, p63, p63, p63, p63, p54, p54]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p54, p54, p54, p54, p54, p54, p54, p54, p54]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p54, p54, p54, p54, p54, p54, p54, p54, p54]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p54, p54, p54, p54, p54, p54, p54, p54, p54]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p54, p54, p54, p54, p54, p54, p53, p64, p64]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p64, p64, p64, p64, p64, p64, p64, p64, p64]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p64, p64, p64, p64, p64, p64, p64, p64, p64]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p64, p64, p64, p64, p64, p64, p64, p65, p65]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p65, p65, p65, p65, p65, p65, p65, p65, p65]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p65, p65, p65, p65, p65, p65, p65, p65, p65]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p65, p55, p55, p55, p55, p55, p55, p55, p55]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p55, p55, p55, p55, p55, p55, p55, p55, p55]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p55, p55, p55, p55, p55, p55, p55, p55, p55]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p55, p55, p55, p55, p55, p55, p55, p55, p55]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p52, p52, p52, p52, p52, p52, p52, p52, p52]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p52, p52, p52, p52, p52, p52, p52, p52, p52]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p52, p52, p52, p49, p49, p49, p49, p49, p49]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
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
end T1542
namespace T1550
def series : FastSeries 9 := ⟨s137, [⟨#[s144, s257, s138], #[[⟨0, 0, 1550, 1⟩], [⟨0, 0, 1038, 1⟩], [⟨0, 0, 1550, 1⟩]]⟩, ⟨#[s264, s145, s258, s172], #[[⟨0, 0, 3086, -1⟩, ⟨1, 0, 1038, 1⟩], [⟨0, 0, 3598, -1⟩, ⟨2, 0, 1566, 1⟩], [⟨1, 0, 1038, -1⟩, ⟨2, 0, 1054, 1⟩], [⟨0, 0, 3596, -1⟩, ⟨1, 0, 12, 1⟩, ⟨2, 0, 1536, 1⟩]]⟩, ⟨#[s265, s292, s173], #[[⟨0, 0, 3086, 1⟩, ⟨1, 0, 3102, -1⟩, ⟨2, 0, 1054, 1⟩], [⟨0, 0, 3084, -1⟩, ⟨2, 0, 1024, -1⟩, ⟨3, 0, 3084, 1⟩], [⟨1, 0, 3612, -1⟩, ⟨2, 0, 28, 1⟩, ⟨3, 0, 3596, 1⟩]]⟩, ⟨#[s293], #[[⟨0, 0, 3100, -1⟩, ⟨1, 0, 3084, -1⟩, ⟨2, 0, 3100, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p50, p51, p51, p51, p51, p51, p53, p64, p64]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p64, p64, p64, p52, p52, p52, p52, p52, p49]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p49, p50, p53, p53, p53, p53, p53, p53, p53]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p51, p54, p54, p54, p54, p54, p54, p54, p55]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p55, p55, p55, p55, p55, p55, p49, p49, p49]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c8_ok : c8.all (verify series) = true := by decide +kernel
def c9 : List Evaluation := a9.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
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
def c15 : List Evaluation := a15.zip [p49, p49, p56, p50, p50, p50, p50, p50, p49]
theorem c15_ok : c15.all (verify series) = true := by decide +kernel
def c16 : List Evaluation := a16.zip [p50, p51, p51, p51, p51, p51, p50, p51, p51]
theorem c16_ok : c16.all (verify series) = true := by decide +kernel
def c17 : List Evaluation := a17.zip [p51, p51, p51, p51, p51, p51, p51, p51, p51]
theorem c17_ok : c17.all (verify series) = true := by decide +kernel
def c18 : List Evaluation := a18.zip [p51, p51, p51, p51, p51, p51, p51, p51, p51]
theorem c18_ok : c18.all (verify series) = true := by decide +kernel
def c19 : List Evaluation := a19.zip [p50, p57, p58, p58, p58, p58, p58, p57, p58]
theorem c19_ok : c19.all (verify series) = true := by decide +kernel
def c20 : List Evaluation := a20.zip [p58, p58, p58, p58, p58, p58, p58, p58, p58]
theorem c20_ok : c20.all (verify series) = true := by decide +kernel
def c21 : List Evaluation := a21.zip [p58, p58, p58, p58, p58, p58, p58, p58, p58]
theorem c21_ok : c21.all (verify series) = true := by decide +kernel
def c22 : List Evaluation := a22.zip [p58, p66, p67, p67, p67, p67, p67, p67, p67]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p67, p67, p67, p67, p67, p67, p67, p67, p67]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p67, p67, p67, p67, p59, p59, p59, p59, p59]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p59, p59, p59, p59, p59, p59, p59, p59, p59]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p59, p53, p53, p53, p53, p53, p53, p53, p53]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p53, p53, p53, p53, p53, p53, p53, p53, p53]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p53, p53, p53, p49, p49, p50, p51, p51, p51]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p51, p51, p49, p51, p60, p60, p60, p60, p60]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p51, p60, p60, p60, p60, p60, p60, p60, p60]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p60, p60, p60, p60, p60, p60, p60, p60, p60]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p60, p60, p60, p51, p61, p62, p62, p62, p62]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p62, p61, p62, p62, p62, p62, p62, p62, p62]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p62, p62, p62, p62, p62, p62, p62, p62, p62]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p62, p62, p62, p62, p68, p69, p69, p69, p69]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p69, p69, p69, p69, p69, p69, p69, p69, p69]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p69, p69, p69, p69, p69, p69, p69, p63, p63]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p63, p63, p63, p63, p63, p63, p63, p63, p63]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p63, p63, p63, p63, p54, p54, p54, p54, p54]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p54, p54, p54, p54, p54, p54, p54, p54, p54]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p54, p54, p54, p54, p54, p54, p49, p53, p64]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p64, p64, p64, p64, p53, p64, p64, p64, p64]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p64, p64, p64, p64, p64, p64, p64, p64, p64]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p64, p64, p64, p64, p64, p64, p64, p70, p71]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p71, p71, p71, p71, p71, p71, p71, p71, p71]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p71, p71, p71, p71, p71, p71, p71, p71, p71]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p71, p65, p65, p65, p65, p65, p65, p65, p65]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p65, p65, p65, p65, p65, p65, p65, p55, p55]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p55, p55, p55, p55, p55, p55, p55, p55, p55]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p55, p55, p55, p55, p55, p55, p55, p55, p55]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p53, p64, p64, p64, p64, p64, p64, p64, p64]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p64, p64, p64, p64, p64, p64, p64, p64, p64]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p64, p64, p64, p52, p52, p52, p52, p52, p52]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p52, p52, p52, p52, p52, p52, p52, p52, p52]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p49, p49, p52, p52, p52, p52, p52, p52, p52]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p52, p52, p52, p52, p52, p52, p52, p52, p49]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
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
end T1550
namespace T1566
def series : FastSeries 9 := ⟨s138, [⟨#[s145, s258, s139], #[[⟨0, 0, 1566, 1⟩], [⟨0, 0, 1054, 1⟩], [⟨0, 0, 1566, 1⟩]]⟩, ⟨#[s265, s146, s259, s173], #[[⟨0, 0, 3102, -1⟩, ⟨1, 0, 1054, 1⟩], [⟨0, 0, 3614, -1⟩, ⟨2, 0, 1598, 1⟩], [⟨1, 0, 1054, -1⟩, ⟨2, 0, 1086, 1⟩], [⟨0, 0, 3612, -1⟩, ⟨1, 0, 28, 1⟩, ⟨2, 0, 1536, 1⟩]]⟩, ⟨#[s266, s293, s174], #[[⟨0, 0, 3102, 1⟩, ⟨1, 0, 3134, -1⟩, ⟨2, 0, 1086, 1⟩], [⟨0, 0, 3100, -1⟩, ⟨2, 0, 1024, -1⟩, ⟨3, 0, 3100, 1⟩], [⟨1, 0, 3644, -1⟩, ⟨2, 0, 60, 1⟩, ⟨3, 0, 3612, 1⟩]]⟩, ⟨#[s294], #[[⟨0, 0, 3132, -1⟩, ⟨1, 0, 3100, -1⟩, ⟨2, 0, 3132, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p49, p50, p51, p51, p51, p51, p49, p53, p64]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p64, p64, p64, p53, p64, p64, p64, p64, p52]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p52, p52, p52, p49, p49, p49, p49, p49, p49]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p49, p50, p53, p53, p53, p53, p53, p53, p53]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p51, p54, p54, p54, p54, p54, p54, p54, p55]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p55, p55, p55, p55, p55, p55, p49, p49, p49]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c8_ok : c8.all (verify series) = true := by decide +kernel
def c9 : List Evaluation := a9.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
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
def c15 : List Evaluation := a15.zip [p49, p49, p49, p56, p50, p50, p50, p50, p49]
theorem c15_ok : c15.all (verify series) = true := by decide +kernel
def c16 : List Evaluation := a16.zip [p49, p50, p51, p51, p51, p51, p49, p50, p51]
theorem c16_ok : c16.all (verify series) = true := by decide +kernel
def c17 : List Evaluation := a17.zip [p51, p51, p51, p50, p51, p51, p51, p51, p51]
theorem c17_ok : c17.all (verify series) = true := by decide +kernel
def c18 : List Evaluation := a18.zip [p51, p51, p51, p51, p51, p51, p51, p51, p51]
theorem c18_ok : c18.all (verify series) = true := by decide +kernel
def c19 : List Evaluation := a19.zip [p50, p50, p57, p58, p58, p58, p58, p50, p57]
theorem c19_ok : c19.all (verify series) = true := by decide +kernel
def c20 : List Evaluation := a20.zip [p58, p58, p58, p58, p57, p58, p58, p58, p58]
theorem c20_ok : c20.all (verify series) = true := by decide +kernel
def c21 : List Evaluation := a21.zip [p58, p58, p58, p58, p58, p58, p58, p58, p58]
theorem c21_ok : c21.all (verify series) = true := by decide +kernel
def c22 : List Evaluation := a22.zip [p58, p53, p66, p67, p67, p67, p67, p66, p67]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p67, p67, p67, p67, p67, p67, p67, p67, p67]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p67, p67, p67, p67, p66, p67, p67, p67, p67]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p67, p67, p67, p67, p67, p67, p67, p67, p67]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p67, p59, p59, p59, p59, p59, p59, p59, p59]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p59, p59, p53, p53, p53, p53, p53, p53, p53]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p53, p53, p53, p49, p49, p49, p50, p51, p51]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p51, p51, p49, p49, p51, p60, p60, p60, p60]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p49, p51, p60, p60, p60, p60, p51, p60, p60]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p60, p60, p60, p60, p60, p60, p60, p60, p60]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p60, p60, p60, p51, p51, p61, p62, p62, p62]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p62, p51, p61, p62, p62, p62, p62, p61, p62]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p62, p62, p62, p62, p62, p62, p62, p62, p62]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p62, p62, p62, p62, p54, p68, p69, p69, p69]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p69, p68, p69, p69, p69, p69, p69, p69, p69]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p69, p69, p69, p69, p69, p69, p69, p68, p69]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p69, p69, p69, p69, p69, p69, p69, p69, p69]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p69, p69, p69, p69, p63, p63, p63, p63, p63]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p63, p63, p63, p63, p63, p54, p54, p54, p54]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p54, p54, p54, p54, p54, p54, p49, p49, p53]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p64, p64, p64, p64, p49, p53, p64, p64, p64]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p64, p53, p64, p64, p64, p64, p64, p64, p64]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p64, p64, p64, p64, p64, p64, p64, p55, p70]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p71, p71, p71, p71, p70, p71, p71, p71, p71]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p71, p71, p71, p71, p71, p71, p71, p71, p71]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p71, p70, p71, p71, p71, p71, p71, p71, p71]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p71, p71, p71, p71, p71, p71, p71, p65, p65]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p65, p65, p65, p65, p65, p65, p65, p65, p55]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p55, p55, p55, p55, p55, p55, p55, p55, p55]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p49, p53, p64, p64, p64, p64, p53, p64, p64]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p64, p64, p64, p64, p64, p64, p64, p64, p64]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p64, p64, p64, p53, p64, p64, p64, p64, p64]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p64, p64, p64, p64, p64, p64, p64, p64, p64]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p52, p52, p52, p52, p52, p52, p52, p52, p52]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p52, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p49, p49, p53, p64, p64, p64, p64, p64, p64]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p64, p64, p64, p64, p64, p64, p64, p64, p52]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p52, p52, p52, p52, p52, p52, p52, p52, p52]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p49, p52, p52, p52, p52, p52, p52, p52, p52]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p52, p52, p49, p49, p49, p49, p49, p49, p49]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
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
end T1566
def certificates : List (Certificate census) := [T65535.cert, T130815.cert, T131071.cert, T262143.cert, T1538.cert, T1542.cert, T1550.cert, T1566.cert]
end P2506_01828.LadderCertificate.WidthNine.B017

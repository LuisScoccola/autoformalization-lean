import P2506_01828.LadderCertificate.WidthNine.SweepShapes
import P2506_01828.LadderCertificate.WidthNine.SweepProfiles

namespace P2506_01828.LadderCertificate.WidthNine.B004
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace T24
def series : FastSeries 9 := ⟨s25, [⟨#[s26, s200], #[[⟨0, 0, 24, 1⟩], [⟨0, 0, 24, 1⟩]]⟩, ⟨#[s201], #[[⟨0, 0, 56, -1⟩, ⟨1, 0, 7704, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p3, p3, p3, p3, p3, p3, p3, p0, p1]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p1, p1, p1, p1, p5, p5, p5, p5, p2]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p2, p2, p2, p3, p3, p3, p3, p3, p3]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p3, p3, p3, p4, p4, p4, p4, p4, p4]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p3, p3, p4, p4, p4, p4, p4, p4, p3]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p4, p4, p4, p4, p4, p4, p4, p4, p4]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p4, p4, p4, p3, p3, p3, p3, p3, p3]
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
def c22 : List Evaluation := a22.zip [p3, p3, p1, p5, p5, p5, p5, p1, p5]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p5, p5, p5, p5, p5, p5, p5, p5, p5]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p5, p5, p5, p5, p7, p8, p8, p8, p8]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p8, p8, p8, p8, p8, p8, p8, p8, p8]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p8, p6, p6, p6, p6, p6, p6, p6, p6]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p6, p6, p4, p4, p4, p4, p4, p4, p4]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p4, p4, p4, p3, p3, p3, p3, p3, p3]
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
def c35 : List Evaluation := a35.zip [p3, p3, p3, p3, p3, p1, p5, p5, p5]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p5, p1, p5, p5, p5, p5, p5, p5, p5]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p5, p5, p5, p5, p5, p5, p5, p7, p8]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p8, p8, p8, p8, p8, p8, p8, p8, p8]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p8, p8, p8, p8, p6, p6, p6, p6, p6]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p6, p6, p6, p6, p6, p4, p4, p4, p4]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p4, p4, p4, p4, p4, p4, p3, p3, p3]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p3, p3, p3, p3, p3, p3, p3, p3, p1]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p5, p5, p5, p5, p1, p5, p5, p5, p5]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p5, p5, p5, p5, p5, p5, p5, p5, p5]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p5, p7, p8, p8, p8, p8, p8, p8, p8]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p8, p8, p8, p8, p8, p8, p8, p6, p6]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p6, p6, p6, p6, p6, p6, p6, p6, p4]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p4, p4, p4, p4, p4, p4, p4, p4, p4]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p3, p1, p5, p5, p5, p5, p1, p5, p5]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p5, p5, p5, p5, p5, p5, p5, p5, p5]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p5, p5, p5, p7, p8, p8, p8, p8, p8]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p8, p8, p8, p8, p8, p8, p8, p8, p8]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p6, p6, p6, p6, p6, p6, p6, p6, p6]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p6, p4, p4, p4, p4, p4, p4, p4, p4]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p4, p4, p1, p5, p5, p5, p5, p5, p5]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p5, p5, p5, p5, p5, p5, p5, p5, p2]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p2, p2, p2, p2, p2, p2, p2, p2, p2]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p3, p2, p2, p2, p2, p2, p2, p2, p2]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p2, p2, p3, p3, p3, p3, p3, p3, p3]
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
end T24
namespace T56
def series : FastSeries 9 := ⟨s26, [⟨#[s27, s201], #[[⟨0, 0, 56, 1⟩], [⟨0, 0, 56, 1⟩]]⟩, ⟨#[s202], #[[⟨0, 0, 120, -1⟩, ⟨1, 0, 7736, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p3, p3, p3, p3, p3, p3, p3, p3, p0]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p1, p1, p1, p3, p1, p5, p5, p5, p1]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p5, p5, p5, p2, p2, p2, p3, p3, p3]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p3, p3, p3, p4, p4, p4, p4, p4, p4]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p3, p3, p4, p4, p4, p4, p4, p4, p3]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p4, p4, p4, p4, p4, p4, p4, p4, p4]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p4, p4, p4, p3, p3, p3, p3, p3, p3]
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
def c22 : List Evaluation := a22.zip [p3, p3, p3, p1, p5, p5, p5, p3, p1]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p5, p5, p5, p1, p5, p5, p5, p5, p5]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p5, p5, p5, p5, p4, p7, p8, p8, p8]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p7, p8, p8, p8, p8, p8, p8, p8, p8]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p8, p7, p8, p8, p8, p8, p8, p8, p8]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p8, p8, p6, p6, p6, p6, p6, p6, p4]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p4, p4, p4, p3, p3, p3, p3, p3, p3]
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
def c35 : List Evaluation := a35.zip [p3, p3, p3, p3, p3, p3, p1, p5, p5]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p5, p3, p1, p5, p5, p5, p1, p5, p5]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p5, p5, p5, p5, p5, p5, p5, p4, p7]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p8, p8, p8, p7, p8, p8, p8, p8, p8]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p8, p8, p8, p8, p7, p8, p8, p8, p8]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p8, p8, p8, p8, p8, p6, p6, p6, p6]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p6, p6, p4, p4, p4, p4, p3, p3, p3]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p1, p5, p5, p5, p3, p1, p5, p5, p5]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p1, p5, p5, p5, p5, p5, p5, p5, p5]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p5, p4, p7, p8, p8, p8, p7, p8, p8]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p8, p8, p8, p8, p8, p8, p8, p7, p8]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p8, p8, p8, p8, p8, p8, p8, p8, p6]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p6, p6, p6, p6, p6, p4, p4, p4, p4]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p3, p3, p1, p5, p5, p5, p3, p1, p5]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p5, p5, p1, p5, p5, p5, p5, p5, p5]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p5, p5, p5, p4, p7, p8, p8, p8, p7]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p8, p8, p8, p8, p8, p8, p8, p8, p8]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p7, p8, p8, p8, p8, p8, p8, p8, p8]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p8, p6, p6, p6, p6, p6, p6, p4, p4]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p4, p4, p3, p1, p5, p5, p5, p1, p5]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p5, p5, p5, p5, p5, p5, p5, p5, p1]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p5, p5, p5, p5, p5, p5, p5, p5, p5]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p2, p2, p2, p2, p2, p2, p3, p3, p3]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p3, p1, p5, p5, p5, p5, p5, p5, p5]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p5, p5, p2, p2, p2, p2, p2, p2, p3]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p3, p3, p3, p2, p2, p2, p2, p2, p2]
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
end T56
namespace T120
def series : FastSeries 9 := ⟨s27, [⟨#[s28, s202], #[[⟨0, 0, 120, 1⟩], [⟨0, 0, 120, 1⟩]]⟩, ⟨#[s203], #[[⟨0, 0, 248, -1⟩, ⟨1, 0, 7800, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p0, p1, p1, p3, p3, p1, p5, p5, p3]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p1, p5, p5, p1, p5, p5, p2, p2, p3]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p3, p3, p3, p4, p4, p4, p4, p4, p4]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p3, p3, p4, p4, p4, p4, p4, p4, p3]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p4, p4, p4, p4, p4, p4, p4, p4, p4]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p4, p4, p4, p3, p3, p3, p3, p3, p3]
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
def c22 : List Evaluation := a22.zip [p3, p3, p3, p3, p1, p5, p5, p3, p3]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p1, p5, p5, p3, p1, p5, p5, p1, p5]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p5, p5, p5, p5, p4, p4, p7, p8, p8]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p4, p7, p8, p8, p7, p8, p8, p8, p8]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p8, p4, p7, p8, p8, p7, p8, p8, p8]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p8, p8, p7, p8, p8, p8, p8, p8, p6]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p6, p6, p4, p3, p3, p3, p3, p3, p3]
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
def c35 : List Evaluation := a35.zip [p3, p3, p3, p3, p3, p3, p3, p1, p5]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p5, p3, p3, p1, p5, p5, p3, p1, p5]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p5, p1, p5, p5, p5, p5, p5, p4, p4]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p7, p8, p8, p4, p7, p8, p8, p7, p8]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p8, p8, p8, p8, p4, p7, p8, p8, p7]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p8, p8, p8, p8, p8, p7, p8, p8, p8]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p8, p8, p6, p6, p6, p4, p3, p3, p3]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p3, p1, p5, p5, p3, p3, p1, p5, p5]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p3, p1, p5, p5, p1, p5, p5, p5, p5]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p5, p4, p4, p7, p8, p8, p4, p7, p8]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p8, p7, p8, p8, p8, p8, p8, p4, p7]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p8, p8, p7, p8, p8, p8, p8, p8, p7]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p8, p8, p8, p8, p8, p6, p6, p6, p4]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p3, p3, p3, p1, p5, p5, p3, p3, p1]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p5, p5, p3, p1, p5, p5, p1, p5, p5]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p5, p5, p5, p4, p4, p7, p8, p8, p4]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p7, p8, p8, p7, p8, p8, p8, p8, p8]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p4, p7, p8, p8, p7, p8, p8, p8, p8]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p8, p7, p8, p8, p8, p8, p8, p6, p6]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p6, p4, p3, p3, p1, p5, p5, p3, p1]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p5, p5, p1, p5, p5, p5, p5, p5, p3]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p1, p5, p5, p1, p5, p5, p5, p5, p5]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p1, p5, p5, p5, p5, p5, p2, p2, p2]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p3, p3, p1, p5, p5, p1, p5, p5, p5]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p5, p5, p1, p5, p5, p5, p5, p5, p2]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p2, p2, p3, p1, p5, p5, p5, p5, p5]
theorem c63_ok : c63.all (verify series) = true := by decide +kernel
def c64 : List Evaluation := a64.zip [p2, p2, p2, p3, p2, p2, p2, p3, p3]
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
end T120
namespace T248
def series : FastSeries 9 := ⟨s28, [⟨#[s29, s203], #[[⟨0, 0, 248, 1⟩], [⟨0, 0, 248, 1⟩]]⟩, ⟨#[s204], #[[⟨0, 0, 504, -1⟩, ⟨1, 0, 7928, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p3, p0, p1, p3, p3, p3, p1, p5, p3]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p3, p1, p5, p3, p1, p5, p1, p5, p2]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p3, p3, p3, p4, p4, p4, p4, p4, p4]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p3, p3, p4, p4, p4, p4, p4, p4, p3]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p4, p4, p4, p4, p4, p4, p4, p4, p4]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p4, p4, p4, p3, p3, p3, p3, p3, p3]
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
def c22 : List Evaluation := a22.zip [p3, p3, p3, p3, p3, p1, p5, p3, p3]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p3, p1, p5, p3, p3, p1, p5, p3, p1]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p5, p1, p5, p5, p4, p4, p4, p7, p8]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p4, p4, p7, p8, p4, p7, p8, p7, p8]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p8, p4, p4, p7, p8, p4, p7, p8, p7]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p8, p8, p4, p7, p8, p7, p8, p8, p7]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p8, p8, p6, p3, p3, p3, p3, p3, p3]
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
def c35 : List Evaluation := a35.zip [p3, p3, p3, p3, p3, p3, p3, p3, p1]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p5, p3, p3, p3, p1, p5, p3, p3, p1]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p5, p3, p1, p5, p1, p5, p5, p4, p4]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p4, p7, p8, p4, p4, p7, p8, p4, p7]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p8, p7, p8, p8, p4, p4, p7, p8, p4]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p7, p8, p7, p8, p8, p4, p7, p8, p7]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p8, p8, p7, p8, p8, p6, p3, p3, p3]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p3, p3, p1, p5, p3, p3, p3, p1, p5]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p3, p3, p1, p5, p3, p1, p5, p1, p5]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p5, p4, p4, p4, p7, p8, p4, p4, p7]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p8, p4, p7, p8, p7, p8, p8, p4, p4]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p7, p8, p4, p7, p8, p7, p8, p8, p4]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p7, p8, p7, p8, p8, p7, p8, p8, p6]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p3, p3, p3, p3, p1, p5, p3, p3, p3]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p1, p5, p3, p3, p1, p5, p3, p1, p5]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p1, p5, p5, p4, p4, p4, p7, p8, p4]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p4, p7, p8, p4, p7, p8, p7, p8, p8]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p4, p4, p7, p8, p4, p7, p8, p7, p8]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p8, p4, p7, p8, p7, p8, p8, p7, p8]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p8, p6, p3, p3, p3, p1, p5, p3, p3]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p1, p5, p3, p1, p5, p1, p5, p5, p3]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p3, p1, p5, p3, p1, p5, p1, p5, p5]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p3, p1, p5, p1, p5, p5, p1, p5, p5]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p2, p3, p3, p1, p5, p3, p1, p5, p1]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p5, p5, p3, p1, p5, p1, p5, p5, p1]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p5, p5, p2, p3, p1, p5, p1, p5, p5]
theorem c63_ok : c63.all (verify series) = true := by decide +kernel
def c64 : List Evaluation := a64.zip [p1, p5, p5, p2, p1, p5, p5, p2, p2]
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
end T248
namespace T504
def series : FastSeries 9 := ⟨s29, [⟨#[s204], #[[⟨0, 0, 504, 1⟩]]⟩, ⟨#[s48], #[[⟨0, 0, 7680, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p3, p3, p0, p3, p3, p3, p3, p1, p3]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p3, p3, p1, p3, p3, p1, p3, p1, p1]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p3, p3, p3, p4, p4, p4, p4, p4, p4]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p3, p3, p4, p4, p4, p4, p4, p4, p3]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p4, p4, p4, p4, p4, p4, p4, p4, p4]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p4, p4, p4, p3, p3, p3, p3, p3, p3]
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
def c22 : List Evaluation := a22.zip [p3, p3, p3, p3, p3, p3, p1, p3, p3]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p3, p3, p1, p3, p3, p3, p1, p3, p3]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p1, p3, p1, p1, p4, p4, p4, p4, p7]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p4, p4, p4, p7, p4, p4, p7, p4, p7]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p7, p4, p4, p4, p7, p4, p4, p7, p4]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p7, p7, p4, p4, p7, p4, p7, p7, p4]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p7, p7, p7, p3, p3, p3, p3, p3, p3]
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
def c36 : List Evaluation := a36.zip [p1, p3, p3, p3, p3, p1, p3, p3, p3]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p1, p3, p3, p1, p3, p1, p1, p4, p4]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p4, p4, p7, p4, p4, p4, p7, p4, p4]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p7, p4, p7, p7, p4, p4, p4, p7, p4]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p4, p7, p4, p7, p7, p4, p4, p7, p4]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p7, p7, p4, p7, p7, p7, p3, p3, p3]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p3, p3, p3, p1, p3, p3, p3, p3, p1]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p3, p3, p3, p1, p3, p3, p1, p3, p1]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p1, p4, p4, p4, p4, p7, p4, p4, p4]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p7, p4, p4, p7, p4, p7, p7, p4, p4]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p4, p7, p4, p4, p7, p4, p7, p7, p4]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p4, p7, p4, p7, p7, p4, p7, p7, p7]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p3, p3, p3, p3, p3, p1, p3, p3, p3]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p3, p1, p3, p3, p3, p1, p3, p3, p1]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p3, p1, p1, p4, p4, p4, p4, p7, p4]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p4, p4, p7, p4, p4, p7, p4, p7, p7]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p4, p4, p4, p7, p4, p4, p7, p4, p7]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p7, p4, p4, p7, p4, p7, p7, p4, p7]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p7, p7, p3, p3, p3, p3, p1, p3, p3]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p3, p1, p3, p3, p1, p3, p1, p1, p3]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p3, p3, p1, p3, p3, p1, p3, p1, p1]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p3, p3, p1, p3, p1, p1, p3, p1, p1]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p1, p3, p3, p3, p1, p3, p3, p1, p3]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p1, p1, p3, p3, p1, p3, p1, p1, p3]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p1, p1, p1, p3, p3, p1, p3, p1, p1]
theorem c63_ok : c63.all (verify series) = true := by decide +kernel
def c64 : List Evaluation := a64.zip [p3, p1, p1, p1, p3, p1, p1, p1, p1]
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
end T504
namespace T16
def series : FastSeries 9 := ⟨s30, [⟨#[s31, s220], #[[⟨0, 0, 16, 1⟩], [⟨0, 0, 16, 1⟩]]⟩, ⟨#[s221], #[[⟨0, 0, 48, -1⟩, ⟨1, 0, 15888, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p3, p3, p3, p0, p1, p1, p1, p1, p2]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p2, p2, p2, p3, p3, p3, p3, p3, p3]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p3, p3, p3, p3, p4, p4, p4, p4, p4]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p3, p3, p3, p4, p4, p4, p4, p4, p3]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p3, p4, p4, p4, p4, p4, p3, p4, p4]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p4, p4, p4, p4, p4, p4, p4, p4, p3]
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
def c24 : List Evaluation := a24.zip [p3, p3, p3, p3, p1, p5, p5, p5, p5]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p5, p5, p5, p5, p5, p5, p5, p5, p5]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p5, p6, p6, p6, p6, p6, p6, p6, p6]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p6, p6, p4, p4, p4, p4, p4, p4, p4]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p4, p4, p4, p3, p3, p3, p3, p3, p3]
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
def c39 : List Evaluation := a39.zip [p5, p5, p5, p5, p6, p6, p6, p6, p6]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p6, p6, p6, p6, p6, p4, p4, p4, p4]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p4, p4, p4, p4, p4, p4, p3, p3, p3]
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
def c48 : List Evaluation := a48.zip [p5, p5, p5, p5, p5, p5, p5, p6, p6]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p6, p6, p6, p6, p6, p6, p6, p6, p4]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p4, p4, p4, p4, p4, p4, p4, p4, p4]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p3, p3, p3, p1, p5, p5, p5, p5, p5]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p5, p5, p5, p5, p5, p5, p5, p5, p5]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p6, p6, p6, p6, p6, p6, p6, p6, p6]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p6, p4, p4, p4, p4, p4, p4, p4, p4]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p4, p4, p1, p5, p5, p5, p5, p5, p5]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p5, p5, p5, p5, p5, p5, p5, p5, p6]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p6, p6, p6, p6, p6, p6, p6, p6, p6]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p4, p4, p4, p4, p4, p4, p4, p4, p4]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p4, p2, p2, p2, p2, p2, p2, p2, p2]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p2, p2, p3, p3, p3, p3, p3, p3, p3]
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
end T16
namespace T48
def series : FastSeries 9 := ⟨s31, [⟨#[s32, s221], #[[⟨0, 0, 48, 1⟩], [⟨0, 0, 48, 1⟩]]⟩, ⟨#[s222], #[[⟨0, 0, 112, -1⟩, ⟨1, 0, 15920, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p3, p3, p3, p3, p0, p1, p1, p1, p1]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p5, p5, p5, p2, p2, p2, p3, p3, p3]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p3, p3, p3, p3, p4, p4, p4, p4, p4]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p3, p3, p3, p4, p4, p4, p4, p4, p3]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p3, p4, p4, p4, p4, p4, p3, p4, p4]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p4, p4, p4, p4, p4, p4, p4, p4, p3]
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
def c24 : List Evaluation := a24.zip [p3, p3, p3, p3, p3, p1, p5, p5, p5]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p1, p5, p5, p5, p5, p5, p5, p5, p5]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p5, p7, p8, p8, p8, p8, p8, p8, p8]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p8, p8, p6, p6, p6, p6, p6, p6, p4]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p4, p4, p4, p3, p3, p3, p3, p3, p3]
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
def c37 : List Evaluation := a37.zip [p3, p3, p3, p3, p3, p3, p3, p3, p1]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p5, p5, p5, p1, p5, p5, p5, p5, p5]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p5, p5, p5, p5, p7, p8, p8, p8, p8]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p8, p8, p8, p8, p8, p6, p6, p6, p6]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p6, p6, p4, p4, p4, p4, p3, p3, p3]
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
def c47 : List Evaluation := a47.zip [p3, p3, p1, p5, p5, p5, p1, p5, p5]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p5, p5, p5, p5, p5, p5, p5, p7, p8]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p8, p8, p8, p8, p8, p8, p8, p8, p6]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p6, p6, p6, p6, p6, p4, p4, p4, p4]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p3, p3, p3, p3, p1, p5, p5, p5, p1]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p5, p5, p5, p5, p5, p5, p5, p5, p5]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p7, p8, p8, p8, p8, p8, p8, p8, p8]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p8, p6, p6, p6, p6, p6, p6, p4, p4]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p4, p4, p3, p1, p5, p5, p5, p1, p5]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p5, p5, p5, p5, p5, p5, p5, p5, p7]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p8, p8, p8, p8, p8, p8, p8, p8, p8]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p6, p6, p6, p6, p6, p6, p4, p4, p4]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p4, p1, p5, p5, p5, p5, p5, p5, p5]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p5, p5, p2, p2, p2, p2, p2, p2, p3]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p3, p3, p3, p2, p2, p2, p2, p2, p2]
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
end T48
namespace T112
def series : FastSeries 9 := ⟨s32, [⟨#[s33, s222], #[[⟨0, 0, 112, 1⟩], [⟨0, 0, 112, 1⟩]]⟩, ⟨#[s223], #[[⟨0, 0, 240, -1⟩, ⟨1, 0, 15984, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p3, p3, p3, p3, p3, p0, p1, p1, p3]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p1, p5, p5, p1, p5, p5, p2, p2, p3]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p3, p3, p3, p3, p4, p4, p4, p4, p4]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p3, p3, p3, p4, p4, p4, p4, p4, p3]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p3, p4, p4, p4, p4, p4, p3, p4, p4]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p4, p4, p4, p4, p4, p4, p4, p4, p3]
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
def c24 : List Evaluation := a24.zip [p3, p3, p3, p3, p3, p3, p1, p5, p5]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p3, p1, p5, p5, p1, p5, p5, p5, p5]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p5, p4, p7, p8, p8, p7, p8, p8, p8]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p8, p8, p7, p8, p8, p8, p8, p8, p6]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p6, p6, p4, p3, p3, p3, p3, p3, p3]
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
def c37 : List Evaluation := a37.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p1, p5, p5, p3, p1, p5, p5, p1, p5]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p5, p5, p5, p5, p4, p7, p8, p8, p7]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p8, p8, p8, p8, p8, p7, p8, p8, p8]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p8, p8, p6, p6, p6, p4, p3, p3, p3]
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
def c47 : List Evaluation := a47.zip [p3, p3, p3, p1, p5, p5, p3, p1, p5]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p5, p1, p5, p5, p5, p5, p5, p4, p7]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p8, p8, p7, p8, p8, p8, p8, p8, p7]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p8, p8, p8, p8, p8, p6, p6, p6, p4]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p3, p3, p3, p3, p3, p1, p5, p5, p3]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p1, p5, p5, p1, p5, p5, p5, p5, p5]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p4, p7, p8, p8, p7, p8, p8, p8, p8]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p8, p7, p8, p8, p8, p8, p8, p6, p6]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p6, p4, p3, p3, p1, p5, p5, p3, p1]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p5, p5, p1, p5, p5, p5, p5, p5, p4]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p7, p8, p8, p7, p8, p8, p8, p8, p8]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p7, p8, p8, p8, p8, p8, p6, p6, p6]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p4, p3, p1, p5, p5, p1, p5, p5, p5]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p5, p5, p1, p5, p5, p5, p5, p5, p2]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p2, p2, p3, p1, p5, p5, p5, p5, p5]
theorem c63_ok : c63.all (verify series) = true := by decide +kernel
def c64 : List Evaluation := a64.zip [p2, p2, p2, p3, p2, p2, p2, p3, p3]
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
end T112
def certificates : List (Certificate census) := [T24.cert, T56.cert, T120.cert, T248.cert, T504.cert, T16.cert, T48.cert, T112.cert]
end P2506_01828.LadderCertificate.WidthNine.B004

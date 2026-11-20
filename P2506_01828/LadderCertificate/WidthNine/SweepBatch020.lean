import P2506_01828.LadderCertificate.WidthNine.SweepShapes
import P2506_01828.LadderCertificate.WidthNine.SweepProfiles

namespace P2506_01828.LadderCertificate.WidthNine.B020
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace T8190
def series : FastSeries 9 := ⟨s155, [⟨#[s160, s275, s183], #[[⟨0, 0, 8190, 1⟩], [⟨0, 0, 7678, 1⟩], [⟨0, 0, 8188, 1⟩]]⟩, ⟨#[s280, s188, s303], #[[⟨0, 0, 15870, -1⟩, ⟨1, 0, 7678, 1⟩], [⟨0, 0, 16380, -1⟩, ⟨2, 0, 8188, 1⟩], [⟨1, 0, 7676, -1⟩, ⟨2, 0, 7676, 1⟩]]⟩, ⟨#[s308], #[[⟨0, 0, 15868, 1⟩, ⟨1, 0, 15868, -1⟩, ⟨2, 0, 7676, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p15, p15, p15, p15, p15, p15, p15, p17, p15]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p15, p15, p36, p15, p15, p36, p15, p36, p36]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p15, p15, p15, p16, p17, p17, p17, p17, p17]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p15, p15, p17, p36, p36, p36, p36, p36, p15]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p17, p36, p36, p36, p36, p36, p17, p36, p36]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p36, p36, p36, p37, p37, p37, p37, p37, p15]
theorem c8_ok : c8.all (verify series) = true := by decide +kernel
def c9 : List Evaluation := a9.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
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
def c17 : List Evaluation := a17.zip [p15, p15, p21, p15, p15, p15, p15, p16, p15]
theorem c17_ok : c17.all (verify series) = true := by decide +kernel
def c18 : List Evaluation := a18.zip [p15, p15, p16, p15, p15, p16, p15, p16, p16]
theorem c18_ok : c18.all (verify series) = true := by decide +kernel
def c19 : List Evaluation := a19.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c19_ok : c19.all (verify series) = true := by decide +kernel
def c20 : List Evaluation := a20.zip [p15, p15, p15, p16, p15, p15, p15, p15, p17]
theorem c20_ok : c20.all (verify series) = true := by decide +kernel
def c21 : List Evaluation := a21.zip [p15, p15, p15, p17, p15, p15, p17, p15, p17]
theorem c21_ok : c21.all (verify series) = true := by decide +kernel
def c22 : List Evaluation := a22.zip [p17, p15, p15, p15, p15, p15, p16, p15, p15]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p15, p15, p17, p15, p15, p15, p17, p15, p15]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p17, p15, p17, p17, p16, p16, p16, p16, p94]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p16, p16, p16, p94, p16, p16, p94, p16, p94]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p94, p17, p17, p17, p95, p17, p17, p95, p17]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p95, p95, p17, p17, p95, p17, p95, p95, p17]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p95, p95, p95, p15, p15, p15, p15, p15, p15]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p15, p15, p15, p15, p15, p16, p15, p15, p15]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p15, p17, p15, p15, p15, p17, p15, p15, p17]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p15, p17, p17, p15, p15, p15, p15, p15, p15]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p15, p15, p15, p15, p15, p15, p17, p15, p15]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p15, p15, p36, p15, p15, p15, p36, p15, p15]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p36, p15, p36, p36, p15, p15, p15, p15, p15]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p17, p15, p15, p15, p15, p36, p15, p15, p15]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p36, p15, p15, p36, p15, p36, p36, p17, p17]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p17, p17, p39, p17, p17, p17, p39, p17, p17]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p39, p17, p39, p39, p36, p36, p36, p43, p36]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p36, p43, p36, p43, p43, p36, p36, p43, p36]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p43, p43, p36, p43, p43, p43, p15, p15, p15]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p17, p15, p15, p15, p15, p36, p15, p15, p15]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p36, p15, p15, p36, p15, p36, p36, p15, p15]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p15, p15, p15, p17, p15, p15, p15, p15, p36]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p15, p15, p15, p36, p15, p15, p36, p15, p36]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p36, p17, p17, p17, p17, p39, p17, p17, p17]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p39, p17, p17, p39, p17, p39, p39, p36, p36]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p36, p43, p36, p36, p43, p36, p43, p43, p36]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p36, p43, p36, p43, p43, p36, p43, p43, p43]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p15, p15, p15, p15, p15, p17, p15, p15, p15]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p15, p36, p15, p15, p15, p36, p15, p15, p36]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p15, p36, p36, p17, p17, p17, p17, p39, p17]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p17, p17, p39, p17, p17, p39, p17, p39, p39]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p36, p36, p36, p43, p36, p36, p43, p36, p43]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p43, p36, p36, p43, p36, p43, p43, p36, p43]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p43, p43, p15, p15, p15, p15, p36, p15, p15]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p15, p36, p15, p15, p36, p15, p36, p36, p37]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p37, p37, p45, p37, p37, p45, p37, p45, p45]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p37, p37, p45, p37, p45, p45, p37, p45, p45]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p45, p15, p15, p15, p36, p15, p15, p36, p15]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p36, p36, p15, p15, p36, p15, p36, p36, p15]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p36, p36, p36, p15, p15, p36, p15, p36, p36]
theorem c63_ok : c63.all (verify series) = true := by decide +kernel
def c64 : List Evaluation := a64.zip [p15, p36, p36, p36, p15, p36, p36, p36, p36]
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
end T8190
namespace T15902
def series : FastSeries 9 := ⟨s156, [⟨#[s276, s157, s184], #[[⟨0, 0, 15390, 1⟩], [⟨0, 0, 15902, 1⟩], [⟨0, 0, 15900, 1⟩]]⟩, ⟨#[s277, s304, s185], #[[⟨0, 0, 15390, -1⟩, ⟨1, 0, 15422, 1⟩], [⟨0, 0, 15388, -1⟩, ⟨2, 0, 15388, 1⟩], [⟨1, 0, 15932, -1⟩, ⟨2, 0, 15900, 1⟩]]⟩, ⟨#[s305], #[[⟨0, 0, 15420, 1⟩, ⟨1, 0, 15388, -1⟩, ⟨2, 0, 15420, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p15, p15, p15, p15, p15, p15, p15, p15, p35]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p35, p35, p35, p15, p15, p15, p15, p15, p15]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p15, p15, p15, p15, p17, p17, p17, p17, p17]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p15, p15, p15, p36, p36, p36, p36, p36, p15]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p15, p36, p36, p36, p36, p36, p15, p36, p36]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p36, p36, p36, p36, p36, p36, p36, p36, p15]
theorem c8_ok : c8.all (verify series) = true := by decide +kernel
def c9 : List Evaluation := a9.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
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
def c17 : List Evaluation := a17.zip [p15, p15, p15, p21, p16, p16, p16, p16, p16]
theorem c17_ok : c17.all (verify series) = true := by decide +kernel
def c18 : List Evaluation := a18.zip [p16, p16, p16, p16, p16, p16, p16, p16, p16]
theorem c18_ok : c18.all (verify series) = true := by decide +kernel
def c19 : List Evaluation := a19.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c19_ok : c19.all (verify series) = true := by decide +kernel
def c20 : List Evaluation := a20.zip [p15, p15, p15, p15, p16, p17, p17, p17, p17]
theorem c20_ok : c20.all (verify series) = true := by decide +kernel
def c21 : List Evaluation := a21.zip [p17, p17, p17, p17, p17, p17, p17, p17, p17]
theorem c21_ok : c21.all (verify series) = true := by decide +kernel
def c22 : List Evaluation := a22.zip [p17, p15, p15, p15, p15, p15, p15, p16, p17]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p17, p17, p17, p17, p17, p17, p17, p17, p17]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p17, p17, p17, p17, p16, p17, p17, p17, p17]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p17, p17, p17, p17, p17, p17, p17, p17, p17]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p17, p77, p77, p77, p77, p77, p77, p77, p77]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p77, p77, p17, p17, p17, p17, p17, p17, p17]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p17, p17, p17, p15, p15, p15, p15, p15, p15]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p15, p15, p15, p15, p15, p15, p16, p17, p17]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p17, p17, p17, p17, p17, p17, p17, p17, p17]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p17, p17, p17, p15, p15, p15, p15, p15, p15]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p15, p15, p15, p15, p15, p15, p15, p17, p36]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p36, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p36, p36, p36, p36, p15, p15, p15, p15, p15]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p15, p17, p36, p36, p36, p36, p36, p36, p36]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p36, p36, p36, p36, p36, p36, p36, p17, p36]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p36, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p36, p36, p36, p36, p40, p40, p40, p40, p40]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p40, p40, p40, p40, p40, p36, p36, p36, p36]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p36, p36, p36, p36, p36, p36, p15, p15, p15]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p15, p17, p36, p36, p36, p36, p36, p36, p36]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p36, p36, p36, p36, p36, p36, p36, p15, p15]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p15, p15, p15, p15, p17, p36, p36, p36, p36]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p36, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p36, p17, p36, p36, p36, p36, p36, p36, p36]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p36, p36, p36, p36, p36, p36, p36, p40, p40]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p40, p40, p40, p40, p40, p40, p40, p40, p36]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p36, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p15, p15, p15, p15, p15, p15, p17, p36, p36]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p36, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p36, p36, p36, p17, p36, p36, p36, p36, p36]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p36, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p40, p40, p40, p40, p40, p40, p40, p40, p40]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p40, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p36, p36, p17, p36, p36, p36, p36, p36, p36]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p36, p36, p36, p36, p36, p36, p36, p36, p40]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p40, p40, p40, p40, p40, p40, p40, p40, p40]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p36, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p36, p35, p35, p35, p35, p35, p35, p35, p35]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p35, p35, p15, p15, p15, p15, p15, p15, p15]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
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
end T15902
namespace T15934
def series : FastSeries 9 := ⟨s157, [⟨#[s161, s277, s158, s185], #[[⟨0, 0, 15934, 1⟩], [⟨0, 0, 15422, 1⟩], [⟨0, 0, 15934, 1⟩], [⟨0, 0, 15932, 1⟩]]⟩, ⟨#[s281, s162, s278, s189, s305, s186], #[[⟨0, 0, 31806, -1⟩, ⟨1, 0, 15422, 1⟩], [⟨0, 0, 32318, -1⟩, ⟨2, 0, 15998, 1⟩], [⟨1, 0, 15422, -1⟩, ⟨2, 0, 15486, 1⟩], [⟨0, 0, 32316, -1⟩, ⟨3, 0, 15932, 1⟩], [⟨1, 0, 15420, -1⟩, ⟨3, 0, 15420, 1⟩], [⟨2, 0, 15996, -1⟩, ⟨3, 0, 15932, 1⟩]]⟩, ⟨#[s282, s309, s190, s306], #[[⟨0, 0, 31806, 1⟩, ⟨1, 0, 31870, -1⟩, ⟨2, 0, 15486, 1⟩], [⟨0, 0, 31804, 1⟩, ⟨3, 0, 31804, -1⟩, ⟨4, 0, 15420, 1⟩], [⟨1, 0, 32380, 1⟩, ⟨3, 0, 32316, -1⟩, ⟨5, 0, 15996, 1⟩], [⟨2, 0, 15484, 1⟩, ⟨4, 0, 15420, -1⟩, ⟨5, 0, 15484, 1⟩]]⟩, ⟨#[s310], #[[⟨0, 0, 31868, -1⟩, ⟨1, 0, 31804, 1⟩, ⟨2, 0, 31868, -1⟩, ⟨3, 0, 15484, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p49, p49, p49, p49, p49, p49, p49, p49, p51]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p60, p60, p60, p78, p78, p78, p49, p49, p49]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p49, p49, p49, p49, p51, p60, p60, p60, p60]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p49, p49, p49, p60, p79, p79, p79, p79, p49]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p49, p60, p79, p79, p79, p79, p49, p60, p79]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p79, p79, p79, p60, p79, p79, p79, p79, p80]
theorem c8_ok : c8.all (verify series) = true := by decide +kernel
def c9 : List Evaluation := a9.zip [p80, p80, p80, p49, p49, p49, p49, p49, p49]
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
def c17 : List Evaluation := a17.zip [p49, p49, p49, p49, p56, p50, p50, p50, p50]
theorem c17_ok : c17.all (verify series) = true := by decide +kernel
def c18 : List Evaluation := a18.zip [p51, p51, p51, p51, p51, p51, p51, p51, p51]
theorem c18_ok : c18.all (verify series) = true := by decide +kernel
def c19 : List Evaluation := a19.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c19_ok : c19.all (verify series) = true := by decide +kernel
def c20 : List Evaluation := a20.zip [p49, p49, p49, p49, p49, p50, p51, p51, p51]
theorem c20_ok : c20.all (verify series) = true := by decide +kernel
def c21 : List Evaluation := a21.zip [p51, p60, p60, p60, p60, p60, p60, p60, p60]
theorem c21_ok : c21.all (verify series) = true := by decide +kernel
def c22 : List Evaluation := a22.zip [p60, p49, p49, p49, p49, p49, p49, p49, p50]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p51, p51, p51, p51, p60, p60, p60, p60, p60]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p60, p60, p60, p60, p49, p50, p51, p51, p51]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p51, p60, p60, p60, p60, p60, p60, p60, p60]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p60, p81, p82, p82, p82, p82, p82, p82, p82]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p82, p82, p83, p83, p83, p83, p83, p83, p60]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p60, p60, p60, p49, p49, p49, p49, p49, p49]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p49, p49, p49, p49, p49, p49, p49, p50, p51]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p51, p51, p51, p60, p60, p60, p60, p60, p60]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p60, p60, p60, p49, p49, p49, p49, p49, p49]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p49, p49, p49, p49, p49, p49, p49, p49, p51]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p60, p60, p60, p60, p79, p79, p79, p79, p79]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p79, p79, p79, p79, p49, p49, p49, p49, p49]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p49, p49, p51, p60, p60, p60, p60, p79, p79]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p79, p79, p79, p79, p79, p79, p79, p49, p51]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p60, p60, p60, p60, p79, p79, p79, p79, p79]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p79, p79, p79, p79, p84, p85, p85, p85, p85]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p85, p85, p85, p85, p85, p86, p86, p86, p86]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p86, p86, p79, p79, p79, p79, p49, p49, p49]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p49, p49, p51, p60, p60, p60, p60, p79, p79]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p79, p79, p79, p79, p79, p79, p79, p49, p49]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p49, p49, p49, p49, p49, p51, p60, p60, p60]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p60, p79, p79, p79, p79, p79, p79, p79, p79]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p79, p49, p51, p60, p60, p60, p60, p79, p79]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p79, p79, p79, p79, p79, p79, p79, p84, p85]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p85, p85, p85, p85, p85, p85, p85, p85, p86]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p86, p86, p86, p86, p86, p79, p79, p79, p79]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p49, p49, p49, p49, p49, p49, p49, p51, p60]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p60, p60, p60, p79, p79, p79, p79, p79, p79]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p79, p79, p79, p49, p51, p60, p60, p60, p60]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p79, p79, p79, p79, p79, p79, p79, p79, p79]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p84, p85, p85, p85, p85, p85, p85, p85, p85]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p85, p86, p86, p86, p86, p86, p86, p79, p79]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p79, p79, p49, p51, p60, p60, p60, p60, p79]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p79, p79, p79, p79, p79, p79, p79, p79, p84]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p85, p85, p85, p85, p85, p85, p85, p85, p85]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p86, p86, p86, p86, p86, p86, p79, p79, p79]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p79, p60, p79, p79, p79, p79, p79, p79, p79]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p79, p79, p87, p87, p87, p87, p87, p87, p80]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p80, p80, p80, p78, p78, p78, p78, p78, p78]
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
end T15934
namespace T15998
def series : FastSeries 9 := ⟨s158, [⟨#[s162, s278, s159, s186], #[[⟨0, 0, 15998, 1⟩], [⟨0, 0, 15486, 1⟩], [⟨0, 0, 15998, 1⟩], [⟨0, 0, 15996, 1⟩]]⟩, ⟨#[s282, s163, s279, s190, s306, s187], #[[⟨0, 0, 31870, -1⟩, ⟨1, 0, 15486, 1⟩], [⟨0, 0, 32382, -1⟩, ⟨2, 0, 16126, 1⟩], [⟨1, 0, 15486, -1⟩, ⟨2, 0, 15614, 1⟩], [⟨0, 0, 32380, -1⟩, ⟨3, 0, 15996, 1⟩], [⟨1, 0, 15484, -1⟩, ⟨3, 0, 15484, 1⟩], [⟨2, 0, 16124, -1⟩, ⟨3, 0, 15996, 1⟩]]⟩, ⟨#[s283, s310, s191, s307], #[[⟨0, 0, 31870, 1⟩, ⟨1, 0, 31998, -1⟩, ⟨2, 0, 15614, 1⟩], [⟨0, 0, 31868, 1⟩, ⟨3, 0, 31868, -1⟩, ⟨4, 0, 15484, 1⟩], [⟨1, 0, 32508, 1⟩, ⟨3, 0, 32380, -1⟩, ⟨5, 0, 16124, 1⟩], [⟨2, 0, 15612, 1⟩, ⟨4, 0, 15484, -1⟩, ⟨5, 0, 15612, 1⟩]]⟩, ⟨#[s311], #[[⟨0, 0, 31996, -1⟩, ⟨1, 0, 31868, 1⟩, ⟨2, 0, 31996, -1⟩, ⟨3, 0, 15612, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p51, p60, p60, p60, p79, p79, p78, p78, p49]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p49, p49, p49, p49, p51, p60, p60, p60, p60]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p49, p49, p49, p60, p79, p79, p79, p79, p49]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p49, p60, p79, p79, p79, p79, p49, p60, p79]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p79, p79, p79, p60, p79, p79, p79, p79, p80]
theorem c8_ok : c8.all (verify series) = true := by decide +kernel
def c9 : List Evaluation := a9.zip [p80, p80, p80, p49, p49, p49, p49, p49, p49]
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
def c17 : List Evaluation := a17.zip [p49, p49, p49, p49, p49, p56, p50, p50, p49]
theorem c17_ok : c17.all (verify series) = true := by decide +kernel
def c18 : List Evaluation := a18.zip [p50, p51, p51, p50, p51, p51, p51, p51, p51]
theorem c18_ok : c18.all (verify series) = true := by decide +kernel
def c19 : List Evaluation := a19.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c19_ok : c19.all (verify series) = true := by decide +kernel
def c20 : List Evaluation := a20.zip [p49, p49, p49, p49, p49, p49, p50, p51, p51]
theorem c20_ok : c20.all (verify series) = true := by decide +kernel
def c21 : List Evaluation := a21.zip [p49, p51, p60, p60, p51, p60, p60, p60, p60]
theorem c21_ok : c21.all (verify series) = true := by decide +kernel
def c22 : List Evaluation := a22.zip [p60, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p50, p51, p51, p49, p51, p60, p60, p51, p60]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p60, p60, p60, p60, p49, p49, p50, p51, p51]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p49, p51, p60, p60, p51, p60, p60, p60, p60]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p60, p51, p81, p82, p82, p81, p82, p82, p82]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p82, p82, p88, p89, p89, p89, p89, p89, p83]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p83, p83, p60, p49, p49, p49, p49, p49, p49]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p49, p49, p49, p49, p49, p49, p49, p49, p50]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p51, p51, p49, p51, p60, p60, p51, p60, p60]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p60, p60, p60, p49, p49, p49, p49, p49, p49]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p51, p60, p60, p49, p60, p79, p79, p60, p79]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p79, p79, p79, p79, p49, p49, p49, p49, p49]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p49, p49, p49, p51, p60, p60, p49, p60, p79]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p79, p60, p79, p79, p79, p79, p79, p49, p49]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p51, p60, p60, p49, p60, p79, p79, p60, p79]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p79, p79, p79, p79, p60, p84, p85, p85, p84]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p85, p85, p85, p85, p85, p90, p91, p91, p91]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p91, p91, p86, p86, p86, p79, p49, p49, p49]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p49, p49, p49, p51, p60, p60, p49, p60, p79]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p79, p60, p79, p79, p79, p79, p79, p49, p49]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p49, p49, p49, p49, p49, p49, p51, p60, p60]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p49, p60, p79, p79, p60, p79, p79, p79, p79]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p79, p49, p49, p51, p60, p60, p49, p60, p79]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p79, p60, p79, p79, p79, p79, p79, p60, p84]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p85, p85, p84, p85, p85, p85, p85, p85, p90]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p91, p91, p91, p91, p91, p86, p86, p86, p79]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p49, p49, p49, p49, p49, p49, p49, p49, p51]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p60, p60, p49, p60, p79, p79, p60, p79, p79]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p79, p79, p79, p49, p49, p51, p60, p60, p49]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p60, p79, p79, p60, p79, p79, p79, p79, p79]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p60, p84, p85, p85, p84, p85, p85, p85, p85]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p85, p90, p91, p91, p91, p91, p91, p86, p86]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p86, p79, p49, p49, p51, p60, p60, p49, p60]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p79, p79, p60, p79, p79, p79, p79, p79, p60]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p84, p85, p85, p84, p85, p85, p85, p85, p85]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p90, p91, p91, p91, p91, p91, p86, p86, p86]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p79, p49, p60, p79, p79, p60, p79, p79, p79]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p79, p79, p92, p93, p93, p93, p93, p93, p87]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p87, p87, p80, p60, p79, p79, p79, p79, p79]
theorem c63_ok : c63.all (verify series) = true := by decide +kernel
def c64 : List Evaluation := a64.zip [p78, p78, p78, p49, p78, p78, p78, p49, p49]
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
end T15998
namespace T16126
def series : FastSeries 9 := ⟨s159, [⟨#[s163, s279, s160, s187], #[[⟨0, 0, 16126, 1⟩], [⟨0, 0, 15614, 1⟩], [⟨0, 0, 16126, 1⟩], [⟨0, 0, 16124, 1⟩]]⟩, ⟨#[s283, s164, s280, s191, s307, s188], #[[⟨0, 0, 31998, -1⟩, ⟨1, 0, 15614, 1⟩], [⟨0, 0, 32510, -1⟩, ⟨2, 0, 16382, 1⟩], [⟨1, 0, 15614, -1⟩, ⟨2, 0, 15870, 1⟩], [⟨0, 0, 32508, -1⟩, ⟨3, 0, 16124, 1⟩], [⟨1, 0, 15612, -1⟩, ⟨3, 0, 15612, 1⟩], [⟨2, 0, 16380, -1⟩, ⟨3, 0, 16124, 1⟩]]⟩, ⟨#[s284, s311, s192, s308], #[[⟨0, 0, 31998, 1⟩, ⟨1, 0, 32254, -1⟩, ⟨2, 0, 15870, 1⟩], [⟨0, 0, 31996, 1⟩, ⟨3, 0, 31996, -1⟩, ⟨4, 0, 15612, 1⟩], [⟨1, 0, 32764, 1⟩, ⟨3, 0, 32508, -1⟩, ⟨5, 0, 16380, 1⟩], [⟨2, 0, 15868, 1⟩, ⟨4, 0, 15612, -1⟩, ⟨5, 0, 15868, 1⟩]]⟩, ⟨#[s312], #[[⟨0, 0, 32252, -1⟩, ⟨1, 0, 31996, 1⟩, ⟨2, 0, 32252, -1⟩, ⟨3, 0, 15868, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p49, p51, p60, p49, p60, p79, p60, p79, p78]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p49, p49, p49, p49, p51, p60, p60, p60, p60]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p49, p49, p49, p60, p79, p79, p79, p79, p49]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p49, p60, p79, p79, p79, p79, p49, p60, p79]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p79, p79, p79, p60, p79, p79, p79, p79, p80]
theorem c8_ok : c8.all (verify series) = true := by decide +kernel
def c9 : List Evaluation := a9.zip [p80, p80, p80, p49, p49, p49, p49, p49, p49]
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
def c17 : List Evaluation := a17.zip [p49, p49, p49, p49, p49, p49, p56, p50, p49]
theorem c17_ok : c17.all (verify series) = true := by decide +kernel
def c18 : List Evaluation := a18.zip [p49, p50, p51, p49, p50, p51, p50, p51, p51]
theorem c18_ok : c18.all (verify series) = true := by decide +kernel
def c19 : List Evaluation := a19.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c19_ok : c19.all (verify series) = true := by decide +kernel
def c20 : List Evaluation := a20.zip [p49, p49, p49, p49, p49, p49, p49, p50, p51]
theorem c20_ok : c20.all (verify series) = true := by decide +kernel
def c21 : List Evaluation := a21.zip [p49, p49, p51, p60, p49, p51, p60, p51, p60]
theorem c21_ok : c21.all (verify series) = true := by decide +kernel
def c22 : List Evaluation := a22.zip [p60, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p49, p50, p51, p49, p49, p51, p60, p49, p51]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p60, p51, p60, p60, p49, p49, p49, p50, p51]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p49, p49, p51, p60, p49, p51, p60, p51, p60]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p60, p51, p51, p81, p82, p51, p81, p82, p81]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p82, p82, p60, p88, p89, p88, p89, p89, p88]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p89, p89, p83, p49, p49, p49, p49, p49, p49]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p50, p51, p49, p49, p51, p60, p49, p51, p60]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p51, p60, p60, p49, p49, p49, p49, p49, p49]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p49, p51, p60, p49, p49, p60, p79, p49, p60]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p79, p60, p79, p79, p49, p49, p49, p49, p49]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p49, p49, p49, p49, p51, p60, p49, p49, p60]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p79, p49, p60, p79, p60, p79, p79, p49, p49]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p49, p51, p60, p49, p49, p60, p79, p49, p60]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p79, p60, p79, p79, p60, p60, p84, p85, p60]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p84, p85, p84, p85, p85, p79, p90, p91, p90]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p91, p91, p90, p91, p91, p86, p49, p49, p49]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p49, p49, p49, p49, p51, p60, p49, p49, p60]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p79, p49, p60, p79, p60, p79, p79, p49, p49]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p49, p49, p49, p49, p49, p49, p49, p51, p60]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p49, p49, p60, p79, p49, p60, p79, p60, p79]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p79, p49, p49, p49, p51, p60, p49, p49, p60]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p79, p49, p60, p79, p60, p79, p79, p60, p60]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p84, p85, p60, p84, p85, p84, p85, p85, p79]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p90, p91, p90, p91, p91, p90, p91, p91, p86]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p51, p60, p49, p49, p60, p79, p49, p60, p79]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p60, p79, p79, p49, p49, p49, p51, p60, p49]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p49, p60, p79, p49, p60, p79, p60, p79, p79]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p60, p60, p84, p85, p60, p84, p85, p84, p85]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p85, p79, p90, p91, p90, p91, p91, p90, p91]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p91, p86, p49, p49, p49, p51, p60, p49, p49]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p60, p79, p49, p60, p79, p60, p79, p79, p60]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p60, p84, p85, p60, p84, p85, p84, p85, p85]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p79, p90, p91, p90, p91, p91, p90, p91, p91]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p86, p49, p49, p60, p79, p49, p60, p79, p60]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p79, p79, p80, p92, p93, p92, p93, p93, p92]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p93, p93, p87, p49, p60, p79, p60, p79, p79]
theorem c63_ok : c63.all (verify series) = true := by decide +kernel
def c64 : List Evaluation := a64.zip [p60, p79, p79, p78, p60, p79, p79, p78, p78]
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
end T16126
namespace T16382
def series : FastSeries 9 := ⟨s160, [⟨#[s164, s280, s188], #[[⟨0, 0, 16382, 1⟩], [⟨0, 0, 15870, 1⟩], [⟨0, 0, 16380, 1⟩]]⟩, ⟨#[s284, s192, s308], #[[⟨0, 0, 32254, -1⟩, ⟨1, 0, 15870, 1⟩], [⟨0, 0, 32764, -1⟩, ⟨2, 0, 16380, 1⟩], [⟨1, 0, 15868, -1⟩, ⟨2, 0, 15868, 1⟩]]⟩, ⟨#[s312], #[[⟨0, 0, 32252, 1⟩, ⟨1, 0, 32252, -1⟩, ⟨2, 0, 15868, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p15, p15, p17, p15, p15, p36, p15, p36, p36]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p15, p15, p15, p15, p16, p17, p17, p17, p17]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p15, p15, p15, p17, p36, p36, p36, p36, p15]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p15, p17, p36, p36, p36, p36, p15, p17, p36]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p36, p36, p36, p17, p36, p36, p36, p36, p37]
theorem c8_ok : c8.all (verify series) = true := by decide +kernel
def c9 : List Evaluation := a9.zip [p37, p37, p37, p15, p15, p15, p15, p15, p15]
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
def c17 : List Evaluation := a17.zip [p15, p15, p15, p15, p15, p15, p15, p21, p15]
theorem c17_ok : c17.all (verify series) = true := by decide +kernel
def c18 : List Evaluation := a18.zip [p15, p15, p16, p15, p15, p16, p15, p16, p16]
theorem c18_ok : c18.all (verify series) = true := by decide +kernel
def c19 : List Evaluation := a19.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c19_ok : c19.all (verify series) = true := by decide +kernel
def c20 : List Evaluation := a20.zip [p15, p15, p15, p15, p15, p15, p15, p15, p16]
theorem c20_ok : c20.all (verify series) = true := by decide +kernel
def c21 : List Evaluation := a21.zip [p15, p15, p15, p17, p15, p15, p17, p15, p17]
theorem c21_ok : c21.all (verify series) = true := by decide +kernel
def c22 : List Evaluation := a22.zip [p17, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p15, p15, p16, p15, p15, p15, p17, p15, p15]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p17, p15, p17, p17, p15, p15, p15, p15, p16]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p15, p15, p15, p17, p15, p15, p17, p15, p17]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p17, p16, p16, p16, p94, p16, p16, p94, p16]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p94, p94, p17, p17, p95, p17, p95, p95, p17]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p95, p95, p95, p15, p15, p15, p15, p15, p15]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p15, p16, p15, p15, p15, p17, p15, p15, p17]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p15, p17, p17, p15, p15, p15, p15, p15, p15]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p15, p15, p17, p15, p15, p15, p36, p15, p15]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p36, p15, p36, p36, p15, p15, p15, p15, p15]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p15, p15, p15, p15, p15, p17, p15, p15, p15]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p36, p15, p15, p36, p15, p36, p36, p15, p15]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p15, p15, p17, p15, p15, p15, p36, p15, p15]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p36, p15, p36, p36, p17, p17, p17, p39, p17]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p17, p39, p17, p39, p39, p36, p36, p43, p36]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p43, p43, p36, p43, p43, p43, p15, p15, p15]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p15, p15, p15, p15, p15, p17, p15, p15, p15]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p36, p15, p15, p36, p15, p36, p36, p15, p15]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p15, p15, p15, p15, p15, p15, p15, p15, p17]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p15, p15, p15, p36, p15, p15, p36, p15, p36]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p36, p15, p15, p15, p15, p17, p15, p15, p15]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p36, p15, p15, p36, p15, p36, p36, p17, p17]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p17, p39, p17, p17, p39, p17, p39, p39, p36]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p36, p43, p36, p43, p43, p36, p43, p43, p43]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p15, p17, p15, p15, p15, p36, p15, p15, p36]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p15, p36, p36, p15, p15, p15, p15, p17, p15]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p15, p15, p36, p15, p15, p36, p15, p36, p36]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p17, p17, p17, p39, p17, p17, p39, p17, p39]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p39, p36, p36, p43, p36, p43, p43, p36, p43]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p43, p43, p15, p15, p15, p15, p17, p15, p15]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p15, p36, p15, p15, p36, p15, p36, p36, p17]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p17, p17, p39, p17, p17, p39, p17, p39, p39]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p36, p36, p43, p36, p43, p43, p36, p43, p43]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p43, p15, p15, p15, p36, p15, p15, p36, p15]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p36, p36, p37, p37, p45, p37, p45, p45, p37]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p45, p45, p45, p15, p15, p36, p15, p36, p36]
theorem c63_ok : c63.all (verify series) = true := by decide +kernel
def c64 : List Evaluation := a64.zip [p15, p36, p36, p36, p15, p36, p36, p36, p36]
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
end T16382
namespace T32318
def series : FastSeries 9 := ⟨s161, [⟨#[s281, s162, s189], #[[⟨0, 0, 31806, 1⟩], [⟨0, 0, 32318, 1⟩], [⟨0, 0, 32316, 1⟩]]⟩, ⟨#[s282, s309, s190], #[[⟨0, 0, 31806, -1⟩, ⟨1, 0, 31870, 1⟩], [⟨0, 0, 31804, -1⟩, ⟨2, 0, 31804, 1⟩], [⟨1, 0, 32380, -1⟩, ⟨2, 0, 32316, 1⟩]]⟩, ⟨#[s310], #[[⟨0, 0, 31868, 1⟩, ⟨1, 0, 31804, -1⟩, ⟨2, 0, 31868, 1⟩]]⟩]⟩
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
def c17 : List Evaluation := a17.zip [p15, p15, p15, p15, p15, p15, p15, p15, p21]
theorem c17_ok : c17.all (verify series) = true := by decide +kernel
def c18 : List Evaluation := a18.zip [p16, p16, p16, p16, p16, p16, p16, p16, p16]
theorem c18_ok : c18.all (verify series) = true := by decide +kernel
def c19 : List Evaluation := a19.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c19_ok : c19.all (verify series) = true := by decide +kernel
def c20 : List Evaluation := a20.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c20_ok : c20.all (verify series) = true := by decide +kernel
def c21 : List Evaluation := a21.zip [p16, p17, p17, p17, p17, p17, p17, p17, p17]
theorem c21_ok : c21.all (verify series) = true := by decide +kernel
def c22 : List Evaluation := a22.zip [p17, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p15, p15, p15, p16, p17, p17, p17, p17, p17]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p17, p17, p17, p17, p15, p15, p15, p15, p15]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p16, p17, p17, p17, p17, p17, p17, p17, p17]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p17, p16, p17, p17, p17, p17, p17, p17, p17]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p17, p17, p77, p77, p77, p77, p77, p77, p17]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p17, p17, p17, p15, p15, p15, p15, p15, p15]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p15, p15, p16, p17, p17, p17, p17, p17, p17]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p17, p17, p17, p15, p15, p15, p15, p15, p15]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p15, p15, p15, p17, p36, p36, p36, p36, p36]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p36, p36, p36, p36, p15, p15, p15, p15, p15]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p15, p15, p15, p15, p15, p15, p17, p36, p36]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p36, p36, p36, p36, p36, p36, p36, p15, p15]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p15, p15, p15, p17, p36, p36, p36, p36, p36]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p36, p36, p36, p36, p17, p36, p36, p36, p36]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p36, p36, p36, p36, p36, p40, p40, p40, p40]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p40, p40, p36, p36, p36, p36, p15, p15, p15]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p15, p15, p15, p15, p15, p15, p17, p36, p36]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p36, p36, p36, p36, p36, p36, p36, p15, p15]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p17, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p36, p15, p15, p15, p15, p15, p17, p36, p36]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p36, p36, p36, p36, p36, p36, p36, p17, p36]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p36, p36, p36, p36, p36, p36, p36, p36, p40]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p40, p40, p40, p40, p40, p36, p36, p36, p36]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p15, p15, p17, p36, p36, p36, p36, p36, p36]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p36, p36, p36, p15, p15, p15, p15, p15, p17]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p36, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p17, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p36, p40, p40, p40, p40, p40, p40, p36, p36]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p36, p36, p15, p15, p15, p15, p15, p17, p36]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p36, p36, p36, p36, p36, p36, p36, p36, p17]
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
end T32318
namespace T32382
def series : FastSeries 9 := ⟨s162, [⟨#[s165, s282, s163, s190], #[[⟨0, 0, 32382, 1⟩], [⟨0, 0, 31870, 1⟩], [⟨0, 0, 32382, 1⟩], [⟨0, 0, 32380, 1⟩]]⟩, ⟨#[s285, s166, s283, s193, s310, s191], #[[⟨0, 0, 64638, -1⟩, ⟨1, 0, 31870, 1⟩], [⟨0, 0, 65150, -1⟩, ⟨2, 0, 32510, 1⟩], [⟨1, 0, 31870, -1⟩, ⟨2, 0, 31998, 1⟩], [⟨0, 0, 65148, -1⟩, ⟨3, 0, 32380, 1⟩], [⟨1, 0, 31868, -1⟩, ⟨3, 0, 31868, 1⟩], [⟨2, 0, 32508, -1⟩, ⟨3, 0, 32380, 1⟩]]⟩, ⟨#[s286, s313, s194, s311], #[[⟨0, 0, 64638, 1⟩, ⟨1, 0, 64766, -1⟩, ⟨2, 0, 31998, 1⟩], [⟨0, 0, 64636, 1⟩, ⟨3, 0, 64636, -1⟩, ⟨4, 0, 31868, 1⟩], [⟨1, 0, 65276, 1⟩, ⟨3, 0, 65148, -1⟩, ⟨5, 0, 32508, 1⟩], [⟨2, 0, 31996, 1⟩, ⟨4, 0, 31868, -1⟩, ⟨5, 0, 31996, 1⟩]]⟩, ⟨#[s314], #[[⟨0, 0, 64764, -1⟩, ⟨1, 0, 64636, 1⟩, ⟨2, 0, 64764, -1⟩, ⟨3, 0, 31996, 1⟩]]⟩]⟩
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
def c18 : List Evaluation := a18.zip [p56, p50, p50, p50, p51, p51, p51, p51, p51]
theorem c18_ok : c18.all (verify series) = true := by decide +kernel
def c19 : List Evaluation := a19.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c19_ok : c19.all (verify series) = true := by decide +kernel
def c20 : List Evaluation := a20.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c20_ok : c20.all (verify series) = true := by decide +kernel
def c21 : List Evaluation := a21.zip [p49, p50, p51, p51, p51, p60, p60, p60, p60]
theorem c21_ok : c21.all (verify series) = true := by decide +kernel
def c22 : List Evaluation := a22.zip [p60, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p49, p49, p49, p49, p50, p51, p51, p51, p60]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p60, p60, p60, p60, p49, p49, p49, p49, p49]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p49, p50, p51, p51, p51, p60, p60, p60, p60]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p60, p49, p50, p51, p51, p51, p60, p60, p60]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p60, p60, p81, p82, p82, p82, p82, p82, p83]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p83, p83, p60, p49, p49, p49, p49, p49, p49]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p49, p49, p49, p50, p51, p51, p51, p60, p60]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p60, p60, p60, p49, p49, p49, p49, p49, p49]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p49, p49, p49, p49, p51, p60, p60, p60, p79]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p79, p79, p79, p79, p49, p49, p49, p49, p49]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p49, p49, p49, p49, p49, p49, p49, p51, p60]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p60, p60, p79, p79, p79, p79, p79, p49, p49]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p49, p49, p49, p49, p51, p60, p60, p60, p79]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p79, p79, p79, p79, p49, p51, p60, p60, p60]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p79, p79, p79, p79, p79, p84, p85, p85, p85]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p85, p85, p86, p86, p86, p79, p49, p49, p49]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p49, p49, p49, p49, p49, p49, p49, p51, p60]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p60, p60, p79, p79, p79, p79, p79, p49, p49]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p49, p51, p60, p60, p60, p79, p79, p79, p79]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p79, p49, p49, p49, p49, p49, p49, p51, p60]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p60, p60, p79, p79, p79, p79, p79, p49, p51]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p60, p60, p60, p79, p79, p79, p79, p79, p84]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p85, p85, p85, p85, p85, p86, p86, p86, p79]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p49, p49, p49, p51, p60, p60, p60, p79, p79]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p79, p79, p79, p49, p49, p49, p49, p49, p49]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p51, p60, p60, p60, p79, p79, p79, p79, p79]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p49, p51, p60, p60, p60, p79, p79, p79, p79]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p79, p84, p85, p85, p85, p85, p85, p86, p86]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p86, p79, p49, p49, p49, p49, p49, p49, p51]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p60, p60, p60, p79, p79, p79, p79, p79, p49]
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
end T32382
def certificates : List (Certificate census) := [T8190.cert, T15902.cert, T15934.cert, T15998.cert, T16126.cert, T16382.cert, T32318.cert, T32382.cert]
end P2506_01828.LadderCertificate.WidthNine.B020

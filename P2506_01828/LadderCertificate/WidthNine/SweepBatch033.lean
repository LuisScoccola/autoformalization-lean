import P2506_01828.LadderCertificate.WidthNine.SweepShapes
import P2506_01828.LadderCertificate.WidthNine.SweepProfiles

namespace P2506_01828.LadderCertificate.WidthNine.B033
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace T1150
def series : FastSeries 9 := ⟨s260, [⟨#[s21, s267, s261], #[[⟨0, 0, 124, 1⟩], [⟨0, 0, 1150, 1⟩], [⟨0, 0, 1150, 1⟩]]⟩, ⟨#[s22, s268, s295], #[[⟨0, 0, 124, -1⟩, ⟨2, 0, 252, 1⟩], [⟨1, 0, 3198, -1⟩, ⟨2, 0, 1278, 1⟩], [⟨0, 0, 124, 1⟩, ⟨1, 0, 3196, -1⟩, ⟨2, 0, 1024, 1⟩]]⟩, ⟨#[s296], #[[⟨0, 0, 252, 1⟩, ⟨1, 0, 3324, -1⟩, ⟨2, 0, 3196, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p15, p15, p15, p16, p17, p17, p15, p15, p15]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p25, p26, p26, p15, p15, p25, p26, p26, p15]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p25, p26, p26, p25, p26, p26, p18, p18, p15]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p16, p19, p19, p19, p19, p19, p19, p19, p20]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p20, p20, p20, p20, p20, p20, p15, p15, p15]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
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
def c17 : List Evaluation := a17.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c17_ok : c17.all (verify series) = true := by decide +kernel
def c18 : List Evaluation := a18.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c18_ok : c18.all (verify series) = true := by decide +kernel
def c19 : List Evaluation := a19.zip [p15, p15, p15, p15, p16, p17, p17, p15, p15]
theorem c19_ok : c19.all (verify series) = true := by decide +kernel
def c20 : List Evaluation := a20.zip [p15, p16, p17, p17, p15, p15, p16, p17, p17]
theorem c20_ok : c20.all (verify series) = true := by decide +kernel
def c21 : List Evaluation := a21.zip [p15, p16, p17, p17, p16, p17, p17, p17, p17]
theorem c21_ok : c21.all (verify series) = true := by decide +kernel
def c22 : List Evaluation := a22.zip [p17, p15, p15, p15, p25, p26, p26, p15, p15]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p25, p26, p26, p15, p25, p26, p26, p25, p26]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p26, p26, p26, p26, p15, p15, p25, p26, p26]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p15, p25, p26, p26, p25, p26, p26, p26, p26]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p26, p15, p25, p26, p26, p25, p26, p26, p26]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p26, p26, p25, p26, p26, p26, p26, p26, p18]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p18, p18, p15, p15, p15, p15, p15, p15, p21]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p16, p16, p15, p15, p15, p15, p16, p17, p17]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p15, p15, p15, p16, p17, p17, p15, p15, p16]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p17, p17, p15, p16, p17, p17, p16, p17, p17]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p17, p17, p17, p16, p16, p16, p16, p22, p23]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p23, p16, p16, p16, p22, p23, p23, p16, p16]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p22, p23, p23, p16, p22, p23, p23, p22, p23]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p23, p23, p23, p23, p19, p19, p19, p28, p29]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p29, p19, p19, p28, p29, p29, p19, p28, p29]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p29, p28, p29, p29, p29, p29, p29, p19, p19]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p28, p29, p29, p19, p28, p29, p29, p28, p29]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p29, p29, p29, p29, p19, p28, p29, p29, p28]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p29, p29, p29, p29, p29, p28, p29, p29, p29]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p29, p29, p24, p24, p24, p19, p15, p15, p15]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p15, p25, p26, p26, p15, p15, p15, p25, p26]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p26, p15, p15, p25, p26, p26, p15, p25, p26]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p26, p25, p26, p26, p26, p26, p26, p20, p20]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p20, p30, p31, p31, p20, p20, p30, p31, p31]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p20, p30, p31, p31, p30, p31, p31, p31, p31]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p31, p20, p20, p30, p31, p31, p20, p30, p31]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p31, p30, p31, p31, p31, p31, p31, p20, p30]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p31, p31, p30, p31, p31, p31, p31, p31, p30]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p31, p31, p31, p31, p31, p27, p27, p27, p20]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p15, p15, p15, p25, p26, p26, p15, p15, p25]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p26, p26, p15, p25, p26, p26, p25, p26, p26]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p26, p26, p26, p15, p15, p25, p26, p26, p15]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p25, p26, p26, p25, p26, p26, p26, p26, p26]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p15, p25, p26, p26, p25, p26, p26, p26, p26]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p26, p25, p26, p26, p26, p26, p26, p18, p18]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p18, p15, p15, p15, p25, p26, p26, p15, p25]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p26, p26, p25, p26, p26, p26, p26, p26, p15]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p25, p26, p26, p25, p26, p26, p26, p26, p26]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p25, p26, p26, p26, p26, p26, p18, p18, p18]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p15, p15, p25, p26, p26, p25, p26, p26, p26]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p26, p26, p25, p26, p26, p26, p26, p26, p18]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p18, p18, p15, p25, p26, p26, p26, p26, p26]
theorem c63_ok : c63.all (verify series) = true := by decide +kernel
def c64 : List Evaluation := a64.zip [p18, p18, p18, p15, p18, p18, p18, p15, p15]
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
end T1150
namespace T1278
def series : FastSeries 9 := ⟨s261, [⟨#[s22, s268, s262], #[[⟨0, 0, 252, 1⟩], [⟨0, 0, 1278, 1⟩], [⟨0, 0, 1278, 1⟩]]⟩, ⟨#[s23, s269, s296], #[[⟨0, 0, 252, -1⟩, ⟨2, 0, 508, 1⟩], [⟨1, 0, 3326, -1⟩, ⟨2, 0, 1534, 1⟩], [⟨0, 0, 252, 1⟩, ⟨1, 0, 3324, -1⟩, ⟨2, 0, 1024, 1⟩]]⟩, ⟨#[s297], #[[⟨0, 0, 508, 1⟩, ⟨1, 0, 3580, -1⟩, ⟨2, 0, 3324, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p15, p15, p15, p15, p16, p17, p15, p15, p15]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p15, p25, p26, p15, p15, p15, p25, p26, p15]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p15, p25, p26, p15, p25, p26, p25, p26, p18]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p16, p19, p19, p19, p19, p19, p19, p19, p20]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p20, p20, p20, p20, p20, p20, p15, p15, p15]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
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
def c17 : List Evaluation := a17.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c17_ok : c17.all (verify series) = true := by decide +kernel
def c18 : List Evaluation := a18.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c18_ok : c18.all (verify series) = true := by decide +kernel
def c19 : List Evaluation := a19.zip [p15, p15, p15, p15, p15, p16, p17, p15, p15]
theorem c19_ok : c19.all (verify series) = true := by decide +kernel
def c20 : List Evaluation := a20.zip [p15, p15, p16, p17, p15, p15, p15, p16, p17]
theorem c20_ok : c20.all (verify series) = true := by decide +kernel
def c21 : List Evaluation := a21.zip [p15, p15, p16, p17, p15, p16, p17, p16, p17]
theorem c21_ok : c21.all (verify series) = true := by decide +kernel
def c22 : List Evaluation := a22.zip [p17, p15, p15, p15, p15, p25, p26, p15, p15]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p15, p25, p26, p15, p15, p25, p26, p15, p25]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p26, p25, p26, p26, p15, p15, p15, p25, p26]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p15, p15, p25, p26, p15, p25, p26, p25, p26]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p26, p15, p15, p25, p26, p15, p25, p26, p25]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p26, p26, p15, p25, p26, p25, p26, p26, p25]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p26, p26, p18, p15, p15, p15, p15, p15, p15]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p21, p16, p15, p15, p15, p15, p15, p16, p17]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p15, p15, p15, p15, p16, p17, p15, p15, p15]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p16, p17, p15, p15, p16, p17, p15, p16, p17]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p16, p17, p17, p16, p16, p16, p16, p16, p22]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p23, p16, p16, p16, p16, p22, p23, p16, p16]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p16, p22, p23, p16, p16, p22, p23, p16, p22]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p23, p22, p23, p23, p19, p19, p19, p19, p28]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p29, p19, p19, p19, p28, p29, p19, p19, p28]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p29, p19, p28, p29, p28, p29, p29, p19, p19]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p19, p28, p29, p19, p19, p28, p29, p19, p28]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p29, p28, p29, p29, p19, p19, p28, p29, p19]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p28, p29, p28, p29, p29, p19, p28, p29, p28]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p29, p29, p28, p29, p29, p24, p15, p15, p15]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p15, p15, p25, p26, p15, p15, p15, p15, p25]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p26, p15, p15, p15, p25, p26, p15, p15, p25]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p26, p15, p25, p26, p25, p26, p26, p20, p20]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p20, p20, p30, p31, p20, p20, p20, p30, p31]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p20, p20, p30, p31, p20, p30, p31, p30, p31]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p31, p20, p20, p20, p30, p31, p20, p20, p30]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p31, p20, p30, p31, p30, p31, p31, p20, p20]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p30, p31, p20, p30, p31, p30, p31, p31, p20]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p30, p31, p30, p31, p31, p30, p31, p31, p27]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p15, p15, p15, p15, p25, p26, p15, p15, p15]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p25, p26, p15, p15, p25, p26, p15, p25, p26]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p25, p26, p26, p15, p15, p15, p25, p26, p15]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p15, p25, p26, p15, p25, p26, p25, p26, p26]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p15, p15, p25, p26, p15, p25, p26, p25, p26]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p26, p15, p25, p26, p25, p26, p26, p25, p26]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p26, p18, p15, p15, p15, p25, p26, p15, p15]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p25, p26, p15, p25, p26, p25, p26, p26, p15]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p15, p25, p26, p15, p25, p26, p25, p26, p26]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p15, p25, p26, p25, p26, p26, p25, p26, p26]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p18, p15, p15, p25, p26, p15, p25, p26, p25]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p26, p26, p15, p25, p26, p25, p26, p26, p25]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p26, p26, p18, p15, p25, p26, p25, p26, p26]
theorem c63_ok : c63.all (verify series) = true := by decide +kernel
def c64 : List Evaluation := a64.zip [p25, p26, p26, p18, p25, p26, p26, p18, p18]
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
end T1278
namespace T1534
def series : FastSeries 9 := ⟨s262, [⟨#[s23, s54, s269], #[[⟨0, 0, 508, 1⟩], [⟨0, 0, 1024, 1⟩], [⟨0, 0, 1534, 1⟩]]⟩, ⟨#[s297], #[[⟨0, 0, 508, -1⟩, ⟨1, 0, 1024, -1⟩, ⟨2, 0, 3580, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p3, p3, p3, p3, p3, p1, p3, p3, p3]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p3, p3, p5, p3, p3, p3, p3, p5, p3]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p3, p3, p5, p3, p3, p5, p3, p5, p5]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p1, p5, p5, p5, p5, p5, p5, p5, p4]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p4, p4, p4, p4, p4, p4, p3, p3, p3]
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
def c15 : List Evaluation := a15.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c15_ok : c15.all (verify series) = true := by decide +kernel
def c16 : List Evaluation := a16.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c16_ok : c16.all (verify series) = true := by decide +kernel
def c17 : List Evaluation := a17.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c17_ok : c17.all (verify series) = true := by decide +kernel
def c18 : List Evaluation := a18.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c18_ok : c18.all (verify series) = true := by decide +kernel
def c19 : List Evaluation := a19.zip [p3, p3, p3, p3, p3, p3, p1, p3, p3]
theorem c19_ok : c19.all (verify series) = true := by decide +kernel
def c20 : List Evaluation := a20.zip [p3, p3, p3, p1, p3, p3, p3, p3, p1]
theorem c20_ok : c20.all (verify series) = true := by decide +kernel
def c21 : List Evaluation := a21.zip [p3, p3, p3, p1, p3, p3, p1, p3, p1]
theorem c21_ok : c21.all (verify series) = true := by decide +kernel
def c22 : List Evaluation := a22.zip [p1, p3, p3, p3, p3, p3, p5, p3, p3]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p3, p3, p5, p3, p3, p3, p5, p3, p3]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p5, p3, p5, p5, p3, p3, p3, p3, p5]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p3, p3, p3, p5, p3, p3, p5, p3, p5]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p5, p3, p3, p3, p5, p3, p3, p5, p3]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p5, p5, p3, p3, p5, p3, p5, p5, p3]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p5, p5, p5, p3, p3, p3, p3, p3, p3]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p3, p0, p3, p3, p3, p3, p3, p3, p1]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p3, p3, p3, p3, p3, p1, p3, p3, p3]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p3, p1, p3, p3, p3, p1, p3, p3, p1]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p3, p1, p1, p1, p1, p1, p1, p1, p1]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p32, p1, p1, p1, p1, p1, p32, p1, p1]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p1, p1, p32, p1, p1, p1, p32, p1, p1]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p32, p1, p32, p32, p5, p5, p5, p5, p5]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p33, p5, p5, p5, p5, p33, p5, p5, p5]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p33, p5, p5, p33, p5, p33, p33, p5, p5]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p5, p5, p33, p5, p5, p5, p33, p5, p5]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p33, p5, p33, p33, p5, p5, p5, p33, p5]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p5, p33, p5, p33, p33, p5, p5, p33, p5]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p33, p33, p5, p33, p33, p33, p3, p3, p3]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p3, p3, p3, p5, p3, p3, p3, p3, p3]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p5, p3, p3, p3, p3, p5, p3, p3, p3]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p5, p3, p3, p5, p3, p5, p5, p4, p4]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p4, p4, p4, p8, p4, p4, p4, p4, p8]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p4, p4, p4, p8, p4, p4, p8, p4, p8]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p8, p4, p4, p4, p4, p8, p4, p4, p4]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p8, p4, p4, p8, p4, p8, p8, p4, p4]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p4, p8, p4, p4, p8, p4, p8, p8, p4]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p4, p8, p4, p8, p8, p4, p8, p8, p8]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p3, p3, p3, p3, p3, p5, p3, p3, p3]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p3, p5, p3, p3, p3, p5, p3, p3, p5]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p3, p5, p5, p3, p3, p3, p3, p5, p3]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p3, p3, p5, p3, p3, p5, p3, p5, p5]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p3, p3, p3, p5, p3, p3, p5, p3, p5]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p5, p3, p3, p5, p3, p5, p5, p3, p5]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p5, p5, p3, p3, p3, p3, p5, p3, p3]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p3, p5, p3, p3, p5, p3, p5, p5, p3]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p3, p3, p5, p3, p3, p5, p3, p5, p5]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p3, p3, p5, p3, p5, p5, p3, p5, p5]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p5, p3, p3, p3, p5, p3, p3, p5, p3]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p5, p5, p3, p3, p5, p3, p5, p5, p3]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p5, p5, p5, p3, p3, p5, p3, p5, p5]
theorem c63_ok : c63.all (verify series) = true := by decide +kernel
def c64 : List Evaluation := a64.zip [p3, p5, p5, p5, p3, p5, p5, p5, p5]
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
end T1534
namespace T3078
def series : FastSeries 9 := ⟨s263, [⟨#[s264, s291], #[[⟨0, 0, 3078, 1⟩], [⟨0, 0, 3076, 1⟩]]⟩, ⟨#[s292], #[[⟨0, 0, 3084, -1⟩, ⟨1, 0, 3076, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p3, p3, p3, p3, p3, p3, p2, p2, p2]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p2, p2, p2, p3, p3, p3, p3, p3, p3]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p3, p5, p5, p5, p5, p5, p5, p5, p5]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p5, p5, p5, p5, p5, p5, p3, p3, p3]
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
def c22 : List Evaluation := a22.zip [p3, p2, p2, p2, p2, p2, p2, p2, p2]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p2, p2, p2, p2, p2, p2, p2, p2, p2]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p2, p2, p2, p2, p3, p3, p3, p3, p3]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p3, p3, p3, p3, p3, p3, p3, p3, p3]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p3, p3, p0, p1, p1, p1, p1, p1, p1]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p1, p1, p1, p1, p1, p1, p1, p1, p1]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p1, p1, p1, p1, p1, p1, p1, p1, p1]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p1, p1, p1, p1, p5, p5, p5, p5, p5]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p5, p5, p5, p5, p5, p5, p5, p5, p5]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p5, p5, p5, p5, p5, p5, p5, p5, p5]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p5, p5, p5, p5, p34, p34, p34, p34, p34]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p34, p34, p34, p34, p34, p34, p34, p34, p34]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p34, p34, p34, p34, p34, p34, p34, p5, p5]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p5, p5, p5, p5, p5, p5, p5, p5, p5]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p5, p5, p5, p5, p5, p5, p5, p5, p5]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p5, p5, p5, p5, p5, p5, p5, p5, p5]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p5, p5, p5, p5, p5, p5, p1, p5, p5]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p5, p5, p5, p5, p5, p5, p5, p5, p5]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p5, p5, p5, p5, p5, p5, p5, p5, p5]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p5, p5, p5, p5, p5, p5, p5, p34, p34]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p34, p34, p34, p34, p34, p34, p34, p34, p34]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p34, p34, p34, p34, p34, p34, p34, p34, p34]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p34, p5, p5, p5, p5, p5, p5, p5, p5]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p5, p5, p5, p5, p5, p5, p5, p5, p5]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p5, p5, p5, p5, p5, p5, p5, p5, p5]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p5, p5, p5, p5, p5, p5, p5, p5, p5]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p2, p2, p2, p2, p2, p2, p2, p2, p2]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p2, p2, p2, p2, p2, p2, p2, p2, p2]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p2, p2, p2, p3, p3, p3, p3, p3, p3]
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
end T3078
namespace T3086
def series : FastSeries 9 := ⟨s264, [⟨#[s270, s265, s292], #[[⟨0, 0, 3086, 1⟩], [⟨0, 0, 3086, 1⟩], [⟨0, 0, 3084, 1⟩]]⟩, ⟨#[s271, s298, s293], #[[⟨0, 0, 7182, -1⟩, ⟨1, 0, 3102, 1⟩], [⟨0, 0, 7180, -1⟩, ⟨2, 0, 3084, 1⟩], [⟨1, 0, 3100, -1⟩, ⟨2, 0, 3084, 1⟩]]⟩, ⟨#[s299], #[[⟨0, 0, 7196, 1⟩, ⟨1, 0, 7180, -1⟩, ⟨2, 0, 3100, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p15, p15, p15, p15, p15, p15, p16, p17, p17]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p17, p17, p17, p35, p35, p35, p35, p35, p15]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p15, p17, p36, p36, p36, p36, p36, p36, p17]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p36, p36, p36, p36, p36, p36, p37, p37, p37]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p37, p37, p37, p15, p15, p15, p15, p15, p15]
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
def c22 : List Evaluation := a22.zip [p15, p16, p17, p17, p17, p17, p17, p17, p17]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p17, p17, p17, p17, p17, p17, p17, p17, p17]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p17, p17, p17, p17, p35, p35, p35, p35, p35]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p35, p35, p35, p35, p35, p35, p35, p35, p35]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p35, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p15, p15, p15, p21, p16, p16, p16, p16, p16]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p16, p17, p17, p17, p17, p17, p17, p17, p17]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p17, p17, p17, p17, p17, p17, p17, p17, p17]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p17, p17, p17, p15, p16, p17, p17, p17, p17]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p17, p17, p36, p36, p36, p36, p36, p36, p36]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p36, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p36, p36, p36, p36, p38, p39, p39, p39, p39]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p39, p39, p39, p39, p39, p39, p39, p39, p39]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p39, p39, p39, p39, p39, p39, p39, p40, p40]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p40, p40, p40, p40, p40, p40, p40, p40, p40]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p40, p40, p40, p40, p36, p36, p36, p36, p36]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p36, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p36, p36, p36, p36, p36, p36, p15, p16, p17]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p17, p17, p17, p17, p17, p36, p36, p36, p36]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p36, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p36, p36, p36, p36, p36, p36, p36, p38, p39]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p39, p39, p39, p39, p39, p39, p39, p39, p39]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p39, p39, p39, p39, p39, p39, p39, p39, p39]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p39, p40, p40, p40, p40, p40, p40, p40, p40]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p40, p40, p40, p40, p40, p40, p40, p36, p36]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p36, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p36, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p17, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p36, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p36, p36, p36, p41, p41, p41, p41, p41, p41]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p41, p41, p41, p41, p41, p41, p41, p41, p41]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p37, p37, p37, p37, p37, p37, p37, p37, p37]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p37, p37, p37, p37, p37, p37, p37, p37, p37]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p37, p37, p35, p35, p35, p35, p35, p35, p35]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p35, p35, p35, p35, p35, p35, p35, p35, p15]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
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
end T3086
namespace T3102
def series : FastSeries 9 := ⟨s265, [⟨#[s271, s266, s293], #[[⟨0, 0, 3102, 1⟩], [⟨0, 0, 3102, 1⟩], [⟨0, 0, 3100, 1⟩]]⟩, ⟨#[s272, s299, s294], #[[⟨0, 0, 7198, -1⟩, ⟨1, 0, 3134, 1⟩], [⟨0, 0, 7196, -1⟩, ⟨2, 0, 3100, 1⟩], [⟨1, 0, 3132, -1⟩, ⟨2, 0, 3100, 1⟩]]⟩, ⟨#[s300], #[[⟨0, 0, 7228, 1⟩, ⟨1, 0, 7196, -1⟩, ⟨2, 0, 3132, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p15, p15, p15, p15, p15, p15, p15, p16, p17]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p17, p17, p17, p17, p36, p36, p36, p36, p35]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p35, p35, p35, p15, p15, p15, p15, p15, p15]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p15, p17, p36, p36, p36, p36, p36, p36, p17]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p36, p36, p36, p36, p36, p36, p37, p37, p37]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p37, p37, p37, p15, p15, p15, p15, p15, p15]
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
def c22 : List Evaluation := a22.zip [p15, p15, p16, p17, p17, p17, p17, p16, p17]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p17, p17, p17, p17, p17, p17, p17, p17, p17]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p17, p17, p17, p17, p17, p36, p36, p36, p36]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p36, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p36, p35, p35, p35, p35, p35, p35, p35, p35]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p35, p35, p15, p15, p15, p15, p15, p15, p15]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p15, p15, p15, p15, p21, p16, p16, p16, p16]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p15, p16, p17, p17, p17, p17, p16, p17, p17]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p17, p17, p17, p17, p17, p17, p17, p17, p17]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p17, p17, p17, p15, p15, p16, p17, p17, p17]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p17, p15, p17, p36, p36, p36, p36, p17, p36]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p36, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p36, p36, p36, p36, p17, p38, p39, p39, p39]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p39, p38, p39, p39, p39, p39, p39, p39, p39]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p39, p39, p39, p39, p39, p39, p39, p42, p43]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p43, p43, p43, p43, p43, p43, p43, p43, p43]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p43, p43, p43, p43, p40, p40, p40, p40, p40]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p40, p40, p40, p40, p40, p36, p36, p36, p36]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p36, p36, p36, p36, p36, p36, p15, p15, p16]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p17, p17, p17, p17, p15, p17, p36, p36, p36]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p36, p17, p36, p36, p36, p36, p36, p36, p36]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p36, p36, p36, p36, p36, p36, p36, p17, p38]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p39, p39, p39, p39, p38, p39, p39, p39, p39]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p39, p39, p39, p39, p39, p39, p39, p39, p39]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p39, p42, p43, p43, p43, p43, p43, p43, p43]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p43, p43, p43, p43, p43, p43, p43, p40, p40]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p40, p40, p40, p40, p40, p40, p40, p40, p36]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p36, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p15, p17, p36, p36, p36, p36, p17, p36, p36]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p36, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p36, p36, p36, p44, p45, p45, p45, p45, p45]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p45, p45, p45, p45, p45, p45, p45, p45, p45]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p41, p41, p41, p41, p41, p41, p41, p41, p41]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p41, p37, p37, p37, p37, p37, p37, p37, p37]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p37, p37, p17, p36, p36, p36, p36, p36, p36]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p36, p36, p36, p36, p36, p36, p36, p36, p35]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p35, p35, p35, p35, p35, p35, p35, p35, p35]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p15, p35, p35, p35, p35, p35, p35, p35, p35]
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
end T3102
namespace T3134
def series : FastSeries 9 := ⟨s266, [⟨#[s272, s267, s294], #[[⟨0, 0, 3134, 1⟩], [⟨0, 0, 3134, 1⟩], [⟨0, 0, 3132, 1⟩]]⟩, ⟨#[s273, s300, s295], #[[⟨0, 0, 7230, -1⟩, ⟨1, 0, 3198, 1⟩], [⟨0, 0, 7228, -1⟩, ⟨2, 0, 3132, 1⟩], [⟨1, 0, 3196, -1⟩, ⟨2, 0, 3132, 1⟩]]⟩, ⟨#[s301], #[[⟨0, 0, 7292, 1⟩, ⟨1, 0, 7228, -1⟩, ⟨2, 0, 3196, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p15, p15, p15, p15, p15, p15, p15, p15, p16]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p17, p17, p17, p15, p17, p36, p36, p36, p17]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p36, p36, p36, p35, p35, p35, p15, p15, p15]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p15, p17, p36, p36, p36, p36, p36, p36, p17]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p36, p36, p36, p36, p36, p36, p37, p37, p37]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p37, p37, p37, p15, p15, p15, p15, p15, p15]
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
def c22 : List Evaluation := a22.zip [p15, p15, p15, p16, p17, p17, p17, p15, p16]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p17, p17, p17, p16, p17, p17, p17, p17, p17]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p17, p17, p17, p17, p15, p17, p36, p36, p36]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p17, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p36, p17, p36, p36, p36, p36, p36, p36, p36]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p36, p36, p35, p35, p35, p35, p35, p35, p15]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p15, p15, p15, p15, p15, p21, p16, p16, p16]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p15, p15, p16, p17, p17, p17, p15, p16, p17]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p17, p17, p16, p17, p17, p17, p17, p17, p17]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p17, p17, p17, p15, p15, p15, p16, p17, p17]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p17, p15, p15, p17, p36, p36, p36, p15, p17]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p36, p36, p36, p17, p36, p36, p36, p36, p36]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p36, p36, p36, p36, p17, p17, p38, p39, p39]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p39, p17, p38, p39, p39, p39, p38, p39, p39]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p39, p39, p39, p39, p39, p39, p39, p36, p42]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p43, p43, p43, p42, p43, p43, p43, p43, p43]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p43, p43, p43, p43, p42, p43, p43, p43, p43]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p43, p43, p43, p43, p43, p40, p40, p40, p40]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p40, p40, p36, p36, p36, p36, p15, p15, p15]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p16, p17, p17, p17, p15, p15, p17, p36, p36]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p36, p15, p17, p36, p36, p36, p17, p36, p36]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p36, p36, p36, p36, p36, p36, p36, p17, p17]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p38, p39, p39, p39, p17, p38, p39, p39, p39]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p38, p39, p39, p39, p39, p39, p39, p39, p39]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p39, p36, p42, p43, p43, p43, p42, p43, p43]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p43, p43, p43, p43, p43, p43, p43, p42, p43]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p43, p43, p43, p43, p43, p43, p43, p43, p40]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p40, p40, p40, p40, p40, p36, p36, p36, p36]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p15, p15, p17, p36, p36, p36, p15, p17, p36]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p36, p36, p17, p36, p36, p36, p36, p36, p36]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p36, p36, p36, p37, p44, p45, p45, p45, p44]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p45, p45, p45, p45, p45, p45, p45, p45, p45]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p44, p45, p45, p45, p45, p45, p45, p45, p45]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p45, p41, p41, p41, p41, p41, p41, p37, p37]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p37, p37, p15, p17, p36, p36, p36, p17, p36]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p36, p36, p36, p36, p36, p36, p36, p36, p17]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p36, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p35, p35, p35, p35, p35, p35, p15, p15, p15]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p15, p17, p36, p36, p36, p36, p36, p36, p36]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p36, p36, p35, p35, p35, p35, p35, p35, p15]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p15, p15, p15, p35, p35, p35, p35, p35, p35]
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
end T3134
namespace T3198
def series : FastSeries 9 := ⟨s267, [⟨#[s273, s268, s295], #[[⟨0, 0, 3198, 1⟩], [⟨0, 0, 3198, 1⟩], [⟨0, 0, 3196, 1⟩]]⟩, ⟨#[s274, s301, s296], #[[⟨0, 0, 7294, -1⟩, ⟨1, 0, 3326, 1⟩], [⟨0, 0, 7292, -1⟩, ⟨2, 0, 3196, 1⟩], [⟨1, 0, 3324, -1⟩, ⟨2, 0, 3196, 1⟩]]⟩, ⟨#[s302], #[[⟨0, 0, 7420, 1⟩, ⟨1, 0, 7292, -1⟩, ⟨2, 0, 3324, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p16, p17, p17, p15, p15, p17, p36, p36, p15]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p17, p36, p36, p17, p36, p36, p35, p35, p15]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p15, p17, p36, p36, p36, p36, p36, p36, p17]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p36, p36, p36, p36, p36, p36, p37, p37, p37]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p37, p37, p37, p15, p15, p15, p15, p15, p15]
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
def c22 : List Evaluation := a22.zip [p15, p15, p15, p15, p16, p17, p17, p15, p15]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p16, p17, p17, p15, p16, p17, p17, p16, p17]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p17, p17, p17, p17, p15, p15, p17, p36, p36]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p15, p17, p36, p36, p17, p36, p36, p36, p36]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p36, p15, p17, p36, p36, p17, p36, p36, p36]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p36, p36, p17, p36, p36, p36, p36, p36, p35]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p35, p35, p15, p15, p15, p15, p15, p15, p15]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p15, p15, p15, p15, p15, p15, p21, p16, p16]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p15, p15, p15, p16, p17, p17, p15, p15, p16]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p17, p17, p15, p16, p17, p17, p16, p17, p17]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p17, p17, p17, p15, p15, p15, p15, p16, p17]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p17, p15, p15, p15, p17, p36, p36, p15, p15]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p17, p36, p36, p15, p17, p36, p36, p17, p36]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p36, p36, p36, p36, p17, p17, p17, p38, p39]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p39, p17, p17, p38, p39, p39, p17, p38, p39]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p39, p38, p39, p39, p39, p39, p39, p36, p36]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p42, p43, p43, p36, p42, p43, p43, p42, p43]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p43, p43, p43, p43, p36, p42, p43, p43, p42]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p43, p43, p43, p43, p43, p42, p43, p43, p43]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p43, p43, p40, p40, p40, p36, p15, p15, p15]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p15, p16, p17, p17, p15, p15, p15, p17, p36]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p36, p15, p15, p17, p36, p36, p15, p17, p36]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p36, p17, p36, p36, p36, p36, p36, p17, p17]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p17, p38, p39, p39, p17, p17, p38, p39, p39]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p17, p38, p39, p39, p38, p39, p39, p39, p39]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p39, p36, p36, p42, p43, p43, p36, p42, p43]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p43, p42, p43, p43, p43, p43, p43, p36, p42]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p43, p43, p42, p43, p43, p43, p43, p43, p42]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p43, p43, p43, p43, p43, p40, p40, p40, p36]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p15, p15, p15, p17, p36, p36, p15, p15, p17]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p36, p36, p15, p17, p36, p36, p17, p36, p36]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p36, p36, p36, p37, p37, p44, p45, p45, p37]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p44, p45, p45, p44, p45, p45, p45, p45, p45]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p37, p44, p45, p45, p44, p45, p45, p45, p45]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p45, p44, p45, p45, p45, p45, p45, p41, p41]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p41, p37, p15, p15, p17, p36, p36, p15, p17]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p36, p36, p17, p36, p36, p36, p36, p36, p15]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p17, p36, p36, p17, p36, p36, p36, p36, p36]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p17, p36, p36, p36, p36, p36, p35, p35, p35]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p15, p15, p17, p36, p36, p17, p36, p36, p36]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p36, p36, p17, p36, p36, p36, p36, p36, p35]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p35, p35, p15, p17, p36, p36, p36, p36, p36]
theorem c63_ok : c63.all (verify series) = true := by decide +kernel
def c64 : List Evaluation := a64.zip [p35, p35, p35, p15, p35, p35, p35, p15, p15]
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
end T3198
def certificates : List (Certificate census) := [T1150.cert, T1278.cert, T1534.cert, T3078.cert, T3086.cert, T3102.cert, T3134.cert, T3198.cert]
end P2506_01828.LadderCertificate.WidthNine.B033

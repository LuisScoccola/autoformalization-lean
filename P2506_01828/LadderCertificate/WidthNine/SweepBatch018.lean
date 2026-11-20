import P2506_01828.LadderCertificate.WidthNine.SweepShapes
import P2506_01828.LadderCertificate.WidthNine.SweepProfiles

namespace P2506_01828.LadderCertificate.WidthNine.B018
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace T1598
def series : FastSeries 9 := ⟨s139, [⟨#[s146, s259, s140], #[[⟨0, 0, 1598, 1⟩], [⟨0, 0, 1086, 1⟩], [⟨0, 0, 1598, 1⟩]]⟩, ⟨#[s266, s147, s260, s174], #[[⟨0, 0, 3134, -1⟩, ⟨1, 0, 1086, 1⟩], [⟨0, 0, 3646, -1⟩, ⟨2, 0, 1662, 1⟩], [⟨1, 0, 1086, -1⟩, ⟨2, 0, 1150, 1⟩], [⟨0, 0, 3644, -1⟩, ⟨1, 0, 60, 1⟩, ⟨2, 0, 1536, 1⟩]]⟩, ⟨#[s267, s294, s175], #[[⟨0, 0, 3134, 1⟩, ⟨1, 0, 3198, -1⟩, ⟨2, 0, 1150, 1⟩], [⟨0, 0, 3132, -1⟩, ⟨2, 0, 1024, -1⟩, ⟨3, 0, 3132, 1⟩], [⟨1, 0, 3708, -1⟩, ⟨2, 0, 124, 1⟩, ⟨3, 0, 3644, 1⟩]]⟩, ⟨#[s295], #[[⟨0, 0, 3196, -1⟩, ⟨1, 0, 3132, -1⟩, ⟨2, 0, 3196, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p49, p49, p50, p51, p51, p51, p49, p49, p53]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p64, p64, p64, p49, p53, p64, p64, p64, p53]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p64, p64, p64, p52, p52, p52, p49, p49, p49]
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
def c15 : List Evaluation := a15.zip [p49, p49, p49, p49, p56, p50, p50, p50, p49]
theorem c15_ok : c15.all (verify series) = true := by decide +kernel
def c16 : List Evaluation := a16.zip [p49, p49, p50, p51, p51, p51, p49, p49, p50]
theorem c16_ok : c16.all (verify series) = true := by decide +kernel
def c17 : List Evaluation := a17.zip [p51, p51, p51, p49, p50, p51, p51, p51, p50]
theorem c17_ok : c17.all (verify series) = true := by decide +kernel
def c18 : List Evaluation := a18.zip [p51, p51, p51, p51, p51, p51, p51, p51, p51]
theorem c18_ok : c18.all (verify series) = true := by decide +kernel
def c19 : List Evaluation := a19.zip [p50, p50, p50, p57, p58, p58, p58, p50, p50]
theorem c19_ok : c19.all (verify series) = true := by decide +kernel
def c20 : List Evaluation := a20.zip [p57, p58, p58, p58, p50, p57, p58, p58, p58]
theorem c20_ok : c20.all (verify series) = true := by decide +kernel
def c21 : List Evaluation := a21.zip [p57, p58, p58, p58, p58, p58, p58, p58, p58]
theorem c21_ok : c21.all (verify series) = true := by decide +kernel
def c22 : List Evaluation := a22.zip [p58, p53, p53, p66, p67, p67, p67, p53, p66]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p67, p67, p67, p66, p67, p67, p67, p67, p67]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p67, p67, p67, p67, p53, p66, p67, p67, p67]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p66, p67, p67, p67, p67, p67, p67, p67, p67]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p67, p66, p67, p67, p67, p67, p67, p67, p67]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p67, p67, p59, p59, p59, p59, p59, p59, p53]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p53, p53, p53, p49, p49, p49, p49, p50, p51]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p51, p51, p49, p49, p49, p51, p60, p60, p60]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p49, p49, p51, p60, p60, p60, p49, p51, p60]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p60, p60, p51, p60, p60, p60, p60, p60, p60]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p60, p60, p60, p51, p51, p51, p61, p62, p62]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p62, p51, p51, p61, p62, p62, p62, p51, p61]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p62, p62, p62, p61, p62, p62, p62, p62, p62]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p62, p62, p62, p62, p54, p54, p68, p69, p69]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p69, p54, p68, p69, p69, p69, p68, p69, p69]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p69, p69, p69, p69, p69, p69, p69, p54, p68]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p69, p69, p69, p68, p69, p69, p69, p69, p69]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p69, p69, p69, p69, p68, p69, p69, p69, p69]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p69, p69, p69, p69, p69, p63, p63, p63, p63]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p63, p63, p54, p54, p54, p54, p49, p49, p49]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p53, p64, p64, p64, p49, p49, p53, p64, p64]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p64, p49, p53, p64, p64, p64, p53, p64, p64]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p64, p64, p64, p64, p64, p64, p64, p55, p55]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p70, p71, p71, p71, p55, p70, p71, p71, p71]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p70, p71, p71, p71, p71, p71, p71, p71, p71]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p71, p55, p70, p71, p71, p71, p70, p71, p71]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p71, p71, p71, p71, p71, p71, p71, p70, p71]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p71, p71, p71, p71, p71, p71, p71, p71, p65]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p65, p65, p65, p65, p65, p55, p55, p55, p55]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p49, p49, p53, p64, p64, p64, p49, p53, p64]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p64, p64, p53, p64, p64, p64, p64, p64, p64]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p64, p64, p64, p49, p53, p64, p64, p64, p53]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p64, p64, p64, p64, p64, p64, p64, p64, p64]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p53, p64, p64, p64, p64, p64, p64, p64, p64]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p64, p52, p52, p52, p52, p52, p52, p49, p49]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p49, p49, p49, p53, p64, p64, p64, p53, p64]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p64, p64, p64, p64, p64, p64, p64, p64, p53]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p64, p64, p64, p64, p64, p64, p64, p64, p64]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p52, p52, p52, p52, p52, p52, p49, p49, p49]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p49, p53, p64, p64, p64, p64, p64, p64, p64]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p64, p64, p52, p52, p52, p52, p52, p52, p49]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p49, p49, p49, p52, p52, p52, p52, p52, p52]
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
end T1598
namespace T1662
def series : FastSeries 9 := ⟨s140, [⟨#[s147, s260, s141], #[[⟨0, 0, 1662, 1⟩], [⟨0, 0, 1150, 1⟩], [⟨0, 0, 1662, 1⟩]]⟩, ⟨#[s267, s148, s261, s175], #[[⟨0, 0, 3198, -1⟩, ⟨1, 0, 1150, 1⟩], [⟨0, 0, 3710, -1⟩, ⟨2, 0, 1790, 1⟩], [⟨1, 0, 1150, -1⟩, ⟨2, 0, 1278, 1⟩], [⟨0, 0, 3708, -1⟩, ⟨1, 0, 124, 1⟩, ⟨2, 0, 1536, 1⟩]]⟩, ⟨#[s268, s295, s176], #[[⟨0, 0, 3198, 1⟩, ⟨1, 0, 3326, -1⟩, ⟨2, 0, 1278, 1⟩], [⟨0, 0, 3196, -1⟩, ⟨2, 0, 1024, -1⟩, ⟨3, 0, 3196, 1⟩], [⟨1, 0, 3836, -1⟩, ⟨2, 0, 252, 1⟩, ⟨3, 0, 3708, 1⟩]]⟩, ⟨#[s296], #[[⟨0, 0, 3324, -1⟩, ⟨1, 0, 3196, -1⟩, ⟨2, 0, 3324, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p49, p49, p49, p50, p51, p51, p49, p49, p49]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p53, p64, p64, p49, p49, p53, p64, p64, p49]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p53, p64, p64, p53, p64, p64, p52, p52, p49]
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
def c15 : List Evaluation := a15.zip [p49, p49, p49, p49, p49, p56, p50, p50, p49]
theorem c15_ok : c15.all (verify series) = true := by decide +kernel
def c16 : List Evaluation := a16.zip [p49, p49, p49, p50, p51, p51, p49, p49, p49]
theorem c16_ok : c16.all (verify series) = true := by decide +kernel
def c17 : List Evaluation := a17.zip [p50, p51, p51, p49, p49, p50, p51, p51, p49]
theorem c17_ok : c17.all (verify series) = true := by decide +kernel
def c18 : List Evaluation := a18.zip [p50, p51, p51, p50, p51, p51, p51, p51, p51]
theorem c18_ok : c18.all (verify series) = true := by decide +kernel
def c19 : List Evaluation := a19.zip [p50, p50, p50, p50, p57, p58, p58, p50, p50]
theorem c19_ok : c19.all (verify series) = true := by decide +kernel
def c20 : List Evaluation := a20.zip [p50, p57, p58, p58, p50, p50, p57, p58, p58]
theorem c20_ok : c20.all (verify series) = true := by decide +kernel
def c21 : List Evaluation := a21.zip [p50, p57, p58, p58, p57, p58, p58, p58, p58]
theorem c21_ok : c21.all (verify series) = true := by decide +kernel
def c22 : List Evaluation := a22.zip [p58, p53, p53, p53, p66, p67, p67, p53, p53]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p66, p67, p67, p53, p66, p67, p67, p66, p67]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p67, p67, p67, p67, p53, p53, p66, p67, p67]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p53, p66, p67, p67, p66, p67, p67, p67, p67]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p67, p53, p66, p67, p67, p66, p67, p67, p67]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p67, p67, p66, p67, p67, p67, p67, p67, p59]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p59, p59, p53, p49, p49, p49, p49, p49, p50]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p51, p51, p49, p49, p49, p49, p51, p60, p60]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p49, p49, p49, p51, p60, p60, p49, p49, p51]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p60, p60, p49, p51, p60, p60, p51, p60, p60]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p60, p60, p60, p51, p51, p51, p51, p61, p62]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p62, p51, p51, p51, p61, p62, p62, p51, p51]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p61, p62, p62, p51, p61, p62, p62, p61, p62]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p62, p62, p62, p62, p54, p54, p54, p68, p69]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p69, p54, p54, p68, p69, p69, p54, p68, p69]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p69, p68, p69, p69, p69, p69, p69, p54, p54]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p68, p69, p69, p54, p68, p69, p69, p68, p69]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p69, p69, p69, p69, p54, p68, p69, p69, p68]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p69, p69, p69, p69, p69, p68, p69, p69, p69]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p69, p69, p63, p63, p63, p54, p49, p49, p49]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p49, p53, p64, p64, p49, p49, p49, p53, p64]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p64, p49, p49, p53, p64, p64, p49, p53, p64]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p64, p53, p64, p64, p64, p64, p64, p55, p55]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p55, p70, p71, p71, p55, p55, p70, p71, p71]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p55, p70, p71, p71, p70, p71, p71, p71, p71]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p71, p55, p55, p70, p71, p71, p55, p70, p71]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p71, p70, p71, p71, p71, p71, p71, p55, p70]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p71, p71, p70, p71, p71, p71, p71, p71, p70]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p71, p71, p71, p71, p71, p65, p65, p65, p55]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p49, p49, p49, p53, p64, p64, p49, p49, p53]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p64, p64, p49, p53, p64, p64, p53, p64, p64]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p64, p64, p64, p49, p49, p53, p64, p64, p49]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p53, p64, p64, p53, p64, p64, p64, p64, p64]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p49, p53, p64, p64, p53, p64, p64, p64, p64]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p64, p53, p64, p64, p64, p64, p64, p52, p52]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p52, p49, p49, p49, p53, p64, p64, p49, p53]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p64, p64, p53, p64, p64, p64, p64, p64, p49]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p53, p64, p64, p53, p64, p64, p64, p64, p64]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p53, p64, p64, p64, p64, p64, p52, p52, p52]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p49, p49, p53, p64, p64, p53, p64, p64, p64]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p64, p64, p53, p64, p64, p64, p64, p64, p52]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p52, p52, p49, p53, p64, p64, p64, p64, p64]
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
end T1662
namespace T1790
def series : FastSeries 9 := ⟨s141, [⟨#[s148, s261, s142], #[[⟨0, 0, 1790, 1⟩], [⟨0, 0, 1278, 1⟩], [⟨0, 0, 1790, 1⟩]]⟩, ⟨#[s268, s149, s262, s176], #[[⟨0, 0, 3326, -1⟩, ⟨1, 0, 1278, 1⟩], [⟨0, 0, 3838, -1⟩, ⟨2, 0, 2046, 1⟩], [⟨1, 0, 1278, -1⟩, ⟨2, 0, 1534, 1⟩], [⟨0, 0, 3836, -1⟩, ⟨1, 0, 252, 1⟩, ⟨2, 0, 1536, 1⟩]]⟩, ⟨#[s269, s296, s177], #[[⟨0, 0, 3326, 1⟩, ⟨1, 0, 3582, -1⟩, ⟨2, 0, 1534, 1⟩], [⟨0, 0, 3324, -1⟩, ⟨2, 0, 1024, -1⟩, ⟨3, 0, 3324, 1⟩], [⟨1, 0, 4092, -1⟩, ⟨2, 0, 508, 1⟩, ⟨3, 0, 3836, 1⟩]]⟩, ⟨#[s297], #[[⟨0, 0, 3580, -1⟩, ⟨1, 0, 3324, -1⟩, ⟨2, 0, 3580, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p49, p49, p49, p49, p50, p51, p49, p49, p49]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p49, p53, p64, p49, p49, p49, p53, p64, p49]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p49, p53, p64, p49, p53, p64, p53, p64, p52]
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
def c15 : List Evaluation := a15.zip [p49, p49, p49, p49, p49, p49, p56, p50, p49]
theorem c15_ok : c15.all (verify series) = true := by decide +kernel
def c16 : List Evaluation := a16.zip [p49, p49, p49, p49, p50, p51, p49, p49, p49]
theorem c16_ok : c16.all (verify series) = true := by decide +kernel
def c17 : List Evaluation := a17.zip [p49, p50, p51, p49, p49, p49, p50, p51, p49]
theorem c17_ok : c17.all (verify series) = true := by decide +kernel
def c18 : List Evaluation := a18.zip [p49, p50, p51, p49, p50, p51, p50, p51, p51]
theorem c18_ok : c18.all (verify series) = true := by decide +kernel
def c19 : List Evaluation := a19.zip [p50, p50, p50, p50, p50, p57, p58, p50, p50]
theorem c19_ok : c19.all (verify series) = true := by decide +kernel
def c20 : List Evaluation := a20.zip [p50, p50, p57, p58, p50, p50, p50, p57, p58]
theorem c20_ok : c20.all (verify series) = true := by decide +kernel
def c21 : List Evaluation := a21.zip [p50, p50, p57, p58, p50, p57, p58, p57, p58]
theorem c21_ok : c21.all (verify series) = true := by decide +kernel
def c22 : List Evaluation := a22.zip [p58, p53, p53, p53, p53, p66, p67, p53, p53]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p53, p66, p67, p53, p53, p66, p67, p53, p66]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p67, p66, p67, p67, p53, p53, p53, p66, p67]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p53, p53, p66, p67, p53, p66, p67, p66, p67]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p67, p53, p53, p66, p67, p53, p66, p67, p66]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p67, p67, p53, p66, p67, p66, p67, p67, p66]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p67, p67, p59, p49, p49, p49, p49, p49, p49]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p50, p51, p49, p49, p49, p49, p49, p51, p60]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p49, p49, p49, p49, p51, p60, p49, p49, p49]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p51, p60, p49, p49, p51, p60, p49, p51, p60]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p51, p60, p60, p51, p51, p51, p51, p51, p61]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p62, p51, p51, p51, p51, p61, p62, p51, p51]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p51, p61, p62, p51, p51, p61, p62, p51, p61]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p62, p61, p62, p62, p54, p54, p54, p54, p68]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p69, p54, p54, p54, p68, p69, p54, p54, p68]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p69, p54, p68, p69, p68, p69, p69, p54, p54]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p54, p68, p69, p54, p54, p68, p69, p54, p68]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p69, p68, p69, p69, p54, p54, p68, p69, p54]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p68, p69, p68, p69, p69, p54, p68, p69, p68]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p69, p69, p68, p69, p69, p63, p49, p49, p49]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p49, p49, p53, p64, p49, p49, p49, p49, p53]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p64, p49, p49, p49, p53, p64, p49, p49, p53]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p64, p49, p53, p64, p53, p64, p64, p55, p55]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p55, p55, p70, p71, p55, p55, p55, p70, p71]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p55, p55, p70, p71, p55, p70, p71, p70, p71]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p71, p55, p55, p55, p70, p71, p55, p55, p70]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p71, p55, p70, p71, p70, p71, p71, p55, p55]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p70, p71, p55, p70, p71, p70, p71, p71, p55]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p70, p71, p70, p71, p71, p70, p71, p71, p65]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p49, p49, p49, p49, p53, p64, p49, p49, p49]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p53, p64, p49, p49, p53, p64, p49, p53, p64]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p53, p64, p64, p49, p49, p49, p53, p64, p49]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p49, p53, p64, p49, p53, p64, p53, p64, p64]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p49, p49, p53, p64, p49, p53, p64, p53, p64]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p64, p49, p53, p64, p53, p64, p64, p53, p64]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p64, p52, p49, p49, p49, p53, p64, p49, p49]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p53, p64, p49, p53, p64, p53, p64, p64, p49]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p49, p53, p64, p49, p53, p64, p53, p64, p64]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p49, p53, p64, p53, p64, p64, p53, p64, p64]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p52, p49, p49, p53, p64, p49, p53, p64, p53]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p64, p64, p49, p53, p64, p53, p64, p64, p53]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p64, p64, p52, p49, p53, p64, p53, p64, p64]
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
end T1790
namespace T2046
def series : FastSeries 9 := ⟨s142, [⟨#[s46, s149, s262], #[[⟨0, 0, 1536, 1⟩], [⟨0, 0, 2046, 1⟩], [⟨0, 0, 1534, 1⟩]]⟩, ⟨#[s54, s269, s177], #[[⟨0, 0, 1024, -1⟩, ⟨2, 0, 1024, 1⟩], [⟨1, 0, 3582, -1⟩, ⟨2, 0, 1534, 1⟩], [⟨0, 0, 1536, 1⟩, ⟨1, 0, 4092, -1⟩, ⟨2, 0, 508, 1⟩]]⟩, ⟨#[s297], #[[⟨0, 0, 1024, 1⟩, ⟨1, 0, 3580, -1⟩, ⟨2, 0, 3580, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p15, p15, p15, p15, p15, p16, p15, p15, p15]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p15, p15, p19, p15, p15, p15, p15, p19, p15]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p15, p15, p19, p15, p15, p19, p15, p19, p19]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p15, p16, p25, p25, p25, p25, p25, p25, p25]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p17, p26, p26, p26, p26, p26, p26, p26, p20]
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
def c15 : List Evaluation := a15.zip [p15, p15, p15, p15, p15, p15, p15, p21, p15]
theorem c15_ok : c15.all (verify series) = true := by decide +kernel
def c16 : List Evaluation := a16.zip [p15, p15, p15, p15, p15, p16, p15, p15, p15]
theorem c16_ok : c16.all (verify series) = true := by decide +kernel
def c17 : List Evaluation := a17.zip [p15, p15, p16, p15, p15, p15, p15, p16, p15]
theorem c17_ok : c17.all (verify series) = true := by decide +kernel
def c18 : List Evaluation := a18.zip [p15, p15, p16, p15, p15, p16, p15, p16, p16]
theorem c18_ok : c18.all (verify series) = true := by decide +kernel
def c19 : List Evaluation := a19.zip [p16, p16, p16, p16, p16, p16, p72, p16, p16]
theorem c19_ok : c19.all (verify series) = true := by decide +kernel
def c20 : List Evaluation := a20.zip [p16, p16, p16, p72, p16, p16, p16, p16, p72]
theorem c20_ok : c20.all (verify series) = true := by decide +kernel
def c21 : List Evaluation := a21.zip [p16, p16, p16, p72, p16, p16, p72, p16, p72]
theorem c21_ok : c21.all (verify series) = true := by decide +kernel
def c22 : List Evaluation := a22.zip [p72, p25, p25, p25, p25, p25, p73, p25, p25]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p25, p25, p73, p25, p25, p25, p73, p25, p25]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p73, p25, p73, p73, p25, p25, p25, p25, p73]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p25, p25, p25, p73, p25, p25, p73, p25, p73]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p73, p25, p25, p25, p73, p25, p25, p73, p25]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p73, p73, p25, p25, p73, p25, p73, p73, p25]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p73, p73, p73, p15, p15, p15, p15, p15, p15]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p15, p16, p15, p15, p15, p15, p15, p15, p17]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p15, p15, p15, p15, p15, p17, p15, p15, p15]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p15, p17, p15, p15, p15, p17, p15, p15, p17]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p15, p17, p17, p17, p17, p17, p17, p17, p17]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p74, p17, p17, p17, p17, p17, p74, p17, p17]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p17, p17, p74, p17, p17, p17, p74, p17, p17]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p74, p17, p74, p74, p26, p26, p26, p26, p26]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p75, p26, p26, p26, p26, p75, p26, p26, p26]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p75, p26, p26, p75, p26, p75, p75, p26, p26]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p26, p26, p75, p26, p26, p26, p75, p26, p26]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p75, p26, p75, p75, p26, p26, p26, p75, p26]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p26, p75, p26, p75, p75, p26, p26, p75, p26]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p75, p75, p26, p75, p75, p75, p15, p15, p15]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p15, p15, p15, p19, p15, p15, p15, p15, p15]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p19, p15, p15, p15, p15, p19, p15, p15, p15]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p19, p15, p15, p19, p15, p19, p19, p20, p20]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p20, p20, p20, p76, p20, p20, p20, p20, p76]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p20, p20, p20, p76, p20, p20, p76, p20, p76]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p76, p20, p20, p20, p20, p76, p20, p20, p20]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p76, p20, p20, p76, p20, p76, p76, p20, p20]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p20, p76, p20, p20, p76, p20, p76, p76, p20]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p20, p76, p20, p76, p76, p20, p76, p76, p76]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p15, p15, p15, p15, p15, p19, p15, p15, p15]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p15, p19, p15, p15, p15, p19, p15, p15, p19]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p15, p19, p19, p15, p15, p15, p15, p19, p15]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p15, p15, p19, p15, p15, p19, p15, p19, p19]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p15, p15, p15, p19, p15, p15, p19, p15, p19]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p19, p15, p15, p19, p15, p19, p19, p15, p19]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p19, p19, p15, p15, p15, p15, p19, p15, p15]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p15, p19, p15, p15, p19, p15, p19, p19, p15]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p15, p15, p19, p15, p15, p19, p15, p19, p19]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p15, p15, p19, p15, p19, p19, p15, p19, p19]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p19, p15, p15, p15, p19, p15, p15, p19, p15]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p19, p19, p15, p15, p19, p15, p19, p19, p15]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p19, p19, p19, p15, p15, p19, p15, p19, p19]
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
end T2046
namespace T3590
def series : FastSeries 9 := ⟨s143, [⟨#[s263, s144, s171], #[[⟨0, 0, 3078, 1⟩], [⟨0, 0, 3590, 1⟩], [⟨0, 0, 3588, 1⟩]]⟩, ⟨#[s264, s291, s172], #[[⟨0, 0, 3078, -1⟩, ⟨1, 0, 3086, 1⟩], [⟨0, 0, 3076, -1⟩, ⟨2, 0, 3076, 1⟩], [⟨1, 0, 3596, -1⟩, ⟨2, 0, 3588, 1⟩]]⟩, ⟨#[s292], #[[⟨0, 0, 3084, 1⟩, ⟨1, 0, 3076, -1⟩, ⟨2, 0, 3084, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p15, p15, p15, p15, p15, p15, p35, p35, p35]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p35, p35, p35, p15, p15, p15, p15, p15, p15]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p15, p15, p17, p17, p17, p17, p17, p17, p17]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p15, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p36, p36, p36, p36, p36, p36, p15, p15, p15]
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
def c15 : List Evaluation := a15.zip [p15, p15, p15, p15, p15, p15, p15, p15, p21]
theorem c15_ok : c15.all (verify series) = true := by decide +kernel
def c16 : List Evaluation := a16.zip [p16, p16, p16, p16, p16, p16, p16, p16, p16]
theorem c16_ok : c16.all (verify series) = true := by decide +kernel
def c17 : List Evaluation := a17.zip [p16, p16, p16, p16, p16, p16, p16, p16, p16]
theorem c17_ok : c17.all (verify series) = true := by decide +kernel
def c18 : List Evaluation := a18.zip [p16, p16, p16, p16, p16, p16, p16, p16, p16]
theorem c18_ok : c18.all (verify series) = true := by decide +kernel
def c19 : List Evaluation := a19.zip [p16, p17, p17, p17, p17, p17, p17, p17, p17]
theorem c19_ok : c19.all (verify series) = true := by decide +kernel
def c20 : List Evaluation := a20.zip [p17, p17, p17, p17, p17, p17, p17, p17, p17]
theorem c20_ok : c20.all (verify series) = true := by decide +kernel
def c21 : List Evaluation := a21.zip [p17, p17, p17, p17, p17, p17, p17, p17, p17]
theorem c21_ok : c21.all (verify series) = true := by decide +kernel
def c22 : List Evaluation := a22.zip [p17, p77, p77, p77, p77, p77, p77, p77, p77]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p77, p77, p77, p77, p77, p77, p77, p77, p77]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p77, p77, p77, p77, p17, p17, p17, p17, p17]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p17, p17, p17, p17, p17, p17, p17, p17, p17]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p17, p17, p17, p17, p17, p17, p17, p17, p17]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p17, p17, p17, p17, p17, p17, p17, p17, p17]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p17, p17, p17, p15, p15, p15, p15, p15, p15]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p15, p15, p16, p17, p17, p17, p17, p17, p17]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p17, p17, p17, p17, p17, p17, p17, p17, p17]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p17, p17, p17, p17, p17, p17, p17, p17, p17]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p17, p17, p17, p17, p36, p36, p36, p36, p36]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p36, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p36, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p36, p36, p36, p36, p40, p40, p40, p40, p40]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p40, p40, p40, p40, p40, p40, p40, p40, p40]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p40, p40, p40, p40, p40, p40, p40, p36, p36]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p36, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p36, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p36, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p36, p36, p36, p36, p36, p36, p17, p36, p36]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p36, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p36, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p36, p36, p36, p36, p36, p36, p36, p40, p40]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p40, p40, p40, p40, p40, p40, p40, p40, p40]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p40, p40, p40, p40, p40, p40, p40, p40, p40]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p40, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p36, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p36, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p36, p36, p36, p36, p36, p36, p36, p36, p36]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p35, p35, p35, p35, p35, p35, p35, p35, p35]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p35, p35, p35, p35, p35, p35, p35, p35, p35]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p35, p35, p35, p15, p15, p15, p15, p15, p15]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p15, p15, p15, p15, p15, p15, p15, p15, p15]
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
end T3590
namespace T3598
def series : FastSeries 9 := ⟨s144, [⟨#[s150, s264, s145, s172], #[[⟨0, 0, 3598, 1⟩], [⟨0, 0, 3086, 1⟩], [⟨0, 0, 3598, 1⟩], [⟨0, 0, 3596, 1⟩]]⟩, ⟨#[s270, s151, s265, s178, s292, s173], #[[⟨0, 0, 7182, -1⟩, ⟨1, 0, 3086, 1⟩], [⟨0, 0, 7694, -1⟩, ⟨2, 0, 3614, 1⟩], [⟨1, 0, 3086, -1⟩, ⟨2, 0, 3102, 1⟩], [⟨0, 0, 7692, -1⟩, ⟨3, 0, 3596, 1⟩], [⟨1, 0, 3084, -1⟩, ⟨3, 0, 3084, 1⟩], [⟨2, 0, 3612, -1⟩, ⟨3, 0, 3596, 1⟩]]⟩, ⟨#[s271, s298, s179, s293], #[[⟨0, 0, 7182, 1⟩, ⟨1, 0, 7198, -1⟩, ⟨2, 0, 3102, 1⟩], [⟨0, 0, 7180, 1⟩, ⟨3, 0, 7180, -1⟩, ⟨4, 0, 3084, 1⟩], [⟨1, 0, 7708, 1⟩, ⟨3, 0, 7692, -1⟩, ⟨5, 0, 3612, 1⟩], [⟨2, 0, 3100, 1⟩, ⟨4, 0, 3084, -1⟩, ⟨5, 0, 3100, 1⟩]]⟩, ⟨#[s299], #[[⟨0, 0, 7196, -1⟩, ⟨1, 0, 7180, 1⟩, ⟨2, 0, 7196, -1⟩, ⟨3, 0, 3100, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p49, p49, p49, p49, p49, p49, p51, p60, p60]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p60, p60, p60, p78, p78, p78, p78, p78, p49]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p49, p49, p51, p60, p60, p60, p60, p60, p60]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p49, p60, p79, p79, p79, p79, p79, p79, p60]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p79, p79, p79, p79, p79, p79, p80, p80, p80]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p80, p80, p80, p49, p49, p49, p49, p49, p49]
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
def c15 : List Evaluation := a15.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c15_ok : c15.all (verify series) = true := by decide +kernel
def c16 : List Evaluation := a16.zip [p56, p50, p50, p50, p50, p50, p50, p51, p51]
theorem c16_ok : c16.all (verify series) = true := by decide +kernel
def c17 : List Evaluation := a17.zip [p51, p51, p51, p51, p51, p51, p51, p51, p51]
theorem c17_ok : c17.all (verify series) = true := by decide +kernel
def c18 : List Evaluation := a18.zip [p51, p51, p51, p51, p51, p51, p51, p51, p51]
theorem c18_ok : c18.all (verify series) = true := by decide +kernel
def c19 : List Evaluation := a19.zip [p49, p50, p51, p51, p51, p51, p51, p51, p60]
theorem c19_ok : c19.all (verify series) = true := by decide +kernel
def c20 : List Evaluation := a20.zip [p60, p60, p60, p60, p60, p60, p60, p60, p60]
theorem c20_ok : c20.all (verify series) = true := by decide +kernel
def c21 : List Evaluation := a21.zip [p60, p60, p60, p60, p60, p60, p60, p60, p60]
theorem c21_ok : c21.all (verify series) = true := by decide +kernel
def c22 : List Evaluation := a22.zip [p60, p81, p82, p82, p82, p82, p82, p82, p82]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p82, p82, p82, p82, p82, p82, p82, p82, p82]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p82, p82, p82, p82, p83, p83, p83, p83, p83]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p83, p83, p83, p83, p83, p83, p83, p83, p83]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p83, p60, p60, p60, p60, p60, p60, p60, p60]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p60, p60, p60, p60, p60, p60, p60, p60, p60]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p60, p60, p60, p49, p49, p49, p49, p49, p49]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p49, p49, p49, p50, p51, p51, p51, p51, p51]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p51, p60, p60, p60, p60, p60, p60, p60, p60]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p60, p60, p60, p60, p60, p60, p60, p60, p60]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p60, p60, p60, p49, p51, p60, p60, p60, p60]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p60, p60, p79, p79, p79, p79, p79, p79, p79]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p79, p79, p79, p79, p79, p79, p79, p79, p79]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p79, p79, p79, p79, p84, p85, p85, p85, p85]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p85, p85, p85, p85, p85, p85, p85, p85, p85]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p85, p85, p85, p85, p85, p85, p85, p86, p86]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p86, p86, p86, p86, p86, p86, p86, p86, p86]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p86, p86, p86, p86, p79, p79, p79, p79, p79]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p79, p79, p79, p79, p79, p79, p79, p79, p79]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p79, p79, p79, p79, p79, p79, p49, p51, p60]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p60, p60, p60, p60, p60, p79, p79, p79, p79]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p79, p79, p79, p79, p79, p79, p79, p79, p79]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p79, p79, p79, p79, p79, p79, p79, p84, p85]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p85, p85, p85, p85, p85, p85, p85, p85, p85]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p85, p85, p85, p85, p85, p85, p85, p85, p85]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p85, p86, p86, p86, p86, p86, p86, p86, p86]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p86, p86, p86, p86, p86, p86, p86, p79, p79]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p79, p79, p79, p79, p79, p79, p79, p79, p79]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p79, p79, p79, p79, p79, p79, p79, p79, p79]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p60, p79, p79, p79, p79, p79, p79, p79, p79]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p79, p79, p79, p79, p79, p79, p79, p79, p79]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p79, p79, p79, p87, p87, p87, p87, p87, p87]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p87, p87, p87, p87, p87, p87, p87, p87, p87]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p80, p80, p80, p80, p80, p80, p80, p80, p80]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p80, p80, p80, p80, p80, p80, p80, p80, p80]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p80, p80, p78, p78, p78, p78, p78, p78, p78]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p78, p78, p78, p78, p78, p78, p78, p78, p49]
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
end T3598
namespace T3614
def series : FastSeries 9 := ⟨s145, [⟨#[s151, s265, s146, s173], #[[⟨0, 0, 3614, 1⟩], [⟨0, 0, 3102, 1⟩], [⟨0, 0, 3614, 1⟩], [⟨0, 0, 3612, 1⟩]]⟩, ⟨#[s271, s152, s266, s179, s293, s174], #[[⟨0, 0, 7198, -1⟩, ⟨1, 0, 3102, 1⟩], [⟨0, 0, 7710, -1⟩, ⟨2, 0, 3646, 1⟩], [⟨1, 0, 3102, -1⟩, ⟨2, 0, 3134, 1⟩], [⟨0, 0, 7708, -1⟩, ⟨3, 0, 3612, 1⟩], [⟨1, 0, 3100, -1⟩, ⟨3, 0, 3100, 1⟩], [⟨2, 0, 3644, -1⟩, ⟨3, 0, 3612, 1⟩]]⟩, ⟨#[s272, s299, s180, s294], #[[⟨0, 0, 7198, 1⟩, ⟨1, 0, 7230, -1⟩, ⟨2, 0, 3134, 1⟩], [⟨0, 0, 7196, 1⟩, ⟨3, 0, 7196, -1⟩, ⟨4, 0, 3100, 1⟩], [⟨1, 0, 7740, 1⟩, ⟨3, 0, 7708, -1⟩, ⟨5, 0, 3644, 1⟩], [⟨2, 0, 3132, 1⟩, ⟨4, 0, 3100, -1⟩, ⟨5, 0, 3132, 1⟩]]⟩, ⟨#[s300], #[[⟨0, 0, 7228, -1⟩, ⟨1, 0, 7196, 1⟩, ⟨2, 0, 7228, -1⟩, ⟨3, 0, 3132, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p49, p49, p49, p49, p49, p49, p49, p51, p60]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p60, p60, p60, p60, p79, p79, p79, p79, p78]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p78, p78, p78, p49, p49, p49, p49, p49, p49]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p49, p49, p51, p60, p60, p60, p60, p60, p60]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p49, p60, p79, p79, p79, p79, p79, p79, p60]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p79, p79, p79, p79, p79, p79, p80, p80, p80]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p80, p80, p80, p49, p49, p49, p49, p49, p49]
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
def c15 : List Evaluation := a15.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c15_ok : c15.all (verify series) = true := by decide +kernel
def c16 : List Evaluation := a16.zip [p49, p56, p50, p50, p50, p50, p49, p50, p51]
theorem c16_ok : c16.all (verify series) = true := by decide +kernel
def c17 : List Evaluation := a17.zip [p51, p51, p51, p50, p51, p51, p51, p51, p51]
theorem c17_ok : c17.all (verify series) = true := by decide +kernel
def c18 : List Evaluation := a18.zip [p51, p51, p51, p51, p51, p51, p51, p51, p51]
theorem c18_ok : c18.all (verify series) = true := by decide +kernel
def c19 : List Evaluation := a19.zip [p49, p49, p50, p51, p51, p51, p51, p49, p51]
theorem c19_ok : c19.all (verify series) = true := by decide +kernel
def c20 : List Evaluation := a20.zip [p60, p60, p60, p60, p51, p60, p60, p60, p60]
theorem c20_ok : c20.all (verify series) = true := by decide +kernel
def c21 : List Evaluation := a21.zip [p60, p60, p60, p60, p60, p60, p60, p60, p60]
theorem c21_ok : c21.all (verify series) = true := by decide +kernel
def c22 : List Evaluation := a22.zip [p60, p51, p81, p82, p82, p82, p82, p81, p82]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p82, p82, p82, p82, p82, p82, p82, p82, p82]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p82, p82, p82, p82, p88, p89, p89, p89, p89]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p89, p89, p89, p89, p89, p89, p89, p89, p89]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p89, p83, p83, p83, p83, p83, p83, p83, p83]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p83, p83, p60, p60, p60, p60, p60, p60, p60]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p60, p60, p60, p49, p49, p49, p49, p49, p49]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p49, p49, p49, p49, p50, p51, p51, p51, p51]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p49, p51, p60, p60, p60, p60, p51, p60, p60]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p60, p60, p60, p60, p60, p60, p60, p60, p60]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p60, p60, p60, p49, p49, p51, p60, p60, p60]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p60, p49, p60, p79, p79, p79, p79, p60, p79]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p79, p79, p79, p79, p79, p79, p79, p79, p79]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p79, p79, p79, p79, p60, p84, p85, p85, p85]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p85, p84, p85, p85, p85, p85, p85, p85, p85]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p85, p85, p85, p85, p85, p85, p85, p90, p91]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p91, p91, p91, p91, p91, p91, p91, p91, p91]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p91, p91, p91, p91, p86, p86, p86, p86, p86]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p86, p86, p86, p86, p86, p79, p79, p79, p79]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p79, p79, p79, p79, p79, p79, p49, p49, p51]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p60, p60, p60, p60, p49, p60, p79, p79, p79]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p79, p60, p79, p79, p79, p79, p79, p79, p79]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p79, p79, p79, p79, p79, p79, p79, p60, p84]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p85, p85, p85, p85, p84, p85, p85, p85, p85]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p85, p85, p85, p85, p85, p85, p85, p85, p85]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p85, p90, p91, p91, p91, p91, p91, p91, p91]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p91, p91, p91, p91, p91, p91, p91, p86, p86]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p86, p86, p86, p86, p86, p86, p86, p86, p79]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p79, p79, p79, p79, p79, p79, p79, p79, p79]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p49, p60, p79, p79, p79, p79, p60, p79, p79]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p79, p79, p79, p79, p79, p79, p79, p79, p79]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p79, p79, p79, p92, p93, p93, p93, p93, p93]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p93, p93, p93, p93, p93, p93, p93, p93, p93]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p87, p87, p87, p87, p87, p87, p87, p87, p87]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p87, p80, p80, p80, p80, p80, p80, p80, p80]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p80, p80, p60, p79, p79, p79, p79, p79, p79]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p79, p79, p79, p79, p79, p79, p79, p79, p78]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p78, p78, p78, p78, p78, p78, p78, p78, p78]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p49, p78, p78, p78, p78, p78, p78, p78, p78]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p78, p78, p49, p49, p49, p49, p49, p49, p49]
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
end T3614
namespace T3646
def series : FastSeries 9 := ⟨s146, [⟨#[s152, s266, s147, s174], #[[⟨0, 0, 3646, 1⟩], [⟨0, 0, 3134, 1⟩], [⟨0, 0, 3646, 1⟩], [⟨0, 0, 3644, 1⟩]]⟩, ⟨#[s272, s153, s267, s180, s294, s175], #[[⟨0, 0, 7230, -1⟩, ⟨1, 0, 3134, 1⟩], [⟨0, 0, 7742, -1⟩, ⟨2, 0, 3710, 1⟩], [⟨1, 0, 3134, -1⟩, ⟨2, 0, 3198, 1⟩], [⟨0, 0, 7740, -1⟩, ⟨3, 0, 3644, 1⟩], [⟨1, 0, 3132, -1⟩, ⟨3, 0, 3132, 1⟩], [⟨2, 0, 3708, -1⟩, ⟨3, 0, 3644, 1⟩]]⟩, ⟨#[s273, s300, s181, s295], #[[⟨0, 0, 7230, 1⟩, ⟨1, 0, 7294, -1⟩, ⟨2, 0, 3198, 1⟩], [⟨0, 0, 7228, 1⟩, ⟨3, 0, 7228, -1⟩, ⟨4, 0, 3132, 1⟩], [⟨1, 0, 7804, 1⟩, ⟨3, 0, 7740, -1⟩, ⟨5, 0, 3708, 1⟩], [⟨2, 0, 3196, 1⟩, ⟨4, 0, 3132, -1⟩, ⟨5, 0, 3196, 1⟩]]⟩, ⟨#[s301], #[[⟨0, 0, 7292, -1⟩, ⟨1, 0, 7228, 1⟩, ⟨2, 0, 7292, -1⟩, ⟨3, 0, 3196, 1⟩]]⟩]⟩
def c0 : List Evaluation := a0.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c0_ok : c0.all (verify series) = true := by decide +kernel
def c1 : List Evaluation := a1.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c1_ok : c1.all (verify series) = true := by decide +kernel
def c2 : List Evaluation := a2.zip [p49, p49, p49, p49, p49, p49, p49, p49, p51]
theorem c2_ok : c2.all (verify series) = true := by decide +kernel
def c3 : List Evaluation := a3.zip [p60, p60, p60, p49, p60, p79, p79, p79, p60]
theorem c3_ok : c3.all (verify series) = true := by decide +kernel
def c4 : List Evaluation := a4.zip [p79, p79, p79, p78, p78, p78, p49, p49, p49]
theorem c4_ok : c4.all (verify series) = true := by decide +kernel
def c5 : List Evaluation := a5.zip [p49, p49, p51, p60, p60, p60, p60, p60, p60]
theorem c5_ok : c5.all (verify series) = true := by decide +kernel
def c6 : List Evaluation := a6.zip [p49, p60, p79, p79, p79, p79, p79, p79, p60]
theorem c6_ok : c6.all (verify series) = true := by decide +kernel
def c7 : List Evaluation := a7.zip [p79, p79, p79, p79, p79, p79, p80, p80, p80]
theorem c7_ok : c7.all (verify series) = true := by decide +kernel
def c8 : List Evaluation := a8.zip [p80, p80, p80, p49, p49, p49, p49, p49, p49]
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
def c15 : List Evaluation := a15.zip [p49, p49, p49, p49, p49, p49, p49, p49, p49]
theorem c15_ok : c15.all (verify series) = true := by decide +kernel
def c16 : List Evaluation := a16.zip [p49, p49, p56, p50, p50, p50, p49, p49, p50]
theorem c16_ok : c16.all (verify series) = true := by decide +kernel
def c17 : List Evaluation := a17.zip [p51, p51, p51, p49, p50, p51, p51, p51, p50]
theorem c17_ok : c17.all (verify series) = true := by decide +kernel
def c18 : List Evaluation := a18.zip [p51, p51, p51, p51, p51, p51, p51, p51, p51]
theorem c18_ok : c18.all (verify series) = true := by decide +kernel
def c19 : List Evaluation := a19.zip [p49, p49, p49, p50, p51, p51, p51, p49, p49]
theorem c19_ok : c19.all (verify series) = true := by decide +kernel
def c20 : List Evaluation := a20.zip [p51, p60, p60, p60, p49, p51, p60, p60, p60]
theorem c20_ok : c20.all (verify series) = true := by decide +kernel
def c21 : List Evaluation := a21.zip [p51, p60, p60, p60, p60, p60, p60, p60, p60]
theorem c21_ok : c21.all (verify series) = true := by decide +kernel
def c22 : List Evaluation := a22.zip [p60, p51, p51, p81, p82, p82, p82, p51, p81]
theorem c22_ok : c22.all (verify series) = true := by decide +kernel
def c23 : List Evaluation := a23.zip [p82, p82, p82, p81, p82, p82, p82, p82, p82]
theorem c23_ok : c23.all (verify series) = true := by decide +kernel
def c24 : List Evaluation := a24.zip [p82, p82, p82, p82, p60, p88, p89, p89, p89]
theorem c24_ok : c24.all (verify series) = true := by decide +kernel
def c25 : List Evaluation := a25.zip [p88, p89, p89, p89, p89, p89, p89, p89, p89]
theorem c25_ok : c25.all (verify series) = true := by decide +kernel
def c26 : List Evaluation := a26.zip [p89, p88, p89, p89, p89, p89, p89, p89, p89]
theorem c26_ok : c26.all (verify series) = true := by decide +kernel
def c27 : List Evaluation := a27.zip [p89, p89, p83, p83, p83, p83, p83, p83, p60]
theorem c27_ok : c27.all (verify series) = true := by decide +kernel
def c28 : List Evaluation := a28.zip [p60, p60, p60, p49, p49, p49, p49, p49, p49]
theorem c28_ok : c28.all (verify series) = true := by decide +kernel
def c29 : List Evaluation := a29.zip [p49, p49, p49, p49, p49, p50, p51, p51, p51]
theorem c29_ok : c29.all (verify series) = true := by decide +kernel
def c30 : List Evaluation := a30.zip [p49, p49, p51, p60, p60, p60, p49, p51, p60]
theorem c30_ok : c30.all (verify series) = true := by decide +kernel
def c31 : List Evaluation := a31.zip [p60, p60, p51, p60, p60, p60, p60, p60, p60]
theorem c31_ok : c31.all (verify series) = true := by decide +kernel
def c32 : List Evaluation := a32.zip [p60, p60, p60, p49, p49, p49, p51, p60, p60]
theorem c32_ok : c32.all (verify series) = true := by decide +kernel
def c33 : List Evaluation := a33.zip [p60, p49, p49, p60, p79, p79, p79, p49, p60]
theorem c33_ok : c33.all (verify series) = true := by decide +kernel
def c34 : List Evaluation := a34.zip [p79, p79, p79, p60, p79, p79, p79, p79, p79]
theorem c34_ok : c34.all (verify series) = true := by decide +kernel
def c35 : List Evaluation := a35.zip [p79, p79, p79, p79, p60, p60, p84, p85, p85]
theorem c35_ok : c35.all (verify series) = true := by decide +kernel
def c36 : List Evaluation := a36.zip [p85, p60, p84, p85, p85, p85, p84, p85, p85]
theorem c36_ok : c36.all (verify series) = true := by decide +kernel
def c37 : List Evaluation := a37.zip [p85, p85, p85, p85, p85, p85, p85, p79, p90]
theorem c37_ok : c37.all (verify series) = true := by decide +kernel
def c38 : List Evaluation := a38.zip [p91, p91, p91, p90, p91, p91, p91, p91, p91]
theorem c38_ok : c38.all (verify series) = true := by decide +kernel
def c39 : List Evaluation := a39.zip [p91, p91, p91, p91, p90, p91, p91, p91, p91]
theorem c39_ok : c39.all (verify series) = true := by decide +kernel
def c40 : List Evaluation := a40.zip [p91, p91, p91, p91, p91, p86, p86, p86, p86]
theorem c40_ok : c40.all (verify series) = true := by decide +kernel
def c41 : List Evaluation := a41.zip [p86, p86, p79, p79, p79, p79, p49, p49, p49]
theorem c41_ok : c41.all (verify series) = true := by decide +kernel
def c42 : List Evaluation := a42.zip [p51, p60, p60, p60, p49, p49, p60, p79, p79]
theorem c42_ok : c42.all (verify series) = true := by decide +kernel
def c43 : List Evaluation := a43.zip [p79, p49, p60, p79, p79, p79, p60, p79, p79]
theorem c43_ok : c43.all (verify series) = true := by decide +kernel
def c44 : List Evaluation := a44.zip [p79, p79, p79, p79, p79, p79, p79, p60, p60]
theorem c44_ok : c44.all (verify series) = true := by decide +kernel
def c45 : List Evaluation := a45.zip [p84, p85, p85, p85, p60, p84, p85, p85, p85]
theorem c45_ok : c45.all (verify series) = true := by decide +kernel
def c46 : List Evaluation := a46.zip [p84, p85, p85, p85, p85, p85, p85, p85, p85]
theorem c46_ok : c46.all (verify series) = true := by decide +kernel
def c47 : List Evaluation := a47.zip [p85, p79, p90, p91, p91, p91, p90, p91, p91]
theorem c47_ok : c47.all (verify series) = true := by decide +kernel
def c48 : List Evaluation := a48.zip [p91, p91, p91, p91, p91, p91, p91, p90, p91]
theorem c48_ok : c48.all (verify series) = true := by decide +kernel
def c49 : List Evaluation := a49.zip [p91, p91, p91, p91, p91, p91, p91, p91, p86]
theorem c49_ok : c49.all (verify series) = true := by decide +kernel
def c50 : List Evaluation := a50.zip [p86, p86, p86, p86, p86, p79, p79, p79, p79]
theorem c50_ok : c50.all (verify series) = true := by decide +kernel
def c51 : List Evaluation := a51.zip [p49, p49, p60, p79, p79, p79, p49, p60, p79]
theorem c51_ok : c51.all (verify series) = true := by decide +kernel
def c52 : List Evaluation := a52.zip [p79, p79, p60, p79, p79, p79, p79, p79, p79]
theorem c52_ok : c52.all (verify series) = true := by decide +kernel
def c53 : List Evaluation := a53.zip [p79, p79, p79, p80, p92, p93, p93, p93, p92]
theorem c53_ok : c53.all (verify series) = true := by decide +kernel
def c54 : List Evaluation := a54.zip [p93, p93, p93, p93, p93, p93, p93, p93, p93]
theorem c54_ok : c54.all (verify series) = true := by decide +kernel
def c55 : List Evaluation := a55.zip [p92, p93, p93, p93, p93, p93, p93, p93, p93]
theorem c55_ok : c55.all (verify series) = true := by decide +kernel
def c56 : List Evaluation := a56.zip [p93, p87, p87, p87, p87, p87, p87, p80, p80]
theorem c56_ok : c56.all (verify series) = true := by decide +kernel
def c57 : List Evaluation := a57.zip [p80, p80, p49, p60, p79, p79, p79, p60, p79]
theorem c57_ok : c57.all (verify series) = true := by decide +kernel
def c58 : List Evaluation := a58.zip [p79, p79, p79, p79, p79, p79, p79, p79, p60]
theorem c58_ok : c58.all (verify series) = true := by decide +kernel
def c59 : List Evaluation := a59.zip [p79, p79, p79, p79, p79, p79, p79, p79, p79]
theorem c59_ok : c59.all (verify series) = true := by decide +kernel
def c60 : List Evaluation := a60.zip [p78, p78, p78, p78, p78, p78, p49, p49, p49]
theorem c60_ok : c60.all (verify series) = true := by decide +kernel
def c61 : List Evaluation := a61.zip [p49, p60, p79, p79, p79, p79, p79, p79, p79]
theorem c61_ok : c61.all (verify series) = true := by decide +kernel
def c62 : List Evaluation := a62.zip [p79, p79, p78, p78, p78, p78, p78, p78, p49]
theorem c62_ok : c62.all (verify series) = true := by decide +kernel
def c63 : List Evaluation := a63.zip [p49, p49, p49, p78, p78, p78, p78, p78, p78]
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
end T3646
def certificates : List (Certificate census) := [T1598.cert, T1662.cert, T1790.cert, T2046.cert, T3590.cert, T3598.cert, T3614.cert, T3646.cert]
end P2506_01828.LadderCertificate.WidthNine.B018

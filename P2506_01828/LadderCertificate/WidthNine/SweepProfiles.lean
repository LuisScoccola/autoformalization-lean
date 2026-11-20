import P2506_01828.LadderCertificate.WidthNine.SweepCore
import P2506_01828.LadderCertificate.WidthNine.WholeWidth9Contracts

namespace P2506_01828.LadderCertificate.WidthNine
set_option maxRecDepth 10000
set_option maxHeartbeats 0
open WholeWidth9Contracts
def p0 : Profile := ⟨[g237, g239, g242, g243], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g237_ok, g239_ok, g242_ok, g243_ok]⟩
def p1 : Profile := ⟨[g241, g237, g239, g242], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g237_ok, g239_ok, g241_ok, g242_ok]⟩
def p2 : Profile := ⟨[g243, g241, g236, g238], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g236_ok, g238_ok, g241_ok, g243_ok]⟩
def p3 : Profile := ⟨[g243, g243, g243, g243], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g243_ok]⟩
def p4 : Profile := ⟨[g243, g241, g237, g239], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g237_ok, g239_ok, g241_ok, g243_ok]⟩
def p5 : Profile := ⟨[g241, g228, g213, g229], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g213_ok, g228_ok, g229_ok, g241_ok]⟩
def p6 : Profile := ⟨[g243, g235, g207, g215], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g207_ok, g215_ok, g235_ok, g243_ok]⟩
def p7 : Profile := ⟨[g241, g227, g212, g230], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g212_ok, g227_ok, g230_ok, g241_ok]⟩
def p8 : Profile := ⟨[g241, g205, g167, g191], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g167_ok, g191_ok, g205_ok, g241_ok]⟩
def p9 : Profile := ⟨[g243, g243, g243], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g243_ok]⟩
def p10 : Profile := ⟨[g237, g239, g242], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g237_ok, g239_ok, g242_ok]⟩
def p11 : Profile := ⟨[g241, g237, g239], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g237_ok, g239_ok, g241_ok]⟩
def p12 : Profile := ⟨[g243, g243], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g243_ok]⟩
def p13 : Profile := ⟨[g237, g239], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g237_ok, g239_ok]⟩
def p14 : Profile := ⟨[g241, g225, g210, g232], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g210_ok, g225_ok, g232_ok, g241_ok]⟩
def p15 : Profile := ⟨[g243, g243, g243, g243, g243], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g243_ok]⟩
def p16 : Profile := ⟨[g241, g237, g239, g242, g243], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g237_ok, g239_ok, g241_ok, g242_ok, g243_ok]⟩
def p17 : Profile := ⟨[g241, g228, g213, g229, g242], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g213_ok, g228_ok, g229_ok, g241_ok, g242_ok]⟩
def p18 : Profile := ⟨[g243, g241, g228, g214, g231], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g214_ok, g228_ok, g231_ok, g241_ok, g243_ok]⟩
def p19 : Profile := ⟨[g241, g228, g187, g188, g229], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g187_ok, g188_ok, g228_ok, g229_ok, g241_ok]⟩
def p20 : Profile := ⟨[g243, g241, g224, g208, g229], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g208_ok, g224_ok, g229_ok, g241_ok, g243_ok]⟩
def p21 : Profile := ⟨[g237, g239, g242, g243, g243], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g237_ok, g239_ok, g242_ok, g243_ok]⟩
def p22 : Profile := ⟨[g235, g185, g170, g221, g242], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g170_ok, g185_ok, g221_ok, g235_ok, g242_ok]⟩
def p23 : Profile := ⟨[g235, g162, g88, g113, g221], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g88_ok, g113_ok, g162_ok, g221_ok, g235_ok]⟩
def p24 : Profile := ⟨[g241, g203, g101, g91, g175], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g91_ok, g101_ok, g175_ok, g203_ok, g241_ok]⟩
def p25 : Profile := ⟨[g241, g228, g214, g231, g242], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g214_ok, g228_ok, g231_ok, g241_ok, g242_ok]⟩
def p26 : Profile := ⟨[g241, g206, g138, g140, g221], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g138_ok, g140_ok, g206_ok, g221_ok, g241_ok]⟩
def p27 : Profile := ⟨[g243, g235, g155, g105, g175], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g105_ok, g155_ok, g175_ok, g235_ok, g243_ok]⟩
def p28 : Profile := ⟨[g235, g160, g86, g115, g217], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g86_ok, g115_ok, g160_ok, g217_ok, g235_ok]⟩
def p29 : Profile := ⟨[g235, g129, g44, g48, g149], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g44_ok, g48_ok, g129_ok, g149_ok, g235_ok]⟩
def p30 : Profile := ⟨[g241, g205, g136, g143, g217], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g136_ok, g143_ok, g205_ok, g217_ok, g241_ok]⟩
def p31 : Profile := ⟨[g241, g181, g68, g58, g149], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g58_ok, g68_ok, g149_ok, g181_ok, g241_ok]⟩
def p32 : Profile := ⟨[g235, g184, g169, g216], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g169_ok, g184_ok, g216_ok, g235_ok]⟩
def p33 : Profile := ⟨[g235, g158, g106, g172], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g106_ok, g158_ok, g172_ok, g235_ok]⟩
def p34 : Profile := ⟨[g241, g202, g164, g189], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g164_ok, g189_ok, g202_ok, g241_ok]⟩
def p35 : Profile := ⟨[g243, g241, g226, g211, g233], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g211_ok, g226_ok, g233_ok, g241_ok, g243_ok]⟩
def p36 : Profile := ⟨[g241, g206, g137, g139, g221], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g137_ok, g139_ok, g206_ok, g221_ok, g241_ok]⟩
def p37 : Profile := ⟨[g243, g241, g224, g209, g231], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g209_ok, g224_ok, g231_ok, g241_ok, g243_ok]⟩
def p38 : Profile := ⟨[g235, g159, g107, g173, g240], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g107_ok, g159_ok, g173_ok, g235_ok, g240_ok]⟩
def p39 : Profile := ⟨[g235, g130, g56, g76, g199], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g56_ok, g76_ok, g130_ok, g199_ok, g235_ok]⟩
def p40 : Profile := ⟨[g241, g180, g67, g59, g151], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g59_ok, g67_ok, g151_ok, g180_ok, g241_ok]⟩
def p41 : Profile := ⟨[g243, g235, g154, g104, g176], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g104_ok, g154_ok, g176_ok, g235_ok, g243_ok]⟩
def p42 : Profile := ⟨[g235, g126, g54, g77, g200], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g54_ok, g77_ok, g126_ok, g200_ok, g235_ok]⟩
def p43 : Profile := ⟨[g235, g96, g27, g33, g121], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g27_ok, g33_ok, g96_ok, g121_ok, g235_ok]⟩
def p44 : Profile := ⟨[g241, g203, g134, g142, g222], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g134_ok, g142_ok, g203_ok, g222_ok, g241_ok]⟩
def p45 : Profile := ⟨[g241, g180, g66, g57, g150], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g57_ok, g66_ok, g150_ok, g180_ok, g241_ok]⟩
def p46 : Profile := ⟨[g235, g186, g171, g220], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g171_ok, g186_ok, g220_ok, g235_ok]⟩
def p47 : Profile := ⟨[g241, g203, g165, g190], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g165_ok, g190_ok, g203_ok, g241_ok]⟩
def p48 : Profile := ⟨[g241, g203, g166, g192], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g166_ok, g192_ok, g203_ok, g241_ok]⟩
def p49 : Profile := ⟨[g243, g243, g243, g243, g243, g243], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g243_ok]⟩
def p50 : Profile := ⟨[g241, g237, g239, g242, g243, g243], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g237_ok, g239_ok, g241_ok, g242_ok, g243_ok]⟩
def p51 : Profile := ⟨[g241, g228, g213, g229, g242, g243], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g213_ok, g228_ok, g229_ok, g241_ok, g242_ok, g243_ok]⟩
def p52 : Profile := ⟨[g243, g241, g228, g187, g188, g229], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g187_ok, g188_ok, g228_ok, g229_ok, g241_ok, g243_ok]⟩
def p53 : Profile := ⟨[g241, g228, g187, g188, g229, g242], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g187_ok, g188_ok, g228_ok, g229_ok, g241_ok, g242_ok]⟩
def p54 : Profile := ⟨[g241, g206, g102, g71, g116, g216], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g71_ok, g102_ok, g116_ok, g206_ok, g216_ok, g241_ok]⟩
def p55 : Profile := ⟨[g243, g241, g201, g131, g144, g216], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g131_ok, g144_ok, g201_ok, g216_ok, g241_ok, g243_ok]⟩
def p56 : Profile := ⟨[g237, g239, g242, g243, g243, g243], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g237_ok, g239_ok, g242_ok, g243_ok]⟩
def p57 : Profile := ⟨[g235, g186, g171, g220, g242, g243], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g171_ok, g186_ok, g220_ok, g235_ok, g242_ok, g243_ok]⟩
def p58 : Profile := ⟨[g235, g163, g89, g110, g220, g242], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g89_ok, g110_ok, g163_ok, g220_ok, g235_ok, g242_ok]⟩
def p59 : Profile := ⟨[g241, g203, g100, g73, g109, g219], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g73_ok, g100_ok, g109_ok, g203_ok, g219_ok, g241_ok]⟩
def p60 : Profile := ⟨[g241, g206, g137, g139, g221, g242], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g137_ok, g139_ok, g206_ok, g221_ok, g241_ok, g242_ok]⟩
def p61 : Profile := ⟨[g235, g161, g87, g111, g216, g242], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g87_ok, g111_ok, g161_ok, g216_ok, g235_ok, g242_ok]⟩
def p62 : Profile := ⟨[g235, g130, g45, g39, g92, g216], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g39_ok, g45_ok, g92_ok, g130_ok, g216_ok, g235_ok]⟩
def p63 : Profile := ⟨[g241, g181, g52, g19, g40, g147], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g19_ok, g40_ok, g52_ok, g147_ok, g181_ok, g241_ok]⟩
def p64 : Profile := ⟨[g241, g206, g103, g72, g117, g216], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g72_ok, g103_ok, g117_ok, g206_ok, g216_ok, g241_ok]⟩
def p65 : Profile := ⟨[g243, g235, g124, g42, g49, g147], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g42_ok, g49_ok, g124_ok, g147_ok, g235_ok, g243_ok]⟩
def p66 : Profile := ⟨[g235, g158, g69, g74, g172, g240], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g69_ok, g74_ok, g158_ok, g172_ok, g235_ok, g240_ok]⟩
def p67 : Profile := ⟨[g235, g128, g38, g20, g63, g194], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g20_ok, g38_ok, g63_ok, g128_ok, g194_ok, g235_ok]⟩
def p68 : Profile := ⟨[g235, g127, g37, g21, g61, g195], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g21_ok, g37_ok, g61_ok, g127_ok, g195_ok, g235_ok]⟩
def p69 : Profile := ⟨[g235, g96, g15, g8, g16, g119], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g8_ok, g15_ok, g16_ok, g96_ok, g119_ok, g235_ok]⟩
def p70 : Profile := ⟨[g241, g203, g83, g46, g78, g195], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g46_ok, g78_ok, g83_ok, g195_ok, g203_ok, g241_ok]⟩
def p71 : Profile := ⟨[g241, g180, g41, g14, g22, g119], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g14_ok, g22_ok, g41_ok, g119_ok, g180_ok, g241_ok]⟩
def p72 : Profile := ⟨[g235, g183, g168, g221, g242], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g168_ok, g183_ok, g221_ok, g235_ok, g242_ok]⟩
def p73 : Profile := ⟨[g235, g156, g84, g114, g219], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g84_ok, g114_ok, g156_ok, g219_ok, g235_ok]⟩
def p74 : Profile := ⟨[g235, g157, g85, g112, g221], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g85_ok, g112_ok, g157_ok, g221_ok, g235_ok]⟩
def p75 : Profile := ⟨[g235, g125, g43, g47, g148], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g43_ok, g47_ok, g125_ok, g148_ok, g235_ok]⟩
def p76 : Profile := ⟨[g241, g203, g99, g90, g172], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g90_ok, g99_ok, g172_ok, g203_ok, g241_ok]⟩
def p77 : Profile := ⟨[g241, g202, g133, g145, g223], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g133_ok, g145_ok, g202_ok, g223_ok, g241_ok]⟩
def p78 : Profile := ⟨[g243, g241, g204, g135, g141, g216], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g135_ok, g141_ok, g204_ok, g216_ok, g241_ok, g243_ok]⟩
def p79 : Profile := ⟨[g241, g182, g53, g30, g64, g197], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g30_ok, g53_ok, g64_ok, g182_ok, g197_ok, g241_ok]⟩
def p80 : Profile := ⟨[g243, g241, g201, g132, g146, g218], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g132_ok, g146_ok, g201_ok, g218_ok, g241_ok, g243_ok]⟩
def p81 : Profile := ⟨[g235, g130, g70, g118, g234, g243], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g70_ok, g118_ok, g130_ok, g234_ok, g235_ok, g243_ok]⟩
def p82 : Profile := ⟨[g235, g98, g29, g34, g122, g240], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g29_ok, g34_ok, g98_ok, g122_ok, g235_ok, g240_ok]⟩
def p83 : Profile := ⟨[g241, g180, g51, g32, g60, g193], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g32_ok, g51_ok, g60_ok, g180_ok, g193_ok, g241_ok]⟩
def p84 : Profile := ⟨[g235, g97, g28, g35, g123, g240], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g28_ok, g35_ok, g97_ok, g123_ok, g235_ok, g240_ok]⟩
def p85 : Profile := ⟨[g235, g82, g11, g6, g25, g179], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g6_ok, g11_ok, g25_ok, g82_ok, g179_ok, g235_ok]⟩
def p86 : Profile := ⟨[g241, g153, g18, g4, g12, g93], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g4_ok, g12_ok, g18_ok, g93_ok, g153_ok, g241_ok]⟩
def p87 : Profile := ⟨[g243, g235, g95, g26, g36, g120], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g26_ok, g36_ok, g95_ok, g120_ok, g235_ok, g243_ok]⟩
def p88 : Profile := ⟨[g235, g96, g27, g33, g121, g240], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g27_ok, g33_ok, g96_ok, g121_ok, g235_ok, g240_ok]⟩
def p89 : Profile := ⟨[g235, g81, g10, g5, g24, g178], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g5_ok, g10_ok, g24_ok, g81_ok, g178_ok, g235_ok]⟩
def p90 : Profile := ⟨[g235, g80, g9, g7, g23, g177], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g7_ok, g9_ok, g23_ok, g80_ok, g177_ok, g235_ok]⟩
def p91 : Profile := ⟨[g235, g65, g1, g0, g2, g79], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g0_ok, g1_ok, g2_ok, g65_ok, g79_ok, g235_ok]⟩
def p92 : Profile := ⟨[g241, g180, g50, g31, g62, g196], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g31_ok, g50_ok, g62_ok, g180_ok, g196_ok, g241_ok]⟩
def p93 : Profile := ⟨[g241, g152, g17, g3, g13, g94], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g3_ok, g13_ok, g17_ok, g94_ok, g152_ok, g241_ok]⟩
def p94 : Profile := ⟨[g235, g163, g108, g174, g240], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g108_ok, g163_ok, g174_ok, g235_ok, g240_ok]⟩
def p95 : Profile := ⟨[g235, g128, g55, g75, g198], by
  simp only [List.all_cons, List.all_nil, Bool.true_and, g55_ok, g75_ok, g128_ok, g198_ok, g235_ok]⟩
end P2506_01828.LadderCertificate.WidthNine

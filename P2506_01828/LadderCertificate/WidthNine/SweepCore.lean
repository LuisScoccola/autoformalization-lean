import P2506_01828.LadderCertificate.WidthNine.SimpleContract

namespace P2506_01828.LadderCertificate.WidthNine

structure Profile where
  blocks : List ContractData
  scalar_ok : blocks.all ContractData.scalarCheck = true

abbrev Evaluation := Shape 9 × Profile

def verify (r : FastSeries 9) (e : Evaluation) : Bool :=
  verifyFastWindows (r.windows e.1) e.2.blocks

structure Certificate (census : List (Shape 9)) where
  series : FastSeries 9
  evaluations : List Evaluation
  windows_ok : evaluations.all (verify series) = true
  covers : evaluations.map Prod.fst = census
  degree : series.steps.length ≤ 4
  valid : (series.steps.all fun s => s.summands.toList.all fun u => decide u.Valid) = true

end P2506_01828.LadderCertificate.WidthNine

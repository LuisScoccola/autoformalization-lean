import P2506_01828.LadderCertificate.WidthNine.CoreBridge
import P2506_01828.LadderCertificate.WidthNine.SimpleContract

open Matrix

namespace P2506_01828.LadderCertificate.WidthNine

theorem scalarCheck_check (w : ContractData) (h : w.scalarCheck = true) : w.check = true := by
  have hh := of_decide_eq_true h
  apply decide_eq_true
  constructor
  · ext i j
    simpa only [entryDot, Fin.sum_ofFn, Matrix.mul_apply, Matrix.zero_apply,
      ContractData.dm, ContractData.em, literal] using hh.1 i j
  · ext i j
    simpa only [entryDot, Fin.sum_ofFn, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply,
      ContractData.dm, ContractData.em, ContractData.hm, ContractData.jm, literal] using hh.2 i j


end P2506_01828.LadderCertificate.WidthNine

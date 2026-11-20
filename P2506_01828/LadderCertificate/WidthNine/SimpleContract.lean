import P2506_01828.LadderCertificate.WidthNine.KernelFast

namespace P2506_01828.LadderCertificate.WidthNine

def entryDot (n : Nat) (x y : Array (Array Int)) (i j : Nat) : Int :=
  (List.ofFn fun t : Fin n => (x[i]!)[t.val]! * (y[t.val]!)[j]!).sum

def ContractData.scalarCheck (w : ContractData) : Bool :=
  decide ((∀ i : Fin w.a, ∀ j : Fin w.c, entryDot w.b w.d w.e i.val j.val = 0) ∧
    (∀ i j : Fin w.b,
      entryDot w.c w.e w.j i.val j.val + entryDot w.a w.h w.d i.val j.val =
        if i = j then 1 else 0))

end P2506_01828.LadderCertificate.WidthNine

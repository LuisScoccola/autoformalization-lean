import P2506_01828.LadderCertificate.WidthFour.Complex

open CategoryTheory P2208_00300 P2410_22242

namespace P2506_01828.LadderCertificate.WidthFour

variable {k : Type} [Field k]

structure ExactMaskTest (U : ConvexSupport Grade) : Prop where
  at3 : Function.Exact (fun x : U.module k ⟶ term4 => x ≫ d4)
    (fun x : U.module k ⟶ term3 => x ≫ d3)
  at2 : Function.Exact (fun x : U.module k ⟶ term3 => x ≫ d3)
    (fun x : U.module k ⟶ term2 => x ≫ d2)
  at1 : Function.Exact (fun x : U.module k ⟶ term2 => x ≫ d2)
    (fun x : U.module k ⟶ term1 => x ≫ d1)

end P2506_01828.LadderCertificate.WidthFour

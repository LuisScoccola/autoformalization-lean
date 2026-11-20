import P2506_01828.LadderCertificate.WidthFour.Complex

open CategoryTheory CategoryTheory.Limits P2208_00300 P2410_22242 P2506_01828

noncomputable section

namespace P2506_01828.LadderCertificate.WidthFour

variable {k : Type} [Field k]

local instance cellLawsFiniteBiproducts : HasFiniteBiproducts (PMod Grade k) := HasFiniteBiproducts.of_hasFiniteProducts

def support0 (i : Fin 1) := (spreads0 i).toConvexSupport

def support1 (i : Fin 3) := (spreads1 i).toConvexSupport

def support2 (i : Fin 4) := (spreads2 i).toConvexSupport

def support3 (i : Fin 3) := (spreads3 i).toConvexSupport

def support4 (i : Fin 1) := (spreads4 i).toConvexSupport

def intCoefficients1 (j : Fin 3) (i : Fin 1) : Grade → ℤ := (![![integralIndicator 54 (1)], ![integralIndicator 38 (1)], ![integralIndicator 54 (1)]] j) i

theorem coord_d1 (j : Fin 3) (x : Grade) :
    coordinate (support1 j) (support0 0) (biproduct.ι (family1 (k := k)) j ≫ d1) x =
      (intCoefficients1 j 0 x : k) := by
  fin_cases j
  · have h : biproduct.ι (family1 (k := k)) 0 ≫ d1 = cell1_0_0 (k := k) := by
      unfold d1
      exact biproduct.ι_desc _ _
    exact (congrArg (fun f => coordinate (support1 0) (support0 0) f x) h).trans
      (congrFun (coordinate_cell (k := k) 118 54 54 (1) (by decide) (by decide) (by decide)) x)
  · have h : biproduct.ι (family1 (k := k)) 1 ≫ d1 = cell1_0_1 (k := k) := by
      unfold d1
      exact biproduct.ι_desc _ _
    exact (congrArg (fun f => coordinate (support1 1) (support0 0) f x) h).trans
      (congrFun (coordinate_cell (k := k) 38 54 38 (1) (by decide) (by decide) (by decide)) x)
  · have h : biproduct.ι (family1 (k := k)) 2 ≫ d1 = cell1_0_2 (k := k) := by
      unfold d1
      exact biproduct.ι_desc _ _
    exact (congrArg (fun f => coordinate (support1 2) (support0 0) f x) h).trans
      (congrFun (coordinate_cell (k := k) 62 54 54 (1) (by decide) (by decide) (by decide)) x)

def intCoefficients2 (j : Fin 4) (i : Fin 3) : Grade → ℤ := (![![integralIndicator 102 (-1), integralIndicator 38 (1), integralIndicator 0 (0)], ![integralIndicator 118 (-1), integralIndicator 0 (0), integralIndicator 62 (1)], ![integralIndicator 0 (0), integralIndicator 38 (-1), integralIndicator 46 (1)], ![integralIndicator 116 (-1), integralIndicator 4 (1), integralIndicator 48 (1)]] j) i

theorem coord_d2 (j : Fin 4) (i : Fin 3) (x : Grade) :
    coordinate (support2 j) (support1 i) (biproduct.ι (family2 (k := k)) j ≫ d2 ≫ biproduct.π (family1 (k := k)) i) x =
      (intCoefficients2 j i x : k) := by
  fin_cases j
  all_goals fin_cases i
  · have h : biproduct.ι (family2 (k := k)) 0 ≫ d2 ≫ biproduct.π (family1 (k := k)) 0 = cell2_0_0 (k := k) := by
      have hι : biproduct.ι (family2 (k := k)) 0 ≫ d2 = column2_0 (k := k) := by
        unfold d2
        exact biproduct.ι_desc _ _
      have hπ : column2_0 (k := k) ≫ biproduct.π (family1 (k := k)) 0 = cell2_0_0 (k := k) := by
        unfold column2_0
        exact biproduct.lift_π _ _
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun f => f ≫ biproduct.π (family1 (k := k)) 0) hι).trans hπ)
    exact (congrArg (fun f => coordinate (support2 0) (support1 0) f x) h).trans
      (congrFun (coordinate_cell (k := k) 102 118 102 (-1) (by decide) (by decide) (by decide)) x)
  · have h : biproduct.ι (family2 (k := k)) 0 ≫ d2 ≫ biproduct.π (family1 (k := k)) 1 = cell2_1_0 (k := k) := by
      have hι : biproduct.ι (family2 (k := k)) 0 ≫ d2 = column2_0 (k := k) := by
        unfold d2
        exact biproduct.ι_desc _ _
      have hπ : column2_0 (k := k) ≫ biproduct.π (family1 (k := k)) 1 = cell2_1_0 (k := k) := by
        unfold column2_0
        exact biproduct.lift_π _ _
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun f => f ≫ biproduct.π (family1 (k := k)) 1) hι).trans hπ)
    exact (congrArg (fun f => coordinate (support2 0) (support1 1) f x) h).trans
      (congrFun (coordinate_cell (k := k) 102 38 38 (1) (by decide) (by decide) (by decide)) x)
  · have h : biproduct.ι (family2 (k := k)) 0 ≫ d2 ≫ biproduct.π (family1 (k := k)) 2 = cell2_2_0 (k := k) := by
      have hι : biproduct.ι (family2 (k := k)) 0 ≫ d2 = column2_0 (k := k) := by
        unfold d2
        exact biproduct.ι_desc _ _
      have hπ : column2_0 (k := k) ≫ biproduct.π (family1 (k := k)) 2 = cell2_2_0 (k := k) := by
        unfold column2_0
        exact biproduct.lift_π _ _
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun f => f ≫ biproduct.π (family1 (k := k)) 2) hι).trans hπ)
    exact (congrArg (fun f => coordinate (support2 0) (support1 2) f x) h).trans
      (congrFun (coordinate_cell (k := k) 102 62 0 (0) (by decide) (by decide) (by decide)) x)
  · have h : biproduct.ι (family2 (k := k)) 1 ≫ d2 ≫ biproduct.π (family1 (k := k)) 0 = cell2_0_1 (k := k) := by
      have hι : biproduct.ι (family2 (k := k)) 1 ≫ d2 = column2_1 (k := k) := by
        unfold d2
        exact biproduct.ι_desc _ _
      have hπ : column2_1 (k := k) ≫ biproduct.π (family1 (k := k)) 0 = cell2_0_1 (k := k) := by
        unfold column2_1
        exact biproduct.lift_π _ _
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun f => f ≫ biproduct.π (family1 (k := k)) 0) hι).trans hπ)
    exact (congrArg (fun f => coordinate (support2 1) (support1 0) f x) h).trans
      (congrFun (coordinate_cell (k := k) 126 118 118 (-1) (by decide) (by decide) (by decide)) x)
  · have h : biproduct.ι (family2 (k := k)) 1 ≫ d2 ≫ biproduct.π (family1 (k := k)) 1 = cell2_1_1 (k := k) := by
      have hι : biproduct.ι (family2 (k := k)) 1 ≫ d2 = column2_1 (k := k) := by
        unfold d2
        exact biproduct.ι_desc _ _
      have hπ : column2_1 (k := k) ≫ biproduct.π (family1 (k := k)) 1 = cell2_1_1 (k := k) := by
        unfold column2_1
        exact biproduct.lift_π _ _
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun f => f ≫ biproduct.π (family1 (k := k)) 1) hι).trans hπ)
    exact (congrArg (fun f => coordinate (support2 1) (support1 1) f x) h).trans
      (congrFun (coordinate_cell (k := k) 126 38 0 (0) (by decide) (by decide) (by decide)) x)
  · have h : biproduct.ι (family2 (k := k)) 1 ≫ d2 ≫ biproduct.π (family1 (k := k)) 2 = cell2_2_1 (k := k) := by
      have hι : biproduct.ι (family2 (k := k)) 1 ≫ d2 = column2_1 (k := k) := by
        unfold d2
        exact biproduct.ι_desc _ _
      have hπ : column2_1 (k := k) ≫ biproduct.π (family1 (k := k)) 2 = cell2_2_1 (k := k) := by
        unfold column2_1
        exact biproduct.lift_π _ _
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun f => f ≫ biproduct.π (family1 (k := k)) 2) hι).trans hπ)
    exact (congrArg (fun f => coordinate (support2 1) (support1 2) f x) h).trans
      (congrFun (coordinate_cell (k := k) 126 62 62 (1) (by decide) (by decide) (by decide)) x)
  · have h : biproduct.ι (family2 (k := k)) 2 ≫ d2 ≫ biproduct.π (family1 (k := k)) 0 = cell2_0_2 (k := k) := by
      have hι : biproduct.ι (family2 (k := k)) 2 ≫ d2 = column2_2 (k := k) := by
        unfold d2
        exact biproduct.ι_desc _ _
      have hπ : column2_2 (k := k) ≫ biproduct.π (family1 (k := k)) 0 = cell2_0_2 (k := k) := by
        unfold column2_2
        exact biproduct.lift_π _ _
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun f => f ≫ biproduct.π (family1 (k := k)) 0) hι).trans hπ)
    exact (congrArg (fun f => coordinate (support2 2) (support1 0) f x) h).trans
      (congrFun (coordinate_cell (k := k) 46 118 0 (0) (by decide) (by decide) (by decide)) x)
  · have h : biproduct.ι (family2 (k := k)) 2 ≫ d2 ≫ biproduct.π (family1 (k := k)) 1 = cell2_1_2 (k := k) := by
      have hι : biproduct.ι (family2 (k := k)) 2 ≫ d2 = column2_2 (k := k) := by
        unfold d2
        exact biproduct.ι_desc _ _
      have hπ : column2_2 (k := k) ≫ biproduct.π (family1 (k := k)) 1 = cell2_1_2 (k := k) := by
        unfold column2_2
        exact biproduct.lift_π _ _
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun f => f ≫ biproduct.π (family1 (k := k)) 1) hι).trans hπ)
    exact (congrArg (fun f => coordinate (support2 2) (support1 1) f x) h).trans
      (congrFun (coordinate_cell (k := k) 46 38 38 (-1) (by decide) (by decide) (by decide)) x)
  · have h : biproduct.ι (family2 (k := k)) 2 ≫ d2 ≫ biproduct.π (family1 (k := k)) 2 = cell2_2_2 (k := k) := by
      have hι : biproduct.ι (family2 (k := k)) 2 ≫ d2 = column2_2 (k := k) := by
        unfold d2
        exact biproduct.ι_desc _ _
      have hπ : column2_2 (k := k) ≫ biproduct.π (family1 (k := k)) 2 = cell2_2_2 (k := k) := by
        unfold column2_2
        exact biproduct.lift_π _ _
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun f => f ≫ biproduct.π (family1 (k := k)) 2) hι).trans hπ)
    exact (congrArg (fun f => coordinate (support2 2) (support1 2) f x) h).trans
      (congrFun (coordinate_cell (k := k) 46 62 46 (1) (by decide) (by decide) (by decide)) x)
  · have h : biproduct.ι (family2 (k := k)) 3 ≫ d2 ≫ biproduct.π (family1 (k := k)) 0 = cell2_0_3 (k := k) := by
      have hι : biproduct.ι (family2 (k := k)) 3 ≫ d2 = column2_3 (k := k) := by
        unfold d2
        exact biproduct.ι_desc _ _
      have hπ : column2_3 (k := k) ≫ biproduct.π (family1 (k := k)) 0 = cell2_0_3 (k := k) := by
        unfold column2_3
        exact biproduct.lift_π _ _
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun f => f ≫ biproduct.π (family1 (k := k)) 0) hι).trans hπ)
    exact (congrArg (fun f => coordinate (support2 3) (support1 0) f x) h).trans
      (congrFun (coordinate_cell (k := k) 116 118 116 (-1) (by decide) (by decide) (by decide)) x)
  · have h : biproduct.ι (family2 (k := k)) 3 ≫ d2 ≫ biproduct.π (family1 (k := k)) 1 = cell2_1_3 (k := k) := by
      have hι : biproduct.ι (family2 (k := k)) 3 ≫ d2 = column2_3 (k := k) := by
        unfold d2
        exact biproduct.ι_desc _ _
      have hπ : column2_3 (k := k) ≫ biproduct.π (family1 (k := k)) 1 = cell2_1_3 (k := k) := by
        unfold column2_3
        exact biproduct.lift_π _ _
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun f => f ≫ biproduct.π (family1 (k := k)) 1) hι).trans hπ)
    exact (congrArg (fun f => coordinate (support2 3) (support1 1) f x) h).trans
      (congrFun (coordinate_cell (k := k) 116 38 4 (1) (by decide) (by decide) (by decide)) x)
  · have h : biproduct.ι (family2 (k := k)) 3 ≫ d2 ≫ biproduct.π (family1 (k := k)) 2 = cell2_2_3 (k := k) := by
      have hι : biproduct.ι (family2 (k := k)) 3 ≫ d2 = column2_3 (k := k) := by
        unfold d2
        exact biproduct.ι_desc _ _
      have hπ : column2_3 (k := k) ≫ biproduct.π (family1 (k := k)) 2 = cell2_2_3 (k := k) := by
        unfold column2_3
        exact biproduct.lift_π _ _
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun f => f ≫ biproduct.π (family1 (k := k)) 2) hι).trans hπ)
    exact (congrArg (fun f => coordinate (support2 3) (support1 2) f x) h).trans
      (congrFun (coordinate_cell (k := k) 116 62 48 (1) (by decide) (by decide) (by decide)) x)

def intCoefficients3 (j : Fin 3) (i : Fin 4) : Grade → ℤ := (![![integralIndicator 102 (1), integralIndicator 110 (-1), integralIndicator 46 (1), integralIndicator 0 (0)], ![integralIndicator 100 (-1), integralIndicator 0 (0), integralIndicator 32 (-1), integralIndicator 100 (1)], ![integralIndicator 0 (0), integralIndicator 124 (-1), integralIndicator 12 (1), integralIndicator 116 (1)]] j) i

theorem coord_d3 (j : Fin 3) (i : Fin 4) (x : Grade) :
    coordinate (support3 j) (support2 i) (biproduct.ι (family3 (k := k)) j ≫ d3 ≫ biproduct.π (family2 (k := k)) i) x =
      (intCoefficients3 j i x : k) := by
  fin_cases j
  all_goals fin_cases i
  · have h : biproduct.ι (family3 (k := k)) 0 ≫ d3 ≫ biproduct.π (family2 (k := k)) 0 = cell3_0_0 (k := k) := by
      have hι : biproduct.ι (family3 (k := k)) 0 ≫ d3 = column3_0 (k := k) := by
        unfold d3
        exact biproduct.ι_desc _ _
      have hπ : column3_0 (k := k) ≫ biproduct.π (family2 (k := k)) 0 = cell3_0_0 (k := k) := by
        unfold column3_0
        exact biproduct.lift_π _ _
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun f => f ≫ biproduct.π (family2 (k := k)) 0) hι).trans hπ)
    exact (congrArg (fun f => coordinate (support3 0) (support2 0) f x) h).trans
      (congrFun (coordinate_cell (k := k) 110 102 102 (1) (by decide) (by decide) (by decide)) x)
  · have h : biproduct.ι (family3 (k := k)) 0 ≫ d3 ≫ biproduct.π (family2 (k := k)) 1 = cell3_1_0 (k := k) := by
      have hι : biproduct.ι (family3 (k := k)) 0 ≫ d3 = column3_0 (k := k) := by
        unfold d3
        exact biproduct.ι_desc _ _
      have hπ : column3_0 (k := k) ≫ biproduct.π (family2 (k := k)) 1 = cell3_1_0 (k := k) := by
        unfold column3_0
        exact biproduct.lift_π _ _
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun f => f ≫ biproduct.π (family2 (k := k)) 1) hι).trans hπ)
    exact (congrArg (fun f => coordinate (support3 0) (support2 1) f x) h).trans
      (congrFun (coordinate_cell (k := k) 110 126 110 (-1) (by decide) (by decide) (by decide)) x)
  · have h : biproduct.ι (family3 (k := k)) 0 ≫ d3 ≫ biproduct.π (family2 (k := k)) 2 = cell3_2_0 (k := k) := by
      have hι : biproduct.ι (family3 (k := k)) 0 ≫ d3 = column3_0 (k := k) := by
        unfold d3
        exact biproduct.ι_desc _ _
      have hπ : column3_0 (k := k) ≫ biproduct.π (family2 (k := k)) 2 = cell3_2_0 (k := k) := by
        unfold column3_0
        exact biproduct.lift_π _ _
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun f => f ≫ biproduct.π (family2 (k := k)) 2) hι).trans hπ)
    exact (congrArg (fun f => coordinate (support3 0) (support2 2) f x) h).trans
      (congrFun (coordinate_cell (k := k) 110 46 46 (1) (by decide) (by decide) (by decide)) x)
  · have h : biproduct.ι (family3 (k := k)) 0 ≫ d3 ≫ biproduct.π (family2 (k := k)) 3 = cell3_3_0 (k := k) := by
      have hι : biproduct.ι (family3 (k := k)) 0 ≫ d3 = column3_0 (k := k) := by
        unfold d3
        exact biproduct.ι_desc _ _
      have hπ : column3_0 (k := k) ≫ biproduct.π (family2 (k := k)) 3 = cell3_3_0 (k := k) := by
        unfold column3_0
        exact biproduct.lift_π _ _
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun f => f ≫ biproduct.π (family2 (k := k)) 3) hι).trans hπ)
    exact (congrArg (fun f => coordinate (support3 0) (support2 3) f x) h).trans
      (congrFun (coordinate_cell (k := k) 110 116 0 (0) (by decide) (by decide) (by decide)) x)
  · have h : biproduct.ι (family3 (k := k)) 1 ≫ d3 ≫ biproduct.π (family2 (k := k)) 0 = cell3_0_1 (k := k) := by
      have hι : biproduct.ι (family3 (k := k)) 1 ≫ d3 = column3_1 (k := k) := by
        unfold d3
        exact biproduct.ι_desc _ _
      have hπ : column3_1 (k := k) ≫ biproduct.π (family2 (k := k)) 0 = cell3_0_1 (k := k) := by
        unfold column3_1
        exact biproduct.lift_π _ _
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun f => f ≫ biproduct.π (family2 (k := k)) 0) hι).trans hπ)
    exact (congrArg (fun f => coordinate (support3 1) (support2 0) f x) h).trans
      (congrFun (coordinate_cell (k := k) 100 102 100 (-1) (by decide) (by decide) (by decide)) x)
  · have h : biproduct.ι (family3 (k := k)) 1 ≫ d3 ≫ biproduct.π (family2 (k := k)) 1 = cell3_1_1 (k := k) := by
      have hι : biproduct.ι (family3 (k := k)) 1 ≫ d3 = column3_1 (k := k) := by
        unfold d3
        exact biproduct.ι_desc _ _
      have hπ : column3_1 (k := k) ≫ biproduct.π (family2 (k := k)) 1 = cell3_1_1 (k := k) := by
        unfold column3_1
        exact biproduct.lift_π _ _
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun f => f ≫ biproduct.π (family2 (k := k)) 1) hι).trans hπ)
    exact (congrArg (fun f => coordinate (support3 1) (support2 1) f x) h).trans
      (congrFun (coordinate_cell (k := k) 100 126 0 (0) (by decide) (by decide) (by decide)) x)
  · have h : biproduct.ι (family3 (k := k)) 1 ≫ d3 ≫ biproduct.π (family2 (k := k)) 2 = cell3_2_1 (k := k) := by
      have hι : biproduct.ι (family3 (k := k)) 1 ≫ d3 = column3_1 (k := k) := by
        unfold d3
        exact biproduct.ι_desc _ _
      have hπ : column3_1 (k := k) ≫ biproduct.π (family2 (k := k)) 2 = cell3_2_1 (k := k) := by
        unfold column3_1
        exact biproduct.lift_π _ _
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun f => f ≫ biproduct.π (family2 (k := k)) 2) hι).trans hπ)
    exact (congrArg (fun f => coordinate (support3 1) (support2 2) f x) h).trans
      (congrFun (coordinate_cell (k := k) 100 46 32 (-1) (by decide) (by decide) (by decide)) x)
  · have h : biproduct.ι (family3 (k := k)) 1 ≫ d3 ≫ biproduct.π (family2 (k := k)) 3 = cell3_3_1 (k := k) := by
      have hι : biproduct.ι (family3 (k := k)) 1 ≫ d3 = column3_1 (k := k) := by
        unfold d3
        exact biproduct.ι_desc _ _
      have hπ : column3_1 (k := k) ≫ biproduct.π (family2 (k := k)) 3 = cell3_3_1 (k := k) := by
        unfold column3_1
        exact biproduct.lift_π _ _
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun f => f ≫ biproduct.π (family2 (k := k)) 3) hι).trans hπ)
    exact (congrArg (fun f => coordinate (support3 1) (support2 3) f x) h).trans
      (congrFun (coordinate_cell (k := k) 100 116 100 (1) (by decide) (by decide) (by decide)) x)
  · have h : biproduct.ι (family3 (k := k)) 2 ≫ d3 ≫ biproduct.π (family2 (k := k)) 0 = cell3_0_2 (k := k) := by
      have hι : biproduct.ι (family3 (k := k)) 2 ≫ d3 = column3_2 (k := k) := by
        unfold d3
        exact biproduct.ι_desc _ _
      have hπ : column3_2 (k := k) ≫ biproduct.π (family2 (k := k)) 0 = cell3_0_2 (k := k) := by
        unfold column3_2
        exact biproduct.lift_π _ _
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun f => f ≫ biproduct.π (family2 (k := k)) 0) hι).trans hπ)
    exact (congrArg (fun f => coordinate (support3 2) (support2 0) f x) h).trans
      (congrFun (coordinate_cell (k := k) 124 102 0 (0) (by decide) (by decide) (by decide)) x)
  · have h : biproduct.ι (family3 (k := k)) 2 ≫ d3 ≫ biproduct.π (family2 (k := k)) 1 = cell3_1_2 (k := k) := by
      have hι : biproduct.ι (family3 (k := k)) 2 ≫ d3 = column3_2 (k := k) := by
        unfold d3
        exact biproduct.ι_desc _ _
      have hπ : column3_2 (k := k) ≫ biproduct.π (family2 (k := k)) 1 = cell3_1_2 (k := k) := by
        unfold column3_2
        exact biproduct.lift_π _ _
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun f => f ≫ biproduct.π (family2 (k := k)) 1) hι).trans hπ)
    exact (congrArg (fun f => coordinate (support3 2) (support2 1) f x) h).trans
      (congrFun (coordinate_cell (k := k) 124 126 124 (-1) (by decide) (by decide) (by decide)) x)
  · have h : biproduct.ι (family3 (k := k)) 2 ≫ d3 ≫ biproduct.π (family2 (k := k)) 2 = cell3_2_2 (k := k) := by
      have hι : biproduct.ι (family3 (k := k)) 2 ≫ d3 = column3_2 (k := k) := by
        unfold d3
        exact biproduct.ι_desc _ _
      have hπ : column3_2 (k := k) ≫ biproduct.π (family2 (k := k)) 2 = cell3_2_2 (k := k) := by
        unfold column3_2
        exact biproduct.lift_π _ _
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun f => f ≫ biproduct.π (family2 (k := k)) 2) hι).trans hπ)
    exact (congrArg (fun f => coordinate (support3 2) (support2 2) f x) h).trans
      (congrFun (coordinate_cell (k := k) 124 46 12 (1) (by decide) (by decide) (by decide)) x)
  · have h : biproduct.ι (family3 (k := k)) 2 ≫ d3 ≫ biproduct.π (family2 (k := k)) 3 = cell3_3_2 (k := k) := by
      have hι : biproduct.ι (family3 (k := k)) 2 ≫ d3 = column3_2 (k := k) := by
        unfold d3
        exact biproduct.ι_desc _ _
      have hπ : column3_2 (k := k) ≫ biproduct.π (family2 (k := k)) 3 = cell3_3_2 (k := k) := by
        unfold column3_2
        exact biproduct.lift_π _ _
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (fun f => f ≫ biproduct.π (family2 (k := k)) 3) hι).trans hπ)
    exact (congrArg (fun f => coordinate (support3 2) (support2 3) f x) h).trans
      (congrFun (coordinate_cell (k := k) 124 116 116 (1) (by decide) (by decide) (by decide)) x)

def intCoefficients4 (j : Fin 1) (i : Fin 3) : Grade → ℤ := (![![integralIndicator 108 (-1), integralIndicator 100 (-1), integralIndicator 108 (1)]] j) i

theorem coord_d4 (i : Fin 3) (x : Grade) :
    coordinate (support4 0) (support3 i) (d4 ≫ biproduct.π (family3 (k := k)) i) x =
      (intCoefficients4 0 i x : k) := by
  fin_cases i
  · have h : d4 ≫ biproduct.π (family3 (k := k)) 0 = cell4_0_0 (k := k) := by
      unfold d4 column4_0
      exact biproduct.lift_π _ _
    exact (congrArg (fun f => coordinate (support4 0) (support3 0) f x) h).trans
      (congrFun (coordinate_cell (k := k) 108 110 108 (-1) (by decide) (by decide) (by decide)) x)
  · have h : d4 ≫ biproduct.π (family3 (k := k)) 1 = cell4_1_0 (k := k) := by
      unfold d4 column4_0
      exact biproduct.lift_π _ _
    exact (congrArg (fun f => coordinate (support4 0) (support3 1) f x) h).trans
      (congrFun (coordinate_cell (k := k) 108 100 100 (-1) (by decide) (by decide) (by decide)) x)
  · have h : d4 ≫ biproduct.π (family3 (k := k)) 2 = cell4_2_0 (k := k) := by
      unfold d4 column4_0
      exact biproduct.lift_π _ _
    exact (congrArg (fun f => coordinate (support4 0) (support3 2) f x) h).trans
      (congrFun (coordinate_cell (k := k) 108 124 108 (1) (by decide) (by decide) (by decide)) x)

end P2506_01828.LadderCertificate.WidthFour

module

public import EHP.Certificates.ClosedDiameterCover

@[expose] public section
namespace EHP.Certificates.FiniteCircle

def quinticLaurentCells : List DiameterCell :=
  [⟨163/11200, 17972159/50000000, 99989409/100000000⟩,
   ⟨647/28000, 42913497/100000000, 99973299/100000000⟩,
   ⟨563/14000, 47070547/100000000, 99919107/100000000⟩,
   ⟨521/7000, 26293359/50000000, 49861317/50000000⟩,
   ⟨1/7, 29738423/50000000, 98974331/100000000⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
theorem quinticLaurentCells_checked :
    DiameterCell.covers 5 (21641/38808) (9/50) (3551/9900) (1/7) (3/500)
      quinticLaurentCells = true := by decide +kernel

end EHP.Certificates.FiniteCircle

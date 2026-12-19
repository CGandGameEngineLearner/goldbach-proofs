module

public import EHP.Certificates.ClosedDiameterCover

@[expose] public section
namespace EHP.Certificates.FiniteCircle

def octicLaurentCells : List DiameterCell :=
  [⟨283/1200, 76718067/100000000, 97179351/100000000⟩,
   ⟨211/600, 41739347/50000000, 5850783/6250000⟩,
   ⟨983/2400, 43876947/50000000, 9122727/10000000⟩,
   ⟨187/400, 11180283/12500000, 88399307/100000000⟩,
   ⟨2383/4800, 90933247/100000000, 17361211/20000000⟩,
   ⟨1261/2400, 45809479/50000000, 42542253/50000000⟩,
   ⟨887/1600, 46135261/50000000, 832267/1000000⟩,
   ⟨5461/9600, 23222847/25000000, 64253/78125⟩,
   ⟨7/12, 18638249/20000000, 40611643/50000000⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
theorem octicLaurentCells_checked :
    DiameterCell.covers 8 (512105/1046016) (53/100) (72713/158900) (7/12) (3/25)
      octicLaurentCells = true := by decide +kernel

end EHP.Certificates.FiniteCircle

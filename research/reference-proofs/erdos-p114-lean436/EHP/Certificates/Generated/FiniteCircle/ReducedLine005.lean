module

public import EHP.Certificates.ClosedDiameterCover

@[expose] public section
namespace EHP.Certificates.FiniteCircle

def quinticReducedLineCells : List DiameterCell :=
  [⟨535/36864, 850283/2000000, 24997367/25000000⟩,
   ⟨31/2048, 42889429/100000000, 99988543/100000000⟩,
   ⟨151/9216, 8650403/20000000, 6249161/6250000⟩,
   ⟨29/1536, 10985679/25000000, 3999287/4000000⟩,
   ⟨55/2304, 45206549/100000000, 99971503/100000000⟩,
   ⟨13/384, 1895117/4000000, 49971339/50000000⟩,
   ⟨31/576, 12701717/25000000, 24963767/25000000⟩,
   ⟨3/32, 55742679/100000000, 99559577/100000000⟩,
   ⟨25/144, 31143273/50000000, 24620357/25000000⟩,
   ⟨1/3, 70455597/100000000, 11785113/12500000⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
theorem quinticReducedLineCells_checked :
    DiameterCell.covers 5 (233/495) (9/50) (3551/9900) (1/3) (1/72)
      quinticReducedLineCells = true := by decide +kernel

end EHP.Certificates.FiniteCircle

module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P090

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 90) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-14949248) 24) (Dyadic.ofIntWithPrec (-14577207) 24)), (.Icc (Dyadic.ofIntWithPrec (-8128690) 24) (Dyadic.ofIntWithPrec (-7818240) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 17635351 24) (Dyadic.ofIntWithPrec 18248544 24)), (.Icc (Dyadic.ofIntWithPrec 5978196 24) (Dyadic.ofIntWithPrec 6536045 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8428105 24) (Dyadic.ofIntWithPrec 8844090 24)), (.Icc (Dyadic.ofIntWithPrec 335360 24) (Dyadic.ofIntWithPrec 743333 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-18808496) 24) (Dyadic.ofIntWithPrec (-18706288) 24)), (.Icc (Dyadic.ofIntWithPrec (-3073923) 24) (Dyadic.ofIntWithPrec (-2965706) 24))⟩
  F := (9529015 / 8388608)
  G := (4367991 / 8388608)
  gamma := (1730287 / 2097152)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P090

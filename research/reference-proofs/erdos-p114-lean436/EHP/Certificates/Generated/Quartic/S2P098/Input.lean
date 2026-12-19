module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P098

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 98) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-15685385) 24) (Dyadic.ofIntWithPrec (-15319994) 24)), (.Icc (Dyadic.ofIntWithPrec (-6565033) 24) (Dyadic.ofIntWithPrec (-6270526) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 18781260 24) (Dyadic.ofIntWithPrec 19395446 24)), (.Icc (Dyadic.ofIntWithPrec 4658554 24) (Dyadic.ofIntWithPrec 5208765 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8606302 24) (Dyadic.ofIntWithPrec 9012688 24)), (.Icc (Dyadic.ofIntWithPrec 307840 24) (Dyadic.ofIntWithPrec 707307 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-19573437) 24) (Dyadic.ofIntWithPrec (-19469332) 24)), (.Icc (Dyadic.ofIntWithPrec (-2800407) 24) (Dyadic.ofIntWithPrec (-2683527) 24))⟩
  F := (1235797 / 1048576)
  G := (8906333 / 16777216)
  gamma := (3430033 / 4194304)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P098

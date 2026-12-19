module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P123

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 123) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-16888659) 24) (Dyadic.ofIntWithPrec (-16604214) 24)), (.Icc (Dyadic.ofIntWithPrec (-1138714) 24) (Dyadic.ofIntWithPrec (-903048) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 21721618 24) (Dyadic.ofIntWithPrec 22204522 24)), (.Icc (Dyadic.ofIntWithPrec 467286 24) (Dyadic.ofIntWithPrec 937977 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 9547758 24) (Dyadic.ofIntWithPrec 9850061 24)), (.Icc (Dyadic.ofIntWithPrec (-36352) 24) (Dyadic.ofIntWithPrec 309065 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-22010285) 24) (Dyadic.ofIntWithPrec (-21917386) 24)), (.Icc (Dyadic.ofIntWithPrec (-707738) 24) (Dyadic.ofIntWithPrec (-561708) 24))⟩
  F := (22021661 / 16777216)
  G := (9763475 / 16777216)
  gamma := (6612999 / 8388608)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P123

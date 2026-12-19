module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P118

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 118) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-16793441) 24) (Dyadic.ofIntWithPrec (-16486354) 24)), (.Icc (Dyadic.ofIntWithPrec (-2269558) 24) (Dyadic.ofIntWithPrec (-2022988) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 21210574 24) (Dyadic.ofIntWithPrec 21736841 24)), (.Icc (Dyadic.ofIntWithPrec 1277679 24) (Dyadic.ofIntWithPrec 1767587 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 9298260 24) (Dyadic.ofIntWithPrec 9630379 24)), (.Icc (Dyadic.ofIntWithPrec 78094 24) (Dyadic.ofIntWithPrec 434919 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-21539278) 24) (Dyadic.ofIntWithPrec (-21441656) 24)), (.Icc (Dyadic.ofIntWithPrec (-1306486) 24) (Dyadic.ofIntWithPrec (-1166383) 24))⟩
  F := (21578865 / 16777216)
  G := (2384293 / 4194304)
  gamma := (13340153 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P118

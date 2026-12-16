module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P105

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 105) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-16198873) 24) (Dyadic.ofIntWithPrec (-15847290) 24)), (.Icc (Dyadic.ofIntWithPrec (-5116293) 24) (Dyadic.ofIntWithPrec (-4838215) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 19703171 24) (Dyadic.ofIntWithPrec 20302011 24)), (.Icc (Dyadic.ofIntWithPrec 3473979 24) (Dyadic.ofIntWithPrec 4008429 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8802411 24) (Dyadic.ofIntWithPrec 9191096 24)), (.Icc (Dyadic.ofIntWithPrec 259333 24) (Dyadic.ofIntWithPrec 646159 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-20261674) 24) (Dyadic.ofIntWithPrec (-20157826) 24)), (.Icc (Dyadic.ofIntWithPrec (-2422653) 24) (Dyadic.ofIntWithPrec (-2297826) 24))⟩
  F := (20405995 / 16777216)
  G := (9087695 / 16777216)
  gamma := (3400021 / 4194304)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P105

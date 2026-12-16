module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P100

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 100) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-15845051) 24) (Dyadic.ofIntWithPrec (-15482841) 24)), (.Icc (Dyadic.ofIntWithPrec (-6158281) 24) (Dyadic.ofIntWithPrec (-5868302) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 19052482 24) (Dyadic.ofIntWithPrec 19663903 24)), (.Icc (Dyadic.ofIntWithPrec 4322065 24) (Dyadic.ofIntWithPrec 4868563 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8658132 24) (Dyadic.ofIntWithPrec 9060362 24)), (.Icc (Dyadic.ofIntWithPrec 296654 24) (Dyadic.ofIntWithPrec 692930 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-19768814) 24) (Dyadic.ofIntWithPrec (-19664586) 24)), (.Icc (Dyadic.ofIntWithPrec (-2706560) 24) (Dyadic.ofIntWithPrec (-2587439) 24))⟩
  F := (1247077 / 1048576)
  G := (8954711 / 16777216)
  gamma := (1710893 / 2097152)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P100

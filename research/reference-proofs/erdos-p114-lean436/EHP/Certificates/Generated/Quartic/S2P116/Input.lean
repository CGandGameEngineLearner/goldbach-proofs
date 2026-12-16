module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P116

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 116) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-16734074) 24) (Dyadic.ofIntWithPrec (-16418694) 24)), (.Icc (Dyadic.ofIntWithPrec (-2717757) 24) (Dyadic.ofIntWithPrec (-2466535) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 20995796 24) (Dyadic.ofIntWithPrec 21537036 24)), (.Icc (Dyadic.ofIntWithPrec 1609855 24) (Dyadic.ofIntWithPrec 2107376 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 9208654 24) (Dyadic.ofIntWithPrec 9551471 24)), (.Icc (Dyadic.ofIntWithPrec 115843 24) (Dyadic.ofIntWithPrec 477427 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-21346075) 24) (Dyadic.ofIntWithPrec (-21246950) 24)), (.Icc (Dyadic.ofIntWithPrec (-1517713) 24) (Dyadic.ofIntWithPrec (-1379981) 24))⟩
  F := (10699981 / 8388608)
  G := (9456149 / 16777216)
  gamma := (13383519 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P116

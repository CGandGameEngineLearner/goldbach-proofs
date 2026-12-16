module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P122

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 122) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-16875753) 24) (Dyadic.ofIntWithPrec (-16586580) 24)), (.Icc (Dyadic.ofIntWithPrec (-1365803) 24) (Dyadic.ofIntWithPrec (-1128054) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 21622282 24) (Dyadic.ofIntWithPrec 22114525 24)), (.Icc (Dyadic.ofIntWithPrec 626585 24) (Dyadic.ofIntWithPrec 1101098 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 9494758 24) (Dyadic.ofIntWithPrec 9803370 24)), (.Icc (Dyadic.ofIntWithPrec (-10973) 24) (Dyadic.ofIntWithPrec 336641 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-21917752) 24) (Dyadic.ofIntWithPrec (-21823794) 24)), (.Icc (Dyadic.ofIntWithPrec (-835881) 24) (Dyadic.ofIntWithPrec (-691036) 24))⟩
  F := (21933685 / 16777216)
  G := (9715281 / 16777216)
  gamma := (6624749 / 8388608)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P122

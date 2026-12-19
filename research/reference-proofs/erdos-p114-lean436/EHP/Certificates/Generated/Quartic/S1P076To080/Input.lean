module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P076To080

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 1 (quarticParameterRange 76 80) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-17292198) 24) (Dyadic.ofIntWithPrec (-16277571) 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 32031742 24) (Dyadic.ofIntWithPrec 35071573 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 11959198 24) (Dyadic.ofIntWithPrec 13909288 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-34027106) 24) (Dyadic.ofIntWithPrec (-33014961) 24)), (.singleton 0)⟩
  F := (17013553 / 8388608)
  G := (843441 / 1048576)
  gamma := (11404577 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P076To080

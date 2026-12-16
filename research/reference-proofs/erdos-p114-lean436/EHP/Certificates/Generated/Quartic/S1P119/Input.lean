module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P119

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 1 (quarticParameterCell 119) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-17008282) 24) (Dyadic.ofIntWithPrec (-16549289) 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 23526888 24) (Dyadic.ofIntWithPrec 24378289 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 10591358 24) (Dyadic.ofIntWithPrec 11135818 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-24047101) 24) (Dyadic.ofIntWithPrec (-23850910) 24)), (.singleton 0)⟩
  F := (24047101 / 16777216)
  G := (5492267 / 8388608)
  gamma := (12705347 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P119

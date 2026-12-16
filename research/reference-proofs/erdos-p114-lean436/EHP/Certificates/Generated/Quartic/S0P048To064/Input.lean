module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S0P048To064

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 0 (quarticParameterRange 48 64) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec 15731793 24) (Dyadic.ofIntWithPrec 17892109 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec (-70371715) 24) (Dyadic.ofIntWithPrec (-56303586) 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec (-1415921) 24) (Dyadic.ofIntWithPrec 6861164 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-65986720) 24) (Dyadic.ofIntWithPrec (-60045111) 24)), (.singleton 0)⟩
  F := (2062085 / 524288)
  G := (201051 / 524288)
  gamma := (10003945 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S0P048To064

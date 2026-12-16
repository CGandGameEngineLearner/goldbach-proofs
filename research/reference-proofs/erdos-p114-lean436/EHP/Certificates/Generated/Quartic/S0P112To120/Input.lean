module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S0P112To120

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 0 (quarticParameterRange 112 120) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec 16103351 24) (Dyadic.ofIntWithPrec 17479279 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec (-72038298) 24) (Dyadic.ofIntWithPrec (-62410957) 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec (-2874686) 24) (Dyadic.ofIntWithPrec 2850927 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-69144857) 24) (Dyadic.ofIntWithPrec (-65022610) 24)), (.singleton 0)⟩
  F := (69144857 / 16777216)
  G := (2759223 / 16777216)
  gamma := (155101 / 262144)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S0P112To120

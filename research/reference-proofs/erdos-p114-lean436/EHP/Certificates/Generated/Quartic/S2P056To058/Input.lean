module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P056To058

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterRange 56 58) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-10645429) 24) (Dyadic.ofIntWithPrec (-10014357) 24)), (.Icc (Dyadic.ofIntWithPrec (-13534592) 24) (Dyadic.ofIntWithPrec (-12919547) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 11672238 24) (Dyadic.ofIntWithPrec 12599012 24)), (.Icc (Dyadic.ofIntWithPrec 10461897 24) (Dyadic.ofIntWithPrec 11375084 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 7860518 24) (Dyadic.ofIntWithPrec 8565919 24)), (.Icc (Dyadic.ofIntWithPrec 100362 24) (Dyadic.ofIntWithPrec 813822 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-16143893) 24) (Dyadic.ofIntWithPrec (-15991546) 24)), (.Icc (Dyadic.ofIntWithPrec (-2919759) 24) (Dyadic.ofIntWithPrec (-2761904) 24))⟩
  F := (16405799 / 16777216)
  G := (8358573 / 16777216)
  gamma := (7094617 / 8388608)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P056To058

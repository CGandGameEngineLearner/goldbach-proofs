module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P094

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 94) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-15336311) 24) (Dyadic.ofIntWithPrec (-14966393) 24)), (.Icc (Dyadic.ofIntWithPrec (-7359960) 24) (Dyadic.ofIntWithPrec (-7056985) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 18220361 24) (Dyadic.ofIntWithPrec 18836380 24)), (.Icc (Dyadic.ofIntWithPrec 5324404 24) (Dyadic.ofIntWithPrec 5879931 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8511704 24) (Dyadic.ofIntWithPrec 8924276 24)), (.Icc (Dyadic.ofIntWithPrec 324750 24) (Dyadic.ofIntWithPrec 729383 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-19187190) 24) (Dyadic.ofIntWithPrec (-19083764) 24)), (.Icc (Dyadic.ofIntWithPrec (-2956724) 24) (Dyadic.ofIntWithPrec (-2844239) 24))⟩
  F := (19413667 / 16777216)
  G := (4408417 / 8388608)
  gamma := (13783119 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P094

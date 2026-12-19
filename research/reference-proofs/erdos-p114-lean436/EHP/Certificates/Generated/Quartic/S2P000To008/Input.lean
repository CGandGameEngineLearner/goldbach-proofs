module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P000To008

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterRange 0 8) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-1545233) 24) (Dyadic.ofIntWithPrec 2 24)), (.Icc (Dyadic.ofIntWithPrec (-16856930) 24) (Dyadic.ofIntWithPrec (-16628163) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec (-2) 24) (Dyadic.ofIntWithPrec 1788947 24)), (.Icc (Dyadic.ofIntWithPrec 14007626 24) (Dyadic.ofIntWithPrec 14291436 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 7897516 24) (Dyadic.ofIntWithPrec 8132313 24)), (.Icc (Dyadic.ofIntWithPrec (-738653) 24) (Dyadic.ofIntWithPrec 811211 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-14223857) 24) (Dyadic.ofIntWithPrec (-14177478) 24)), (.Icc (Dyadic.ofIntWithPrec (-476624) 24) (Dyadic.ofIntWithPrec 2 24))⟩
  F := (444745 / 524288)
  G := (8060385 / 16777216)
  gamma := (14433015 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P000To008

module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P068To070

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterRange 68 70) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-12479697) 24) (Dyadic.ofIntWithPrec (-11784332) 24)), (.Icc (Dyadic.ofIntWithPrec (-11922651) 24) (Dyadic.ofIntWithPrec (-11273501) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 13849870 24) (Dyadic.ofIntWithPrec 14920401 24)), (.Icc (Dyadic.ofIntWithPrec 8931133 24) (Dyadic.ofIntWithPrec 9963612 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 7934562 24) (Dyadic.ofIntWithPrec 8716610 24)), (.Icc (Dyadic.ofIntWithPrec 125979 24) (Dyadic.ofIntWithPrec 904829 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-17005296) 24) (Dyadic.ofIntWithPrec (-16828984) 24)), (.Icc (Dyadic.ofIntWithPrec (-3195758) 24) (Dyadic.ofIntWithPrec (-3019813) 24))⟩
  F := (17302975 / 16777216)
  G := (8488595 / 16777216)
  gamma := (14078267 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P068To070

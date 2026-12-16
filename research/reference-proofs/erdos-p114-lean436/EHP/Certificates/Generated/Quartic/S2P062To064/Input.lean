module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P062To064

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterRange 62 64) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-11588798) 24) (Dyadic.ofIntWithPrec (-10923463) 24)), (.Icc (Dyadic.ofIntWithPrec (-12767784) 24) (Dyadic.ofIntWithPrec (-12130763) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 12779936 24) (Dyadic.ofIntWithPrec 13781255 24)), (.Icc (Dyadic.ofIntWithPrec 9724456 24) (Dyadic.ofIntWithPrec 10702919 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 7891288 24) (Dyadic.ofIntWithPrec 8639023 24)), (.Icc (Dyadic.ofIntWithPrec 114421 24) (Dyadic.ofIntWithPrec 863991 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-16557174) 24) (Dyadic.ofIntWithPrec (-16392255) 24)), (.Icc (Dyadic.ofIntWithPrec (-3080677) 24) (Dyadic.ofIntWithPrec (-2914201) 24))⟩
  F := (16841335 / 16777216)
  G := (8419997 / 16777216)
  gamma := (14136515 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P062To064

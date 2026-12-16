module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P082To084

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 1 (quarticParameterRange 82 84) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-17050050) 24) (Dyadic.ofIntWithPrec (-16508748) 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 31500763 24) (Dyadic.ofIntWithPrec 33041312 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 12394254 24) (Dyadic.ofIntWithPrec 13387346 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-32512592) 24) (Dyadic.ofIntWithPrec (-32013028) 24)), (.singleton 0)⟩
  F := (2032037 / 1048576)
  G := (13173125 / 16777216)
  gamma := (5768167 / 8388608)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P082To084

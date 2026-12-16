module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P016To024

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 1 (quarticParameterRange 16 24) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-17301654) 24) (Dyadic.ofIntWithPrec (-16268674) 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 45861749 24) (Dyadic.ofIntWithPrec 50772041 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8487686 24) (Dyadic.ofIntWithPrec 11449364 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-49233075) 24) (Dyadic.ofIntWithPrec (-47295331) 24)), (.singleton 0)⟩
  F := (49233075 / 16777216)
  G := (11102319 / 16777216)
  gamma := (10538185 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P016To024

module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P096To098

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 1 (quarticParameterRange 96 98) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-17108179) 24) (Dyadic.ofIntWithPrec (-16452656) 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 28065147 24) (Dyadic.ofIntWithPrec 29664450 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 11978920 24) (Dyadic.ofIntWithPrec 13019262 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-29090587) 24) (Dyadic.ofIntWithPrec (-28618782) 24)), (.singleton 0)⟩
  F := (29090587 / 16777216)
  G := (12767403 / 16777216)
  gamma := (11895435 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P096To098

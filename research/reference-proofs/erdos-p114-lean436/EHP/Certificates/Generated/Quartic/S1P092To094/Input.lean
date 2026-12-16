module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P092To094

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 1 (quarticParameterRange 92 94) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-17089938) 24) (Dyadic.ofIntWithPrec (-16470216) 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 29026228 24) (Dyadic.ofIntWithPrec 30608605 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 12145199 24) (Dyadic.ofIntWithPrec 13172774 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-30048514) 24) (Dyadic.ofIntWithPrec (-29567264) 24)), (.singleton 0)⟩
  F := (15024257 / 8388608)
  G := (3232933 / 4194304)
  gamma := (5892279 / 8388608)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P092To094

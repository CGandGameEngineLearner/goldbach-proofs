module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P048To056

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 1 (quarticParameterRange 48 56) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-17533598) 24) (Dyadic.ofIntWithPrec (-16053464) 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 37482700 24) (Dyadic.ofIntWithPrec 43096551 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 10539475 24) (Dyadic.ofIntWithPrec 14037940 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-41237415) 24) (Dyadic.ofIntWithPrec (-39172560) 24)), (.singleton 0)⟩
  F := (41237415 / 16777216)
  G := (13432359 / 16777216)
  gamma := (5458709 / 8388608)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P048To056

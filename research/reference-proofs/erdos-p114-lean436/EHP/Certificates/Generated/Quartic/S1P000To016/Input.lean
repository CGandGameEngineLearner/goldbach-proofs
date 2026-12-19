module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P000To016

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 1 (quarticParameterRange 0 16) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-17706260) 24) (Dyadic.ofIntWithPrec (-15896919) 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 46649828 24) (Dyadic.ofIntWithPrec 55857941 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 6178368 24) (Dyadic.ofIntWithPrec 11674365 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-52927095) 24) (Dyadic.ofIntWithPrec (-49233070) 24)), (.singleton 0)⟩
  F := (52927095 / 16777216)
  G := (11061815 / 16777216)
  gamma := (10397145 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P000To016

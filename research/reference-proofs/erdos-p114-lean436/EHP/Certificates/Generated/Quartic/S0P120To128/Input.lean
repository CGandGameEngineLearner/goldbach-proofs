module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S0P120To128

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 0 (quarticParameterRange 120 128) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec 16094180 24) (Dyadic.ofIntWithPrec 17489240 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec (-72153985) 24) (Dyadic.ofIntWithPrec (-62385910) 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec (-2948595) 24) (Dyadic.ofIntWithPrec 2865763 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-69216453) 24) (Dyadic.ofIntWithPrec (-65033555) 24)), (.singleton 0)⟩
  F := (69216453 / 16777216)
  G := (353569 / 2097152)
  gamma := (9924769 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S0P120To128

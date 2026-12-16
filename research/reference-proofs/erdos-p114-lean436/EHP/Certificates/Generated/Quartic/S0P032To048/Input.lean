module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S0P032To048

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 0 (quarticParameterRange 32 48) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec 15803303 24) (Dyadic.ofIntWithPrec 17811149 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec (-67184438) 24) (Dyadic.ofIntWithPrec (-54672376) 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 544917 24) (Dyadic.ofIntWithPrec 7798346 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-63284407) 24) (Dyadic.ofIntWithPrec (-58041672) 24)), (.singleton 0)⟩
  F := (63284407 / 16777216)
  G := (7345655 / 16777216)
  gamma := (10074823 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S0P032To048

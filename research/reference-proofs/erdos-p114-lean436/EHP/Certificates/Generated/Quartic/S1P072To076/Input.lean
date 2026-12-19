module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P072To076

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 1 (quarticParameterRange 72 76) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-17266262) 24) (Dyadic.ofIntWithPrec (-16302021) 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 33063329 24) (Dyadic.ofIntWithPrec 36069012 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 11956708 24) (Dyadic.ofIntWithPrec 13876945 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-35047406) 24) (Dyadic.ofIntWithPrec (-34027101) 24)), (.singleton 0)⟩
  F := (17523703 / 8388608)
  G := (13483899 / 16777216)
  gamma := (5661475 / 8388608)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P072To076

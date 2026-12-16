module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P090To092

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 1 (quarticParameterRange 90 92) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-17081339) 24) (Dyadic.ofIntWithPrec (-16478508) 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 29513518 24) (Dyadic.ofIntWithPrec 31087502 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 12213896 24) (Dyadic.ofIntWithPrec 13234834 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-30534012) 24) (Dyadic.ofIntWithPrec (-30048509) 24)), (.singleton 0)⟩
  F := (7633503 / 4194304)
  G := (6499599 / 8388608)
  gamma := (5865875 / 8388608)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P090To092

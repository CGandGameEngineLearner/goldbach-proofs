module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S0P064To072

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 0 (quarticParameterRange 64 72) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec 16217483 24) (Dyadic.ofIntWithPrec 17356268 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec (-68355527) 24) (Dyadic.ofIntWithPrec (-60743960) 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec (-440482) 24) (Dyadic.ofIntWithPrec 3962357 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-66075013) 24) (Dyadic.ofIntWithPrec (-62840479) 24)), (.singleton 0)⟩
  F := (66075013 / 16777216)
  G := (1915081 / 8388608)
  gamma := (1250213 / 2097152)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S0P064To072

module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S0P096To104

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 0 (quarticParameterRange 96 104) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec 16136695 24) (Dyadic.ofIntWithPrec 17443162 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec (-71402003) 24) (Dyadic.ofIntWithPrec (-62315387) 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec (-2455489) 24) (Dyadic.ofIntWithPrec 2923006 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-68676025) 24) (Dyadic.ofIntWithPrec (-64788891) 24)), (.singleton 0)⟩
  F := (68676025 / 16777216)
  G := (702853 / 4194304)
  gamma := (9937629 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S0P096To104

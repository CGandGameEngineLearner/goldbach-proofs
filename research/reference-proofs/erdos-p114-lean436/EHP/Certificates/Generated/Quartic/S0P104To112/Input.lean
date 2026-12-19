module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S0P104To112

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 0 (quarticParameterRange 104 112) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec 16118391 24) (Dyadic.ofIntWithPrec 17462969 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec (-71791964) 24) (Dyadic.ofIntWithPrec (-62403270) 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec (-2713796) 24) (Dyadic.ofIntWithPrec 2859643 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-68972775) 24) (Dyadic.ofIntWithPrec (-64953938) 24)), (.singleton 0)⟩
  F := (68972775 / 16777216)
  G := (686837 / 4194304)
  gamma := (9930549 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S0P104To112

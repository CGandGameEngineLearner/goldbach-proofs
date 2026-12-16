module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S0P016To032

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 0 (quarticParameterRange 16 32) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec 15871557 24) (Dyadic.ofIntWithPrec 17734553 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec (-63554587) 24) (Dyadic.ofIntWithPrec (-52570562) 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 2498024 24) (Dyadic.ofIntWithPrec 8915511 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-60123828) 24) (Dyadic.ofIntWithPrec (-55570320) 24)), (.singleton 0)⟩
  F := (15030957 / 4194304)
  G := (131785 / 262144)
  gamma := (10163845 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S0P016To032

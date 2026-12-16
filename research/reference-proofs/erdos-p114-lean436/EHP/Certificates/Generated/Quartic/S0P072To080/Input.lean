module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S0P072To080

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 0 (quarticParameterRange 72 80) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec 16197439 24) (Dyadic.ofIntWithPrec 17377746 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec (-69336458) 24) (Dyadic.ofIntWithPrec (-61337741) 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec (-1082895) 24) (Dyadic.ofIntWithPrec 3578775 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-66940380) 24) (Dyadic.ofIntWithPrec (-63533277) 24)), (.singleton 0)⟩
  F := (16735095 / 4194304)
  G := (1727551 / 8388608)
  gamma := (2494993 / 4194304)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S0P072To080

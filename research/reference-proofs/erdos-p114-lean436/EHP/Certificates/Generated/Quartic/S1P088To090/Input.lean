module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P088To090

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 1 (quarticParameterRange 88 90) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-17073065) 24) (Dyadic.ofIntWithPrec (-16486493) 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 30004906 24) (Dyadic.ofIntWithPrec 31570523 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 12273057 24) (Dyadic.ofIntWithPrec 13287214 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-31023460) 24) (Dyadic.ofIntWithPrec (-30534007) 24)), (.singleton 0)⟩
  F := (7755865 / 4194304)
  G := (6528485 / 8388608)
  gamma := (5840297 / 8388608)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P088To090

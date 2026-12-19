module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P080To082

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 1 (quarticParameterRange 80 82) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-17042933) 24) (Dyadic.ofIntWithPrec (-16515642) 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 32005687 24) (Dyadic.ofIntWithPrec 33537850 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 12416255 24) (Dyadic.ofIntWithPrec 13402124 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-33014966) 24) (Dyadic.ofIntWithPrec (-32512587) 24)), (.singleton 0)⟩
  F := (16507483 / 8388608)
  G := (13193173 / 16777216)
  gamma := (11491103 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P080To082

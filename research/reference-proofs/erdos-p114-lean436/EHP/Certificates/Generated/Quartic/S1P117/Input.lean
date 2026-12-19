module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P117

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 1 (quarticParameterCell 117) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-17001154) 24) (Dyadic.ofIntWithPrec (-16556228) 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 23926207 24) (Dyadic.ofIntWithPrec 24772567 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 10785642 24) (Dyadic.ofIntWithPrec 11329184 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-24446269) 24) (Dyadic.ofIntWithPrec (-24245564) 24)), (.singleton 0)⟩
  F := (24446269 / 16777216)
  G := (11179959 / 16777216)
  gamma := (6310369 / 8388608)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P117

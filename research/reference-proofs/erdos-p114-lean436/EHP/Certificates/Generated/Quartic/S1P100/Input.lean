module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P100

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 1 (quarticParameterCell 100) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-16950391) 24) (Dyadic.ofIntWithPrec (-16605810) 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 27635703 24) (Dyadic.ofIntWithPrec 28442781 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 12059096 24) (Dyadic.ofIntWithPrec 12584479 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-28152197) 24) (Dyadic.ofIntWithPrec (-27920956) 24)), (.singleton 0)⟩
  F := (28152197 / 16777216)
  G := (12455911 / 16777216)
  gamma := (12013889 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P100

module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P119

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 119) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-16818596) 24) (Dyadic.ofIntWithPrec (-16515828) 24)), (.Icc (Dyadic.ofIntWithPrec (-2044444) 24) (Dyadic.ofIntWithPrec (-1800146) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 21315702 24) (Dyadic.ofIntWithPrec 21833970 24)), (.Icc (Dyadic.ofIntWithPrec 1113071 24) (Dyadic.ofIntWithPrec 1599136 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 9345156 24) (Dyadic.ofIntWithPrec 9671660 24)), (.Icc (Dyadic.ofIntWithPrec 57593 24) (Dyadic.ofIntWithPrec 412067 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-21634995) 24) (Dyadic.ofIntWithPrec (-21538206) 24)), (.Icc (Dyadic.ofIntWithPrec (-1194970) 24) (Dyadic.ofIntWithPrec (-1053682) 24))⟩
  F := (21667971 / 16777216)
  G := (2394903 / 4194304)
  gamma := (13317985 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P119

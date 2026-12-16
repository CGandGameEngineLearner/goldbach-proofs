module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P060To062

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterRange 60 62) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-11279853) 24) (Dyadic.ofIntWithPrec (-10625553) 24)), (.Icc (Dyadic.ofIntWithPrec (-13032170) 24) (Dyadic.ofIntWithPrec (-12401370) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 12414776 24) (Dyadic.ofIntWithPrec 13391686 24)), (.Icc (Dyadic.ofIntWithPrec 9976667 24) (Dyadic.ofIntWithPrec 10934550 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 7879608 24) (Dyadic.ofIntWithPrec 8614228 24)), (.Icc (Dyadic.ofIntWithPrec 109929 24) (Dyadic.ofIntWithPrec 848279 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-16415450) 24) (Dyadic.ofIntWithPrec (-16254600) 24)), (.Icc (Dyadic.ofIntWithPrec (-3031836) 24) (Dyadic.ofIntWithPrec (-2868329) 24))⟩
  F := (16693083 / 16777216)
  G := (8398803 / 16777216)
  gamma := (7077343 / 8388608)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P060To062

module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P091

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 91) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-15049466) 24) (Dyadic.ofIntWithPrec (-14677734) 24)), (.Icc (Dyadic.ofIntWithPrec (-7939049) 24) (Dyadic.ofIntWithPrec (-7630362) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 17783828 24) (Dyadic.ofIntWithPrec 18398145 24)), (.Icc (Dyadic.ofIntWithPrec 5816032 24) (Dyadic.ofIntWithPrec 6373591 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8448039 24) (Dyadic.ofIntWithPrec 8863426 24)), (.Icc (Dyadic.ofIntWithPrec 333239 24) (Dyadic.ofIntWithPrec 740560 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-18902368) 24) (Dyadic.ofIntWithPrec (-18799808) 24)), (.Icc (Dyadic.ofIntWithPrec (-3048120) 24) (Dyadic.ofIntWithPrec (-2938849) 24))⟩
  F := (19146555 / 16777216)
  G := (4377723 / 8388608)
  gamma := (13827847 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P091

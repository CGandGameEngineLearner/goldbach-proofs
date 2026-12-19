module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P108

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 108) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-16378886) 24) (Dyadic.ofIntWithPrec (-16035484) 24)), (.Icc (Dyadic.ofIntWithPrec (-4475288) 24) (Dyadic.ofIntWithPrec (-4204580) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 20074640 24) (Dyadic.ofIntWithPrec 20661912 24)), (.Icc (Dyadic.ofIntWithPrec 2962943 24) (Dyadic.ofIntWithPrec 3488503 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8900108 24) (Dyadic.ofIntWithPrec 9278478 24)), (.Icc (Dyadic.ofIntWithPrec 229529 24) (Dyadic.ofIntWithPrec 609888 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-20558879) 24) (Dyadic.ofIntWithPrec (-20455761) 24)), (.Icc (Dyadic.ofIntWithPrec (-2216147) 24) (Dyadic.ofIntWithPrec (-2087836) 24))⟩
  F := (20677979 / 16777216)
  G := (9176801 / 16777216)
  gamma := (13544555 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P108

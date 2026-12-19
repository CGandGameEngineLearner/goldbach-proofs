module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P095

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 95) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-15427220) 24) (Dyadic.ofIntWithPrec (-15058206) 24)), (.Icc (Dyadic.ofIntWithPrec (-7163620) 24) (Dyadic.ofIntWithPrec (-6862679) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 18362871 24) (Dyadic.ofIntWithPrec 18978882 24)), (.Icc (Dyadic.ofIntWithPrec 5158958 24) (Dyadic.ofIntWithPrec 5713429 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8534274 24) (Dyadic.ofIntWithPrec 8945562 24)), (.Icc (Dyadic.ofIntWithPrec 321157 24) (Dyadic.ofIntWithPrec 724660 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-19283113) 24) (Dyadic.ofIntWithPrec (-19179464) 24)), (.Icc (Dyadic.ofIntWithPrec (-2921436) 24) (Dyadic.ofIntWithPrec (-2807864) 24))⟩
  F := (19503159 / 16777216)
  G := (8838353 / 16777216)
  gamma := (13767737 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P095
